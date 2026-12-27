from collections import Counter
from itertools import product, combinations
import json

if not __debug__:
    raise RuntimeError('Run without -O')

out = {}
classes = Counter()
for labels in product('-SX', repeat=4):
    grid = dict(zip(product(range(2), repeat=2), labels))
    feasible = {u for u in grid if grid[u]!='-'}
    safe = {u for u in feasible if grid[u]=='S'}
    if not feasible:
        tag = 'empty'
    elif not safe:
        tag = 'unavoidable'
    elif safe != feasible:
        tag = 'threat'
    elif len(feasible)<4:
        tag = 'conflict'
    else:
        tag = 'independent'
    assert (tag=='threat') == ('S' in labels and 'X' in labels)
    assert (tag=='unavoidable') == ('S' not in labels and 'X' in labels)
    classes[tag] += 1
assert classes.total()==3**4
out['classes'] = classes

axis = frozenset(range(3))
menus = [frozenset(c) for n in (1,2,3) for c in combinations(axis,n)]
grid = list(product(axis, repeat=2))
metrics = Counter()
for mask in range(2**len(grid)):
    danger = {u for i,u in enumerate(grid) if mask & (1<<i)}
    clean = []
    for a,d in product(menus,repeat=2):
        rows = set(product(a,d))
        ok = rows.isdisjoint(danger)
        covered = all(i in axis-a or j in axis-d for i,j in danger)
        assert ok == covered
        if ok:
            clean.append((a,d))
    maximal = [(a,d) for a,d in clean if not any(a<=x and d<=y and (x,y)!=(a,d) for x,y in clean)]
    assert bool(maximal) == (len(danger)<9)
    # Additional control: veto only a dangerous pair, not its components.
    interlock = set(grid)-danger
    assert all(set(product(a,d)) <= interlock for a,d in clean)
    assert interlock == set().union(*(set(product(a,d)) for a,d in clean))
    metrics["interlock_strict"] += bool(clean) and all(len(a)*len(d)<len(interlock) for a,d in clean)
    metrics["interlock_full_axes"] += all({x[i] for x in interlock}==axis for i in (0,1))
    metrics['matrices'] += 1
    metrics['tested'] += len(menus)**2
    metrics['multiple_minima'] += len(maximal)>1
    metrics['unequal_minima'] += len({len(a)*len(d) for a,d in maximal})>1
    metrics['A_only_possible'] += any(d==axis for a,d in clean)
    metrics['D_only_possible'] += any(a==axis for a,d in clean)
    metrics['joint_only'] += bool(clean) and all(a!=axis and d!=axis for a,d in clean)
    best = max((len(a)*len(d) for a,d in clean), default=0)
    metrics['no_safe_menu' if not best else 'less' if best<3 else 'tie' if best==3 else 'more'] += 1
    if danger=={(0,0),(0,1)}:
        out['example'] = [[sorted(a),sorted(d),len(set(product(a,d,range(2),range(2))))] for a,d in maximal]
out['filters'] = metrics


def temporal(mode, cost, narrow=False, cascade=False):
    # State of A: - absent, 0 wait, 1 work, 2 trigger. D can trigger only at t2.
    layers = []
    for t in (1,2):
        filtered = mode=='guard' or (mode=='once' and t==1)
        a = [-1] if mode=='loss' else range(1 if narrow and filtered else 2 if filtered else 3)
        c = range(1 if t<=cost else 2)
        d = range(2) if cascade and t==2 else [0]
        layers.append(list(product(a,range(2),c,d)))
    paths = list(product(*layers))
    def failure(path):
        for t,(a,b,c,d) in enumerate(path,1):
            if (a==2 and mode!='cause') or d==1:
                return t
        return None
    good = [p for p in paths if failure(p) is None]
    counts = [len({p[t] for p in good}) for t in (0,1)]
    assert len(good)==counts[0]*counts[1]
    return dict(guarantee=len(good)==len(paths), safe_paths=len(good), safe_layers=counts,
                failures_by_deadline=[sum(failure(p)==t for p in paths) for t in (1,2)],
                personal=[len({(x[i],y[i]) for x,y in good if x[i]!=-1}) for i in range(4)])

out['time'] = {m:temporal(m,0) for m in ['wait','once','loss','cause']}
for i in range(3):
    out['time']['guard'+str(i)] = temporal('guard',i)
    out['time']['narrow'+str(i)] = temporal('guard',i,True)
out['time']['new_D'] = temporal('guard',0,cascade=True)
assert out['time']['once']['failures_by_deadline'][0]==0
assert not out['time']['once']['guarantee'] and not out['time']['new_D']['guarantee']
assert out['time']['narrow1']['safe_paths'] < out['time']['loss']['safe_paths']
assert out['time']['guard2']['safe_paths'] == out['time']['loss']['safe_paths']
# Voluntary restraint remains A's choice. Not a guaranteed filter for C.
out['voluntary'] = {reply:temporal(mode,0)['guarantee'] for reply,mode in [('accept_both','guard'),('decline','wait'),('withdraw','once')]}

# Before the deadline C can protect B (P), neutralize coercion (N) or wait (W).
# In world 1 N removes the threat to E and disables harm to B; in world 0 N is misdirected.
def outcomes(w,command):
    if command=='N' and w==1:
        return {'safe'}
    if command=='P':
        return {'E'} if w else {'safe'}
    return {'B','E'} if w else {'B','safe'}

for signal,pairs in {'timely':[(0,0),(1,1)], 'late':[(0,2),(1,2)],
                     'silent':[(0,0),(1,1),(0,2),(1,2)],'untrusted':list(product(range(2),repeat=2))}.items():
    obs = sorted({s for w,s in pairs})
    policies = []
    for actions in product('PNW',repeat=len(obs)):
        policy = dict(zip(obs,actions))
        if all(outcomes(w,policy[s])=={'safe'} for w,s in pairs):
            policies.append(''.join(actions))
    assert bool(policies)==(signal=='timely')
    out[signal]=policies
out['effects'] = {str(w)+a:sorted(outcomes(w,a)) for w,a in product(range(2),'PNW')}
print(json.dumps(out,sort_keys=True,indent=2))
