from collections import Counter
from itertools import product, combinations, permutations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

# O: independent optical observation, R: radio transmission.
plans = set(product('OR',repeat=2))

def assign(windows,jobs):
    return any(all(t==slot[0] for t,slot in zip(jobs,choice))
               for choice in permutations(windows,len(jobs)))

slots = list(product(range(2),repeat=2))
checks = 0
for mask in range(16):
    windows = [s for i,s in enumerate(slots) if mask>>i & 1]
    for service in product(range(2),repeat=2):
        for p in plans:
            jobs = [t for t in range(2) for _ in range(service[t]+(p[t]=='R'))]
            assert assign(windows,jobs)==all(jobs.count(t)<=sum(s[0]==t for s in windows) for t in range(2))
            checks += 1
out['capacity_checks'] = checks


def evaluate(mode):
    safe,failed,allowed,guaranteed = set(),set(),set(),set()
    for p in plans:
        menus = []
        for t,act in enumerate(p):
            manual = mode in ('shared','parallel','interrupt','backup') or (mode=='setup' and t==0)
            free = 2 if mode=='parallel' else 1
            fits = assign([(t,k) for k in range(free)], [t]*(manual+(act=='R')))
            if not fits and mode not in ('interrupt','backup'):
                break
            protected = mode=='auto' or (mode=='once' and t==0) or (manual and (fits or mode=='backup')) or (mode=='setup' and t==1)
            menus.append('-' if mode=='loss' else '01' if protected else '012')
        if len(menus)!=2:
            continue
        allowed.add(''.join(p))
        if mode=='cause' or all('2' not in menu for menu in menus):
            guaranteed.add(''.join(p))
        for a in product(*menus):
            for b in product('01',repeat=2):
                path = tuple(zip(a,b,p))
                if '2' in a and mode!='cause':
                    failed.add(path[:a.index('2')+1])
                else:
                    safe.add(path)
    assert guaranteed == {p for p in allowed if not any(p.startswith(''.join(u[2] for u in pre)) for pre in failed)}
    return dict(C=sorted(allowed),guaranteed=sorted(guaranteed),safe=len(safe),
                failures=[sum(len(x)==t for x in failed) for t in (1,2)],
                personal=[len({(x[i],y[i]) for x,y in safe if x[i]!='-'}) for i in range(3)])

out['modes'] = {k:evaluate(k) for k in ('wait','once','auto','parallel','setup','shared','interrupt','backup','cause','loss')}
ref_data=json.loads((Path(__file__).resolve().parents[1]/'H12-conflicts/results.json').read_text())['time']
for key,ref in {'wait':'wait','once':'once','auto':'guard0','parallel':'guard0','setup':'guard1','shared':'guard2','cause':'cause','loss':'loss'}.items():
    m=out['modes'][key]
    assert m['safe']==ref_data[ref]['safe_paths'] and m['personal']==ref_data[ref]['personal'][:3]
# The same two deadlines, but a decision now may delay the next call.
out['deadlines'] = {str(d):[name for name,ready in [('now',1),('resume',2),('never',3)] if ready<=d] for d in (1,2)}
out['negotiation'] = {name:sorted({'observe','radio'}|({'talk'} if present else set())) for name,present in [('keep',True),('loss',False)]}
worlds = {0:{'observe','radio','talk'},1:{'observe','radio','relay'}}
out['forecast'] = {key:dict(possible=sorted(set.union(*(worlds[w] for w in states))),
    certain=sorted(set.intersection(*(worlds[w] for w in states)))) for key,states in [('before',[0,1]),('signal',[0]),('no_reply',[0,1])]}
out['actual_change'] = sorted(worlds[0]-{'radio'})


# Exploratory deadline control: actions lead to states with explicit elapsed time.
for deadline in (1,2):
    reached = {}
    for action,(state,elapsed) in {"wait":("start",1),"reversible":("trial",1),"commit":("done",1)}.items():
        edges={"trial":["start","done"],"start":["trial","done"],"done":["done"]}
        current={state}
        for t in range(elapsed,deadline):
            current={y for x in current for y in edges[x]}
        reached[action]=sorted(current)
    out["by"+str(deadline)]=reached
    assert ("done" in reached["reversible"])==(deadline==2)

print(json.dumps(out, sort_keys=True, indent=2))
