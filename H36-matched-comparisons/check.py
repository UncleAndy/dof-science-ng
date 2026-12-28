from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Assertions required')


pairs = list(product(range(2),repeat=2))
menus = {m:[p for i,p in enumerate(pairs) if m & (1<<i)] for m in range(1,16)}


def profile(a,b):
    tree = {p:menus[b] for p in menus[a]}
    paths = {(p,q) for p in tree for q in tree[p]}
    for m in (a,b):
        forbidden = set(pairs)-set(menus[m])
        assert len(menus[m]) == 2*2-len(forbidden)
    for actor in (0,1):
        own = {(p[actor],q[actor]) for p,q in paths}
        assert own == set(product({p[actor] for p in tree},{p[actor] for p in menus[b]}))
    assert len(paths) == a.bit_count()*b.bit_count()
    return (len(tree),len(menus[b])), (len(tree),len(paths))


def order(x,y):
    if x == y:
        return 'equal'
    if all(a>=b for a,b in zip(x,y)):
        return 'A'
    if all(a<=b for a,b in zip(x,y)):
        return 'B'
    return 'cross'


models = {m:profile(*m) for m in product(menus,repeat=2)}
counts,local,historical,joint = Counter(),Counter(),Counter(),Counter()
witnesses = {}
for x,y in product(models,repeat=2):
    a,f = models[x]
    b,g = models[y]
    u,v = order(a,b),order(f,g)
    local[u] += 1
    historical[v] += 1
    joint[u+':'+v] += 1
    for left,right,verdict,root in [(a,b,u,2),(f,g,v,1)]:
        diff = [r-s for r,s in zip(left,right)]
        assert diff == [(r-root)-(s-root) for r,s in zip(left,right)]
        assert (verdict == 'A') == (min(diff)>=0 and max(diff)>0)
        assert (verdict == 'B') == (max(diff)<=0 and min(diff)<0)
    counts['different'] += u!=v
    counts['win_no_growth'] += a[1] > b[1] and a[1] <= 2
    counts['growth_no_win'] += a[1] > 2 and a[1] <= b[1]
    if u!=v:
        witnesses.setdefault(u+':'+v, [x,y,a,b,f,g])
# Enlarged root: A has four policies including idle, B a single action.
fall = [4,len(menus[3]),len(menus[1])]
assert fall[0] > fall[1] > fall[2]
wrong = [3-4,2-2]
assert wrong[0] < wrong[1] and 3 > 2
mixed = {pairs[0]:menus[1],pairs[1]:menus[15]}
same = {pairs[0]:menus[3],pairs[1]:menus[3]}
heterogeneous = [[len(v) for v in tree.values()] for tree in (mixed,same)]
assert sum(heterogeneous[0]) > sum(heterogeneous[1]) and order(*heterogeneous)=='cross'
result = dict(local=local, historical=historical, joint=joint, counts=counts, witnesses=witnesses,
              fall=fall, wrong=wrong, heterogeneous=heterogeneous)

assert sum(local.values()) == 15**4 and counts['different'] == 7848
print(json.dumps(result, sort_keys=True, indent=2))
