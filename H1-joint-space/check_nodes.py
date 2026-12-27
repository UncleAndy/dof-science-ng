"""Additional check: reconstruct ordered histories, not just their counts."""
from itertools import product
from math import prod
import json

if not __debug__:
    raise RuntimeError('Assertions required')


def local(menus, bans):
    candidates = set(product(*menus))
    excluded = candidates.intersection(set().union(*bans))
    n = prod(map(len, menus))-len(excluded)
    choices = candidates-excluded
    assert len(choices)==n
    return choices


menus = ('01', '01')
U = sorted(product(*menus))
edges = list(product(U, repeat=2))


def decode(mask):
    # Four bits per predecessor; excluded bits encode its local prohibitions.
    return {x: local(menus, [{y for j,y in enumerate(U) if not (mask >> (4*i+j)) & 1}])
            for i,x in enumerate(U)}


both = full_personal = 0
for mask in range(1<<len(edges)):
    direct = {e for j,e in enumerate(edges) if mask & (1<<j)}
    tree = decode(mask)
    assert tree==decode(mask)
    rebuilt = {(x,y) for x in U for y in tree[x]}
    assert direct==rebuilt and len(direct)==sum(map(len, tree.values())),mask
    if all(tree.values()) and set().union(*tree.values())==set(U):
        both += 1
        full_personal += all({(x[i],y[i]) for x,y in rebuilt}==set(U) for i in (0,1))

out = dict(relations=mask+1, nodes=(mask+1)*len(U), both=both, full_personal=full_personal)
for mode in ('hot','cooled','merge'):
    tree = {}
    for x in U:
        bans = []
        if mode=='hot' and x==('1','1'):
            bans.append({('1','1')})
        if mode=='merge':
            bans.extend({y for y in U if y[i]=='1'} for i in range(2))
        tree[x] = local(menus,bans)
    out[mode] = dict(next={''.join(x):sorted(''.join(y) for y in tree[x]) for x in U},
                     paths=sum(map(len,tree.values())), labels=len(set().union(*tree.values())))
assert out['merge']['paths']==4 and out['merge']['labels']==1
assert [out[x]['paths'] for x in ('hot','cooled')]==[15,16]
# A single binary actor. The number of prefixes arriving at each label matters.
last = {0:(0,1),1:(0,)}
for name,second in [('left',{0:(0,1),1:(0,)}),('right',{0:(0,1),1:(1,)})]:
    paths = [(x,y,z) for x in second for y in second[x] for z in last[y]]
    assert len(paths)==sum(len(last[y]) for x in second for y in second[x])
    out[name] = {'second':[len(second[x]) for x in second], 'paths':paths}
assert out['left']['second']==out['right']['second']
assert len(out['left']['paths'])!=len(out['right']['paths'])
print(json.dumps(out,indent=2,sort_keys=True))
