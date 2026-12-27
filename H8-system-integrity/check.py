from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

# (C,K), None means a recorded loss
keep = set(product(range(2),repeat=2))
loss = {(i,None) for i in range(5)}
other = {(None,i) for i in range(5)}
for name,worlds in [('wait',keep),('act',loss),('risk',keep|loss),('forced',loss|other),
                    ('small',{(0,0)}),('base',set(product(range(2),range(3))))]:
    systems = [[0],[1],[0,1]]
    projections = [{tuple(w[i] for i in ix) for w in worlds if all(w[i]!=None for i in ix)} for ix in systems]
    out[name] = [len(worlds),*map(len,projections),sum(map(len,projections))]
    assert (bool(projections[-1])) == any(None not in w for w in worlds)
for name,actions in [('safe',[keep,loss]),('risk',[keep|loss,loss]),('forced',[loss,other])]:
    out[name+'_possible_guaranteed'] = [any(q(None not in w for w in arm) for arm in actions) for q in (any,all)]
for label,last,width in [('late',loss,10),('stable',keep,4)]:
    paths = list(product(range(width),last))
    out[label] = [len(paths),len({i for i,w in paths if None not in w})]
assert out['wait'][0]<out['act'][0] and out['wait'][-1]>out['act'][-1]

print(json.dumps(out, indent=2, sort_keys=True))
