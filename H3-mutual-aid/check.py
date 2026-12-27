from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

def layer(a,b,race):
    return {(x,y) for x,y in product(range(a),range(b)) if not (race and x and y)}

for race in (False,True):
    for name,aa,bb in [('wait',(2,2),2),('free',(2,2),3),('recover',(1,3),3),('loss',(1,1),3)]:
        layers = [layer(a,bb,race) for a in aa]
        paths = list(product(*layers))
        individual = [len({(x[i],y[i]) for x,y in paths}) for i in range(2)]
        assert individual == [prod(aa),bb**2]
        out[name+str(int(race))] = [list(map(len,layers)),len(paths),individual]
    out['minimum'+str(int(race))] = min((a+b+c+d,a,b,c,d) for a,b,c,d in product(range(1,4),repeat=4)
        if c<a and len(layer(c,d,race))>len(layer(a,b,race)))

print(json.dumps(out, indent=2, sort_keys=True))
