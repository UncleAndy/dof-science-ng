from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

for mode in ('wait','alias','copy','restore','new','composite'):
    histories = set()
    for a,c in product(range(2),repeat=2):
        for b in (range(2) if mode in ('new','composite') else [a]):
            for route in (range(2) if mode=='restore' else [0]):
                for action in range(2+int(a!=b)):
                    histories.add((a,c,b,route,action))
    first = {(a,c,b) for a,c,b,r,x in histories}
    last = {(a,b,x) for a,c,b,r,x in histories}
    out[mode] = [len(histories),len(first),len(last),len({x for a,b,x in last}),
                 len({(c,x) for a,c,b,r,x in histories})]
    assert {(a,c) for a,c,b in first} == set(product(range(2),repeat=2))
assert out['wait']==out['alias']==out['copy']
assert out['restore'][1:] == out['wait'][1:]
assert out['new']==out['composite']

print(json.dumps(out, indent=2, sort_keys=True))
