from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

for signal, pairs in {'true':[(0,0),(1,1)],'untrusted':list(product(range(2),repeat=2)),
                      'late':[(0,2),(1,2)]}.items():
    observations = sorted({s for w,s in pairs})
    for mode in ('wait','consent','refuse','forced','bypass','no_power'):
        valid = []
        for commands in product('LRW',repeat=len(observations)):
            policy = dict(zip(observations,commands))
            if mode in ('wait','no_power') and set(commands) != {'W'}: continue
            if all(policy[s]=='LR'[w] and mode in ('consent','forced','bypass') for w,s in pairs):
                valid.append(''.join(commands))
        assert bool(valid) == (signal=='true' and mode in ('consent','forced','bypass'))
        out[signal+'_'+mode] = valid
for background in (1,2):
    for mode in ('wait','consent','forced','bypass'):
        k = 1 if mode in ('consent','forced') else 2
        b = background*(1 if mode=='wait' else 2)
        rows = list(product(range(2),range(k),range(b),range(b)))
        assert len(rows) == 2*k*b*b
        out[mode+str(background)] = len(rows)

print(json.dumps(out, indent=2, sort_keys=True))
