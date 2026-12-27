from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

base = set(product(range(2),repeat=2))  # C,A
for t in (1,2):
    paths = set(product(base, repeat=t))
    for case in ('wait','stone','block','unknown','awake','edge'):
        extended = set()
        for p in paths:
            labels = [0]
            if case == 'stone': labels = [p[-1][0]]
            if case == 'unknown': labels = [0,1] if t==1 else [p[-1][1]]
            if case == 'awake' and t==2: labels = [0,1]
            if case == 'block' and t==2 and p[-1][1]: continue
            if case == 'edge' and t==2 and p[0][0] != p[1][1]: continue
            extended.update((p,z) for z in labels)
        proj = {p for p,z in extended}
        out[case+str(t)] = [len(extended),len(proj),len({p[-1] for p in proj}),
                             *[len({tuple(x[i] for x in p) for p in proj}) for i in range(2)]]
        assert (proj == paths) == (t==1 or case not in ('block','edge'))
        if case == 'unknown' and t==2:
            assert not set.intersection(*[{p for p,w in extended if w==z} for z in range(2)])

print(json.dumps(out, indent=2, sort_keys=True))
