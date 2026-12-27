from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

# program entries: (executor, job, finish)
for name, slots in [('pair',[('C','x',1),('K','y',1)]),('solo',[('C','x',1),('C','y',2)])]:
    programs = [[s for s,on in zip(slots,bits) if on] for bits in product(range(2),repeat=2)]
    assert len(programs)==4
    for deadline in (1,2):
        for named in (False,True):
            witnesses = {}
            for p in programs:
                done = sorted((a+j if named else j) for a,j,t in p if t<=deadline)
                for size in range(len(done)+1):
                    for req in combinations(done,size):
                        witnesses.setdefault('+'.join(req),p)
            out[name+str(deadline)+str(int(named))] = witnesses
assert out['solo10'].keys() < out['pair10'].keys()
assert out['solo20'].keys() == out['pair20'].keys()
assert 'Cy' in out['solo21'] and 'Cy' not in out['pair21']

print(json.dumps(out, indent=2, sort_keys=True))
