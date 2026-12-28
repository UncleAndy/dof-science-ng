"""All monotone route types modulo permutation of route labels."""
from itertools import combinations, combinations_with_replacement
import json

if not __debug__:
    raise RuntimeError('Assertions required')
W = range(8)
pairs = list(combinations(W, 2))
types = [m for m in range(1, 256, 2)
         if all(not (m >> j & 1) or (m >> (i & j) & 1) for i in W for j in W)]
fixed = [sum(1 << w for w in W if not w & need) for need in W]
assert set(fixed) <= set(types)

def study(pool, n):
    groups = [{}, {}]
    total = 0
    revealed = [0]*4
    blind = [0]*4
    for routes in combinations_with_replacement(pool, n):
        total += 1
        rows = [sum((m >> w & 1) << i for i,m in enumerate(routes)) for w in W]
        sizes = tuple(r.bit_count() for r in rows)
        overlap = tuple((rows[i] & rows[j]).bit_count() for i,j in pairs)
        flags = 0
        for k in range(4):
            worlds = [w for w in W if w.bit_count() <= k]
            common = (1 << n)-1
            for w in worlds:
                common &= rows[w]
            known = all(rows[w] for w in worlds)
            assert not common or known
            blind[k] += bool(common)
            revealed[k] += known
            flags |= bool(common) << k
        for group,key in zip(groups, (sizes, sizes+overlap)):
            group.setdefault(key, {}).setdefault(flags, routes)
    result = dict(total=total, blind=blind, revealed=revealed)
    for label,group in zip(('sizes','pairs'),groups):
        mixed = [0]*4
        example = {}
        for key,variants in group.items():
            for k in range(4):
                sides = {bool(flag >> k & 1):r for flag,r in variants.items()}
                if len(sides)==2:
                    mixed[k] += 1
                    example.setdefault(str(k), [key[:8],sides[False],sides[True]])
        result[label] = dict(groups=len(group),mixed=mixed,example=example)
    return result

out = {label:[study(pool,n) for n in range(1,5)]
       for label,pool in [('fixed',fixed),('general',types)]}
assert [r['total'] for r in out['general']] == [19,190,1330,7315]
assert [r['pairs']['mixed'] for r in out['general']] == [[0]*4]*3 + [[0,1,1,0]]
assert all(r['sizes']['groups']==r['total'] for r in out['fixed'])
assert out['general'][1]['sizes']['mixed']==[0,16,7,0]
print(json.dumps(out,indent=2,sort_keys=True))
