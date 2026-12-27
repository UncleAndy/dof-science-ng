from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

from decimal import Decimal, getcontext
getcontext().prec = 35
counts = [0,0,0]
for k,a,b,c,d in product(range(1,5),repeat=5):
    keep = set(product(range(k),range(a),range(b)))
    lost = set(product(range(c),range(d)))
    sign = (len(lost)>len(keep))-(len(lost)<len(keep))
    counts[1+sign] += 1
    assert sign == (c*d>k*a*b)-(c*d<k*a*b)
    assert (c*7*d*9 >= k*a*7*b*9) == (sign>=0)
out['below_equal_above'] = counts
out['threshold_percent'] = str(100*(Decimal(10**6)**Decimal('0.001')-1))
for bp in (139,140):
    left, right = (10000+bp)**1000,10**6*10000**1000
    assert (left>=right) == (bp==140)
    out[str(bp)] = str(Decimal(left)/right)
keep = set(product(range(2),repeat=3))
lost = set(product(range(3),repeat=2))
out['conflict'] = [len(keep),len(lost),len({(a,b) for a,b in lost if a==b})]
out['reverse'] = [len({r for r in keep if len(set(r))==1}),len(set(product(range(2),repeat=2)))]

print(json.dumps(out, indent=2, sort_keys=True))
