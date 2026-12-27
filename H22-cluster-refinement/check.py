"""H22: exact enclosure checks; decimal logarithms for display only."""
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import prod
import json

getcontext().prec = 40


def bounds(blocks, cross):
    lo, hi = (prod(b[j] for b in blocks) for j in (0, 1))
    return max(0, lo-cross[1]), hi-cross[0]


def decision(iv, theta):
    lo, hi = iv
    assert 0 <= lo <= hi
    if hi < theta:
        return '<'
    if lo > theta:
        return '>'
    if lo == hi == theta:
        return '='
    return '?'


def width(blocks):
    return str(sum(n*(Decimal(b).ln()-Decimal(a).ln()) for n,a,b in blocks))


def ratio(blocks):
    return prod(Fraction(b,a)**n for n,a,b in blocks)


universe = list(product((0,1), repeat=3))
checks = 0
for mask in range(1 << len(universe)):
    valid = {r for j,r in enumerate(universe) if mask >> j & 1}
    block = {r[:2] for r in valid}
    candidates = {ab+(c,) for ab in block for c in (0,1)}
    cross = len(candidates-valid)
    assert valid <= candidates and len(block)*2-cross == len(valid)
    tight = bounds([(len(block),len(block)),(2,2)], (cross,cross))
    loose = bounds([(max(0,len(block)-1),4),(2,2)], (max(0,cross-1),cross+1))
    assert tight == (len(valid),)*2 and loose[0] <= len(valid) <= loose[1]
    for ref in range(10):
        correct = '<' if len(valid)<ref else '>' if len(valid)>ref else '='
        assert decision(tight,ref)==correct and decision(loose,ref) in (correct,'?')
        checks += 1

internal = {r for r in universe if r[:2] != (1,1)}
assert len(internal)==6 and len({r[:2] for r in internal})==3
parent = bounds([(3,3),(2,2)], (0,0))
child = bounds([(2,2)]*3, (0,2))
assert child[0]==parent[0] and child[1]>parent[1]
assert decision((6,8),6)=='?' and decision((6,6),6)=='='
coarse = [(10,2,10)]
refined = [(5,2,4),(5,6,10)]
assert ratio(refined)<ratio(coarse)
exact = prod([3,4,5,6,2])
interval = bounds([(2,8)]*5, (0,0))
theta = 1000
assert interval[0]<=exact<=interval[1] and exact==720
before = decision(interval,theta)
after = decision((exact,exact),theta)
assert (before,after)==('?','<')
raw = set(product(range(4),range(3)))
allowed = raw-{(0,0)}
assert len(raw)==12 and len(allowed)==11
N = 8_000_000_000
candidates = {'block_A':(100_000_000,3,6), 'block_B':(50_000_000,4,5), 'single':(1,3,10)}
# Compare exponent ratios after cancelling the common power, not decimal logs.
a,b,c = candidates.values()
assert a[0]==2*b[0] and b[0]>=6 and c[0]==1
assert Fraction(a[2],a[1])**2>Fraction(b[2],b[1])
assert Fraction(b[2],b[1])**6>Fraction(c[2],c[1])
result = dict(
    refinement=dict(coarse_width=width(coarse), refined_width=width(refined), narrows=ratio(refined)<ratio(coarse)),
    control=dict(relations=1<<len(universe), comparisons=checks, before=parent, after=child),
    exact_vs_cluster=dict(exact_product=exact, coarse_interval=interval, contains_exact=interval[0]<=exact<=interval[1]),
    cross_incompatibilities=dict(raw_product=len(raw), C=len(raw-allowed), omega=len(allowed), overestimate_if_C_ignored=len(raw)-len(allowed)),
    external_reference=dict(theta=theta, coarse_interval=interval, coarse_decisive=before!='?', refined_exact=exact, refined_decisive=after!='?', decision='Omega '+after+' theta'),
    log_scale=dict(N=N, menu_range=[3,5], log_width=width([(N,3,5)])),
    adaptive_selection=dict(contributions={k:width([v]) for k,v in candidates.items()}, refine_first='block_A'))
print(json.dumps(result, indent=2, sort_keys=True))
