"""Exact history counts. No random sampling or floating point arithmetic."""
from collections import Counter
from itertools import product
from math import comb
import json

if not __debug__:
    raise RuntimeError('Assertions required')


def tree(d, s, horizon):
    values = [1]
    for _ in range(horizon):
        n = values[-1]
        values.append(n * (d + s*n))
    return values


def forward(d, s, horizon):
    states = Counter({1: 1})
    totals = [1]
    for t in range(horizon):
        nxt = Counter()
        for n, count in states.items():
            if t < 3:
                actions = product(range(d+s), repeat=n)
                direct = Counter(sum(a >= d for a in row) for row in actions)
            for k in range(n+1):
                ways = comb(n,k)*d**(n-k)*s**k
                if t < 3:
                    assert ways == direct[k]
                if ways:
                    nxt[n+k] += count*ways
        states = nxt
        totals.append(states.total())
    return totals


def channel(initial, modes, horizon):
    states = Counter({initial: 1})
    totals = [1]
    for _ in range(horizon):
        nxt = Counter()
        for n,count in states.items():
            for row in product(range(modes+1),repeat=n):
                births = sum(a != 0 for a in row)
                if births <= 1:
                    nxt[n+births] += count
        assert nxt.total() == sum(count*(1+modes*n) for n,count in states.items())
        states = nxt
        totals.append(states.total())
    return totals, sorted(states)


H = 6
rules = list(product(range(1,4),range(3)))
f = {r:tree(*r,H) for r in rules}
for r in rules:
    assert f[r] == forward(*r,H)
patterns = Counter()
for a,b,c in product(rules, repeat=3):
    signs = ''.join('K' if x*y>z else 'L' if x*y<z else '='
                    for x,y,z in zip(f[a][1:],f[b][1:],f[c][1:]))
    if a == c:
        assert signs == ('=' if b==(1,0) else 'K')*H
    patterns[signs] += 1
assert patterns.total()==len(rules)**3
base = f[1,1]
keep = [n*n for n in base]
loss = f[2,2]
assert loss[1]==keep[1] and all(x>y for x,y in zip(loss[2:],keep[2:]))
# An initial delay with no new birth or action choice for K.
delayed = [1]+[x*y for x,y in zip(base[1:],base)]
assert delayed[1] == base[1] and delayed[2]>base[2]
channels = {key:channel(n,m,H) for key,n,m in [('keep',2,1),('loss',1,2),('bypass',2,2),('fixed',1,1)]}
assert channels['keep'][0][1]==channels['loss'][0][1]
assert all(b>l>k>u for b,l,k,u in zip(*(channels[key][0][2:] for key in ('bypass','loss','keep','fixed'))))
# C can ask K to yield the second channel mode, but cannot compel it.
responses = {'locked':[1], 'consensual':[1,2], 'guaranteed':[2]}
access = {k:[max(m),min(m)] for k,m in responses.items()}
print(json.dumps(dict(histories={str(r):f[r] for r in rules}, patterns=patterns,
    cases=patterns.total(), keep=keep, loss=loss, bypass=[x*y for x,y in zip(loss,base)],
    delayed=delayed, channel=channels, available_and_guaranteed=access),sort_keys=True,indent=2))
