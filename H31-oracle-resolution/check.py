from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Run without -O')


def words(row):
    return {''.join(w) for w in product(*('01' if c == '?' else c for c in row))}


def completions(rows):
    return {frozenset(x) for x in product(*(words(r) for r in rows))}


def clique(rows):
    choices = [words(r) for r in rows]
    return max(len(g) for n in range(len(rows) + 1) for g in combinations(choices, n)
               if all(a.isdisjoint(b) for a, b in combinations(g, 2)))


def metrics(pred, true):
    return len(true - pred), len(pred - true)


def exhaust(t):
    counts = Counter()
    bounds = {}
    for cells in product('01?', repeat=3*t):
        s = ''.join(cells)
        rows = [s[j:j+t] for j in range(0, len(s), t)]
        outcomes = [frozenset(c) for c in product(*(words(r) for r in rows))]
        lo, hi = min(map(len, outcomes)), max(map(len, outcomes))
        bounds[s] = (lo, hi)
        certain = frozenset.intersection(*outcomes)
        possible = frozenset.union(*outcomes)
        assert certain == {w for w in rows if '?' not in w}
        assert possible == set.union(*(words(r) for r in rows))
        assert clique(rows) == lo  # only three rows
        counts['fixed_count'] += lo == hi
        counts['fixed_set'] += certain == possible
        counts['tables'] += 1
        pred = {w.replace('?', '0') for w in rows}
        for true in outcomes:
            counts['pairs'] += 1
            missed, invented = metrics(pred, true)
            counts['missed'] += missed
            counts['invented'] += invented
            counts['false_tie'] += missed == invented > 0
            assert certain <= true <= possible
    for s, (lo, hi) in bounds.items():
        for i, c in enumerate(s):
            if c == '?':
                for bit in '01':
                    a, b = bounds[s[:i] + bit + s[i+1:]]
                    assert lo <= a <= b <= hi
                    counts['refinements'] += 1
    assert counts['pairs'] == 4**(3*t) and counts['tables'] == 3**(3*t)
    return counts


def forecast(t, cells):
    true = {w[:t] for w in signal}
    rows = [''.join(w[j] if 3*j+i < cells else '?' for j in range(t))
            for i, w in enumerate(signal)]
    sets = completions(rows)
    assert true in sets
    confirmed = frozenset.intersection(*sets)
    return [len(true), min(map(len, sets)), max(map(len, sets)),
            str(Q(len(confirmed), len(true)))]


signal = ['000', '010', '011']
budget = {f'{r}x{d}': [forecast(t, r*d) for t in (1, 2, 3)]
          for r in (1, 2, 3) for d in range(4)}
exact = [forecast(t, 9) for t in (1, 2, 3)]
assert all(n == lo == hi and c == '1' for n, lo, hi, c in exact)
cycle = [''.join('0' if i == j else '1' if i == (j+1)%5 else '?'
                 for j in range(5)) for i in range(5)]
limit = [clique(cycle), min(map(len, completions(cycle)))]
assert limit[0] < limit[1]
assert budget['2x2'] == [[1,1,1,'1'], [2,1,2,'1/2'], [3,1,3,'0']]
result = dict(tables={str(t): exhaust(t) for t in range(1,4)}, budget=budget,
              exact=exact, cycle=cycle, limit=limit)

print(json.dumps(result, indent=2, sort_keys=True))
