from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Run without -O')


def profiles(m, sl):
    rows = [tuple(w[sl] if w != '-' else w for w in row) for row in m]
    cols = list(zip(*rows))
    J = {(rows[i], cols[j]) for i, j in product(range(2), repeat=2) if m[i][j] != '-'}
    C = {(rows[i], cols[j]) for i, j in product(range(2), repeat=2) if m[i][j] == '-'}
    sizes = len(set(rows)), len(set(cols)), len(J)
    assert J.isdisjoint(C) and sizes[2] == sizes[0] * sizes[1] - len(C)
    return sizes, J


counts = Counter()
examples = {}
for seq in product(['-', '00', '01', '10', '11'], repeat=4):
    m = seq[:2], seq[2:]
    (a, b, n), early = profiles(m, slice(1))
    (aa, bb, nn), full = profiles(m, slice(None))
    last, _ = profiles(m, slice(1, None))
    assert a <= aa and b <= bb and n <= nn
    assert (nn > n) == (a < aa or b < bb)
    fibers = Counter(tuple(tuple(w[:1] for w in profile) for profile in pair) for pair in full)
    assert set(fibers) == early
    assert nn - n == sum(k - 1 for k in fibers.values())
    assert (nn > n) == any(k > 1 for k in fibers.values())
    for axis, rows in [('A', m), ('B', tuple(zip(*m)))]:
        t = next((s for s in range(3) if any(
            ('-' if x == '-' else x[:s]) != ('-' if y == '-' else y[:s])
            for x, y in zip(*rows))), None)
        counts[f'{axis}_{t}'] += 1
        idx = int(axis == 'B')
        assert (t in (0, 1)) == ((a, b)[idx] > 1)
        assert (t is None) == ((aa, bb)[idx] == 1)
    counts['tables'] += 1
    counts['strict'] += nn > n
    counts['equal'] += nn == n
    for label, test in [('merge', last[2] < n), ('delay', nn > n),
                        ('hidden', nn == n and (aa > a or bb > b))]:
        if test:
            counts[label] += 1
            if label not in examples and ('-' not in seq or label == 'hidden'):
                examples[label] = [seq, [a, b, n], [aa, bb, nn], last]
assert counts['tables'] == 5**4 and {'merge','delay'} <= examples.keys()
paths = [('x',), ('y','next')]
viable = [len({p[0] for p in paths if len(p) >= t}) for t in (1, 2)]
assert viable[0] > viable[1]
assert (counts['strict'], counts['merge']) == (92, 84)
result = dict(counts=counts, examples=examples, viability=viable)

print(json.dumps(result, indent=2, sort_keys=True))
