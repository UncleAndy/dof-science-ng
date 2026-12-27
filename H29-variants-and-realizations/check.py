from fractions import Fraction as Q
from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Run without -O')


def consequence(a):
    return 'hit' if a < 5 else ('avoid' if a < 20 else 'skid')


def duplicate_count(m):
    return sum(x != '-' for r in m for x in r)


def audit(m):
    # Return first representatives and the entire reduced table.
    cols = list(zip(*m))
    rows = list(dict.fromkeys(m))
    ids = [cols.index(c) for c in dict.fromkeys(cols)]
    reduced = tuple(tuple(r[j] for j in ids) for r in rows)
    feasible = {(rows.index(row), ids.index(cols.index(cols[j])))
                for row in m for j, v in enumerate(row) if v != '-'}
    assert feasible == {(i, j) for i, r in enumerate(reduced)
                        for j, v in enumerate(r) if v != '-'}
    assert len(feasible) == len(rows) * len(ids) - sum(r.count('-') for r in reduced)
    return reduced, feasible


grids = {}
for step in [Q(1), Q(1, 10), Q(1, 100), Q(15)]:
    counts = Counter(consequence(j * step) for j in range(int(30 / step) + 1))
    grids[str(step)] = dict(counts)
    assert set(counts) == {'hit', 'avoid', 'skid'}
assert [consequence(Q(t)) for t in (5, 20)] == ['avoid', 'skid']
summary = Counter()
witness = None
for seq in product('-01', repeat=6):
    table = tuple(seq[j:j+2] for j in range(0, 6, 2))
    base = audit(table)
    summary['tables'] += 1
    if len({frozenset(r) for r in table}) < len(set(table)):
        summary['set_merges'] += 1
        if '-' not in seq and witness is None:
            witness = [''.join(r) for r in table]
    for duplicate in ([table + (r,) for r in table] +
                      [tuple(r + (r[j],) for r in table) for j in range(2)]):
        assert audit(duplicate) == base
        summary['copies'] += 1
        summary['raw_increases'] += duplicate_count(duplicate) > duplicate_count(table)
assert witness and summary['copies'] == 5 * 3**6
assert (summary['set_merges'], summary['raw_increases']) == (144, 3348)
result = dict(summary=summary, grids=grids, set_witness=witness)

print(json.dumps(result, indent=2, sort_keys=True))
