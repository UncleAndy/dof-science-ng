from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

def subsets(grid):
    for size in range(len(grid)+1):
        for rows in combinations(grid, size):
            yield set(rows)


def rectangle(rows, n):
    axes = [{r[i] for r in rows} for i in range(n)]
    full = len(rows) == prod(map(len, axes))
    closed = all(x[:i]+(y[i],)+x[i+1:] in rows
                 for x in rows for y in rows for i in range(n))
    assert closed == full == (set(product(*axes)) == rows), rows
    return full


for n in (2, 3):
    grid = list(product(range(2), repeat=n))
    counts = [0, 0]
    for rows in subsets(grid):
        counts[rectangle(rows, n)] += 1
    assert sum(counts) == 2**len(grid) and counts[1] == 1+3**n
    out[str(n)] = counts
    for name, rows in [('all', grid), ('diagonal', [grid[0], grid[-1]]), ('ban', grid[:-1])]:
        out[name+str(n)] = rows
        assert rectangle(set(rows), n) == (name == 'all')
    if n == 3:
        assert all(len({(r[i],r[j]) for r in grid[:-1]}) == 4 for i,j in combinations(range(n),2))

square = list(product(range(2), repeat=2))
edges = list(product(square, repeat=2))
total = both = hidden = 0
for paths in subsets(edges):
    total += 1
    histories = {tuple(zip(x,y)) for x,y in paths}
    exact = rectangle(histories, 2)
    layers = [{p[t] for p in paths} for t in range(2)]
    if all(len(layer)==4 for layer in layers):
        both += 1
        hidden += not exact
    if exact:
        assert all(rectangle(layer,2) for layer in layers)
    if paths:
        a,b = [list(map(lambda axis: len(set(axis)), zip(*layer))) for layer in layers]
        mixed = a[0]*b[1]+a[1]*b[0]
        nodes = sum(map(len,layers))
        assert prod(map(sum,zip(a,b))) == mixed+prod(a)+prod(b) > nodes
assert total == 2**len(edges)
out['transition_counts'] = [total,both,hidden]
for label, paths in [('wait', edges), ('ban', edges[:-1]), ('merge', [(x,square[0]) for x in square]), ('minimal',edges[:1])]:
    layers = [{p[t] for p in paths} for t in range(2)]
    axes = [[len({r[i] for r in layer}) for i in range(2)] for layer in layers]
    singles = [len({(x[i],y[i]) for x,y in paths}) for i in range(2)]
    out[label] = [axes,sum(map(len,layers)),len(paths),singles,prod(map(sum,zip(*axes)))]

print(json.dumps(out, indent=2, sort_keys=True))
