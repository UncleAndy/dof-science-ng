from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Run without -O')


pairs = tuple(product(range(2), repeat=2))
menus = [frozenset(p for j, p in enumerate(pairs) if mask & (1 << j))
         for mask in range(16)]


def projections(words):
    return tuple({tuple(p[i] for p in word) for word in words} for i in (0,1))


def verify(words, restored):
    assert words == restored and projections(words) == projections(restored)


def paths(masks):
    return {(p, q) for p, m in zip(pairs, masks) for q in menus[m]}


def rectangular(relation):
    return set(product({a for a,b in relation}, {b for a,b in relation}))


def level(tree, day):
    if day == 1:
        return {(p,) for p in tree}
    return {(p,q) for p,s in tree.items() for q in s}


def census():
    counts = Counter()
    witnesses = {}
    for masks in product(range(16), repeat=4):
        by_parent = {p: menus[m] for p, m in zip(pairs, masks) if m}
        first = {(p,) for p in by_parent}
        full = paths(masks)
        assert len(first) == 4 - masks.count(0)
        assert len(full) == sum(4 - len(set(pairs) - s) for s in by_parent.values())
        assert set(projections(first)[0]) == {(a,) for a,b in by_parent}
        assert set(projections(first)[1]) == {(b,) for a,b in by_parent}
        counts['trees'] += 1
        counts['histories'] += len(full)
        # Rebuild the transformed trees from local rules before decoding.
        coarse = {2*a+b: {2*x+y for x,y in s} for (a,b),s in by_parent.items()}
        fine = {p: {None: s} for p,s in by_parent.items()}
        raw = {(a,b): by_parent[a % 2,b] for a,b in product(range(3),range(2))
               if (a % 2,b) in by_parent}
        renamed_tree = {(1-a,1-b): {(1-x,1-y) for x,y in s}
                        for (a,b),s in by_parent.items()}
        for day, words in enumerate((first, full), 1):
            renamed = level(renamed_tree, day)
            verify(words, {tuple((1-a, 1-b) for a,b in w) for w in renamed})
            aliases = level(raw, day)
            verify(words, {((w[0][0] % 2, w[0][1]),) + w[1:] for w in aliases})
            blocks = level(coarse, day)
            verify(words, {tuple(divmod(k,2) for k in w) for w in blocks})
            micro = (level(fine, 1) if day == 1 else
                     {(p,k,q) for p,step in fine.items() for k,s in step.items() for q in s})
            verify(words, {tuple(p for p in w if p is not None) for w in micro})
            counts[f'alias_inflates_{day}'] += len(aliases) > len(words)
        pool = {(p,q) for p in by_parent for q in set().union(*by_parent.values())}
        rect = {(p,q) for p,s in by_parent.items() for q in rectangular(s)}
        assert full <= pool and full <= rect
        for label, bad in [('pool',len(pool)), ('rect',len(rect)), ('depth',len(level(fine, 2)))]:
            if bad != len(full):
                counts[label] += 1
                witnesses.setdefault(label, [masks,len(full),bad])
    assert counts['trees'] == 16**4 and len(witnesses) == 3
    return dict(counts=counts,witnesses=witnesses)


result = census()
assert result['counts']['histories'] == 524288

print(json.dumps(result, indent=2, sort_keys=True))
