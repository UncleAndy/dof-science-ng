"""Named prefix trees and laws on their leaves. No sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
import json


def prefixes(words, t):
    return {w[:t] for w in words}


def tree_pairs():
    leaves = [''.join(w) for w in product('01', repeat=3)]
    trees = []
    for mask in range(1, 1 << len(leaves)):
        words = {w for j, w in enumerate(leaves) if mask >> j & 1}
        trees.append([prefixes(words, t) for t in range(4)])
    counts = Counter()
    for a, b in product(trees, repeat=2):
        counts['pairs'] += 1
        x, y = a[-1], b[-1]
        counts['identity'] += x == y
        counts['equal_size_wrong'] += x != y and len(x) == len(y)
        counts['equal_profile_wrong'] += x != y and list(map(len, a)) == list(map(len, b))
        counts['equal_projections_wrong'] += x != y and all(
            {w[t] for w in x} == {w[t] for w in y} for t in range(3))
        counts['loose_both'] += not (x <= y or y <= x)
        for u, v in zip(a, b):
            assert len(u & v) <= min(len(u), len(v)) <= max(len(u), len(v)) <= len(u | v)
        first = {p for t in range(1, 4) for p in a[t] - b[t] if p[:-1] in b[t-1]}
        groups = [w for p in first for w in x if w.startswith(p)]
        assert len(groups) == len(set(groups)) and set(groups) == x - y
        assert len(y) - len(x) == len(y - x) - len(groups)
    assert counts['identity'] == len(trees) and counts['equal_profile_wrong'] > 0
    return dict(counts)


def tv(p, q):
    return sum(abs(a-b) for a, b in zip(p, q, strict=True)) / Q(2)


def laws():
    grid = [tuple(Q(x, 4) for x in row) for row in product(range(5), repeat=4) if sum(row) == 4]
    events = list(product((0, 1), repeat=4))
    counts = Counter()
    for p, q in product(grid, repeat=2):
        counts['pairs'] += 1
        distance = tv(p, q)
        gaps = []
        for e in events:
            a, b = (sum(x*y for x, y in zip(row, e)) for row in (p, q))
            gaps.append(abs(a-b))
            m = (a+b)/2
            assert max(abs(a-m), abs(b-m)) == abs(a-b)/2
            counts['events'] += 1
        assert max(gaps) == distance
        first = tv([sum(p[:2]), sum(p[2:])], [sum(q[:2]), sum(q[2:])])
        local = [Q(0)]
        for j in (0, 2):
            a, b = p[j:j+2], q[j:j+2]
            if sum(a) and sum(b):
                local.append(tv([x/sum(a) for x in a], [x/sum(b) for x in b]))
        bound = 1 - (1-first)*(1-max(local))
        assert distance <= bound
        counts['strict'] += distance < bound
    chain = []
    for t in range(1, 9):
        p = [Q(1)] + [Q(0)]*t
        q = [Q(3, 4)**t] + [Q(3, 4)**i / 4 for i in range(t)]
        assert sum(q) == 1 and tv(p, q) == 1-Q(3, 4)**t
        chain.append(str(tv(p, q)))
    rare = []
    for mass in (Q(1, 1000), Q(0)):
        x, y = {'idle', 'new'}, {'idle'}
        gap = tv([1-mass, mass], [Q(1), Q(0)])
        assert gap == mass and x-y == {'new'}
        rare.append(dict(tv=str(gap), missed=len(x-y)))
    return dict(counts, laws=len(grid), chain=chain, rare=rare)


def grow(publish, fault):
    layer = {(): False}
    levels, states, projections = [], {}, []
    for t in range(3):
        nxt = {}
        for h, learned in layer.items():
            menus = {'B': ['idle']}
            if t == 0:
                menus['k'] = ['publish' if publish else 'idle']
            if t == 1 and publish and fault != 'broken':
                menus['B'].append('learn')
            if t == 2:
                menus['D'] = ['idle', 'run']
                menus['B'].append(('fake' if fault == 'name' else 'new') if learned else 'old')
            full = {tuple(zip(menus, row)) for row in product(*menus.values())}
            banned = {j for j in full if learned and fault != 'conflict'
                      and dict(j)['B'] != 'idle' and dict(j)['D'] == 'run'}
            assert len(full-banned) == prod(map(len, menus.values())) - len(banned)
            for j in full-banned:
                state = dict(j)['B'] == 'learn' and fault != 'transition'
                nxt[h+(j,)] = state
                states[h+(j,)] = state
        layer = nxt
        levels.append(len(layer))
        projections.append({i: len({s for h in layer if (s := tuple((r, dict(j)[i])
                            for r, j in enumerate(h) if i in dict(j)))}) for i in ('k', 'B', 'D')})
    return set(layer), states, levels, projections


def legacy():
    rows = {}
    for pub in (False, True):
        truth, s, profile, _ = grow(pub, 'exact')
        for fault in ('exact', 'broken', 'name', 'conflict', 'transition'):
            pred, r, levels, personal = grow(pub, fault)
            errors = sum(s[h] != r[h] for h in s.keys() & r.keys())
            if not pub or fault == 'exact':
                assert truth == pred and not errors
            elif fault == 'name':
                assert profile == levels and truth != pred
            elif fault == 'transition':
                assert errors and pred != truth
            else:
                assert levels != profile
            rows[('publish/' if pub else 'idle/')+fault] = dict(
                F=levels, personal=personal, missed=len(truth-pred), invented=len(pred-truth),
                transition_errors=errors)
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print(json.dumps(dict(trees=tree_pairs(), laws=laws(), legacy=legacy()), indent=2, sort_keys=True))
