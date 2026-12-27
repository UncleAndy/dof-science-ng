"""A closed technical model. No probabilities inferred from path counts."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod
import json

CHANNELS = ('x', 'y')
ACTORS = ('u', 'f', 'k', 'a', 'b')
GRID = (0, 97, 98, 99, 100)


def policies(deadline, signal, universal):
    menu = ('idle', 'x', 'y', 'L') + (('both',) if universal else ())
    for action in menu:
        yield action, (action, action)
    if deadline:
        for row in product(menu, repeat=2 if signal else 1):
            yield 'wait:' + ','.join(row), (row[0], row[-1])


def tuples(menus):
    words = [tuple(zip(menus, choices)) for choices in product(*menus.values())]
    assert len(words) == prod(map(len, menus.values()))
    return words


def evaluate(name, action, world, deadline, width, faulty):
    # Before the event every action except the controller's command is fixed.
    before = tuple((i, 'wait' if i != 'u' or name.startswith('wait:') else action)
                   for i in ACTORS if i != 'k' or name != 'L')
    prefix = (before,) if deadline else ()
    removed = action == 'L'
    menus = {'u': [action if not deadline or name.startswith('wait:') else 'hold'],
             'f': ['ok', 'surge'] if removed and faulty else ['ok'],
             'a': ['wait'], 'b': ['wait']}
    if not removed:
        menus['k'] = ['idle', 'trip']
    event = tuples(menus)
    paths, safe = set(), set()
    for j in event:
        response = dict(j)
        lost = (response['f'] == 'surge' or
                (response.get('k') == 'trip' and action not in (world, 'both')))
        after = {'u': ['hold'], 'f': ['ok']}
        if not removed:
            after['k'] = (0, 1)
        if not lost:
            after['a'] = range(width if removed else 2)
            after['b'] = range(width if removed else 2)
        for end in tuples(after):
            h = prefix + (j, end)
            paths.add(h)
            if not lost:
                safe.add(h)
    assert paths
    projections = {i: {s for h in safe if (s := tuple((t, dict(row)[i])
                   for t, row in enumerate(h) if i in dict(row)))} for i in ACTORS}
    profile = [len({h[:t] for h in paths}) for t in range(1, deadline+3)]
    return dict(F=len(paths), safe=len(safe), guaranteed=paths == safe,
                proj=projections, profile=profile)


def dominates(a, b):
    weak = a['safe'] >= b['safe'] and all(a['proj'][i] >= b['proj'][i] for i in ACTORS)
    return weak and (a['safe'] > b['safe'] or a['proj'] != b['proj'])


def summarize(r):
    return dict(F=r['F'], profile=r['profile'], safe=r['safe'],
                personal={k: len(v) for k,v in r['proj'].items()})


def model(D, signal, width, faulty, universal=False):
    menu = dict(policies(D, signal, universal))
    table = [{name: evaluate(name, row[j], w, D, width, faulty)
              for name, row in menu.items()} for j,w in enumerate(CHANNELS)]
    guaranteed = [{p for p,r in t.items() if r['guaranteed']} for t in table]
    common = set.intersection(*guaranteed)
    keeps = {p for p,row in menu.items() if 'L' not in row}
    deferred = {p for p in common if p.startswith('wait:')}
    # Independent check: safe responses before the event for each observation.
    def safe_actions(w):
        a = {w}
        if not faulty:
            a.add('L')
        if universal:
            a.add('both')
        return a
    for p, row in menu.items():
        cells = [(0,), (1,)] if signal and p.startswith('wait:') else [(0,1)]
        assert all(len({row[j] for j in cell}) == 1 for cell in cells)
        valid = all(row[cell[0]] in set.intersection(*(safe_actions(CHANNELS[j]) for j in cell))
                    for cell in cells)
        assert valid == (p in common)
    assert all(g & keeps for g in guaranteed)
    assert bool(common & keeps) == (universal or bool(D and signal))
    assert all(t['idle']['safe'] < t['idle']['F'] for t in table)
    for t in table:
        assert not t['L']['proj']['k'] and t['idle']['proj']['k']
    def h21(pools):
        return 'L' in common and all(
            t['idle']['safe'] < t['idle']['F'] and
            all(t['L']['F'] >= t[p]['F'] and not dominates(t[p], t['L']) for p in pool)
            for t, pool in zip(table, pools))
    local = h21(guaranteed)
    robust = h21([common, common])
    assert local == (not faulty and width**2 >= 2*2*2*2)
    assert not local or robust
    return dict(D=D, signal=signal, width=width, faulty=faulty, universal=universal,
                policies=len(menu), common=sorted(common), preserving=sorted(common & keeps),
                deferred=sorted(deferred), h21=local, common_only=robust,
                x={p: summarize(table[0][p]) for p in ('idle','x','y','L')})


def verdict(row, lower, theta, covered=True):
    if not covered:
        return 'unknown'
    if not row['h21'] or lower <= theta or row['preserving'] or row['deferred']:
        return 'fail'
    return 'pass'


def main():
    rows = [model(*args) for args in product((0,1), (False,True), (2,3,4), (False,True))]
    totals = Counter(structures=len(rows), policy_rows=sum(r['policies'] for r in rows))
    sensitivity = {}
    for theta in GRID:
        counts = Counter({'pass': 0, 'fail': 0, 'high_but_fail': 0})
        for r in rows:
            for lo, hi in combinations_with_replacement(GRID, 2):
                outcome = verdict(r, Q(lo,100), Q(theta,100))
                assert (outcome == 'pass') == (not r['faulty'] and r['width'] == 4
                                               and not r['D'] and lo > theta)
                counts[outcome] += 1
                counts['high_but_fail'] += lo > theta and outcome == 'fail'
                counts['straddles'] += lo <= theta < hi
                counts['point_only'] += hi > theta >= lo and verdict(r,hi,theta) == 'pass'
                totals['tests'] += 1
        sensitivity[str(theta)] = counts
    primary = model(0, False, 4, False)
    assert verdict(primary,99,98) == 'pass' and verdict(primary,98,98) == 'fail'
    assert verdict(primary,99,99) == 'fail'
    assert verdict(model(1,True,4,False),99,98) == 'fail'
    assert verdict(model(1,False,4,False),99,98) == 'fail'
    assert verdict(model(0,False,4,True),99,98) == 'fail'
    assert verdict(model(0,False,4,False,True),99,98) == 'fail'
    assert verdict(primary,99,98,False) == 'unknown'
    lower = max(Q(0), Q(99,100)-Q(30,100))
    assert verdict(primary,lower,Q(98,100)) == 'fail'
    return dict(totals=totals, by_threshold=sensitivity, cases=rows,
                unknown=verdict(primary,99,98,False), omitted=model(0,False,4,False,True),
                bounded_error_lower=str(lower))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print(json.dumps(main(), indent=2, sort_keys=True))
