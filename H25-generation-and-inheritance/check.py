"""H25: exact finite controls. Run from this directory, without -O."""
from collections import Counter
from itertools import product
from math import prod
import json

if not __debug__:
    raise SystemExit('Run with assertions enabled')


def subsets(items):
    items = tuple(sorted(items))
    for mask in range(1 << len(items)):
        yield frozenset(x for i, x in enumerate(items) if mask & (1 << i))


def node(menus, forbidden=()):
    universe = frozenset(product(*menus))
    c = frozenset(forbidden)
    assert c <= universe
    return menus, universe, c, universe - c


def difference(old, new):
    p, u, c, j = old
    q, v, d, k = new
    assert len(p) == len(q)
    reconstructed = prod(len(x) + len(y-x) - len(x-y) for x, y in zip(p, q)) - len(d)
    gain, loss = k-j, j-k
    entered, freed = k-u, k & c
    exited, banned = j-v, j & d
    assert entered.isdisjoint(freed) and entered | freed == gain
    assert exited.isdisjoint(banned) and exited | banned == loss
    assert reconstructed == len(k) == len(j) + len(gain) - len(loss)
    # Group tuples by exactly the coordinates taking a new action.
    groups = Counter(tuple(i for i, value in enumerate(w) if value not in p[i]) for w in d)
    sizes = Counter(tuple(i for i, value in enumerate(w) if value not in p[i]) for w in entered)
    for s in subsets(range(len(p))):
        if s:
            key = tuple(sorted(s))
            total = prod(len(y-x) if i in s else len(x & y) for i, (x, y) in enumerate(zip(p, q)))
            assert sizes[key] == total - groups[key]
    return tuple(map(len, (entered, freed, exited, banned)))


def local():
    menus = tuple(subsets({0, 1}))[1:]
    nodes = [node(ps, c) for ps in product(menus, repeat=3) for c in subsets(product(*ps))]
    hist = Counter()
    for a, b in product(nodes, repeat=2):
        inc, free, dec, ban = difference(a, b)
        hist['pairs'] += 1
        hist['double_if_added'] += bool(inc + free)
        hist['four_nonempty'] += all((inc, free, dec, ban))
        hist['equal_counts_different_sets'] += len(a[3]) == len(b[3]) and a[3] != b[3]
        hist['more_menu_less_joint'] += (all(x <= y for x, y in zip(a[0], b[0])) and
                                         a[0] != b[0] and len(a[3]) > len(b[3]))
    assert hist['pairs'] == len(nodes)**2 and hist['four_nonempty'] > 0
    binary, larger = ({0, 1},)*2, ({0, 1, 2},)*2
    examples = {
        'add': (node(binary), node(larger)),
        'release': (node(binary, [(1, 1)]), node(binary)),
        'swap': (node(binary), node(({0, 2}, {0, 1}))),
        'blocked': (node(binary), node(({0, 1, 2}, {0, 1}), [(2, 0), (2, 1)])),
        'all_four': (node(({0, 1}, {0, 1}), [(0, 1)]), node(({0, 2}, {0, 1}), [(0, 0)])),
        'empty_menu': (node((set(),)), node(({1},))),
        'empty_roster': (node(()), node(())),
    }
    rows = {s: [len(a[3]), len(b[3]), *difference(a, b)] for s, (a, b) in examples.items()}
    assert rows['add'] == [4, 9, 5, 0, 0, 0]
    assert rows['all_four'] == [3, 3, 2, 1, 2, 1]
    return dict(nodes=len(nodes), counts=hist, examples=rows)


def first_edges(base, treatment, horizon):
    # Rows at index t contain all feasible dated words of length t.
    out = []
    for t in range(1, horizon+1):
        both = base[t-1] & treatment[t-1]
        edges = {w for w in treatment[t]-base[t] if w[:-1] in both}
        suffixes = Counter(w[:t] for w in treatment[horizon])
        out.append([len(edges), sum(suffixes[w] for w in edges)])
    assert sum(x[1] for x in out) == len(treatment[horizon]-base[horizon])
    # Independent check: label each new full word by its unique first miss.
    dates = Counter(next(t for t in range(1, horizon+1) if word[:t] not in base[t])
                    for word in treatment[horizon]-base[horizon])
    assert [dates[t] for t in range(1, horizon+1)] == [x[1] for x in out]
    return out


def trees():
    states = [None, *subsets({0, 1})]
    sample = [({()}, {(i,) for i, s in enumerate(p) if s is not None},
               {(i, j) for i, s in enumerate(p) if s is not None for j in s})
              for p in product(states, repeat=2)]
    assert len({(frozenset(x[1]), frozenset(x[2])) for x in sample}) == len(sample)
    counts = Counter()
    for a, b in product(sample, repeat=2):
        for t in (1, 2):
            plus, minus = first_edges(a, b, t), first_edges(b, a, t)
            weighted = sum(x[1]-y[1] for x, y in zip(plus, minus))
            assert weighted == len(b[t])-len(a[t])
            counts['slices'] += 1
            if t == 2:
                simple = sum(x[0]-y[0] for x, y in zip(plus, minus))
                counts['pairs'] += 1
                counts['wrong_net'] += simple != weighted
                counts['wrong_gain'] += sum(x[0] for x in plus) != len(b[t]-a[t])
                counts['opposite_sign'] += simple * weighted < 0
    return dict(trees=len(sample), **counts)


MODES = ('chain', 'cut_A', 'cut_B', 'sealed', 'expiry', 'rediscovery',
         'paid', 'release', 'conflict', 'replace', 'mixed', 'destroy')
ROLES = ('H', 'A', 'B', 'CD', 'CD', 'CD')


def late(mode, live):
    p, q, forbidden = {0, 1}, {0, 1}, set()
    if mode == 'release':
        if not live:
            forbidden.add((1, 1))
    elif live:
        if mode == 'replace':
            p = {0, 2}
        elif mode == 'mixed':
            p, q = set(range(5)), {0}
        else:
            p.add(2)
            q.add(2)
            if mode == 'conflict':
                forbidden.add((2, 2))
    return node((p, q), forbidden)


def successors(mode, publish, t, memory):
    # No reference to the original decision after t=0.
    if t == 0:
        for helper in range(1 if mode == 'paid' and publish else 2):
            yield (helper,), 'record' if publish else '-'
    elif t in (1, 2):
        for action in (0, 1):
            works = (memory == ('record' if t == 1 else 'copy') and action == 1
                     and mode != ('cut_A' if t == 1 else 'cut_B'))
            yield (action,), ('copy' if t == 1 else 'method') if works else '-'
    else:
        if mode == 'destroy' or (mode == 'expiry' and t >= 4):
            memory = '-'
        if mode == 'rediscovery' and t >= 4:
            memory = 'independent'
        for action in late(mode, memory != '-' and mode != 'sealed')[3]:
            yield action, memory


def branch(mode, publish):
    paths = {(): '-'}
    levels = [set(paths)]
    states = Counter({'-': 1})
    for t in range(len(ROLES)):
        next_states = Counter()
        for memory, n in states.items():
            for _, dest in successors(mode, publish, t, memory):
                next_states[dest] += n
        children = {}
        for word, memory in paths.items():
            for j, dest in successors(mode, publish, t, memory):
                assert word+(j,) not in children
                children[word+(j,)] = dest
        assert Counter(children.values()) == next_states
        paths, states = children, next_states
        levels.append(set(paths))
    return levels


def closed(mode, publish, t):
    # Independently count transmitting vs nontransmitting prefixes.
    h = 1 if publish and mode == 'paid' else 2
    if t < 3:
        return h * 2**t
    ordinary = 3 if mode == 'release' else 4
    active = {'release': 4, 'conflict': 8, 'replace': 4, 'mixed': 5}.get(mode, 9)
    initial = publish and mode not in ('cut_A', 'cut_B', 'destroy', 'sealed')
    if mode == 'rediscovery':
        return h * (ordinary*3 + (active if initial else ordinary)) * active**(t-3)
    if not initial:
        return h * 4 * ordinary**(t-2)
    duration = 1 if mode == 'expiry' else t-2
    return h * (3 * ordinary**(t-2) + active**duration * ordinary**(t-2-duration))


def projections(words, roles):
    # The fixed k choice is reported separately; do not count it as a benefit.
    return {i: {tuple(j[r.index(i)] for j, r in zip(w, roles) if i in r) for w in words}
            for i in sorted(set(''.join(roles)))}


def delta(a, b):
    return [len(a), len(b), len(b-a), len(a-b)]


def relay():
    models = {}
    for mode in MODES:
        control, actual = (branch(mode, pub) for pub in (False, True))
        rows = []
        for h in range(1, len(ROLES)+1):
            a, b = control[h], actual[h]
            assert [len(a), len(b)] == [closed(mode, pub, h-1) for pub in (False, True)]
            pa, pb = (projections(words, ROLES[:h]) for words in (a, b))
            rows.append(dict(t=h-1, joint=delta(a, b), personal={i: delta(pa[i], pb[i]) for i in pa},
                             first_gain=first_edges(control, actual, h),
                             first_loss=first_edges(actual, control, h)))
        models[mode] = rows
        if mode == 'mixed':
            def after_transfer(level):
                return {w for w in level if w[1:3] == ((1,), (1,))}
            old, new = (projections(after_transfer(level[-1]), ROLES) for level in (control, actual))
            assert delta(old['D'], new['D']) == [8, 1, 0, 7]
        if mode == 'chain':
            assert control[-1] < actual[-1]
            assert control[:4] == actual[:4] and control[4] < actual[4]
            assert ((0,), (1,), (1,), (2, 2), (2, 2), (2, 2)) in actual[-1] - control[-1]
            for ab in product(range(2), repeat=2):
                late_only = {w[3:] for w in actual[-1] if w[1:3] == ((ab[0],), (ab[1],))}
                assert len(late_only) == (9**3 if ab == (1, 1) else 4**3)
        if mode in ('cut_A', 'cut_B', 'sealed', 'destroy'):
            assert control == actual
        if mode == 'rediscovery':
            assert all(w[3][0] == 2 or w[3][1] == 2 for w in actual[-1]-control[-1])
    end = {m: rows[-1] for m, rows in models.items()}
    assert end['release']['personal']['C'][2:] == end['release']['personal']['D'][2:] == [0, 0]
    assert end['mixed']['joint'][1] > end['mixed']['joint'][0]
    assert end['mixed']['personal']['D'][3] == 0  # the refusal branch preserves D's options
    assert end['replace']['joint'][2] == end['replace']['joint'][3] > 0
    assert end['paid']['joint'][1] > end['paid']['joint'][0] and end['paid']['joint'][3] > 0
    return models


def generations():
    audit = []
    for n in range(1, 9):
        rows = []
        for live in (False, True):
            paths = {(): live}
            for _ in range(n):
                paths = {w+(x,): state and x == 1 for w, state in paths.items() for x in (0, 1)}
            rows.append({w+(j,) for w, state in paths.items() for j in late('chain', state)[3]})
        assert rows[0] < rows[1]
        assert delta(*rows) == [4*2**n, 4*2**n+5, 5, 0]
        audit.append([n, *delta(*rows)])
    return audit


def interactions(f):
    # Bit 0 = X, 1 = Y, 2 = enabling the channel R.
    coeff = [sum((-1)**((s ^ t).bit_count()) * f[t] for t in range(8) if (s & t) == t)
             for s in range(8)]
    for s in range(8):
        assert f[s] == sum(coeff[t] for t in range(8) if (s & t) == t)
    return coeff


def sources():
    stats = Counter()
    for f in product((0, 1), repeat=8):
        c = interactions(f)
        stats['tables'] += 1
        stats['degree_three'] += c[7] != 0
        if all(f[s] <= f[s | b] for s in range(8) for b in (1, 2, 4)):
            stats['monotone'] += 1
            stats['monotone_singletons_fail'] += sum(c[b] for b in (1, 2, 4)) != f[7]-f[0]
            stats['monotone_deletions_fail'] += sum(f[7]-f[7-b] for b in (1, 2, 4)) != f[7]-f[0]
    paths = []
    for mask in range(8):
        # Two possible publications are fixed; R may decline to combine them.
        copies = {i for i in (1, 2) if i & mask}
        c_menu = {0, 1} | {2 for _ in copies}
        ws = set()
        for r in (0, 1):
            d_menu = {0, 1, 2} if r and mask & 4 and len(copies) == 2 else {0, 1}
            ws.update(((r,), j) for j in product(c_menu, d_menu))
        paths.append(ws)
    assert paths[1] == paths[2] == paths[3] == paths[5] == paths[6] < paths[7]
    assert paths[0] == paths[4] < paths[1]
    output = {}
    projections_by_mask = [projections(p, ('R', 'CD')) for p in paths]
    for i in ('joint', 'R', 'C', 'D'):
        sets = paths if i == 'joint' else [p[i] for p in projections_by_mask]
        values = list(map(len, sets))
        coeff = interactions(values)
        individual = [interactions([int(w in s) for s in sets]) for w in set.union(*sets)]
        assert list(map(sum, zip(*individual))) == coeff
        output[i] = dict(values=values, coefficients=coeff,
                         singletons=sum(coeff[j] for j in (1, 2, 4)),
                         deletions=sum(values[7]-values[7-j] for j in (1, 2, 4)))
    # Same observations in the full arm; unlike the real mechanism, the
    # alternative already has a substitute, even without X or Y.
    def accessible(mask, external):
        return {0, 1, 2} if external or mask & 3 else {0, 1}
    assert accessible(7, False) == accessible(7, True)
    assert accessible(0, False) != accessible(0, True)
    return dict(tables=stats, outcomes=output)


def sign_audit():
    def tree(p):
        return ({()}, {(i,) for i, s in enumerate(p) if s is not None},
                {(i, j) for i, s in enumerate(p) if s is not None for j in s})
    sample = [tree(x) for x in product([None, *subsets(range(3))], repeat=3)]
    signs = Counter()
    for a, b in product(sample, repeat=2):
        common = a[1] & b[1]
        naive = (len(b[1])-len(a[1]) + sum(w[:1] in common for w in b[2])
                 - sum(w[:1] in common for w in a[2]))
        flip = naive * (len(b[2])-len(a[2])) < 0
        signs['pairs'] += 1
        signs['opposite_sign'] += flip
        if flip and all({w[:1] for w in x[2]} == x[1] and x[1] for x in (a, b)):
            signs['opposite_no_dead'] += 1
    def prefix(words):
        return [{w[:t] for w in words} for t in range(4)]
    a = prefix({'000', '001', '010'})
    b = prefix({'000', '100', '101', '110', '111'})
    x, y = first_edges(a, b, 3), first_edges(b, a, 3)
    assert sum(i[0]-j[0] for i, j in zip(x, y)) < 0 < len(b[3])-len(a[3])
    assert signs['opposite_no_dead'] > 0
    assert len(sample)**2 == signs['pairs']
    return dict(ternary=signs, binary=dict(gained=x, lost=y))


def cascade():
    from math import comb, factorial
    result = {}
    for mode in ('all', 'latest', 'cut'):
        # A method's immutable name is its derivation chain of dates.
        states = {(): ((),)}
        control, actual = [{()}], [{()}]
        multiplicity = Counter({1: 1})
        audit = []
        for n in range(1, 31):
            later = Counter()
            for m, count in multiplicity.items():
                later[m if mode == 'all' else 0] += 2*count
                if m:
                    size = {'all': m+1, 'latest': 1, 'cut': 0}[mode]
                    later[size] += m*count
            multiplicity = later
            total = sum(later.values())
            if mode == 'all':
                formula = sum(comb(n, k)*factorial(k)*2**(n-k) for k in range(n+1))
            elif mode == 'latest':
                formula = sum(2**(n-k) for k in range(n+1))
            else:
                formula = 3*2**(n-1)
            assert total == formula
            row = dict(n=n, control=2**n, histories=total)
            if n <= 6:
                parents = list(states.values())
                children = {}
                for word, methods in states.items():
                    for j in (0, 1, *methods):
                        new = () if j in (0, 1) else (j+(n,),)
                        children[word+(j,)] = {'all': methods+new, 'latest': new, 'cut': ()}[mode]
                states = children
                assert Counter(map(len, states.values())) == later
                actual.append(set(states))
                control.append(set(product((0, 1), repeat=n)))
                assert control[n] <= actual[n] and len(actual[n]) == total
                row['first'] = first_edges(control, actual, n)
                row['personal'] = len({w[-1] for w in states})
                row['local_range'] = [min(len(s) for s in parents)+2, max(len(s) for s in parents)+2]
                expected = {'all': 2+2**(n-1), 'latest': 3, 'cut': 3 if n == 1 else 2}
                assert row['personal'] == expected[mode]
            audit.append(row)
        result[mode] = audit
    return result


def attributed_changes(k, menus):
    """Only labels differing between the same endpoints receive a sign."""
    if set(menus) != set(subsets(k)):
        return None
    result = {}
    initial, final = menus[frozenset()], menus[k]
    for sign, changed in (('plus', final-initial), ('minus', initial-final)):
        families, sources = {}, set()
        for name in sorted(changed):
            matches = [s for s in subsets(k) if (name in menus[s]) == (sign == 'plus')]
            minimal = [s for s in matches if not any(r < s for r in matches)]
            assert minimal and all(minimal)
            families[name] = [sorted(s) for s in minimal]
            sources.update(*minimal)
        result[sign] = dict(K=sorted(sources), families=families)
    return result


def source_audit():
    k = frozenset('ABC')
    domain = list(subsets(k))
    counts = Counter()
    witness = None
    for bits in product((0, 1), repeat=len(domain)):
        menus = {s: ({'base', 'x'} if bit else {'base'}) for s, bit in zip(domain, bits)}
        change = attributed_changes(k, menus)
        reverse = attributed_changes(k, {s: m ^ {'x'} for s, m in menus.items()})
        assert change['plus'] == reverse['minus'] and change['minus'] == reverse['plus']
        counts['tables'] += 1
        if bits[0] == bits[-1]:
            assert all(not x['families'] and not x['K'] for x in change.values())
            counts['no_net'] += 1
            continue
        sign = 'plus' if bits[-1] else 'minus'
        counts[sign] += 1
        item = change[sign]
        active = {s for s in domain if menus[s] == menus[k]}
        # Descend even through unsuccessful subsets: one-step tests can miss smaller causes.
        def descend(s):
            below = set().union(*(descend(s-{a}) for a in s))
            if not below and s in active:
                return {s}
            return below
        found = {frozenset(group) for group in item['families']['x']}
        assert found == descend(k)
        assert all(s in active and all(t not in active for t in subsets(s) if t != s) for s in found)
        union = frozenset(item['K'])
        assert union == frozenset.union(*found) <= k
        monotone = all(s | {a} in active for s in active for a in k)
        if monotone:
            counts['monotone_effect'] += 1
            assert union in active
        if union not in active:
            counts['union_fails'] += 1
            if sign == 'plus' and witness is None:
                witness = dict(positive=[sorted(s) for s in domain if s in active], **item)
    assert counts['tables'] == 2**len(domain) and witness
    sources = frozenset('ABCD')
    first, second = {}, {}
    for s in subsets(sources):
        p = {'wait', 'land', 'route'}
        if 'A' in s:
            p.add('method')
        if {'A', 'B'} <= s:
            p.add('tool')
        if 'C' in s:
            p.remove('land')
        if 'D' in s:
            p.remove('route')
            p.add('rail')
        first[s] = p
        second[s] = {'wait'} | ({'method'} if s & {'A', 'B'} else set())
    before, after = frozenset(), sources
    x, y = (attributed_changes(sources, table) for table in (first, second))
    assert x['plus']['K'] == list('ABD') and x['minus']['K'] == list('CD')
    assert x['plus']['families']['tool'] == [['A', 'B']]
    assert y['plus']['families']['method'] == [['A'], ['B']] and not y['minus']['K']
    assert attributed_changes(sources, {before: first[before], after: first[after]}) is None
    assert attributed_changes(before, {before: {'wait'}})['plus']['K'] == []
    menus = [(first[s], second[s]) for s in (before, after)]
    old, new = node(menus[0]), node(menus[1], [('rail', 'method')])
    difference(old, new)
    expanded = prod(len(p)+len(a['plus']['families'])-len(a['minus']['families'])
                    for p, a in zip(menus[0], (x, y))) - len(new[2])
    assert expanded == len(new[3])
    return dict(counts=counts, union_counterexample=witness, i=x, j=y,
                omega=[len(old[3]), len(new[3])])


def main():
    data = dict(local=local(), trees=trees(), relay=relay(), generations=generations(),
                sources=sources(), sign=sign_audit(), cascade=cascade(),
                source_sets=source_audit())
    print(json.dumps(data, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
