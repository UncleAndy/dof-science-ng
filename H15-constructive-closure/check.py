"""H15. Exhaustive finite controls; standard library only."""
from collections import Counter
from itertools import combinations, product
import json


def relations(k, b, full):
    u = list(product([1], k, b))
    for size in range(1, len(u) + 1):
        for j in combinations(u, size):
            if not full or (set(a[1] for a in j) == set(k) and set(a[2] for a in j) == set(b)):
                yield j


def paths(layers):
    current = {()}
    for menu in layers:
        assert menu
        current = {h + (a,) for h in current for a in menu}
        yield current


def balance(s, l):
    counts = Counter(tuple((c, 0, b) for c, _, b in h) for h in s)
    p = sum(n for h, n in counts.items() if h not in l)
    g = sum(max(0, counts[h] - 1) for h in l)
    blocked = sum(counts[h] == 0 for h in l)
    assert len(s) + blocked == len(l) + p + g
    return p + g - blocked


def compare(s, l):
    if s == l:
        return 'tie'
    if all(x >= y for x, y in zip(s, l)):
        return 'keep'
    if all(x <= y for x, y in zip(s, l)):
        return 'loss'
    return 'incomparable'


def trial(s, l):
    # Repeat the last menu beyond the cutoff to check continuing activity.
    def safe(layers):
        return all(any(a[i] != 0 for a in j) for j in (*layers, layers[-1]) for i in range(3))
    assert safe(s) and not safe(l)
    hs, hl = list(paths(s)), list(paths(l))
    fs, fl = tuple(map(len, hs)), tuple(map(len, hl))
    for layers, f in [(s, fs), (l, fl)]:
        a, b = map(len, layers)
        assert f == (a, a*b)
    diff = [balance(a, b) for a, b in zip(hs, hl)]
    label = compare(fs, fl)
    assert (label == 'keep') == (min(diff) >= 0 and max(diff) > 0)
    coverage = all({a[2] for a in y} <= {a[2] for a in x} for x, y in zip(s, l))
    split = len({a[2] for a in s[0]}) < len(s[0])
    if coverage and split:
        assert label == 'keep'
    return label, coverage and split, fs, fl


def main():
    keeps = list(relations([1, 2], [1, 2], True))
    losses = list(relations([0], [1, 2, 3], False))
    labels, certified = Counter(), Counter()
    for a, b, c, d in product(keeps, keeps, losses, losses):
        name, cert, _, _ = trial((a,b), (c,d))
        labels[name] += 1
        if cert:
            certified[name] += 1
    assert sum(labels.values()) == len(keeps)**2 * len(losses)**2
    controls = {}
    for size in [2, 4, 5]:
        s = tuple(product([1], [1, 2], [1, 2]))
        l = tuple(product([1], [0], range(1, size+1)))
        controls[size] = trial((s,s), (l,l))
    assert [x[0] for x in controls.values()] == ['keep', 'tie', 'loss']
    # Equal numbers of actions at first level do not imply equal deeper paths.
    diagonal = ((1,1,1), (1,2,2))
    same = ((1,0,1), (1,0,2))
    wide = ((1,0,1), (1,0,2), (1,0,3))
    no_extra = trial((diagonal, diagonal), (same, same))
    later = trial((s, diagonal), (wide, wide))
    assert no_extra[0] == 'tie' and later[0] == 'incomparable'
    # Two menus at the next date agree after pooling, not per parent.
    tree_s = {0: [0], 1: [1]}
    tree_l = {0: [0,1], 1: [0,1]}
    def histories(tree):
        return {(x,y) for x, menu in tree.items() for y in menu}
    assert set(sum(tree_s.values(),[])) == set(sum(tree_l.values(),[]))
    assert histories(tree_s) < histories(tree_l)
    # Separate control: derive conflicts from overlap of occupied channels.
    uses = {1:set(), 2:{1}, 3:{2}, 4:{1,2}, 5:{1,2}}
    def slots(ks):
        return tuple((1,k,b) for k in ks for b in uses if k not in uses[b])
    active, off, standby = slots([1,2]), slots([0]), slots([1,2,3])
    assert active == ((1,1,1),(1,1,3),(1,2,1),(1,2,2))
    assert len(off) == 5 and len(standby) == 9
    channels = [trial((j,j),(off,off)) for j in (active,standby)]
    assert [r[0] for r in channels] == ['loss','keep']
    print(json.dumps(dict(channels=channels,total=sum(labels.values()), labels=labels, certified=certified,
        keep_menus=len(keeps), loss_menus=len(losses), controls=controls,
        coverage_without_extra=no_extra, early_only=later,
        pooled=[len(histories(tree_s)),len(histories(tree_l))]), indent=2,sort_keys=True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    main()
