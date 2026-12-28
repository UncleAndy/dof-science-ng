from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Assertions required')


pairs = [(0,1),(0,2),(1,2)]
commands = range(2)


def classify(delta, labels):
    def step(p,a):
        return tuple(sorted(delta[2*i+a] for i in p))

    blocks = labels
    while True:
        keys = [(blocks[i], blocks[delta[2*i]], blocks[delta[2*i+1]]) for i in range(3)]
        refined = tuple(keys.index(k) for k in keys)
        if all((blocks[x]==blocks[y]) == (refined[x]==refined[y]) for x,y in pairs):
            break
        blocks = refined

    def same(p):
        return blocks[p[0]] == blocks[p[1]]

    # Least set of pairs forced to merge, grown backwards.
    rank = {p:0 for p in pairs if same(p)}
    for t in range(1,len(pairs)+1):
        new = {p:t for p in pairs if p not in rank and
               all(same(step(p,a)) or step(p,a) in rank for a in commands)}
        rank.update(new)
    for p in pairs:
        front,seen = {p},set()
        depth = 0
        first = None
        while front:
            if first is None and any(labels[x]!=labels[y] for x,y in front):
                first = depth
            seen |= front
            front = {step(q,a) for q in front for a in commands} - seen
            depth += 1
        assert (first is None) == same(p), (labels,delta,p)
        layer = {p}
        forced = None
        for t in range(len(pairs)+1):
            if all(same(q) for q in layer):
                forced = t
                break
            layer = {step(q,a) for q in layer for a in commands}
        assert forced == rank.get(p), (labels,delta,p)
        reach = any(same(q) for q in seen)
        kind = ('same' if same(p) else 'forced' if forced is not None else
                'optional' if reach else 'never')
        yield p,first,kind,forced


counts,firsts,ranks = Counter(),Counter(),Counter()
witness = {}
for delta in product(range(3),repeat=6):
    for labels in product(range(2),repeat=3):
        for pair,first,kind,t in classify(delta,labels):
            counts[kind] += 1
            firsts[str(first)] += 1
            ranks[str(t)] += 1
            if first == 1 or kind == 'optional':
                witness.setdefault('delayed' if first == 1 else kind,[delta,labels,pair,first,kind,t])
assert sum(counts.values()) == 3**6 * 2**3 * len(pairs)
result = dict(counts=counts, first=firsts, forced_time=ranks, witness=witness)

assert counts == dict(same=5724,forced=2028,optional=7968,never=1776)
print(json.dumps(result, sort_keys=True, indent=2))
