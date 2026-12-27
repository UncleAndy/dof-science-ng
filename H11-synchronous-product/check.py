"""Exact, synchronous, finite controls. K is the last coordinate unless specified."""
from collections import Counter
from itertools import product
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def compare(keep, lost):
    # All constraints disappear with K in this experiment.
    assert {x[:-1] for x in keep} <= lost
    fibers = Counter(x[:-1] for x in keep)
    extra = sum(max(0, fibers[u]-1) for u in lost)
    blocked = len(lost-fibers.keys())
    delta = len(keep)-len(lost)
    assert extra-blocked == delta
    return [len(keep), len(lost), extra, blocked]


def sweep(n):
    grid = list(product(range(2), repeat=n))
    lost = set(product(range(2), repeat=n-1))
    groups = {k: [0,0,0] for k in ['all','full_axes','neutral','neutral_full_axes']}
    for mask in range(1 << len(grid)):
        keep = {x for i,x in enumerate(grid) if mask & (1<<i)}
        s,l,extra,blocked = compare(keep,lost)
        full = all(len({x[i] for x in keep})==2 for i in range(n))
        neutral = any(all(u+(k,) in keep for u in lost) for k in range(2))
        if neutral:
            assert blocked == 0 and (not full or extra > 0)
        for key,condition in zip(groups,[True,full,neutral,neutral and full]):
            if condition:
                groups[key][1+(s>l)-(s<l)] += 1
    assert sum(groups['all'])==2**len(grid)
    return groups


def layer(widths):
    rows = set(product(*(range(w) for w in widths)))
    assert len(rows)==prod(widths)
    return rows


def slots(mode):
    # C uses slot 1, A slot 2. Each has two jobs plus waiting.
    lost = layer([3,3])
    keep = set()
    for c,a in lost:
        for k in (1,2):
            busy = ({1} if c else set()) | ({2} if a else set())
            if mode=='scheduled' or k not in busy:
                keep.add((c,a,k))
    assert list(map(lambda axis:len(set(axis)),zip(*keep)))==[3,3,2]
    return compare(keep,lost)


out = {'pairs':sweep(2),'triples':sweep(3)}
out['slots'] = {m:slots(m) for m in ['concurrent','scheduled']}
assert out['slots']['concurrent'][0]<out['slots']['concurrent'][1]<out['slots']['scheduled'][0]
out['fixed'] = []
for w in [(2,2,2),(3,2,3),(3,5,4)]:
    out['fixed'].append([len(layer(w))]+[len(layer(w[:i]+w[i+1:])) for i in range(3)])
for case, widths in {'keep':[(1,1,1,1),(2,2,2,2),(2,2,2,2)],
                     'loss':[(1,1,1,1),(2,2,2),(2,2,2)],
                     'latent':[(1,1,1,1),(2,2,2,1),(2,2,2,2)]}.items():
    layers = [layer(w) for w in widths]
    paths = list(product(*layers))
    assert len(paths)==prod(map(len,layers))
    out[case] = [list(map(len,layers)),len(paths)]
world = layer([2,2])
paths = set(product(world,repeat=2))-{((1,1),(1,1))}
assert all({p[t] for p in paths}==world for t in (0,1))
out['transition'] = [len(world)**2,len(paths)]
# Full-cohort convention: both active at t1, loss at t2.
for name, layers in [('safe',[layer([2,2]),layer([2,2])]),('late',[layer([5,2]),layer([5,0])])]:
    counts = list(map(len,layers))
    out[name] = [counts,sum(counts),len(list(product(*layers)))]
assert out['late'][1]>out['safe'][1] and out['late'][2]==0
out['possible_guaranteed'] = {k:[any(v),all(v)] for k,v in
    {'certain':[True,True],'risk':[True,False],'impossible':[False,False]}.items()}
print(json.dumps(out, sort_keys=True, indent=2))
