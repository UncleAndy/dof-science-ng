from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Assertions required')


# Each bit represents one world. A row is the success event of a route.
groups = {'blind':(15,), 'early_bit':(3,12), 'full':(1,2,4,8)}


def optimal(events,cells):
    # 0 is the always available idle action; other rows are distinct attempts.
    scores = [max((e & g).bit_count() for e in events) for g in cells]
    direct = max(sum(bool(choice[j] & (1 << w)) for j,g in enumerate(cells)
                     for w in range(4) if g & (1 << w))
                 for choice in product(events,repeat=len(cells)))
    assert direct == sum(scores), (events,cells)
    return direct,scores


def compare():
    stats = {k:Counter() for k in groups}
    signs = Counter()
    for rows in product(range(16),repeat=3):
        menus = {m:[0]+[r for i,r in enumerate(rows) if m & (1<<i)] for m in range(8)}
        vals = {m:{k:optimal(menu,g) for k,g in groups.items()} for m,menu in menus.items()}
        for m,menu in menus.items():
            union = 0
            for event in menu:
                union |= event
            v = vals[m]
            assert v['blind'][0] <= v['early_bit'][0] <= v['full'][0] == union.bit_count()
            for k,cells in groups.items():
                old,local = v[k]
                stats[k]['guarantees'] += old == 4
                stats[k]['open_not_guaranteed'] += union == 15 and old < 4
                for i,e in enumerate(rows):
                    if m & (1<<i):
                        continue
                    delta = vals[m | (1<<i)][k][0] - old
                    rescue = sum(max(0,(e & g).bit_count()-s) for g,s in zip(cells,local))
                    assert delta == rescue and delta >= 0, (rows,m,i,k)
                    if k == 'full':
                        assert delta == (e & ~union).bit_count()
                    stats[k]['strict' if delta else 'tie'] += 1
        a,b = vals[3]['full'][0],vals[4]['full'][0]
        signs['more' if a>b else 'less' if a<b else 'equal'] += 1
    return stats,signs


def example(rows):
    # Count completed histories separately in each fixed world, excluding idle.
    histories = []
    for w in range(4):
        paths = [(r,action) for r,e in enumerate(rows)
                 for action in (('repair','store') if e & (1<<w) else ('wait',))]
        n = sum(bool(e & (1<<w)) for e in rows)
        assert len(paths) == 2*n + len(rows)-n
        histories.append([n,len(paths)])
    scores = {k:str(Q(optimal([0]+rows,cells)[0],4)) for k,cells in groups.items()}
    # A late observation may label outcomes but cannot change the initial action.
    scores['late'] = str(Q(max(sum(bool(e & (1 << w)) for w in range(4)) for e in rows),4))
    assert scores['late'] == scores['blind']
    scores['retry'] = str(Q(max((a|b).bit_count() for a,b in product(rows,repeat=2)),4))
    retry = max(sum(bool((1 << w) & x) or (not ((1 << w) & x) and bool((1 << w) & y))
                    for w in range(4)) for x,y in product(rows,repeat=2))
    assert scores['retry'] == str(Q(retry,4))
    return dict(scores=scores, paths=histories)


stats,signs = compare()
trials = {}
for q in [Q(0),Q(1,2),Q(1)]:
    for n in (1,2,3):
        prob = sum((1-q)**sum(w)*q**(n-sum(w)) for w in product(range(2),repeat=n) if any(w))
        assert prob == 1-q**n
        trials[f'{q}:{n}'] = str(prob)
examples = {k:example(v) for k,v in {'one':[3],'backup':[3,12], 'shared':[3,3,3],
             'independent':[3,5],'blocked':[0], 'clear':[15,15,15]}.items()}
result = dict(stats=stats, signs=signs, examples=examples, independent=trials)

assert [stats[k]['strict'] for k in groups] == [23037,28341,33405]
assert examples['backup']['scores']['retry']=='1' and signs['less']==525
print(json.dumps(result, sort_keys=True, indent=2))
