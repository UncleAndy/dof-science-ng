"""Information partitions, causal policies, and time in a fixed calendar."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n-1):
        for x in range(max(p, default=-1)+2):
            yield p+(x,)


def forecast(y, p):
    return [Q(sum(v for v, z in zip(y, p) if z == x), p.count(x)) for x in p]


def mse(a, b):
    return sum((x-y)**2 for x, y in zip(a, b, strict=True))/Q(len(a))


def information():
    parts = list(partitions(4))
    assert len(parts) == len(set(parts))
    counts = Counter(partitions=len(parts))
    for coarse, fine in product(parts, repeat=2):
        if len(set(zip(coarse, fine))) != len(set(fine)):
            continue
        counts['nested'] += 1
        for y in product((0, 1), repeat=4):
            p, q = forecast(y, coarse), forecast(y, fine)
            counts['events'] += 1
            assert mse(y, p) == mse(y, q) + mse(p, q)
            counts['improved'] += mse(y, p) > mse(y, q)
            counts['worse_somewhere'] += any(abs(t-a) < abs(t-b) for t,a,b in zip(y,p,q))
            if coarse == fine:
                assert p == q
            if len(set(fine)) == 4:
                assert not mse(y, q)
    y = (1, 0, 0, 0)
    p, q = forecast(y, (0,0,0,0)), forecast(y, (0,0,1,1))
    wrong = [1-x for x in forecast(y, (0,1,2,3))]
    assert q[1] > p[1] and mse(y, wrong) > mse(y, p)
    return dict(counts, example={k: str(mse(y, v)) for k,v in
                                [('coarse', p), ('fine', q), ('wrong', wrong)]})


@cache
def profile(T, d, c, jobs):
    sizes = [c+1]*d + [jobs+1]*(T-d)
    result = []
    count = 1
    for t, size in enumerate(sizes, 1):
        count *= size
        result.append(count)
        if T <= 3:
            # Each letter names the fixed controller command and the operator action.
            alphabets = [[('compute' if j < d else 'serve', a) for a in range(s)]
                         for j, s in enumerate(sizes[:t])]
            words = set(product(*alphabets))
            assert len(words) == count == len({tuple(a for _,a in h) for h in words})
            assert len({tuple(u for u,_ in h) for h in words}) == 1
    return tuple(result)


@cache
def policies(T, b, n, c, d, informed, open_route):
    actions = ('base', 'left', 'right') if open_route else ('base',)
    candidates = []
    for pi in product(actions, repeat=2 if informed else 1):
        pair = []
        for i, world in enumerate(('left', 'right')):
            action = pi[i if informed else 0]
            jobs = b if action == 'base' else n if action == world else 0
            pair.append(profile(T, d, c, jobs))
        candidates.append(tuple(map(min, zip(*pair))))
    best = tuple(map(max, zip(*candidates)))
    assert best in candidates  # one causal policy for the whole profile
    return best, len(candidates)


def compare(x, y):
    return 'gain' if x > y else 'loss' if x < y else 'tie'


def timing():
    totals, exact, opt = Counter(), Counter(), Counter()
    examples = []
    for T in range(1, 7):
        for b in (1, 2):
            for n, c, D in product(range(b+1, 6), range(b+1), range(T+1)):
                base = policies(T,b,n,c,0,False,True)[0]
                assert base == tuple((1+b)**s for s in range(1,T+1))
                previous = 0
                for R in (1,2,3):
                    values = []
                    for d in range(T+1):
                        timely = d <= D
                        ready = R*d >= 3
                        blind, u = policies(T,b,n,c,d,False,timely)
                        actual, v = policies(T,b,n,c,d,ready,timely)
                        totals['rows'] += 1
                        totals['policy_evaluations'] += u+v
                        power = 1+n if ready and timely else 1+b
                        assert all(a == (1+c)**min(s,d)*power**max(0,s-d)
                                   for s,a in enumerate(actual,1))
                        gain, cost = actual[-1]-blind[-1], base[-1]-blind[-1]
                        assert min(gain,cost) >= 0 and gain-cost == actual[-1]-base[-1]
                        if not ready or not timely:
                            assert actual == blind
                        if ready:
                            exact[compare(actual[-1],base[-1])] += 1
                            exact['crossing'] += (max(a-z for a,z in zip(actual,base)) > 0 and
                                                  min(a-z for a,z in zip(actual,base)) < 0)
                        values.append(actual[-1])
                        if (T,b,n,R) == (4,1,3,3) and (c,D) in ((0,4),(1,4),(0,0)):
                            examples.append(dict(d=d,c=c,D=D,base=base,blind=blind,actual=actual,
                                                 gain=gain,cost=cost))
                    earliest = (3+R-1)//R
                    eligible = [0] + ([earliest] if earliest <= min(T,D) else [])
                    assert max(values) == max(values[j] for j in eligible) >= previous
                    previous = max(values)
                    opt['series'] += 1
                    opt['strict_gain'] += previous > base[-1]
    assert all(exact[s] for s in ('gain','tie','loss','crossing'))
    return dict(totals, exact=exact, optimum=opt, examples=examples)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print(json.dumps(dict(information=information(), timing=timing()), indent=2, sort_keys=True))
