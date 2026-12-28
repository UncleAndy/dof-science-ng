from collections import Counter
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Assertions required')


menu = [{'wait'}, {'wait','L'}, {'wait','R'}]


def inspect(x,y):
    ds = [menu[a] ^ menu[b] for a,b in zip(x,y)]
    last = max((j for j,d in enumerate(ds,1) if d), default=0)
    start = next(j for j in range(6) if x[j:] == y[j:])
    assert start == last, (x,y)
    seen = False
    prev = set()
    for t,now in enumerate(ds,1):
        assert len(now) + len(prev-now) == len(prev) + len(now-prev), (x,y,t)
        seen |= bool(now)
        assert seen == (x[:t] != y[:t]), (x,y,t)
        prev = now
    return last, list(map(len,ds))


counts = Counter()
tails = Counter()
words = list(product(range(3),repeat=5))
for x,y in product(words,repeat=2):
    end,dist = inspect(x,y)
    tails[end] += 1
    counts['pairs'] += 1
    counts['return'] += any(not dist[t] and any(dist[:t]) and any(dist[t+1:])
                            for t in range(1,4))
    counts['same_sizes'] += x != y and all(len(menu[a]) == len(menu[b]) for a,b in zip(x,y))
    counts['local_fall'] += any(a>b for a,b in zip(dist,dist[1:]))
    counts['faded_by_end'] += 0 < end < 5
assert counts['pairs'] == 3**10 and tails[0] == 3**5
control = (1,1,0,0,0)
examples = {k: inspect(control,w)[1] for k,w in {
    'same':control, 'tow':(2,0,0,0,0), 'latent':(2,0,0,0,1)}.items()}
result = dict(counts=counts, last=tails, examples=examples)

assert counts['pairs'] == 59049 and counts['return'] == 31104 and tails[0] == 243
print(json.dumps(result, sort_keys=True, indent=2))
