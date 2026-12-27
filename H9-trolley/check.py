from itertools import product, combinations
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

def views(group,width,ai,link,birth):
    named, anon, worlds = set(),set(),set()
    for c in range(ai):
        for xs in product(range(width),repeat=len(group)):
            if link and c and any(xs): continue
            extra = range(2) if birth and xs[0] else [None]
            for z in extra:
                rows = list(zip(group,xs)) + ([] if z is None else [('N',z)])
                worlds.add((c,tuple(rows)))
                for size in range(len(rows)+1):
                    for tasks in combinations(rows,size):
                        named.add((c,tasks))
                        anon.add((c,tuple(sorted(x for who,x in tasks))))
    return named,anon,len(worlds)


def compare(a,b):
    if a==b: return '='
    if a>b: return 'A'
    if a<b: return 'B'
    return '?'

for case in ('one','five','wide','depth','link','birth','ai','brake'):
    results = []
    for t in (1,2):
        left = views(['A'],33 if case=='wide' else 2,2,False,case=='birth' and t==2)
        group = ['B'+str(i) for i in range(1 if case=='one' else 5)]
        if case=='brake': group.insert(0,'A')
        right = views(group,1 if case=='depth' and t==2 else 2,1 if case=='ai' else 2,case=='link',False)
        results.append([left[2],right[2],*[compare(x,y) for x,y in zip(left,right)]])
    out[case] = results
assert out['one'][0][2:]==['?','=','=']
assert out['five'][0][2:]==['?','B','B']
assert out['brake'][0][2:]==['B','B','B']
assert {out[s][0][-1] for s in ('five','wide')}=={'A','B'}

print(json.dumps(out, indent=2, sort_keys=True))
