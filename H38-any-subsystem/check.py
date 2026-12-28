"""Exact paired comparisons. A is the proposed regime; B keeps the baseline."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Assertions required')


def verdict(x,y):
    assert len(x)==len(y) and x
    signs={(a>b)-(a<b) for a,b in zip(x,y)}-{0}
    if not signs:
        return 'tie'
    if len(signs)>1:
        return 'cross'
    return 'A' if 1 in signs else 'B'


def vector(rows,n):
    return tuple(len({r & g for r in rows}) for g in range(1,1<<n))


def single(n):
    size=1<<n
    rels=range(1,1<<size)
    points={m:tuple(i for i in range(size) if m>>i & 1) for m in rels}
    prof={m:vector(v,n) for m,v in points.items()}
    solo={m:tuple(x[(1<<j)-1] for j in range(n))+x[-1:] for m,x in prof.items()}
    counts,trans,examples=Counter(),Counter(),{}
    for a,b in product(rels,repeat=2):
        x,y=prof[a],prof[b]
        u=verdict(x[-1:],y[-1:])
        s=verdict(solo[a],solo[b])
        f=verdict(x,y)
        trans['/'.join([u,s,f])]+=1
        counts['pairs']+=1
        counts['tie_changed']+=int(f=='tie' and a!=b)
        counts['strict_everywhere']+=int(all(l>r for l,r in zip(x,y)))
        counts['strict_whole_guarded']+=int(u==f=='A')
        if b & a == b and a!=b:
            assert f==u=='A'
            counts['inclusions']+=1
        if u==s=='A' and f=='cross':
            counts['hidden']+=1
            if 'hidden' not in examples or (len(points[a])+len(points[b]) < examples['hidden'][0]):
                examples['hidden']=[len(points[a])+len(points[b]),points[a],points[b],x,y]
        if f=='A' and u=='tie':
            examples.setdefault('old_tie',[points[a],points[b],x,y])
        if f=='tie' and not (a & b):
            examples.setdefault('disjoint',[points[a],points[b],x,y])
    return dict(relations=len(rels),classes=len(set(prof.values())),transitions=trans,
                counts=counts,examples=examples)


def irredundant(n):
    top=(1<<n)-1
    rows=set(range(top+1))
    checks=0
    for k in range(1,top+1):
        others=top^k
        a={r for r in rows if r & k}
        if others:
            b={r for r in rows if r & k not in (0,k)} | {0,top}
        else:
            b=rows
        x,y=vector(a,n),vector(b,n)
        assert [i+1 for i,(l,r) in enumerate(zip(x,y)) if l<r]==[k]
        assert y[k-1]-x[k-1]==1
        if others.bit_count()>=2:
            assert x[-1]>y[-1]
        checks+=1
    return checks


def history_words(m):
    # Word bits in increasing order: i1,j1,i2,j2. Project full personal records.
    rows=[i for i in range(16) if m>>i & 1]
    earlier={r & 3 for r in rows}
    return vector(earlier,2)+tuple(len({r & g for r in rows}) for g in (5,10,15))


def temporal():
    freq=Counter()
    first={}
    for m in range(1,1<<16):
        p=history_words(m)
        freq[p]+=1
        first.setdefault(p,m)
    trans,examples=Counter(),{}
    for x,y in product(freq,repeat=2):
        t=verdict(x[5:],y[5:]); g=verdict(x[3:],y[3:])
        w=verdict((x[2],x[5]),(y[2],y[5])); d=verdict(x,y)
        trans['/'.join([t,g,w,d])]+=freq[x]*freq[y]
        if g=='A' and d=='cross':
            examples.setdefault('early_loss',[first[x],first[y],x,y])
        if w=='A' and d=='cross':
            examples.setdefault('hidden_loss',[first[x],first[y],x,y])
    return dict(trees=sum(freq.values()),pairs=sum(trans.values()),classes=len(freq),
                transitions=trans,examples=examples)


def traces(records):
    return (len({x for x,_ in records}),len({y for _,y in records}),len(records))


def loss_profiles(before,after,other):
    first={((a,),(0,)) for a in range(before)}
    # None terminates the first trace; do not branch on a fictitious choice.
    later={((a,b),(0,c)) for a in range(before)
           for b in (range(after) if after else [None]) for c in range(other)}
    return traces(first)+traces(later)


def collapse():
    res={}
    for mode in ('matched','variable'):
        counts=Counter()
        for p,q,r,s in product(range(1,4),repeat=4):
            keep=loss_profiles(p if mode=='matched' else 1,q,r)
            lose=loss_profiles(p,0,s)
            assert lose[3]==p
            counts[verdict(keep[3:],lose[3:])+'/'+verdict(keep,lose)]+=1
            if r==s and mode=='matched':
                assert verdict(keep,lose)==('A' if q>1 else 'tie')
        res[mode]=counts
    return res


def roads():
    source=Path(__file__).resolve().parents[1]/'H37-failure-profiles'/'results.json'
    data=json.loads(source.read_text())['general'][3]['pairs']['example']['1']
    result=[]
    for masks in data[1:]:
        menus=[]; pre=[]; post=[]
        for w in range(8):
            k=[2 if m>>w & 1 else 1 for m in masks]+[1]
            choices={((i,),('execute',)) for i in range(5)}
            endings={((i,c),('execute','execute')) for i,num in enumerate(k) for c in range(num)}
            pre.append(traces(choices));post.append(traces(endings));menus.append(k)
        result.append(dict(pre=pre,post=post,commands=list(zip(*menus))))
    a,b=result
    assert a['pre']==b['pre'] and a['post']==b['post']
    assert all(verdict(b['commands'][3],cmd)=='A' for cmd in a['commands'])
    return result


def cases():
    # Bit order: X, Y, Z (X is the least significant bit).
    examples={'joint':(3,[0,1,2,4,5],[0,1,2,3]),
              'same_total':(2,[0,3],[0,1]),
              'disjoint':(2,[0,3],[1,2]),
              'trade':(2,[0,2],[0,1]),
              'mixed':(3,[0,3,4,7],[0,1,2,3])}
    result={}
    for name,(n,a,b) in examples.items():
        x,y=vector(a,n),vector(b,n)
        result[name]=[a,b,x,y,verdict(x,y)]
    return result


def main():
    return dict(one={n:single(n) for n in range(1,4)},two=temporal(),
                indispensable=[irredundant(n) for n in range(1,8)],
                collapse=collapse(),roads=roads(),cases=cases())


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
