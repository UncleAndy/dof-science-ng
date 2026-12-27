from itertools import product
from collections import Counter
import json


def actions(d,k,g):
    busy = {0:set(),1:{1},2:{2},**{3+i:{1,2} for i in range(d)}}
    return {b for b,u in busy.items() if k not in u} | set(range(-g,0))


def run(d,r,s,mode):
    paths = {():False}
    cold, hot = 1,0
    rows = []
    for t in range(1,4):
        new = {}
        for h,trained in paths.items():
            for k in ([0] if mode=='loss' else [1,2]):
                g = (r if k==1 else s) if mode=='now' else (s if trained else 0)
                for b in actions(d,k,g):
                    new[h+((1,k,b),)] = trained or mode=='always' or (mode=='teach' and k==2)
        paths = new
        if mode=='loss': cold *= 3+d
        elif mode=='now': cold *= 4+r+s
        else:
            train = 4 if mode=='always' else 2
            cold,hot = cold*(4-train),hot*(4+2*s)+cold*train
        assert len(paths)==cold+hot
        proj = [len({tuple(a[i] for a in h) for h in paths if all(a[i] for a in h) or i==2}) for i in range(3)]
        assert proj[:2]==[1,0 if mode=='loss' else 2**t]
        if mode=='now': assert proj[2]==(3+s)**t
        if mode=='loss': assert proj[2]==(3+d)**t
        rows.append([len(paths),*proj])
    return rows


def label(x,y):
    signs = {(a[0]>b[0])-(a[0]<b[0]) for a,b in zip(x,y)}-{0}
    return 'tie' if not signs else 'cross' if len(signs)>1 else 'keep' if 1 in signs else 'loss'


def main():
    cases=[]
    for d in range(1,7):
        loss=run(d,0,0,'loss')
        for r,s in product(range(4),repeat=2):
            if r>s: continue
            for mode in ['now']+(['teach','always'] if not r and s else []):
                rows=run(d,r,s,mode)
                verdict=label(rows,loss)
                if mode=='now':
                    assert verdict==('keep' if 1+r+s>d else 'loss' if 1+r+s<d else 'tie')
                    extra=[]
                    for k,g in [(1,r),(2,s)]:
                        new=actions(d,k,g)-actions(d,0,0)
                        assert new==actions(d,k,g)-actions(d,k,0)
                        extra.append(new)
                    assert len(set.intersection(*extra))==r and len(set.union(*extra))==s
                cases.append(dict(d=d,r=r,s=s,mode=mode,keep=rows,loss=loss,result=verdict))
    assert cases[0]['keep'][0][0]==4
    h15=next(x for x in cases if x['d']==2 and not x['s'])
    assert [[a[0] for a in h15[key][:2]] for key in ['keep','loss']]==[[4,16],[5,25]]
    def counts(pred): return Counter(x['result'] for x in cases if pred(x))
    summary={m:counts(lambda x:x['mode']==m) for m in ['now','teach','always']}
    summary['guaranteed_and_variable']=counts(lambda x:x['mode']=='now' and 0<x['r']<x['s'])
    print(json.dumps(dict(summary=summary,cases=cases),ensure_ascii=False,sort_keys=True,indent=1))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    main()
