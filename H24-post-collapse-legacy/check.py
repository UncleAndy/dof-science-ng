"""H24. Prefix enumeration vs independent recurrences; dates are 0 through 4."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json

LAST = 4
COST = {'paid', 'reset', 'brief'}
RELAY = {'relay', 'no_transfer'}
GENERATION = RELAY | {'late', 'delayed'}
MODES = ('free','paid','reset','brief','expiry','rediscovery','present',
         'stock','conflict','blocked','replace','window','mixed','relay',
         'no_transfer','late','delayed')


def actors(mode,t):
    return 'AB' + ('D' if mode in GENERATION and t>=2 else '') + ('k' if t and mode=='present' else '')


def options(mode, published, h):
    # The root action of k is conditioned upon; h names all other choices.
    t=len(h)
    if t==0:
        width=1 if published and mode in COST else 2
        return set(product(range(width),repeat=2))
    menus={i:[0,1] for i in actors(mode,t)}
    readable=published and mode not in {'blocked','reset'}
    if mode=='rediscovery' and t>=3:
        readable=True
    if mode in {'brief','expiry'} and t>1:
        readable=False
    if mode=='stock' and any(2 in row for row in h[1:]):
        readable=False
    if mode=='window' and h[0][0]!=(t>2):
        readable=False
    if readable:
        if mode=='replace':
            menus['A']=[0,2]
        elif mode=='mixed':
            menus['A']=[0,1,2,3,4]
            menus['B']=[0]
        elif mode in RELAY:
            if t==1:
                menus['A'].append(2)
            elif mode=='relay' and h[1][0]==1:
                menus['D'].append(2)
        elif mode=='delayed':
            if t>=2:
                menus['D'].append(2)
        else:
            for i in menus:
                if i!='k':
                    menus[i].append(2)
    return {x for x in product(*menus.values()) if mode not in {'stock','conflict'} or x.count(2)<=1}


def suffix_count(mode,pub,root,n):
    # Independent transition multiplicities for n steps AFTER the decision.
    if n==0:
        return 1
    if mode in RELAY:
        if not pub:
            return 4*8**(n-1)
        if mode=='no_transfer':
            return 6*8**(n-1)
        return 2*12**(n-1)+4*8**(n-1)
    if mode=='late':
        size=2+int(pub)
        return size**2 * (size**3)**(n-1)
    if mode=='delayed':
        return 4*(4*(2+int(pub)))**(n-1)
    if mode=='present':
        return (2*(2+int(pub))**2)**n
    if mode=='rediscovery':
        return (9 if pub else 4)**min(2,n)*9**max(n-2,0)
    if not pub or mode in {'reset','blocked','replace'}:
        return 4**n
    if mode=='stock':
        unspent,spent=1,0
        for _ in range(n):
            unspent,spent=4*unspent,4*spent+4*unspent
        return unspent+spent
    if mode=='window':
        active=min(n,2) if root[0]==0 else max(n-2,0)
        return 9**active*4**(n-active)
    if mode in {'brief','expiry'}:
        return 9*4**(n-1)
    return {'conflict':8,'mixed':5}.get(mode,9)**n


def inspect(mode):
    layers=[{()}, {()}]  # control b, publication a
    profile=[]
    common_gains=[]
    for t in range(LAST+1):
        menus=[{h:options(mode,pub,h) for h in layer} for pub,layer in enumerate(layers)]
        shared=layers[0] & layers[1]
        assert shared
        gained=set()
        contrasts=Counter()
        if t:
            for h in shared:
                x,y=menus[0][h],menus[1][h]
                changes=[]
                for j,i in enumerate(actors(mode,t)):
                    old,new=({row[j] for row in u} for u in (x,y))
                    if new-old and i!='k':
                        gained.add(h)
                    if new!=old:
                        changes.append((i,tuple(sorted(new-old)),tuple(sorted(old-new))))
                contrasts[(len(x),len(y),tuple(changes))]+=1
            common_gains.append(gained)
        # Unlike matched-prefix checks, this includes consumers of a new action.
        available_after_use = sum(any(2 in x for x in rows) for rows in menus[1].values())
        if mode=='stock' and t:
            assert available_after_use==4**t
            assert (available_after_use==len(layers[1]))==(t==1)
        if mode=='conflict' and t:
            assert all(len(rows)==8 and (2,2) not in rows for rows in menus[1].values())
        if mode=='rediscovery' and t>=3:
            assert all(menus[1][h]==menus[0][h] for h in shared)
        if mode in ('reset','blocked') and t:
            assert all(menus[1][h]==menus[0][h] for h in shared)
        if mode=='window' and t:
            assert len(gained)*2==len(shared)
        prior_a=len(layers[1])
        layers=[{h+(row,) for h,rows in table.items() for row in rows} for table in menus]
        if not t:
            roots=[set(layer) for layer in layers]
            assert len(roots[0])==4 and len(roots[1])==(1 if mode in COST else 4)
        personal=[]
        suffixes=[]
        for pub,layer in enumerate(layers):
            counts=Counter(h[0] for h in layer)
            assert set(counts)=={h[0] for h in roots[pub]}
            for start,count in counts.items():
                assert suffix_count(mode,pub,start,t)==count,(mode,pub,start,t,count)
            suffixes.append(counts)
            proj={}
            for i in actors(mode,t):
                indices=[(s,actors(mode,s).index(i)) for s in range(t+1) if i in actors(mode,s)]
                proj[i]=len({tuple(h[s][j] for s,j in indices) for h in layer})
            # The root coordinate k is fixed by the intervention, not absent.
            if not t:
                proj['k']=1
            personal.append(proj)
        paired=Counter((suffixes[0][h[0]],suffixes[1][h[0]]) for h in roots[0]&roots[1])
        b,a=map(len,layers)
        matched=sum((na-nb)*freq for (nb,na),freq in paired.items())
        unmatched_b,unmatched_a=[sum(counts[h[0]] for h in roots[j]-roots[1-j])
                                 for j,counts in enumerate(suffixes)]
        assert a-b==matched+unmatched_a-unmatched_b
        if mode=='paid' and t==LAST:
            assert matched>0 and unmatched_b>0
        if mode=='reset':
            assert matched==0
        profile.append(dict(t=t,F_b=b,F_a=a,ratio=str(Fraction(a,b)),personal_b_a=personal,
                            suffix_b_a_multiplicity=[[*k,v] for k,v in sorted(paired.items())],
                            matched_difference=matched,unmatched_b_a=[unmatched_b,unmatched_a],
                            common=len(shared),gain=len(gained),a_parents=prior_a,
                            a_parents_with_action_2=available_after_use,
                            omega_b_a_changes_count=[[*k,v] for k,v in sorted(contrasts.items())]))
    final=layers[0]&layers[1]
    assert final
    strong=any(all(h[:t] in common_gains[t-1] for t in range(1,LAST+1)) for h in final)
    weak=all(common_gains)
    every=all(x['common']==x['gain'] for x in profile[1:])
    signs=[x['F_a']>=x['F_b'] for x in profile]
    first=next((i for i,s in enumerate(signs) if s),None)
    stable=next((i for i in range(len(signs)) if all(signs[i:])),None)
    if mode=='reset':
        assert {h for h in layers[0] if h[0]==(0,0)}==layers[1]
    if mode=='mixed':
        assert all(x['F_a']>x['F_b'] and x['personal_b_a'][1]['B']<x['personal_b_a'][0]['B'] for x in profile[1:])
    if mode=='relay':
        assert any(h[1][0]==1 and h[2][2]==2 for h in layers[1])
    return dict(profile=profile,weak=weak,strong=strong,every_common=every,first=first,stable=stable),layers

out={}
links={}
for mode in MODES:
    out[mode],trees=inspect(mode)
    if mode in RELAY:
        links[mode]=trees
    del trees
for mode in ('free','paid','stock','conflict'):
    assert out[mode]['every_common']
assert out['relay']['strong'] and not out['relay']['every_common']
assert out['paid']['first']==out['paid']['stable']==2
assert out['reset']['stable'] is None
assert out['window']['weak'] and not out['window']['strong']
assert out['stock']['strong'] and not out['expiry']['weak']
assert out['blocked']['weak'] is False and out['replace']['strong']
assert out['paid']['stable'] is not None and out['brief']['stable'] is None
assert all(x['ratio']==y['ratio'] for x,y in zip(out['present']['profile'],out['free']['profile']))
assert out['late']['profile'][2]['personal_b_a'][1]['D']==3
assert out['delayed']['profile'][1]['gain']==0 and out['delayed']['profile'][2]['gain']>0
baseline,full=links['relay']
both,no_transfer=links['no_transfer']
assert both==baseline and baseline<no_transfer<full
lost_origin=full-baseline
lost_transfer=full-no_transfer
assert lost_transfer<lost_origin and lost_transfer and full-both==lost_origin|lost_transfer
losses=dict(origin=len(lost_origin),transfer=len(lost_transfer),both=len(full-both),overlap=len(lost_origin&lost_transfer))
print(json.dumps(dict(models=out,losses=losses),indent=2,sort_keys=True))
