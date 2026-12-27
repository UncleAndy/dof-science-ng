import json
from itertools import product

def relation(case,measure):
    A=('wait','work','danger'); B=('b0','b1'); C=('observe','radio'); D=('quiet','threat'); E=('e0','e1')
    if case=='coercion':
        A={'idle':('comply','refuse'),'limit':('comply',),'isolate':('refuse',),'support':('refuse',),'loss':('absent',)}[measure]
        D=('quiet',) if measure=='support' else D
    elif case=='joint':
        A={'idle':A,'limit':('wait','work'),'isolate':('wait',),'veto':A,'loss':('absent',)}[measure]
    else:
        A={'idle':A,'limit':('wait','work'),'isolate':('wait',),'loss':('absent',),'cure':A}[measure]
    if case not in ('coercion','joint'):
        D=('quiet',); E=('e0',)
    rows=set(product(A,B,C,D,E))
    if case=='joint' and measure=='veto':
        rows={x for x in rows if not(x[0]=='danger' and x[3]=='threat')}
    return rows

def outcome(case,measure,x):
    a,b,c,d,e=x
    if case in ('carrier','intent'): return (a=='danger' and measure!='cure',False)
    if case=='treatment': return (a=='danger' and measure!='cure',False)
    if case=='error': return (False,False)
    if case=='joint': return (a=='danger' and d=='threat',False)
    if case=='last': return (a!='absent',False)
    if case=='coercion': return (a=='comply',a in ('refuse','absent') and d=='threat')
    raise KeyError(case)

def evaluate(case,measure):
    R=relation(case,measure)
    S={x for x in R if not any(outcome(case,measure,x))}
    proj={str(i):{x[i] for x in S if x[i]!='absent'} for i in range(5)}
    # Second step records one continuation per survivor, not another decision.
    paths = { (x, tuple('stay' if a!='absent' else 'absent' for a in x)) for x in S }
    assert len(paths)==len(S)
    personal = [[list(y) for y in sorted({(x[i],z[i]) for x,z in paths if x[i]!='absent'})] for i in range(5)]
    assert all({a for a,_ in personal[i]}==proj[str(i)] for i in range(5))
    return dict(R=len(R),S=len(S),guaranteed=bool(R) and R==S,projection=proj,
                safe_paths_2=len(paths), personal_2=personal, safe_rows=sorted(S),
                harm_rows=[(x,outcome(case,measure,x)) for x in sorted(R-S)])

cases={'carrier':['idle','limit','isolate','loss'], 'intent':['idle','limit'],
       'coercion':['idle','limit','isolate','support','loss'], 'treatment':['idle','limit','isolate','cure','loss'],
       'error':['idle','limit','isolate','loss'], 'joint':['idle','limit','isolate','veto','loss'],
       'last':['idle','limit','isolate','loss']}
out={c:{m:evaluate(c,m) for m in ms} for c,ms in cases.items()}

# ---- Dominance and Pareto frontier (post-registration addition, §7) ----
# Per-element safe-action projection. A collapsed coordinate contributes the
# empty set, so it is automatically contained in any live projection: this is
# a preorder on summaries, not safe-history inclusion. Dominance = pointwise
# projection containment on all five coordinates AND a safe-count bound.
def proj(x, i): return set(x['projection'][str(i)])
def ge(a,b):
    return a['S']>=b['S'] and all(proj(a,i)>=proj(b,i) for i in range(5))
def dominates(a,b):
    return ge(a,b) and (a['S']>b['S'] or any(proj(a,i)>proj(b,i) for i in range(5)))

frontier={}
matrix={}
separate={}
for c,ms in cases.items():
    G=[m for m in ms if out[c][m]['guaranteed']]
    frontier[c]=[m for m in G if not any(n!=m and dominates(out[c][n],out[c][m]) for n in G)]
    matrix[c]={m:{n:('strict' if dominates(out[c][m],out[c][n]) else 'equal' if m==n else 'tie' if ge(out[c][m],out[c][n]) and ge(out[c][n],out[c][m]) else 'reverse' if dominates(out[c][n],out[c][m]) else 'inc') for n in G} for m in G}

    summaries={m:out[c][m] for m in G}
    orders={
        'histories':lambda x,y:set(x['safe_rows'])>set(y['safe_rows']),
        'number':lambda x,y:x['S']>y['S'],
        'individual':lambda x,y:all(proj(x,i)>=proj(y,i) for i in range(5)) and x['projection']!=y['projection']}
    separate[c]={name:[m for m in G if not any(gt(summaries[n],summaries[m]) for n in G)]
                 for name,gt in orders.items()}
    for m,n in product(G,repeat=2):
        assert (matrix[c][m][n]=='strict')==(matrix[c][n][m]=='reverse')
assert separate['carrier']['histories']==['limit','loss']
assert out['last']['limit']['R']>out['last']['isolate']['R']
# Sanity: no self-domination, and the reported frontier matches the handwritten criterion.
for c,ms in cases.items():
    for m in ms:
        assert not dominates(out[c][m],out[c][m])
assert frontier['carrier']==['limit']
assert frontier['intent']==['limit']
assert frontier['coercion']==['support']
assert frontier['treatment']==['cure']
assert frontier['error']==['idle']
assert frontier['joint']==['veto']
assert frontier['last']==['loss']
# Cross-roster witness: isolate keeps A alive with one action, loss removes A.
assert dominates(out['carrier']['isolate'],out['carrier']['loss'])
assert dominates(out['carrier']['limit'],out['carrier']['loss'])
assert not dominates(out['carrier']['loss'],out['carrier']['isolate'])

def labels(x): return sorted(x,key=str)
for c,rows in out.items():
    for m,x in rows.items():
        x['projection']={i:labels(v) for i,v in x['projection'].items()}

out['dominance']={'frontier':frontier,'matrix':matrix}
out['case_labels']={c:{m:[v['R'],v['S'],v['guaranteed']] for m,v in rows.items()} for c,rows in out.items() if c not in ('dominance',)}

# Four independent attributes of loss; they may coexist, they are not mutually exclusive classes.
out['loss_attributes']={
 'local':{'alive':[True,True],'capabilities':[{'travel','communicate'},{'travel'}],'duration':'permanent'},
 'temporary':{'alive':[True,True,True],'capabilities':[{'travel','communicate'},{'travel'},{'travel','communicate'}],'duration':'one interval'},
 'irreversible_partial':{'alive':[True,True,True],'capabilities':[{'travel','communicate'},{'travel'},{'travel'}],'duration':'permanent'},
 'full':{'alive':[True,False,False],'capabilities':[{'travel','communicate'},set(),set()],'duration':'permanent'}}
out['separate_frontiers']=separate
same={(0,0),(1,1)}
other={(0,1),(1,0),(0,0)}
assert len(other)>len(same) and not other>=same
assert all({x[i] for x in same}=={x[i] for x in other} for i in range(2))
out['noninclusion']=[sorted(same),sorted(other)]
# consent at t=1, observation of the resulting ability at t=2
choices={'free':('keep','give'), 'forced':('give',)}
out['consent']={}
for mode,menu in choices.items():
    paths=[(a,b,c,'stay' if a=='keep' else 'absent') for a,b,c in product(menu,('b0','b1'),('observe','radio'))]
    out['consent'][mode]=dict(paths=paths,loss=sum(h[-1]=='absent' for h in paths),can_refuse='keep' in menu)
assert out['consent']['free']['loss']==out['consent']['forced']['loss']
assert not out['consent']['forced']['can_refuse'] and out['consent']['free']['can_refuse']
for name,v in out['loss_attributes'].items():
    before,after,*future=v['capabilities']
    regained=any(before<=s for s in future)
    v['flags']=dict(local=bool(before-after and after),temporary=regained,
                    irreversible_partial=bool(before-after and after and not regained),full=not v['alive'][1])
    assert v['flags'][name]
print(json.dumps(out,ensure_ascii=False,sort_keys=True,indent=2,default=lambda x:sorted(x,key=str)))
