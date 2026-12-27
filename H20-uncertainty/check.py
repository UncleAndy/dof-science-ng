from itertools import product,combinations
from collections import Counter
import json
W=('w0','w1'); O=('o0','o1'); A=('a','b','c')
nonempty=[frozenset(c) for n in (1,2,3) for c in combinations(A,n)]
relations=[]
for mask in range(1,1<<4):
    r=frozenset((W[i],O[j]) for i in range(2) for j in range(2) if mask>>(2*i+j)&1)
    if all(any(w==x for x,o in r) for w in W): relations.append(r)
checks=Counter(); examples={}
for R in relations:
    Obs=tuple(sorted({o for w,o in R}))
    for S0,S1 in product(nonempty,repeat=2):
        safe={'w0':S0,'w1':S1}
        policies=[]
        for acts in product(A,repeat=len(Obs)):
            f=dict(zip(Obs,acts))
            if all(f[o] in safe[w] for w,o in R): policies.append(tuple(acts))
        intersections={o:set.intersection(*(set(safe[w]) for w,oo in R if oo==o)) for o in Obs}
        predicted=__import__('math').prod(len(x) for x in intersections.values())
        assert len(policies)==predicted
        full=[f for f in product(A,repeat=len(O)) if all(f[O.index(o)] in safe[w] for w,o in R)]
        assert len(full)==predicted*len(A)**(len(O)-len(Obs))
        checks['full_safe']+=len(full)
        checks['relations']+=1
        checks['policies']+=len(A)**len(Obs)
        checks['safe_policies']+=len(policies)
        checks['empty_intersection']+=predicted==0
        checks['all_worlds_have_safe_action']+=all(bool(safe[w]) for w in W)
        if len(R)==2 and len(Obs)==2 and R==frozenset({('w0','o0'),('w1','o1')}) and S0==frozenset({'a','b'}) and S1==frozenset({'b','c'}):examples['early']=(len(policies),{o:sorted(v) for o,v in intersections.items()})
        if R==frozenset({('w0','o0'),('w1','o0')}) and S0==frozenset({'a'}) and S1==frozenset({'c'}):examples['blind']=(len(policies),{o:sorted(v) for o,v in intersections.items()})
        if len(R)==4 and S0==frozenset({'a','b'}) and S1==frozenset({'b','c'}):examples.setdefault('error_or_refusal',[]).append((len(policies),intersections))
assert checks['relations']==len(relations)*49 and examples['early'][0]==4 and examples['blind'][0]==0

# ---- Two-step extension (§4): the one-step intersection does not extend by product ----
# Two-step model, no observation distinguishes worlds (C is "blind"), so a policy
# is a single trajectory (a1,a2). T(w) ⊆ A×A is the set of world-w-safe trajectories.
# True safe trajectories = T(w0) ∩ T(w1). The naive per-step product applies the
# single-step intersection independently to each column.
pairs=[(x,y) for x in A for y in A]
subs=[set(c) for n in range(len(pairs)+1) for c in combinations(pairs,n)]
def fproj(T): return {a for a,b in T}
def sproj(T): return {b for a,b in T}
tot=over=under=empty_true=0; mild=None; strong=None
for T0 in subs:
    for T1 in subs:
        true=len(T0 & T1)
        s1=len(fproj(T0) & fproj(T1))
        s2=len(sproj(T0) & sproj(T1))
        naive=s1*s2
        tot+=1
        if naive!=true:
            if naive>true: over+=1
            else: under+=1
            if mild is None: mild=(sorted(T0),sorted(T1),true,naive,s1,s2)
            if true==0 and naive>0 and strong is None: strong=(sorted(T0),sorted(T1),true,naive,s1,s2)
        if true==0 and naive>0: empty_true+=1
# Explicit witnesses with known values:
T0_mild={('a','a'),('a','b')}; T1_mild={('b','b'),('a','a')}
T0_strong={('a','a'),('b','b')}; T1_strong={('a','b'),('b','a')}
def check_wit(T0,T1):
    return dict(true=len(T0&T1), s1=len(fproj(T0)&fproj(T1)), s2=len(sproj(T0)&sproj(T1)), naive=len(fproj(T0)&fproj(T1))*len(sproj(T0)&sproj(T1)))
w_mild=check_wit(T0_mild,T1_mild)
w_strong=check_wit(T0_strong,T1_strong)
assert w_mild==dict(true=1, s1=1, s2=2, naive=2)          # naive over-counts (2 vs 1)
assert w_strong==dict(true=0, s1=2, s2=2, naive=4)        # naive>0 while true=0
two_step=dict(total=tot, mismatch=over+under, over=over, under=under, empty_true=empty_true,
              mild_witness=w_mild, strong_witness=w_strong)
assert (tot,over,under,empty_true)==(262144,239028,0,14208)
assert (checks['policies'],checks['safe_policies'],checks['empty_intersection'])==(3381,840,84)
# At t=0 query or retain a free channel. At t=1 the display is blank.
# The source in world w can transmit iff not blocked by the measure.
measures=('none','X','Y','XY')
worlds=('X','Y')
def robust(signals,remember=True,query=False):
    rel={(w,o if remember else '?') for w in worlds for o in signals[w]}
    domain=sorted({o for w,o in rel})
    policies=[]
    for values in product(measures,repeat=len(domain)):
        f=dict(zip(domain,values))
        if all(w in f[o] for w,o in rel):
            policies.append(f)
    common={o:[m for m in measures if all(w in m for w,v in rel if v==o)] for o in domain}
    assert len(policies)==__import__('math').prod(map(len,common.values()))
    return dict(policies=policies, C_options=['read'] if query else ['wait','radio'],common=common)
precise={'X':'x','Y':'y'}
examples.update(early_memory=robust(precise,query=True),forgotten=robust(precise,False,True),
                late=robust({'X':'?','Y':'?'}),hidden=robust({'X':'*','Y':'*'}),
                refusal=robust({'X':'x?','Y':'y?'},query=True),
                error=robust({'X':'xy','Y':'xy'},query=True))
assert len(examples['early_memory']['policies'])==4
assert examples['forgotten']['policies']==examples['late']['policies']==[{'?':'XY'}]
assert examples['refusal']['common']['?']==['XY']
assert examples['error']['policies']==[{'x':'XY','y':'XY'}]
print(json.dumps(dict(relations=len(relations),checks=checks,examples=examples,two_step=two_step),indent=2,sort_keys=True,default=lambda x:sorted(x,key=str)))
