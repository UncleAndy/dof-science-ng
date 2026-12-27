from collections import Counter
from itertools import product, combinations, permutations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run without -O')
out = {}

def relations(grid):
    for mask in range(1<<len(grid)):
        yield {x for i,x in enumerate(grid) if mask>>i & 1}


def full(r,axis):
    return all({x[i] for x in r}==axis for i in (0,1))


def guarantees(r):
    return {(i,x) for i,x in product(range(2),axis) if sum(u[i]==x for u in r)==len(axis)}

axis=set(range(3))
relations3=[r for r in relations(list(product(axis,repeat=2))) if full(r,axis)]
counts=Counter()
for a,b in product(relations3,repeat=2):
    counts['pairs']+=1
    added,removed=b-a,a-b
    assert len(b)-len(a)==len(added)-len(removed)
    # For each action of either partner compare all compatible answers.
    preserves=all({x[1-i] for x in a if x[i]==v}<={x[1-i] for x in b if x[i]==v} for i,v in product(range(2),axis))
    assert preserves==(a<=b)
    if a<b:
        counts['strict']+=1
        assert guarantees(a)<=guarantees(b)
        counts['strict_no_new_guarantee']+=guarantees(a)==guarantees(b)
    elif len(b)>len(a):
        counts['more_with_loss']+=1
        counts['more_lost_guarantee']+=bool(guarantees(a)-guarantees(b))
    elif a!=b and len(a)==len(b):
        counts['equal_different']+=1
assert counts['pairs']==len(relations3)**2
out['relations']=len(relations3)
out['counts']=counts
old={(0,0),(0,1),(0,2),(1,0),(2,0)}
new=set(product(axis,repeat=2))-{(0,0),(1,1),(2,2)}
assert full(old,axis) and full(new,axis) and len(new)>len(old)
out['example'] = [[len(r), sorted(guarantees(r))] for r in (old,new)]
square=set(product(range(2),repeat=2))
edges=list(product(square,repeat=2))
trans=Counter()
for r in relations(edges):
    if full(r,square):
        trans['both_layers']+=1
        histories={tuple(zip(x,y)) for x,y in r}
        if full(histories,square):
            trans['same_personal_paths']+=1
            trans['missing_joint_paths']+=len(r)<len(edges)
            assert full(r,square) and len(histories)==len(r)
out['transitions']=trans
out['edge_control']=[len(set(edges)-{((1,1),(1,1))}),len(edges)]

# Tasks A and B each take one slot; finish times are not outputs unless stated.
for deadline in (1,2):
    for mode in ('fixed','plan','second','joint'):
        histories=set()
        for a,b in product(range(deadline+1),repeat=2):
            if mode=='fixed' and max(a,b)>1: continue
            if a==b>0 and mode not in ('second','joint'): continue
            histories.add((a,b))
        outcomes={(int(a>0),int(b>0)) for a,b in histories}
        out[mode+str(deadline)]=[len(histories),len(outcomes),len(set(product(outcomes,range(2)))),len(set(product(outcomes,range(1))))]
# A picks a slot. B has to choose another; messages arrive before choice or too late.
for name,pairs in [('early',[(1,1),(2,2)]),('late',[(1,0),(2,0)]),('refusal',[(1,1),(2,2),(1,0),(2,0)])]:
    signals=sorted({s for a,s in pairs})
    valid=[]
    for choices in product((1,2),repeat=len(signals)):
        rule=dict(zip(signals,choices))
        if all(rule[s]!=a for a,s in pairs):valid.append(choices)
    assert bool(valid)==(name=='early')
    out[name]=valid


# Exploratory control: unlocking a pair without increasing any universal menu.
diag={(i,i) for i in axis}
plus=diag|{(0,1)}
assert full(diag,axis) and full(plus,axis) and not guarantees(diag) and not guarantees(plus)
out["diagonal"]=[len(diag),len(plus)]
assert 2*(counts["strict"]+counts["more_with_loss"])+counts["equal_different"]+len(relations3)==counts["pairs"]

print(json.dumps(out, sort_keys=True, indent=2))
