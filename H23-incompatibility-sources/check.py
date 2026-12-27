"""H23. One fixed world; compare projections, forbidden cylinders and direct enumeration."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json


def scopes(n, r):
    for k in range(1, r+1):
        yield from combinations(range(n), k)


def restrict(row, scope):
    return tuple(row[i] for i in scope)


def join_projections(valid, universe, r):
    answer = set(universe)
    for scope in scopes(len(universe[0]), r):
        observed = {restrict(x, scope) for x in valid}
        answer = {x for x in answer if restrict(x, scope) in observed}
    return answer


def minimal_bans(universe, valid):
    # Enumerate assignments, discarding any that extend a shorter ban.
    bans = []
    for scope in scopes(3, 3):
        for values in product(range(2), repeat=len(scope)):
            assignment = frozenset(zip(scope, values))
            if any(b <= assignment for b in bans):
                continue
            cylinder = {x for x in universe if all(x[i] == v for i,v in assignment)}
            if not (cylinder & valid):
                bans.append(assignment)
    return bans


def inclusion_exclusion(bans):
    total = 0
    for k in range(1,len(bans)+1):
        for family in combinations(bans,k):
            items = frozenset().union(*family)
            if len(dict(items)) == len(items):
                total += (-1)**(k+1) * 2**(3-len(items))
    return total


U = list(product(range(2),repeat=3))
orders = Counter()
full_marginals = Counter()
partitions = 0
redundancy = None
for mask in range(1<<len(U)):
    J = {x for i,x in enumerate(U) if mask >> i & 1}
    C = set(U)-J
    bans = minimal_bans(U,J)
    assert inclusion_exclusion(bans) == len(C)
    for r in (1,2,3):
        closure = join_projections(J,U,r)
        covered = {x for x in U if any(len(b)<=r and b<=set(enumerate(x)) for b in bans)}
        assert closure == set(U)-covered and J<=closure
        if closure == J:
            order = r
            break
    else:
        raise AssertionError(mask)
    orders[order] += 1
    if all(len({x[i] for x in J})==2 for i in range(3)):
        full_marginals[order] += 1
    if redundancy is None and any(len(b)>order for b in bans):
        redundancy = dict(valid=sorted(J),order=order,bans=[sorted(b) for b in bans])
    for i in range(3):
        rest = tuple(j for j in range(3) if i!=j)
        solo = {x[i] for x in J}
        pair = {restrict(x,rest) for x in J}
        raw = {x for x in U if x[i] in solo and restrict(x,rest) in pair}
        cross = raw-J
        assert len(solo)*len(pair)-len(cross)==len(J)
        assert (not cross)==(raw==J)
        partitions += 1


def resource_count(costs,k):
    previous = [1]+[0]*k
    for menu in costs:
        previous = [sum(previous[q-d] for d in menu if d<=q) for q in range(k+1)]
    return sum(previous)


def capacity(k):
    rows = {x for x in U if sum(x)<=k}
    assert len(rows)==sum(comb(3,i) for i in range(k+1))
    assert resource_count([(0,1)]*3,k)==len(rows)
    return rows


one,two = capacity(1),capacity(2)
assert join_projections(one,U,2)==one and join_projections(two,U,2)==set(U)
assert join_projections(two,U,1)==set(U)
assert len(one)==len({x for x in U if x[0]==0}) and len(one)==4
V = list(product((0,1),repeat=2))
# 0 = idle; intervals [0,2) and [start,start+2).
overlap = {x for x in V if not all(x)}
mechanisms = {'capacity':{x for x in V if sum(x)<=1},
              'unique_role':{x for x in V if x.count(1)<=1},
              'write':{x for x in V if len({i for i,v in enumerate(x) if v})<=1},
              'synchronization':{x for x in V if x[0]==x[1]},
              'offline':{x for x in V if not x[0]},
              'online':set(V)}
for start in (1,2):
    mechanisms[f'start_{start}']={x for x in V if not all(x) or not set(range(2)) & set(range(start,start+2))}
assert all(mechanisms[k]==overlap for k in ('capacity','unique_role','write','start_1'))
assert mechanisms['start_2']==set(V) and len(mechanisms['synchronization'])==len(mechanisms['offline'])==2
assert {x[0] for x in mechanisms['synchronization']}=={0,1}
assert all({x[i] for x in overlap}=={0,1} for i in range(2))
# Extension by a third option for A. Then change compatibility on old rows.
expanded = set(product(range(3),range(2)))-{(1,1)}
changed = {(0,0),(1,1)}
assert overlap<expanded and len(changed)<len(overlap)
# A acts at t=0, B at t=1. The other coordinate always waits.
stock = {((a,0),(0,b)) for a in (0,1) for b in range(2-a)}
precedence = {((a,0),(0,b)) for a in (0,1) for b in range(1+a)}
assert len(stock)==len(precedence)==3 and stock!=precedence
# The physical action is possible; its consequence is recorded on the next step.
paths = {(x,'lost' if all(x) else 'live') for x in V}
assert len(paths)==4 and sum(end=='live' for x,end in paths)==3
assert orders[3]>0 and redundancy is None
# Follow-up outside the three-bit census: the fourth coordinate selects an idle participant.
extended = list(product(range(2),range(2),range(2),range(3)))
selected = {x for x in extended if x[x[3]]==0}
assert join_projections(selected,extended,2)==selected
assert join_projections(selected,extended,1)!=selected
assert not any(x[:3]==(1,1,1) for x in selected)
assert all(any(x[i]==x[j]==1 for x in selected) for i,j in combinations(range(3),2))
result = dict(relations=sum(orders.values()), order=orders, full_projections=full_marginals,
              splits=partitions, redundant_higher_ban=redundancy, follow_up=sorted(selected),
              capacity_1=sorted(one),capacity_2=sorted(two),
              mechanisms={k:sorted(v) for k,v in mechanisms.items()},
              extension=[len(overlap),len(expanded),len(changed)],
              stock=sorted(stock),precedence=sorted(precedence),consequences=sorted(paths))
print(json.dumps(result,indent=2,sort_keys=True))
