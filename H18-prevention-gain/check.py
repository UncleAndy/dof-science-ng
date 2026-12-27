import json
from itertools import product, combinations
# Named, root-matched histories. Target harm set is fixed per model.
def classify(R0,R1,H):
 return dict(Omega0=len(R0),Omega1=len(R1),
  prevented=sorted(H & R0 - R1),new_safe=sorted((R1-H)-R0),
  removed=sorted(R0-R1),added=sorted(R1-R0),
  harm0=len(R0&H),harm1=len(R1&H),safe0=len(R0-H),safe1=len(R1-H))
models={
 'pure_prevention':({'s0','hA','hD'},{'s0','hD'},{'hA','hD'}),
 'pure_gain':({'s0','hA'},{'s0','hA','g0'},{'hA'}),
 'prevention_and_gain':({'s0','hA','hD'},{'s0','s1','hD'},{'hA','hD'}),
 'same_count_gain_only':({'s0','hA'},{'s0','hA','g0'},{'hA'}),
 'same_count_prevention_plus_gain':({'s0','hA','hD'},{'s0','s1','hD'},{'hA','hD'})}
out={k:classify(*v) for k,v in models.items()}
assert out['same_count_gain_only']['Omega1']==out['same_count_prevention_plus_gain']['Omega1']==3
assert out['same_count_gain_only']['prevented']==[]
assert out['same_count_prevention_plus_gain']['prevented']==['hA']
assert out['prevention_and_gain']['prevented'] and out['prevention_and_gain']['new_safe']
# Attribution without a cross-world matching is underdetermined.
world0={'x','y'}; world1={'u','v'}; assert len(world0)==len(world1)
out['unmatched_worlds']={'counts':[2,2],'identification':'no cross-world relation supplied'}
U={'hA','hD','s0','s1'}
H={'hA','hD'}
sets=[set(x) for k in range(1,5) for x in combinations(sorted(U),k)]
patterns=set()
for B,I in product(sets,repeat=2):
    row=classify(B,I,H)
    assert len(I)-len(B)==len(row['new_safe'])+len((I-B)&H)-len(row['prevented'])-len((B-I)-H)
    assert set(row['prevented'])=={x for x in B if x in H and x not in I}
    assert set(row['new_safe'])=={x for x in I if x not in H and x not in B}
    patterns.add((bool(row['prevented']),bool(row['new_safe'])))
assert len(patterns)==4
B={'s0','hA'}
I={'s1','hD'}
witness=[classify(B,X,H) for X in (B,I)]
assert all(witness[0][k]==witness[1][k] for k in ('Omega0','Omega1','harm0','harm1','safe0','safe1'))
assert witness[0]['prevented']!=witness[1]['prevented']
# C fixes the intervention, A selects a named branch, B observes the outcome.
def tree(names):
    paths=[((x,'observe','fixed'),('stay','loss' if x in H else 'stay','fixed')) for x in sorted(names)]
    return [dict(count=len(paths),safe=sum(h[0][0] not in H for h in paths),
                 personal=[[list(y) for y in sorted({tuple(a[i] for a in h[:t]) for h in paths})] for i in range(3)]) for t in (1,2)]
coarse=lambda names: {'harm' if x in H else 'safe' for x in names}
assert coarse(B)==coarse(I) and B!=I
out['audit']=dict(pairs=len(sets)**2,patterns=sorted(patterns),same_baseline=witness,
    collapsed_labels=sorted(coarse(I)), trees=[tree(B),tree(I)],
    orientations=[classify(X,I,H) for X in (B,I)],
    gain_grid=[classify({'hA'},{'hA'}|set(['s0','s1'][:q]),H) for q in range(3)])
assert [len(row['new_safe']) for row in out['audit']['gain_grid']]==[0,1,2]
print(json.dumps(out,ensure_ascii=False,sort_keys=True,indent=2))
