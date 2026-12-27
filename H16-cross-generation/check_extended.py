from itertools import product
import json

C=2 # independent decisions by the decision-maker per interval

def immediate(d,r,s,h):
    keep_step=C*(4+r+s)
    loss_step=C*(3+d)
    keep=[keep_step**t for t in range(1,h+1)]
    loss=[loss_step**t for t in range(1,h+1)]
    return keep,loss

def enumerate_immediate(d,r,s,h):
    # K has modes 1/2. B has two base actions compatible with each mode,
    # plus mode-specific generated actions. C has two independent actions.
    layer_keep=[]
    for _ in range(h):
        rows=[]
        for k in (1,2):
            Bmenu=('wait','channel2')+tuple(f'gen1_{i}' for i in range(r)) if k==1 else ('wait','channel1')+tuple(f'gen2_{i}' for i in range(s))
            for b in Bmenu:
                for c in (0,1): rows.append((k,b,c))
        layer_keep.append(rows)
    layer_loss=[]
    loss_menu=('wait','channel1','channel2')+tuple(f'dual_{i}' for i in range(d))
    for _ in range(h):
        layer_loss.append([(b,c) for b in loss_menu for c in (0,1)])
    kp=[];lp=[]
    for t in range(1,h+1):
        kp.append(len(set(product(*layer_keep[:t]))))
        lp.append(len(set(product(*layer_loss[:t]))))
    return kp,lp


def mode_sets(d,r,s):
    # Per mode: (K mode, B action, C action)
    keep=set()
    for k in (1,2):
        Bmenu=('wait','channel2')+tuple(f'gen1_{i}' for i in range(r)) if k==1 else ('wait','channel1')+tuple(f'gen2_{i}' for i in range(s))
        for b in Bmenu:
            for c in (0,1): keep.add((k,b,c))
    loss_menu=('wait','channel1','channel2')+tuple(f'dual_{i}' for i in range(d))
    loss={(b,c) for b in loss_menu for c in (0,1)}
    return keep,loss


def existing_learner(s,h,train_mode):
    # Existing B is in the root. At each event K chooses regular/train.
    # B's new learned menu begins next event and then persists.
    frontier={(False,())}
    paths=[]
    for t in range(h):
        nxt=set()
        for trained,history in frontier:
            for k,b,c in product((0,1),range(2+(s if trained else 0)),range(2)):
                tr=trained or (train_mode and k==1)
                nxt.add((tr,history+((k,b,c),)))
        frontier=nxt
        paths.append(len(frontier))
    return paths

out=[]
for d in range(1,7):
 for r in range(4):
  for s in range(r,4):
   keep_step=2*(4+r+s);loss_step=2*(3+d)
   kp,lp=immediate(d,r,s,4)
   ek,el=enumerate_immediate(d,r,s,4)
   assert kp==ek and lp==el
   keep_modes,loss_modes=mode_sets(d,r,s)
   keep_b={b for k,b,c in keep_modes}
   available_by_mode=[{b for q,b,c in keep_modes if q==k} for k in (1,2)]
   guaranteed_b=set.intersection(*available_by_mode)
   assert guaranteed_b=={'wait'} and len(keep_b)==3+r+s
   # Permanent, mode-independent output: disjoint families remain available.
   permanent=[{'wait',channel}|set(range(r+s)) for channel in ('channel1','channel2')]
   assert len(set.intersection(*permanent))==1+r+s
   assert sum(map(len,permanent))*C==C*(4+2*(r+s))
   label='keep' if keep_step>loss_step else 'loss' if keep_step<loss_step else 'tie'
   assert label==('keep' if 1+r+s>d else 'loss' if 1+r+s<d else 'tie')
   out.append(dict(d=d,r=r,s=s,keep_step=keep_step,loss_step=loss_step,keep_profile=kp,loss_profile=lp,
      keep_B_projection=len(keep_b),guaranteed_B_actions=len(guaranteed_b),
      loss_B_projection=3+d,label=label))
learn={str(s):existing_learner(s,4,True) for s in (1,2,3)}
notrain={str(s):existing_learner(s,4,False) for s in (1,2,3)}
assert all(existing_learner(s,4,False)==[8,64,512,4096] for s in (1,2,3))

# ---- New-participant model (protocol C): creating a fresh generator K' ----
def new_participant(d,r,s,m,h):
    # Step 0: K one-time creates K'; during creation K frees both channels, so B
    # has all 3 base actions that step. From step 1 K' is present with m actions;
    # K resumes 2 modes, B has 2+r / 2+s. C has 2 actions throughout.
    step0 = 1*3*2                 # create x B(3 base) x C(2)
    post  = 2*m*(4+r+s)           # (2+r)+(2+s) x C(2) x K'(m)
    create = [step0] + [step0 * post**t for t in range(1,h)]
    keep   = [(2*(4+r+s))**t for t in range(1,h+1)]
    loss   = [(2*(3+d))**t for t in range(1,h+1)]
    return create, keep, loss

def enum_create(d,r,s,m,h):
    layers=[]
    rows0=[('create',b,c) for b in ('wait','channel1','channel2') for c in (0,1)]
    layers.append(rows0)
    for _ in range(1,h):
        rows=[]
        for k in (1,2):
            Bm=('wait','channel2')+tuple(f'gen1_{i}' for i in range(r)) if k==1 else ('wait','channel1')+tuple(f'gen2_{i}' for i in range(s))
            for b in Bm:
                for c in (0,1):
                    for kp in range(m):
                        rows.append((k,b,c,kp))
        layers.append(rows)
    return [len(set(product(*layers[:t]))) for t in range(1,h+1)]

for d,r,s,m in [(2,0,1,2),(2,1,1,3),(3,0,2,2),(1,0,0,2),(2,0,0,2),(5,1,2,2)]:
    c,k,l = new_participant(d,r,s,m,4)
    assert c == enum_create(d,r,s,m,4), (d,r,s,m,c,enum_create(d,r,s,m,4))
    assert (k,l)==immediate(d,r,s,4)
    assert all(q>=1 for q in (d,m))

# Compare counts, not B labels: the primary model uses channel identities.
from check import run
for s in (1,2,3):
    u,v=1,0
    for t,count in enumerate(learn[str(s)],1):
        u,v=4*u,4*u+(8+4*s)*v
        assert u+v==count
        if t<=3:
            assert count==2**t*run(2,0,s,'teach')[t-1][0]
assert [2**t*x[0] for t,x in enumerate(run(2,0,0,'loss'),1)]==[10,100,1000]
new_participant_results={
    'cases':[dict(d=d,r=r,s=s,m=m,create=new_participant(d,r,s,m,4)[0],
                  keep=new_participant(d,r,s,m,4)[1], loss=new_participant(d,r,s,m,4)[2])
             for d,r,s,m in [(2,0,1,2),(2,1,1,3),(3,0,2,2),(1,0,0,2),(2,0,0,2),(5,1,2,2)]],
    'note': "create keeps K alive (step 0 K is busy creating; K' joins at step 2); loss removes K"}
print(json.dumps(dict(immediate=out,existing_learner_training=learn,no_training=notrain,new_participant=new_participant_results),indent=2,sort_keys=True))
