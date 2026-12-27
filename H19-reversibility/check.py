import json
from itertools import product

def run(horizon, policy, threat_schedule, maintenance=False):
    # State: threat, restriction, has-ever-seen-clear, full path.
    layer={(threat_schedule[0],False,not threat_schedule[0],True,())}
    profiles=[]
    for t in range(horizon):
        nxt=set(); current_all=set();current_safe=set()
        for threat,restricted,cleared,safe_so_far,h in layer:
            if policy=='idle': restricted=False
            elif policy in ('hold','cost'): restricted=restricted or threat
            elif policy=='monitor': restricted=threat
            elif policy=='release':
                if not cleared and threat: restricted=True
                else: restricted=False
            elif policy=='delay':
                restricted=bool(threat) or t==1
            elif policy=='disable': restricted=True
            elif policy=='once': restricted=(t==0 and threat)
            A=('absent',) if policy=='disable' else ('wait','work') if restricted else ('wait','work','risk')
            B=('b0','b1')
            C=('observe',) if maintenance and restricted else ('observe','radio')
            for a,b,c in product(A,B,C):
                bad=(threat and a=='risk')
                row=h+((t,threat,restricted,a,b,c,bad),)
                current_all.add(row)
                path_safe=safe_so_far and not bad
                if path_safe: current_safe.add(row)
                nt=bool(threat_schedule[t+1]) if t+1<len(threat_schedule) else False
                nc=cleared or not nt
                nxt.add((nt,restricted,nc,path_safe,row))
        profiles.append(dict(all=len(current_all),safe=len(current_safe),
            guaranteed=bool(current_all) and current_all==current_safe,
            sequences=[len({tuple(x[i] for x in h) for h in current_safe if h[-1][i]!='absent'}) for i in (3,4,5)],
            A_live=len({x[-1][3] for x in current_safe}-{'absent'}),
            B_live=len({x[-1][4] for x in current_safe}),
            C_live=len({x[-1][5] for x in current_safe})))
        layer=nxt
    return profiles

out={}
for H in (1,2,3):
 out[str(H)]={}
 schedules={'clears':[True]+[False]*H,
            'persists':[True]* (H+1),
            'reappears':[True,False,True]+[False]*max(0,H-2)}
 for world,schedule in schedules.items():
  out[str(H)][world]={p:run(H,p,schedule) for p in ('idle','once','hold','release','delay','monitor','disable')}
 out[str(H)]['maintenance']={str(c):{p:run(H,p,schedules['clears'],maintenance=bool(c)) for p in ('hold','release')} for c in (0,1)}
for H in (2,3):
 assert out[str(H)]['clears']['release'][-1]['safe']>=out[str(H)]['clears']['hold'][-1]['safe']
assert not out['3']['reappears']['release'][-1]['guaranteed']
assert out['3']['reappears']['hold'][-1]['guaranteed']
assert out['3']['reappears']['monitor'][-1]['guaranteed']
assert out['2']['maintenance']['1']['hold'][-1]['all']==16
assert out['2']['maintenance']['1']['release'][-1]['all']==48
# Same two cleared steps. The extra operation expires after its deadline.
def cleared(release, capacity, deadline):
    paths={()}
    profile=[]
    for t in range(2):
        A=('wait','work')+(('risk',) if release<=t<=deadline else ())
        C=('observe','radio')[:capacity] if release==t else ('observe','radio')
        paths={h+(row,) for h in paths for row in product(A,('b0','b1'),C)}
        marginal=[len({tuple(row[i] for row in h) for h in paths}) for i in range(3)]
        assert len(paths)==marginal[0]*marginal[1]*marginal[2]
        profile.append([len(paths),*marginal])
    return profile
out['deadline']={f'{r},{c},{d}':cleared(r,c,d) for r,c,d in product(range(3),(1,2),(0,1))}
assert cleared(0,1,1)[0][0]<cleared(2,2,1)[0][0] and cleared(0,1,1)[1][0]>cleared(2,2,1)[1][0]
assert cleared(1,2,0)==cleared(2,2,0)
assert out['3']['clears']['disable'][-1]['sequences'][0]==0
print(json.dumps(out,ensure_ascii=False,sort_keys=True,indent=2))
