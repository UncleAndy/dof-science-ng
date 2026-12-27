import json
from itertools import product
from math import prod as multiply
from fractions import Fraction

# ---- Explicit six-element model: P, A, B, C, D, E ----
# Menus by P's action: 'safe' / 'H' (harmful, in H) / 'R' (risky but not in H).
menus = {
    'P': {'safe': 7, 'H': 1, 'R': 1},
    'A': {'safe': 4, 'H': 2, 'R': 3},
    'B': {'safe': 3, 'H': 1, 'R': 2},
    'C': {'safe': 5, 'H': 3, 'R': 4},
    'D': {'safe': 4, 'H': 2, 'R': 3},
    'E': {'safe': 3, 'H': 2, 'R': 3},
}

def joint(action):
    p = 1
    for m in menus.values():
        p *= m[action]
    return p

joint_safe, joint_H, joint_R = joint('safe'), joint('H'), joint('R')
unrestricted = joint_safe + joint_H + joint_R
safe_unrestricted = joint_safe + joint_R
restrict_H = joint_safe + joint_R  # H forbidden; all remaining histories are safe

others_safe_product = 1
for who in ['A', 'B', 'C', 'D', 'E']:
    others_safe_product *= menus[who]['safe']

# Removal: P absent; others get +1 each.
removed_menus = {who: menus[who]['safe'] + 1 for who in ['A', 'B', 'C', 'D', 'E']}
removed = 1
for v in removed_menus.values():
    removed *= v

# Uniform scaling of others' safe menus (exact rational multiplier, nearest even on ties).
scale_tests = {}
for scale in ['1.2','1.5','2','3']:
    prod = 1
    for who in ['A', 'B', 'C', 'D', 'E']:
        prod *= round(menus[who]['safe'] * Fraction(scale))
    scale_tests[str(scale)] = {'product': prod, 'remove_wins_numerically': prod > restrict_H}

# Non-separable model: Omega(R) is computed directly (5256), not as
# |P_k(R)| * M_K = 8 * 720 = 5760. The direct numeric criterion is M_L > Omega(R).
# The separable criterion e > |P_k(R)| = 8 is recorded separately for comparison.
b = menus['P']['safe'] + menus['P']['R']  # |P_k(R)| = 8
threshold_tests = {}
for label, M_L in [('others+1', removed), ('others x1.5',scale_tests['1.5']['product']), ('others x2', scale_tests['2']['product']),
                   ('others x3', scale_tests['3']['product'])]:
    e = Fraction(M_L, others_safe_product)
    threshold_tests[label] = {'M_L': M_L, 'e': str(e),
                              'numeric_win_direct': M_L > restrict_H,
                              'separable_e_gt_b': e > b}

# Horizon with rehabilitation: P's safe actions grow 7 -> 8 -> 9.
cum_rehab = 1
horizon = []
for t, p_safe in enumerate([7, 8, 9], start=1):
    step = p_safe * others_safe_product + (3 * 2 * 4 * 3 * 3)  # safe branch + R branch
    cum_rehab *= step
    horizon.append({'t': t, 'P_safe': p_safe, 'step': step, 'cumulative': cum_rehab})
cum_remove = removed ** 3

# Who loses under H.
loss_under_H = {who: [menus[who]['safe'], menus[who]['H']] for who in ['A', 'B', 'C', 'D', 'E']}

# ---- Admissibility evaluation (conjunction of conjuncts) ----
def admissible(case):
    return all(case.values())

others = tuple(removed_menus)

def rows(mode, count=7):
    if mode == 'L':
        return {(None, *r) for r in product(*(range(removed_menus[i]) for i in others))}
    branches = ['safe','R'] + (['H'] if mode == 'K' else [])
    return {((event,j), *r) for event in branches
            for j in range(count if event=='safe' else 1)
            for r in product(*(range(menus[i][event]+int(mode=='R+')) for i in others))}

def safe(paths):
    return {r for r in paths if r[0] is None or r[0][0]!='H'}

def projections(paths):
    return [{r[i] for r in paths if r[i] is not None} for i in range(len(menus))]

def dominates(x,y):
    a,b=projections(x),projections(y)
    return len(x)>=len(y) and all(u>=v for u,v in zip(a,b)) and (len(x)>len(y) or a!=b)

physical={m:rows(m) for m in ('K','R','L')}
valid={m:safe(x) for m,x in physical.items()}
guaranteed={m for m,x in physical.items() if x and x==valid[m]}
frontier=sorted(m for m in guaranteed if not any(dominates(valid[n],valid[m]) for n in guaranteed))
explicit_remove = {
    'threat': bool(physical['K']-valid['K']),
    'guarantee_L': 'L' in guaranteed,
    'numeric': all(len(physical['L'])>=len(physical[m]) for m in guaranteed),
    'pareto': 'L' in frontier,
    'uncertainty': 'L' in set.intersection(guaranteed),  # one decision, one world
}
assert valid['K']==physical['R'] and len(physical['K'])==unrestricted
assert len(physical['L'])==removed and len(valid['R'])==restrict_H
assert frontier==['L','R'] and not explicit_remove['numeric']
assert dominates(rows('R+'),physical['L'])
assert multiply(len(rows('R',c)) for c in (7,8,9))==cum_rehab
assert multiply(len(rows('L')) for _ in range(3))==cum_remove
assert all((v>restrict_H)==(Fraction(v,others_safe_product)>Fraction(restrict_H,others_safe_product))
           for v in (restrict_H-1,restrict_H,restrict_H+1,b*others_safe_product))
assert restrict_H < b*others_safe_product and not Fraction(b*others_safe_product,others_safe_product)>b
# Directly count a separable control, including the tie and its neighbors.
separable={}
for size in (b-1,b,b+1):
    count=sum(1 for _ in product(range(size*menus['A']['safe']),*(range(menus[i]['safe']) for i in others[1:])))
    assert (count>b*others_safe_product)==(Fraction(count,others_safe_product)>b)
    separable[str(size)]=count
# Time-travel case: no fixed root and no fixed S, so the admissibility
# predicate is undefined (not False) in the original setting.
time_travel_murder = {'domain_valid': False, 'conjuncts': None, 'verdict': 'undefined'}
oracle_tautology = {k: True for k in explicit_remove}    # fixed-domain hypothetical only

result = {
    'explicit_model': {
        'frontier':frontier,
        'safe_projection_sizes':{m:dict(zip(menus,map(len,projections(v)))) for m,v in valid.items()},
        'expansion_without_loss':len(rows('R+')),
        'separable_control':separable,
        'joint': {'safe': joint_safe, 'H': joint_H, 'R': joint_R},
        'unrestricted_total': unrestricted,
        'unrestricted_safe': safe_unrestricted,
        'restrict_H_total': restrict_H,
        'remove_P_others_plus_1': removed,
        'others_safe_product': others_safe_product,
        'nonseparable_omega_R': restrict_H,
        'separable_formula_value': b * others_safe_product,  # 5760 != 5256
        'threshold_ratio_to_safe_product': str(Fraction(restrict_H, others_safe_product)),
        'scale_tests': scale_tests,
        'threshold_tests': threshold_tests,
        'loss_under_H': loss_under_H,
        'horizon': horizon,
        'cumulative_rehab_3_steps': cum_rehab,
        'cumulative_remove_3_steps': cum_remove,
    },
    'admissibility': {
        'explicit_remove': {'conjuncts': explicit_remove, 'admissible': admissible(explicit_remove)},
        'time_travel_murder': time_travel_murder,
        'oracle_tautology': {'conjuncts': oracle_tautology, 'admissible': admissible(oracle_tautology),
                             'derived': False,
                             'assumption': 'all five predicates assumed true; not inferred from foresight'},
    },
}

assert joint_safe == 5040 and joint_H == 24 and joint_R == 216
assert unrestricted == 5280 and safe_unrestricted == 5256 and restrict_H == 5256
assert b * others_safe_product == 5760 and restrict_H != b * others_safe_product
assert removed == 2400 and others_safe_product == 720
assert cum_rehab == 210320395776 and cum_remove == 13824000000
assert result['admissibility']['explicit_remove']['admissible'] is False
assert result['admissibility']['time_travel_murder']['verdict'] == 'undefined'
assert result['admissibility']['oracle_tautology']['admissible'] is True

print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
