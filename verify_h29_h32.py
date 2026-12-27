"""Read-only checks from any working directory. Python 3.10+, Lean Std."""
from itertools import product
from pathlib import Path
import json
import re
import subprocess as sp
import sys

if not __debug__:
    raise RuntimeError('Run without -O')
root = Path(__file__).resolve().parent
plan = root / 'PLAN.ru.md'
rows = re.findall(r'^\| H(\d+) \| (.*)', plan.read_text(), re.M)
ids = [int(k) for k, _ in rows]
assert ids == list(range(1, max(ids)+1)) and max(ids) >= 32
folders = {}
files = [plan, root / 'README.md']
for i in range(29, 33):
    folder, = root.glob(f'H{i}-*')
    folders[i] = folder
    for doc in ['README.ru.md', 'protocol.ru.md', 'research.ru.md']:
        path = folder / doc
        files.append(path)
        if doc != 'protocol.ru.md':
            assert str(path.relative_to(root)) in dict(rows)[str(i)]
for f in files:
    text = f.read_text()
    if f.parent != root:
        assert all(line.count('$') % 2 == 0 for line in text.splitlines())
        assert not re.search(r'[\x00-\x09\x0b-\x1f\u00a0\u200b\u2028\u2029\u202f\ufeff]', text)
    for link in re.findall(r'\]\(([^)#\n]+)', text):
        if not link.startswith(('http://','https://')):
            assert (f.parent / link).is_file(), (f, link)
print(f'{len(files)} documents and plan links OK', flush=True)
data = {i: json.loads((p / 'results.json').read_text()) for i,p in folders.items()}

# Per reordered pair of distinct symbols there are two opposite rows.
# Inclusion-exclusion over the three row positions; only three rows, so no overlap across pairs.
a = data[29]
assert a['summary'] == dict(tables=9**3, copies=5*9**3,
    set_merges=3*(9**3-2*8**3+7**3), raw_increases=5*9**3-3*3**4-2*3**3)
assert a['set_witness'] == ['00','01','10']
for n in [1,10,100]:
    assert a['grids']['1' if n == 1 else f'1/{n}'] == dict(hit=5*n,avoid=15*n,skid=10*n+1)
assert a['grids']['15'] == dict(hit=1,avoid=1,skid=1)

# On a 2x2 table count only masks of unequal rows and unequal columns.
b = data[30]
def distinctions(cells, stage):
    x,y,z,w = [word if word == '-' or stage == 2 else word[stage] for word in cells]
    return int((x,y)!=(z,w)) + int((x,z)!=(y,w))

hist = [tuple(distinctions(cells,j) for j in range(3))
        for cells in product(['-','00','01','10','11'], repeat=4)]
assert b['counts']['strict'] == sum(first < both for first,_,both in hist) == 92
assert b['counts']['merge'] == sum(last < first for first,last,_ in hist) == 84
assert b['counts']['equal'] == len(hist)-92
for axis in 'AB':
    assert [b['counts'][f'{axis}_{t}'] for t in (0,1,2,None)] == [625-17**2,17**2-9**2,9**2-5**2,5**2]
assert b['examples']['delay'][1:3] == [[1,1,1],[2,2,4]]
assert b['examples']['merge'][2:] == [[2,2,4],[1,1,1]]
assert b['viability'] == [2,1]

# With three rows, pairwise conflicts determine the minimum; Hall's condition
# gives the maximum directly from the sizes of unions, without filling tables.
c = data[31]
for t in (1,2,3):
    values = c['tables'][str(t)]
    assert values['tables'] == 3**(3*t) and values['pairs'] == 4**(3*t)
    assert values['refinements'] == 6*t*3**(3*t-1)
    patterns = list(product('01?',repeat=t))
    options = [{w for w in product('01',repeat=t) if all(a in ('?',b) for a,b in zip(p,w))}
               for p in patterns]
    fixed = complete = 0
    for x,y,z in product(options,repeat=3):
        u = x|y|z
        lo = 1 if x&y&z else (3 if not (x&y or x&z or y&z) else 2)
        hi = min(3,len(u),1+min(len(x|y),len(x|z),len(y|z)))
        fixed += lo == hi
        complete += u == set().union(*(s for s in (x,y,z) if len(s) == 1))
    assert (fixed,complete) == (values['fixed_count'],values['fixed_set'])
    line = [t] + [values[k] for k in ('tables','pairs','refinements','fixed_count','fixed_set','false_tie')]
    assert '| ' + ' | '.join(map(str,line)) + ' |' in (folders[31]/'research.ru.md').read_text()
assert c['limit'] == [2,3] and c['budget']['2x2'] == [[1,1,1,'1'],[2,1,2,'1/2'],[3,1,3,'0']]

# Count exact controls via complements, not by enumerating trees again.
d = data[32]
n = 16**4
assert d['counts'] == dict(trees=n, histories=16*(n//2),
    alias_inflates_1=n-16**2,alias_inflates_2=n-16**2,
    depth=n-5**4,pool=n-1-15*15,rect=n-(1+3*3)**4)
assert d['witnesses'] == {'pool':[[0,0,1,2],2,4], 'rect':[[0,0,0,6],2,4], 'depth':[[0,0,0,3],2,1]}
print('Independent counts and witnesses OK', flush=True)
verified = 0
for i,folder in folders.items():
    raw = sp.check_output([sys.executable,'-B','verify.py'],cwd=folder,text=True)
    print(raw, end='')
    reports = re.findall(rf"^'H{i}\.(\w+)' ", raw, re.M)
    names = re.findall(r'^theorem (\w+)', (folder/'Proofs.lean').read_text(), re.M)
    assert reports == names and len(names) == (4 if i == 30 else 3)
    verified += len(reports)
print(f'OK: {len(folders)} byte-identical JSON, {verified} Lean theorems')
