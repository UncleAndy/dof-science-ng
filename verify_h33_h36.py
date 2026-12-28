"""Read-only reproduction; Python 3.10+, Lean Std 4.29.1."""
from collections import Counter
from itertools import product, combinations
from math import comb
from pathlib import Path
import json
import re
import subprocess as sp
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
root = Path(__file__).resolve().parent
plan = (root/'PLAN.ru.md').read_text()
ids = [int(i) for i in re.findall(r'^\| H(\d+) \|',plan,re.M)]
assert ids == list(range(1,max(ids)+1)) and max(ids) >= 36
folders = {}
files = [root/'README.md',root/'PLAN.ru.md']
for i in range(33,37):
    folder, = root.glob(f'H{i}-*')
    folders[i] = folder
    for name in ('protocol.ru.md','README.ru.md','research.ru.md'):
        f = folder/name
        files.append(f)
        if name != 'protocol.ru.md':
            assert str(f.relative_to(root)) in plan
        else:
            assert 'порог разности ноль' in f.read_text().lower()
for f in files:
    s = f.read_text()
    for link in re.findall(r'\]\(([^)#\n]+)',s):
        if not link.startswith(('http://','https://')):
            assert (f.parent/link).is_file(),(f,link)
    if f.parent != root:
        assert not re.search(r'[\x00-\x09\x0b-\x1f\u00a0\u200b\u2028\u2029\u202f\ufeff]',s)
        assert all(line.count('$')%2==0 for line in s.splitlines())
print(f'{len(files)} documents: plan and links OK',flush=True)
a,b,c,d = [json.loads((f/'results.json').read_text()) for f in folders.values()]

def row(i, *fields):
    line = '| ' + ' | '.join(map(str,fields)) + ' |'
    assert line in (folders[i]/'research.ru.md').read_text().splitlines(),line

# Multiplicity of difference sizes 0, 1 and 2 on each date.
counts = Counter()
for w in product(range(3), repeat=5):
    weight = 1
    for t in w:
        weight *= (3,4,2)[t]
    counts['pairs'] += weight
    counts['local_fall'] += weight * (list(w)!=sorted(w))
    counts['same_sizes'] += weight * (1 not in w and 2 in w)
    counts['faded_by_end'] += weight * (w[-1]==0 and any(w))
    counts['return'] += weight * ('101' in re.sub('0+', '0', ''.join(str(int(bool(t))) for t in w)))
assert counts == a['counts']
assert a['last'] == {'0':3**5,**{str(k):9**(k-1)*6*3**(5-k) for k in range(1,6)}}
for name,w in [('tow',[2,1,0,0,0]),('latent',[2,1,0,0,1]),('same',[0]*5)]:
    assert a['examples'][name] == w
    assert ','.join(map(str,w)) in (folders[33]/'research.ru.md').read_text()

# Independent graph test. Three states: two strict splits at most, starting
# with one or two classes. Length <= 2 suffices for detecting inequivalence.
def graph(delta,labels):
    def read(i,w):
        for command in w:
            i = delta[2*i+command]
        return labels[i]
    signatures = [tuple(read(i,w) for t in range(3) for w in product(range(2),repeat=t))
                  for i in range(3)]
    for x,y in combinations(range(3),2):
        if signatures[x] == signatures[y]:
            yield 'same'
            continue
        merges,cycle = False,False
        stack = [(x,y,())]
        while stack:
            l,r,past = stack.pop()
            key = tuple(sorted((l,r)))
            if signatures[l] == signatures[r]:
                merges = True
            elif key in past:
                cycle = True
            else:
                for j in (0,1):
                    stack.append((delta[2*l+j],delta[2*r+j],past+(key,)))
        yield 'never' if not merges else ('optional' if cycle else 'forced')

summary = Counter(k for f in product(range(3),repeat=6) for y in product(range(2),repeat=3)
                  for k in graph(f,y))
assert summary == b['counts'] and sum(summary.values()) == 17496
assert b['first'] == {'0':8748,'1':3024,'None':5724}
assert b['forced_time'] == {'0':5724,'1':1644,'2':384,'None':9744}
for k,n in summary.items():
    assert str(n) in (folders[34]/'research.ru.md').read_text()

# For k old routes ties require the added route to win in no information cell.
# Of the 3 labelled rows, each unused row contributes a free factor of 16.
for s,signal,title in [(4,'blind','Нет'),(2,'early_bit','Первый бит'),(1,'full','Оба бита')]:
    ties = guaranteed = 0
    for k in range(3):
        win = sum(comb(s,j)*sum(comb(s,l) for l in range(j))**k for j in range(1,s+1))
        ties += 3*comb(2,k)*16**(2-k)*(2**(s*(k+1))-win)**(4//s)
    for k in range(4):
        guaranteed += comb(3,k)*16**(3-k)*(2**(s*k)-(2**s-1)**k)**(4//s)
    stats = c['stats'][signal]
    missed = c['stats']['full']['guarantees']-guaranteed
    strict = 3*4*16**3-ties
    assert stats == dict(tie=ties,strict=strict,guarantees=guaranteed,open_not_guaranteed=missed)
    row(35,title,strict,ties,guaranteed,missed)
signs = Counter()
for i,j in product(range(5),repeat=2):
    signs['more' if i>j else 'less' if i<j else 'equal'] += comb(4,i)*3**i*comb(4,j)
assert signs == c['signs']
for name,title in [('one','Один: 3'),('backup','Взаимно страхующие: 3,12'),
                   ('shared','Три через один мост: 3,3,3'),('independent','Два независимых: 3,5')]:
    row(35,title,*(c['examples'][name]['scores'][k] for k in ('blind','early_bit','full','late','retry')))
assert c['examples']['clear']['paths'] == [[3,6]]*4
assert c['independent']['1/2:3'] == '7/8'

# Aggregate by Hamming weight of each independent mask.
def verdict(a,b):
    signs = {(x>y)-(x<y) for x,y in zip(a,b)} - {0}
    return 'equal' if not signs else 'cross' if len(signs)>1 else 'A' if 1 in signs else 'B'

joint,local,historical,counts = (Counter() for _ in range(4))
for x,y,u,v in product(range(1,5),repeat=4):
    weight = comb(4,x)*comb(4,y)*comb(4,u)*comb(4,v)
    a1 = verdict((x,y),(u,v))
    b1 = verdict((x,x*y),(u,u*v))
    joint[a1+':'+b1] += weight
    local[a1] += weight
    historical[b1] += weight
    counts['different'] += weight*(a1!=b1)
    counts['win_no_growth'] += weight*(v<y<=2)
    counts['growth_no_win'] += weight*(2<y<=v)
assert [joint,local,historical,counts] == [d[k] for k in ('joint','local','historical','counts')]
for title,values in [('Локальные мощности',local),('Число историй',historical)]:
    row(36,title,*(values[k] for k in ('A','B','equal','cross')))
assert d['witnesses']['cross:A'] == [[3,1],[1,3],[2,1],[1,2],[2,2],[1,2]]
print('Independent counts, graphs and table witnesses OK',flush=True)
verified = 0
for i,f in folders.items():
    report = sp.check_output([sys.executable,'-B','verify.py'],cwd=f,text=True)
    print(report,end='',flush=True)
    names = re.findall(r'^theorem (\w+)',(f/'Proofs.lean').read_text(),re.M)
    assert names == re.findall(rf"^'H{i}\.(\w+)' ",report,re.M)
    assert len(names) == (2 if i==34 else 3)
    verified += len(names)
print(f'OK: {len(folders)} byte-identical JSON, {verified} Lean theorems')
