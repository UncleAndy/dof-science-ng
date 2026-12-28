"""Independent controls, reproduction, document and Lean audit. Python 3.10+."""
import json
import re
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Assertions required')


def order(x, y):
    rise = any(i>j for i,j in zip(x,y,strict=True))
    fall = any(i<j for i,j in zip(x,y,strict=True))
    return ('tie','A','B','cross')[rise+2*fall]


def shape_one(n):
    # Tuple-valued projection, no mask operations. Position i is bit i.
    points = list(product((0,1),repeat=n))
    groups = sorted((c for j in range(1,n+1) for c in combinations(range(n),j)),
                    key=lambda c:sum(2**i for i in c))
    shape = Counter()
    for j in range(1,len(points)+1):
        for rows in combinations(points,j):
            shape[tuple(len({tuple(r[i] for i in g) for r in rows}) for g in groups)] += 1
    return shape


def shape_two():
    # A 4x4 incidence matrix of personal words, by rows rather than joint histories.
    sets = [set(c) for j in range(5) for c in combinations(range(4),j)]
    shape = Counter()
    for matrix in product(sets,repeat=4):
        cols = set.union(*matrix)
        if not cols:
            continue
        rows = {i for i,r in enumerate(matrix) if r}
        blocks = sum(len({j//2 for j in matrix[i] | matrix[i+1]}) for i in (0,2))
        first = (len({i//2 for i in rows}),len({i//2 for i in cols}),blocks)
        shape[first+(len(rows),len(cols),sum(map(len,matrix)))] += 1
    return shape


def one(d,n):
    shape = shape_one(n)
    count = 2**(2**n)-1
    assert d['relations']==sum(shape.values())==count
    assert d['classes']==len(shape)
    solo = [2**i-1 for i in range(n)]+[2**n-2]
    matrix,summary = Counter(),Counter()
    for x,y in product(shape,repeat=2):
        m=shape[x]*shape[y]
        f=order(x,y)
        u=order(x[-1:],y[-1:])
        s=order([x[j] for j in solo],[y[j] for j in solo])
        matrix['/'.join((u,s,f))]+=m
        if all(a>b for a,b in zip(x,y)):
            summary['strict_everywhere']+=m
        if f=='A' and u=='A':
            summary['strict_whole_guarded']+=m
        if u=='A' and s=='A' and f=='cross':
            summary['hidden']+=m
        if f=='tie':
            summary['tie_changed']+=m
    summary['tie_changed']-=count
    summary['inclusions']=3**(2**n)-2*2**(2**n)+1
    summary['pairs']=count**2
    assert matrix==d['transitions'] and summary==d['counts'],(summary,d)
    assert sum(matrix.values())==count**2
    assert sum(v for k,v in matrix.items() if k.startswith('tie/'))==comb(2*2**n,2**n)-1


def two(d):
    shape=shape_two()
    assert sum(shape.values())==d['trees']==2**16-1 and len(shape)==d['classes']
    table=Counter()
    for x,y in product(shape,repeat=2):
        orders=[order(x[5:],y[5:]),order(x[3:],y[3:]),order(x[2::3],y[2::3]),order(x,y)]
        table['/'.join(orders)] += shape[x]*shape[y]
    assert table==d['transitions'] and sum(table.values())==d['pairs']==(2**16-1)**2


def losses(d):
    matrix=Counter()
    for p,q,r,s in product(range(1,4),repeat=4):
        for before in (1,p):
            a=(before,1,before,before*q,r,before*q*r)
            b=(p,1,p,p,s,p*s)
            # Preserve both experimental arms even where parameter p=1 coincides.
            matrix['/'.join([order(a[3:],b[3:]),order(a,b)])]+=1
    summed=Counter(d['matched']);summed.update(d['variable'])
    assert matrix==summed
    for mode in ('matched','variable'):
        expected=Counter()
        for p,q,r,s in product(range(1,4),repeat=4):
            u=p if mode=='matched' else 1
            expected[order((u*q,r,u*q*r),(p,s,p*s))+'/'+order((u,u*q,r),(p,p,s))]+=1
        assert expected==d[mode]


def numeric():
    assert (here/'check.py').exists(), 'missing H38 enumerator'
    run=sp.check_output([sys.executable,'-B','check.py'],cwd=here)
    d=json.loads(run)
    for n in range(1,4):
        one(d['one'][str(n)],n)
    two(d['two'])
    losses(d['collapse'])
    print('Independent tuple projections, 4x4 incidence matrices and collapse counts OK')
    return d,run


def witnesses(d):
    # Closed formula for each projected size in the construction, checked
    # against the actual projection function, not just the number of groups.
    import check
    seen=[]
    for n in range(1,8):
        universe=set(range(2**n))
        top=2**n-1
        for k in range(1,top+1):
            a={r for r in universe if r & k}
            b=universe if k==top else {r for r in a if r & k != k} | {0,top}
            x,y=check.vector(a,n),check.vector(b,n)
            for j,(l,r) in enumerate(zip(x,y),1):
                if j==k:
                    assert (l,r)==(2**k.bit_count()-1,2**k.bit_count())
                elif j & k == k:
                    m=2**((j^k).bit_count())
                    assert (l,r)==((2**k.bit_count()-1)*m,(2**k.bit_count()-2)*m+2)
                else:
                    assert l==2**j.bit_count() and l>=r
        seen.append(top)
    assert seen==d['indispensable'] and sum(seen)==247
    assert d['cases']['joint']==[[0,1,2,4,5],[0,1,2,3],[2,2,3,2,4,3,5],[2,2,4,1,2,2,4],'cross']
    for name,(a,b,x,y,f) in d['cases'].items():
        assert order(x,y)==f
        for points,values in ((a,x),(b,y)):
            for j,v in enumerate(values,1):
                coords=[i for i in range(j.bit_length()) if j//2**i%2]
                assert v==len({tuple(r//2**i%2 for i in coords) for r in points}),name
    assert d['two']['examples']['early_loss']==[20,3,[1,2,2,2,2,2],[2,1,2,2,1,2]]
    assert check.loss_profiles(1,2,2)==(1,1,1,2,2,4)
    assert check.loss_profiles(3,0,3)==(3,1,3,3,3,9)
    assert check.loss_profiles(3,2,2)==(3,1,3,6,2,12)
    assert check.loss_profiles(3,2,3)==(3,1,3,6,3,18)
    assert check.loss_profiles(3,1,3)==check.loss_profiles(3,0,3)
    # Liveness is not an additional choice. Only records with a live suffix count here.
    for u,q,r in product(range(1,4),range(4),range(1,4)):
        words={(i,j,k) for i in range(u) for j in (range(q) if q else [None]) for k in range(r)}
        assert len({(i,j) for i,j,k in words if j is not None})==u*q
        assert len(words)==check.loss_profiles(u,q,r)[-1]
    # H37 witness directly from the table of road identities, without bit masks.
    for record,single in zip(d['roads'],[['23','24','34'],['14','24','34']],strict=True):
        x,y,z=single
        for w,roads in enumerate(['1234',x,y,'',z,'','','']):
            assert record['pre'][w]==[5,1,5]
            assert record['post'][w]==[5+len(roads),1,5+len(roads)]
            assert [cmd[w] for cmd in record['commands']]==[1+(r in roads) for r in '12345']
    print('247 group witnesses, examples, lost and live traces, H37 commands OK')


def documents(d):
    paper=(here/'research.ru.md').read_text()
    lines=paper.splitlines()
    plan=(here.parent/'PLAN.ru.md').read_text()
    root_readme=(here.parent/'README.md').read_text()
    assert len(re.findall(r'^\| H38 \|',plan,re.M))==1
    assert all('H38-any-subsystem/research.ru.md' in text for text in (plan,root_readme))
    assert [int(i) for i in re.findall(r'^## §(\d+)\.',paper,re.M)]==list(range(1,13))
    phrase='> Предпочтительным направлением развития системы является сохранение и увеличение на глобальном временном промежутке комбинаторной мощности пространства осуществимых будущих возможностей системы и любой выделяемой в ней подсистемы.'
    assert lines[2]==phrase==(here/'protocol.ru.md').read_text().splitlines()[2]
    for f in [here.parent/'README.md',here.parent/'PLAN.ru.md',*here.glob('*.md')]:
        text=f.read_text()
        for target in re.findall(r'\]\(([^)#\n]+)',text):
            if not target.startswith(('https://','http://')):
                assert (f.parent/target).is_file(),target
        if f.parent==here:
            assert all(s.count('$')%2==0 for s in text.splitlines()),f
            assert not re.search(r'[\x00-\x09\x0b-\x1f\u00a0\u200b\u2028\u2029\u202f\ufeff]',text)
    def row(*fields):
        t='| '+' | '.join(map(str,fields))+' |'
        assert t in lines,t
    def totals(d,index):
        count=Counter()
        for k,n in d.items():
            count[k.split('/')[index]]+=n
        return [count[x] for x in ('A','B','tie','cross')]
    for n,one_step in d['one'].items():
        row(n,one_step['relations'],one_step['counts']['pairs'],*totals(one_step['transitions'],2))
    for j,name in enumerate(['Только целое','Целое и одиночные','Любая подсистема']):
        row(name,*totals(d['one']['3']['transitions'],j))
    for j,name in enumerate(['Целое на T','Любая группа на T','Целое на обеих датах','Любая группа на обеих датах']):
        row(name,*totals(d['two']['transitions'],j))
    for key,name in [('matched','Одинаковая предыстория'),('variable','Разная свобода до утраты допускается')]:
        for j,suffix in enumerate(['T','обе даты']):
            row(name+', '+suffix,*totals(d['collapse'][key],j))
    for i,tag in enumerate('AB'):
        row(tag,*d['cases']['joint'][2+i])
    assert d['one']['3']['counts']['hidden']==1824
    for stamp,pair in [('A, 1',[1,1,1,2]),('B, 1',[3,1,3,0]),
                       ('A, 2',[2,2,4,2]),('B, 2',[3,3,9,0])]:
        row(stamp,*pair)
    for i,label in [(0,'Без отказа'),(1,'Любой одиночный отказ'),(3,'Любые два или три отказа')]:
        for roads in d['roads']:
            row(label,str(tuple(roads['pre'][i])),str(tuple(roads['post'][i])))
    trans=d['two']['transitions']
    assert sum(v for k,v in trans.items() if k.split('/')[1]=='A' and k.endswith('/cross'))==87631632
    assert sum(v for k,v in trans.items() if k.endswith('/A/cross'))==183325792
    assert all(str(n) in paper for n in (87631632,183325792,2**30-1,150**2))
    print('Exact proposed wording, study and plan links, result tables OK')


def formal():
    names='strictTrans noReverse veto commonBest maximalLoss projection allContexts independent properSuperset erasedBeats liveVeto'.split()
    allowed={'propext','Classical.choice','Quot.sound'}
    src=(here/'Proofs.lean').read_text()
    assert re.findall(r'^theorem (\w+)',src,re.M)==names
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src)
    assert all('`'+name+'`' in (here/'research.ru.md').read_text() for name in names)
    sp.run(['lean','--version'],check=True)
    result=sp.run(['lean','-DwarningAsError=true','Proofs.lean'],cwd=here,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(result.stdout,end='')
    result.check_returncode()
    found=[]
    for line in result.stdout.splitlines():
        m=re.fullmatch(r"'H38\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        assert m,line
        name,axioms=m.groups()
        assert not axioms or set(axioms.split(', '))<=allowed
        found.append(name)
    assert found==names
    print(f'H38: {len(names)} Lean declarations audited; results.json byte-identical')


if __name__=='__main__':
    data,run=numeric()
    assert run==(here/'results.json').read_bytes()
    witnesses(data)
    documents(data)
    formal()
