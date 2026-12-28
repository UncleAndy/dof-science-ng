"""Verify formal statements and reproduce the finite experiment separately."""
from pathlib import Path
import re
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Assertions required')
expected = ['pairwise', 'gap', 'fixed']
expected = set(expected)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
sp.run(['lean', '--version'], check=True)
report = sp.run(['lean', '-DwarningAsError=true', 'Proofs.lean'], cwd=here,
                stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
print(report.stdout, end='')
report.check_returncode()
seen = set()
for line in report.stdout.splitlines():
    match = re.fullmatch(r"'H37\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    assert match, line
    name, axioms = match.groups()
    assert name not in seen and (not axioms or set(axioms.split(', ')) <= allowed)
    seen.add(name)
assert seen == expected
assert sp.check_output([sys.executable, '-B', 'check.py'], cwd=here) == (here/'results.json').read_bytes()
print(f'{len(seen)} public theorems checked; results.json reproduced')


# Generate downward closed sets via their maximal scenarios, independently of bit masks.
from itertools import combinations, combinations_with_replacement
import json

worlds = [frozenset(i for i in range(3) if m & (1 << i)) for m in range(8)]
limits = [{w for w in worlds if len(w)<=k} for k in range(4)]
data = json.loads((here/'results.json').read_text())
for label in ('general','fixed'):
    types = []
    for length in range(1, 9 if label=='general' else 2):
        for maxima in combinations(worlds,length):
            if all(not (x<=y or y<=x) for x,y in combinations(maxima,2)):
                types.append({w for w in worlds if any(w<=x for x in maxima)})
    for n,ref in enumerate(data[label],1):
        seen = {'sizes':{},'pairs':{}}
        outcomes = []
        for roads in combinations_with_replacement(types,n):
            yes = tuple(any(L<=r for r in roads) for L in limits)
            known = tuple(L<=set.union(*roads) for L in limits)
            outcomes.append((yes,known))
            rows = [{i for i,r in enumerate(roads) if w in r} for w in worlds]
            for key,order in [('sizes',1),('pairs',2)]:
                sig = tuple(len(set.intersection(*subset)) for subset in combinations_with_replacement(rows,order))
                seen[key].setdefault(sig,set()).add(yes)
        assert len(outcomes)==ref['total']
        for j,name in enumerate(('blind','revealed')):
            assert [sum(v[j][k] for v in outcomes) for k in range(4)]==ref[name]
        for name,g in seen.items():
            assert len(g)==ref[name]['groups']
            assert [sum(len({y[k] for y in z})>1 for z in g.values()) for k in range(4)]==ref[name]['mixed']
            for limit,(sizes,left,right) in ref[name]['example'].items():
                for expected,ms in enumerate((left,right)):
                    roads = [{w for i,w in enumerate(worlds) if m & (1<<i)} for m in ms]
                    assert all(r in types for r in roads) and len(roads)==n
                    assert any(limits[int(limit)]<=r for r in roads)==expected
                    rows = [{i for i,r in enumerate(roads) if w in r} for w in worlds]
                    assert list(map(len,rows))==sizes
                    if name=='pairs':
                        sig = [len(x&y) for x,y in combinations(rows,2)]
                        if expected:
                            assert sig==old
                        old=sig
                    if n==4 and name=='pairs' and limit=='1':
                        masks=[sum(1<<i for i in row) for row in rows]
                        assert str(masks).replace(' ','') in (here/'Proofs.lean').read_text()
    print(label,sum(r['total'] for r in data[label]),'verified independently')
