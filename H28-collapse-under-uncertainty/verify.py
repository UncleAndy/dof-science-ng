"""Verify formal statements and reproduce the finite experiment separately."""
from pathlib import Path
import re
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Assertions required')
expected = {'cells', 'obstruction', 'refineSignal', 'delay', 'robustThreshold'}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
sp.run(['lean', '--version'], check=True)
report = sp.run(['lean', '-DwarningAsError=true', 'Decision.lean'], cwd=here,
                stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
print(report.stdout, end='')
report.check_returncode()
seen = set()
for line in report.stdout.splitlines():
    match = re.fullmatch(r"'H28\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    assert match, line
    name, axioms = match.groups()
    assert name not in seen and (not axioms or set(axioms.split(', ')) <= allowed)
    seen.add(name)
assert seen == expected
assert sp.check_output([sys.executable, '-B', 'check.py'], cwd=here) == (here/'results.json').read_bytes()
print(f'{len(seen)} public theorems checked; results.json reproduced')
