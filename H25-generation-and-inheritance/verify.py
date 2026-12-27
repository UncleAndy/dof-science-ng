from pathlib import Path
import hashlib, os, re, subprocess as sp, sys, tempfile

here = Path(__file__).resolve().parent
rev = 'b12cf6cd69255cd450798dc9d1a11b8c08f1afe9'
local = here / 'DOF.lean'
core = local.read_bytes() if local.exists() else sp.check_output([
    'git', '-C', here.parents[1] / 'DOF-CORE-NG', 'show', rev + ':lean/DOF.lean'])
if hashlib.sha256(core).hexdigest() != 'fed9f6ccfea04e1be5430db927371dae73bee8facc4952648d805d6a2d99079e':
    sys.exit('Wrong core revision')
source = (here / 'Inheritance.lean').read_text()
names = re.findall(r'^theorem (\w+)', source, re.M)
lean = ['lean', '-DwarningAsError=true']
sp.run(['lean', '--version'], check=True)
with tempfile.TemporaryDirectory() as tmp:
    (Path(tmp) / 'DOF.lean').write_bytes(core)
    sp.run(lean + ['-o', 'DOF.olean', 'DOF.lean'], cwd=tmp, check=True)
    audit = source + ''.join(f'\n#print axioms H25.{n}\n' for n in names)
    (Path(tmp) / 'Inheritance.lean').write_text(audit)
    run = sp.run(lean + ['Inheritance.lean'], cwd=tmp, env=dict(os.environ, LEAN_PATH=tmp), text=True, stdout=sp.PIPE)
    print(run.stdout)
    run.check_returncode()
    if not names or any(f"'H25.{n}'" not in run.stdout for n in names):
        sys.exit('Missing audit')
    for line in run.stdout.splitlines():
        if 'depends on axioms:' in line and set(line.split('[')[-1].rstrip(']').split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            sys.exit('Unexpected axiom: ' + line)
if not __debug__:
    sys.exit('Run with assertions enabled')
if sp.check_output([sys.executable, '-B', here / 'check.py']) != (here / 'results.json').read_bytes():
    sys.exit('Results differ')
print(len(names), 'public theorems checked; results.json reproduced')
