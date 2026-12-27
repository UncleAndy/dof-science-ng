"""Reproduce H16–H24 without updating any reference file."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STUDIES = range(16, 25)
LEAN = {16: 5, 19: 7}


def check_documents(dirs):
    plan = ROOT / 'PLAN.ru.md'
    rows = re.findall(r'^\| H(\d+) \| (.*)$', plan.read_text(), re.M)
    numbers = [int(n) for n, _ in rows]
    assert all(numbers.count(n) == 1 for n in range(1, 25)), numbers
    docs = [plan, ROOT / 'PROTOCOL-H16-H24.ru.md', ROOT / 'REVIEW-H16-H24.ru.md']
    for n, folder in dirs.items():
        row = dict(rows)[str(n)]
        assert f'[Результат]({folder.name}/research.ru.md)' in row, row
        assert f'({folder.name}/README.ru.md)' in row, row
        assert (folder / 'protocol.ru.md').is_file(), folder
        docs.extend(folder.glob('*.md'))
    for file in docs:
        text = file.read_text(encoding='utf-8')
        assert text.strip() and not re.search(r'[\x00-\x08\x0b-\x1f]', text), file
        for link in re.findall(r'\[[^\]\n]+\]\(([^)\n]+)\)', text):
            name = link.partition('#')[0]
            if name and not re.match(r'\w+:', name):
                assert (file.parent / name).exists(), (file, link)
    print(f'{len(docs)} documents: plan and local links OK', flush=True)


def run(folder, script):
    return subprocess.check_output([sys.executable, '-B', script], cwd=folder,
                                   env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'))


def check_witnesses(data, dirs):
    teach, = [x for x in data[16]['cases'] if (x['mode'], x['d'], x['s']) == ('teach', 2, 2)]
    for key in ('keep', 'loss'):
        profile = ','.join(str(row[0] * 2**t) for t, row in enumerate(teach[key], 1))
        assert f'${profile}$' in (dirs[16] / 'research.ru.md').read_text(), profile
    assert data[17]['separate_frontiers']['carrier'] == {
        'histories': ['limit', 'loss'], 'individual': ['limit'], 'number': ['limit']}
    assert data[18]['audit']['pairs'] == 225 and len(data[18]['audit']['patterns']) == 4
    assert [x[0] for x in data[19]['deadline']['0,1,1']] == [6, 72]
    assert data[20]['checks']['safe_policies'] < data[20]['checks']['full_safe']
    assert data[20]['two_step']['empty_true'] == 14208
    decision = data[21]['admissibility']['explicit_remove']
    assert data[21]['explicit_model']['frontier'] == ['L', 'R']
    assert not decision['admissible'] and decision['conjuncts']['pareto']
    assert [k for k, ok in decision['conjuncts'].items() if not ok] == ['numeric']
    control = data[22]['control']
    assert control['before'] == [6, 6] and control['after'] == [6, 8]
    assert control['relations'] == data[23]['relations'] == 256
    assert data[23]['order'] == {'1': 28, '2': 138, '3': 90}
    models = data[24]['models']
    assert len(models) == 17 and 'present' in models
    rows = []
    for name, model in sorted(models.items()):
        assert [x['t'] for x in model['profile']] == list(range(5)), name
        if name == 'present':
            continue  # separate control, no post-collapse window
        counts = [' · '.join(str(x[k]) for x in model['profile']) for k in ('F_a', 'F_b')]
        flags = ' / '.join('да' if model[k] else 'нет' for k in ('weak', 'strong', 'every_common'))
        rows.append('| ' + ' | '.join([f'`{name}`', *counts, flags]) + ' |')
    text = (dirs[24] / 'research.ru.md').read_text()
    assert rows == [line for line in text.splitlines() if line.startswith('| `')], 'H24 table'
    relay = models['relay']['profile'][-1]
    assert [x['D'] for x in relay['personal_b_a']] == [8, 27]
    losses = data[24]['losses']
    assert losses['origin'] == losses['both'] == relay['F_a'] - relay['F_b']
    assert losses['overlap'] == losses['transfer'] == relay['F_a'] - models['no_transfer']['profile'][-1]['F_a']
    print(f'Witnesses OK; H24: {len(rows)} table rows + control, '
          f'{sum(len(m["profile"]) for m in models.values())} slices', flush=True)


def main():
    if not __debug__:
        sys.exit('Run without -O or PYTHONOPTIMIZE')
    dirs = {}
    for n in STUDIES:
        folder, = ROOT.glob(f'H{n}-*')
        dirs[n] = folder
    check_documents(dirs)
    data = {}
    files = 0
    for n, folder in dirs.items():
        for suffix in (('', '_extended') if n == 16 else ('',)):
            output = run(folder, f'check{suffix}.py')
            reference = folder / f'results{suffix}.json'
            assert output == reference.read_bytes(), f'Results differ: {reference}'
            result = json.loads(output)
            assert result, reference
            if not suffix:
                data[n] = result
            files += 1
            print(f'H{n}: {reference.name} byte-identical', flush=True)
    check_witnesses(data, dirs)
    total = 0
    for n, expected in LEAN.items():
        log = run(dirs[n], 'verify.py').decode()
        print(log, end='', flush=True)
        count = int(re.search(r'^(\d+) public theorems checked;', log, re.M)[1])
        assert count == expected, (n, count)
        total += count
    print(f'OK: {len(data)} studies, {files} JSON, {total} Lean theorems')


if __name__ == '__main__':
    main()
