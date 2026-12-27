"""Reproduce H26–H28, audit published witnesses and invoke Lean, read-only."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import json
import re
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent


def documents(dirs):
    plan = ROOT / 'PLAN.ru.md'
    rows = re.findall(r'^\| H(\d+) \| (.*)$', plan.read_text(), re.M)
    ids = Counter(int(n) for n, _ in rows)
    assert all(ids[i] == 1 for i in range(1, 29))
    files = [plan, ROOT / 'README.md']
    for i, path in dirs.items():
        row = dict(rows)[str(i)]
        for name in ('README.ru.md', 'research.ru.md'):
            assert f'({path.name}/{name})' in row
        files.extend(path/name for name in ('protocol.ru.md', 'research.ru.md', 'README.ru.md'))
    for path in files:
        text = path.read_text()
        assert text.strip() and not re.search(r'[\x00-\x08\x0b-\x1f]', text), path
        for url in re.findall(r'\[[^\]\n]+\]\(([^)\n]+)\)', text):
            target = url.partition('#')[0]
            if target and not re.match(r'\w+:', target):
                assert (path.parent / target).is_file(), (path, url)
    print(f'{len(files)} documents: plan and local links OK', flush=True)


def check26(data, text):
    trees = data['trees']
    assert trees['pairs'] == (2**8-1)**2
    assert trees['equal_size_wrong'] == sum(comb(8,i)*(comb(8,i)-1) for i in range(1,9))
    assert trees['equal_profile_wrong'] == 6326 and '6 326' in text
    assert data['laws']['events'] == comb(7,3)**2 * 2**4
    for case, row in data['legacy'].items():
        if case.startswith('idle/') and case != 'idle/exact':
            assert row == data['legacy']['idle/exact']
        profile = ', '.join(map(str, row['F']))
        assert f"| {profile} | {row['missed']} | {row['invented']} |" in text


def check27(data, text):
    info, timing = data['information'], data['timing']
    assert info['events'] == info['nested'] * 2**4 and info['worse_somewhere'] > 0
    rows = Counter()
    for t in range(1,7):
        for b in (1,2):
            for n,c,D,r,d in product(range(b+1,6), range(b+1), range(t+1), (1,2,3), range(t+1)):
                rows['total'] += 1
                if r*d < 3:
                    continue
                final = (1+c)**d * (1+(n if d <= D else b))**(t-d)
                start = (1+b)**t
                rows['gain' if final > start else 'loss' if final < start else 'tie'] += 1
                rows['crossing'] += c < b and final > start
    assert rows.pop('total') == timing['rows'] and dict(rows) == timing['exact']
    for row in timing['examples']:
        if row['c'] == 0 and row['D'] == 4:
            profile = ', '.join(map(str,row['actual']))
            assert f"| {row['d']} | {profile} | {row['blind'][-1]} | {row['gain']} | {row['cost']} |" in text


def check28(data, text):
    rows = data['cases']
    assert len(rows) == 24 and sum(r['h21'] for r in rows) == 4
    assert sum(r['common_only'] for r in rows) == 10
    assert data['unknown'] == 'unknown' and data['omitted']['preserving'] == ['both']
    grid = [0, 97, 98, 99, 100]
    assert data['totals']['tests'] == len(rows)*comb(len(grid)+1, 2)*len(grid)
    for j, threshold in enumerate(grid):
        r = data['by_threshold'][str(threshold)]
        high = comb(len(grid)-j, 2)
        assert r['pass'] == 2*high and r['high_but_fail'] == (len(rows)-2)*high
        assert r['pass']+r['fail'] == len(rows)*comb(len(grid)+1, 2)
        assert f"| {threshold} | {r['pass']} | {r['fail']} | {r['high_but_fail']} |" in text
    for r in rows:
        if r['width'] == 4 and not r['D']:
            for result in r['x'].values():
                profile = ', '.join(map(str, result['profile']))
                personal = ', '.join(str(result['personal'][i]) for i in ('u','f','k','a','b'))
                assert f"| {profile} | {result['safe']} | {personal} |" in text


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    checks = {26: check26, 27: check27, 28: check28}
    dirs = {}
    for i in checks:
        dirs[i], = ROOT.glob(f'H{i}-*')
    documents(dirs)
    for i, folder in dirs.items():
        out = sp.check_output([sys.executable, '-B', 'check.py'], cwd=folder)
        assert out == (folder / 'results.json').read_bytes(), folder
        checks[i](json.loads(out), (folder / 'research.ru.md').read_text())
        print(f'H{i}: results.json byte-identical, witnesses OK', flush=True)
    sp.run([sys.executable, '-B', 'verify.py'], cwd=dirs[28], check=True)


if __name__ == '__main__':
    main()
