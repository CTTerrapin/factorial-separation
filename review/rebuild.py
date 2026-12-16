"""Memory-limited alternative to Lake's build scheduler. Run from project root
with lake env python3 review/rebuild.py after fetching mathlib's cache.
Each selected stage is rebuilt unconditionally. A one-stage run requires the
previous stage's matching artifacts. No external Python packages are used.
"""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess

arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument('--jobs', type=int, default=2, help='maximum simultaneous Lean processes')
arg.add_argument('--stage', choices=['all', 'upstream', 'separation'], default='all')
opts = arg.parse_args()
if opts.jobs < 1:
    arg.error('--jobs must be positive')
if not Path('Solution.lean').is_file():
    arg.error('run this script from the project root')
base = Path('.lake/build/lib/lean')
base.mkdir(parents=True, exist_ok=True)
os.environ['LEAN_PATH'] = str(base.resolve()) + os.pathsep + os.environ.get('LEAN_PATH', '')
imports = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)', re.M)
paths = list(Path('.').glob('*.lean'))
for d in ['OAI', 'Brocard', 'SquareWindows']:
    paths.extend(Path(d).rglob('*.lean'))
sources = {'.'.join(p.with_suffix('').parts): p for p in paths}
deps = {m: set(imports.findall(p.read_text(encoding='utf-8'))) & sources.keys()
        for m,p in sources.items()}

def check(m):
    p = sources[m]
    output = base / p.with_suffix('.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    cmd = ['lean', '-j1']
    if m.startswith('OAI.'):
        cmd += ['-DautoImplicit=false']
    subprocess.run(cmd + ['-o', str(output), str(p)],check=True)

def stage(names):
    if not names:
        return
    prior = set.union(*(deps[m] for m in names)) - names
    for p in prior:
        if not (base / sources[p].with_suffix('.olean')).is_file():
            raise SystemExit('Missing prerequisite ' + p + '. Run the full build.')
    todo = set(names)
    active = {}
    count = 0
    with cf.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while todo or active:
            waiting = todo | set(active.values())
            for m in sorted(todo):
                if len(active) >= opts.jobs:
                    break
                if deps[m] & waiting:
                    continue
                if m.startswith('SquareWindows.') and sum(
                        n.startswith('SquareWindows.') for n in active.values()) >= 2:
                    continue
                active[pool.submit(check, m)] = m
                todo.remove(m)
            if not active:
                raise SystemExit('Unresolved local dependency cycle')
            finished,_ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for task in finished:
                task.result()
                count += 1
                print(f'[{count}/{len(names)}] {active.pop(task)}', flush=True)

upstream = {m for m in sources if m.startswith(('OAI.', 'Brocard.'))}
if opts.stage != 'separation':
    stage(upstream)
if opts.stage != 'upstream':
    stage(set(sources) - upstream)
