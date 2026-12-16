"""Verify the contents of the distributed project without third-party dependencies."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
manifest = (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
expected = set()
for line in manifest:
    digest, rel = line.split('  ', 1)
    path = root/rel
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        sys.exit(f'File missing or modified: {rel}')
    expected.add(rel)
for path in root.rglob('*.lean'):
    if '.lake' in path.relative_to(root).parts:
        continue
    if path.relative_to(root).as_posix() not in expected:
        sys.exit(f'Unexpected Lean file: {path}')
print(f'All {len(manifest)} recorded file hashes match.')
