#!/usr/bin/env python3
"""Reads PROPOSED-CORRECTIONS.md. Never writes into the papers repository.
  corrections.py --check DIR   every old passage occurs exactly once in DIR
  corrections.py --apply DIR   the same, then writes the new passages (use a copy)
A third argument names another file of this folder in the same format,
e.g. PROPOSED-CORRECTIONS-ALEXANDER.md for alexander-open-problems-results.
DIR is a tree of logic-lineages-papers, e.g. made with git archive."""
import re, sys
from pathlib import Path
F = Path(__file__).with_name(sys.argv[3] if len(sys.argv) > 3 else 'PROPOSED-CORRECTIONS.md').read_text()
P = re.compile(r'^### (\S+) · `([^`]+)`[^\n]*\nOLD\n```\n(.*?)\n```\nNEW\n```\n(.*?)\n```$', re.S | re.M)
items = P.findall(F)
assert len(items) == len(re.findall(r'^OLD$', F, re.M)), 'a passage was not parsed'
mode, root = sys.argv[1], Path(sys.argv[2])
assert mode in ('--check', '--apply')
if mode == '--apply' and (root / '.git').exists():
    sys.exit('refused: DIR is a repository; use a copy')
texts, bad = {}, 0
for key, name, old, new in items:
    t = texts.setdefault(name, (root / name).read_text())
    n = t.count(old)
    if n != 1:
        bad += 1
    print(f'{key:18} {n} {name}')
    if n == 1:
        texts[name] = t.replace(old, new)
print('passages', len(items), 'bad', bad)
if mode == '--apply' and not bad:
    for name, t in texts.items():
        (root / name).write_text(t)
sys.exit(bool(bad))
