#!/usr/bin/env python3
"""Which Lineages modules do the kept imports of the ported files already
cover, and are they built? (reading aid, not Lean-checked)"""
import re, pathlib, sys
L = pathlib.Path('/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean')
memo = {}
def clo(m):
    if m in memo: return memo[m]
    memo[m] = set()
    p = L / (m.replace('.', '/') + '.lean')
    s = {m}
    if p.exists():
        for i in re.findall(r'^import\s+(\S+)', p.read_text(), re.M):
            if not i.startswith('Mathlib'): s |= clo(i)
    memo[m] = s
    return s
need = sys.argv[2:]
bases = sys.argv[1].split(',')
c = set()
for b in bases: c |= clo(b)
print(bases, len(c), 'missing:', [n for n in need if n not in c])
b = L / '.lake/build/lib/lean'
un = [m for m in c if not (b / (m.replace('.', '/') + '.olean')).exists()]
print('  unbuilt:', len(un), un[:10])
