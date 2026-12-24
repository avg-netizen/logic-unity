"""suggested texts: checks that each old text occurs exactly once, and writes them into NOTE.md at the mark SUGG"""
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='second reader N:audit-combined-9'
L='second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`'
T=[('ROADMAP.md','[Lean, not audited, N:restriction-models]',f'[Lean, {A}, N:restriction-models]'),
('ROADMAP.md','[Lean, not audited, N:restriction-all]',f'[Lean, statements: {A}, N:restriction-all]'),
('ROADMAP.md','covering of recognized tapes depends only on the rows [Lean, not audited, N:rows-cover]',f'legal sources with the same rows have the same tree (`tree_rows`), so covering does not depend on the source that the parser finds [Lean, {A}, N:rows-cover]'),
('ROADMAP.md','[Lean, no second reader, N:min-finite]',f'[Lean, {A}, N:min-finite]'),
('ROADMAP.md','(`no_descent_of_good`) [Lean, not audited, N:finite-rest, N:audit-method]',f'(`no_descent_of_good`) [Lean, {A}, N:finite-rest, N:audit-method]'),
('ROADMAP-DETAILS.md','[Lean, `RoadWeakBaseRes*`, not audited, ',f'[Lean, `RoadWeakBaseRes*`, {L}, '),
('ROADMAP-DETAILS.md','[Lean, `RoadWeakBaseRea*`, not audited, ',f'[Lean, `RoadWeakBaseRea*`, statements: {L}, '),
('ROADMAP-DETAILS.md','is not empty there (`cod_seed`) [Lean, not audited]',f'is not empty there (`cod_seed`) [Lean, {L}]')]
o=''; 
for f,a,b in T:
    c=open(R+f).read().count(a); print(c,f,a[:80])
    o+=f'**{f}**, old (once):\n> {a}\n\nnew:\n> {b}\n\n'
p=R+'lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md'; s=open(p).read()
if s.count('\nSUGG\n')==1: open(p,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
