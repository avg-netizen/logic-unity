#!/usr/bin/env python3
# gen2.py: writes ../REPORT.md and ../ROW-DRAFT.md from entries.py, row.txt and the declarations; checks every quotation against ROADMAP.md
import sys,glob,re
sys.dont_write_bytecode=True
from entries import E,S,R
from stmts2 import G,path,decls
C={}
def at(ref):
    g,n=ref.split(':')
    for m in G[g][0].split():
        if m not in C: C[m]=decls(path(m))[1]
        for d in C[m]:
            if d[2]==n or d[2].endswith('.'+n) or (d[3]+'.'+d[2]).endswith('.'+n): return f'`{n}` {m}:{d[0]+1}'
    raise SystemExit('not found '+ref)
def refs(s): return ', '.join(at(x) for x in s.split())
t=open('/home/other/storage/projects/palace2/projects/logic-unity/ROADMAP.md').read().split('\n')[88]
for q in [e[3] for e in E]+[s[2] for s in S]: assert t.count(q)>=1,q
n=len(E); ok=sum(len(r[2]) for r in R)
o=open('../REPORT.md','w'); w=lambda *a: print(*a,file=o)
w(open('head.md').read().replace('@OK',str(ok)).replace('@N',str(n)).replace('@ALL',str(n+ok)).replace('@S',str(len(S))))
w('## (a) Wrong and unclear claims\n\n"Row" quotes ROADMAP.md, line 89; "Replace by" is the proposed sentence. `Module:line` is the line in `lean/LogicUnity/CrossRepo/RoadCrossRoot<Module>.lean`.\n')
for i,v,r,q,p,why in E: w(f'**{i}, {v}** ({refs(r)})\n- Row: {q}\n- Replace by: {p}\n- Reason: {why}\n')
w('## (b) Sentences overtaken by later paragraphs\n\nEach was right for its date. The later paragraphs do not refer back to them, except in S4 (the 01:13 paragraph says that the criterion is settled).\n\n| # | paragraph | sentence | state now |\n|---|---|---|---|')
for i,p,q,z in S: w(f'| {i} | {p} | {q} | {z} |')
w('\n'+open('mid.md').read())
w('## (d) Claims that match the Lean statement\n\n| paragraph, commit | claim | statement |\n|---|---|---|')
for p,c,L in R:
    for k,(a,r) in enumerate(L): w(f'| {p+", "+c if k==0 else ""} | {a} | {refs(r)} |')
w('\n'+open('tail.md').read().rstrip())
o.close()
row=open('row.txt').read().strip(); assert '\n' not in row and row.count('|')==5 and len(row)<=6000
open('../ROW-DRAFT.md','w').write(f'''# Draft of a shorter CROSS-ROOT row

23 December 2026, Claude (Opus 5.6), subagent. A proposal; `ROADMAP.md` was not edited. {len(row)} characters against {len(t)} now. It replaces the draft in section (d) of
`../claims-audit/REPORT.md`, whose module list for 22 December stays useful as an index. The present row should be kept in a lane note before it is replaced, since
some of its paragraphs have measurements and limits that stand in no other place [not checked one by one].

```
{row}
```
''')
print(n,ok,len(S),len(row))
