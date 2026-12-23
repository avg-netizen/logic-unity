#!/usr/bin/env python3
# gen4.py (from claims-audit-3): writes ../REPORT.md from entries4.py; checks every quotation against the committed file
import sys,re,subprocess
sys.dont_write_bytecode=True
from entries4 import E,S,R
from stmts4 import G,path,decls
RT='/home/other/storage/projects/palace2/projects/logic-unity'
C={}
def at(ref):
    g,n=ref.split(':')
    for m in G[g][0].split():
        if m not in C: C[m]=decls(path(m))[1]
        for d in C[m]:
            if d[2]==n or d[2].endswith('.'+n) or (d[3]+'.'+d[2]).endswith('.'+n): return f'`{n}` {m}:{d[0]+1}'
    raise SystemExit('not found '+ref)
refs=lambda s: ', '.join(at(x) for x in s.split())
def loc(pl,q):
    t=subprocess.run(['git','-C',RT,'show',':'.join(pl)],capture_output=True,text=True,check=True).stdout
    assert t.count(q)>=1,(pl,q)
    return f"{pl[1].split('agents-2026-12-23/')[-1]}:{t[:t.index(q)].count(chr(10))+1}, at `{pl[0]}`"
log=open('Axioms4.log').read()
D,K=re.search(r'declarations (\d+), constants reached (\d+)',log).groups()
N=len(re.findall('depends on axioms|does not depend',log))
n=len(E); ok=sum(len(r[2]) for r in R)
o=open('../REPORT.md','w'); w=lambda *a: print(*a,file=o)
w(open('head.md').read().replace('@OK',str(ok)).replace('@N',str(n)).replace('@ALL',str(n+ok)).replace('@S',str(len(S))))
w('## (a) Wrong and unclear claims\n\n`Module:line` is the line in `lean/LogicUnity/CrossRepo/RoadCrossRoot<Module>.lean`.\n')
b=lambda s: '\n\n```\n'+s+'\n```\n' if '\n' in s else ' '+s
for i,v,r,pl,q,p,why in E: w(f'**{i}, {v}** ({refs(r)})\n- Text ({loc(pl,q)}):{b(q)}\n- Replace by:{b(p)}\n- Reason: {why}\n')
w('## (b) Sentences overtaken by later commits\n\nEach was right for its date.\n\n| # | place | sentence | state now |\n|---|---|---|---|')
for i,p,pl,q,z in S: loc(pl,q); w(f'| {i} | {p} | {q} | {z} |')
w('\n'+open('mid.md').read().replace('@DECL',D).replace('@REACH',K).replace('@NAMES',str(N)))
w('## (g) Claims that match the Lean statement\n\n| text, commit | claim | statement |\n|---|---|---|')
for p,c,L in R:
    for k,(a,r) in enumerate(L): w(f'| {p+", "+c if k==0 else ""} | {a} | {refs(r)} |')
w('\n'+open('tail.md').read().rstrip())
o.close(); print(n,ok,n+ok,len(S),D,K,N)
