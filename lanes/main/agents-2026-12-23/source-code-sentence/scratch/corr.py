"""suggested texts: checks that each old text occurs exactly once, and writes them into NOTE.md at the mark SUGG"""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
N='lanes/main/agents-2026-12-23/source-code-sentence/NOTE.md'
def add(f,a,x): return (f,a,a+x)
T=[add('ROADMAP.md','proved without ranks (`cod_iff`, `unique_reading`) [Lean, second reader N:audit-unique; N:unique-reading, file `NOTE-tapes.md`].',' As sentences, RCA₀ derives both (`prt_prv`, `urd_prv`), and that no sequence of legal sources descends iff no sequence of canonical codes does (`src_code_prv`) [Lean, not audited, N:source-code-sentence].'),
add('ROADMAP.md','(`no_descent_of_good`) [Lean, second reader N:audit-combined-9, N:finite-rest, N:audit-method]','; as a sentence `cov_nd_prv` [Lean, not audited, N:source-code-sentence]'),
add('ROADMAP.md','(`ktl_main`, with the meanings written out) [Lean, second reader N:audit-combined-7, N:kruskal-sentence]','; the printed embedding and the weaker one of the remark in that paper give equivalent statements (`ktl_iff`, `ktl_remark_prv`) [Lean, not audited, N:source-code-sentence]'),
add('ROADMAP-DETAILS.md','[Lean, second reader of the paper proof and of the statements in Lean `lanes/main/agents-2026-12-23/audit-unique/NOTE.md`].',f' As single sentences that RCA₀ derives: these facts (`prt_prv`, `urd_prv`, `ord_prv`), "legal sources with the same rows have the same tree" and covering without the parser (`tree_prv`, `ctr_prv`, `pcv_prv`), and "no sequence of legal sources descends iff no sequence of canonical codes descends" (`src_code_prv`) [Lean, `RoadWeakBaseSoc*`, not audited, `{N}`].')]
o=''
for f,a,b in T:
    c=open(R+f).read().count(a); print(c,f,a[:70]); assert c==1
    o+=f'**{f}**, old (once):\n> {a}\n\nnew:\n> {b}\n\n'
p=R+N; s=open(p).read()
if s.count('\nSUGG\n')==1: open(p,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
