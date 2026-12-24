"""corr.py: suggested texts of audit-combined-19; each old text occurs once; with an argument writes them into NOTE.md at the mark SUGG"""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
N=R+'lanes/main/agents-2026-12-23/audit-combined-19/NOTE.md'
o1='[Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]'; n1='[Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]'
L=[('ROADMAP.md','(`Omr.leaFM_prv`) [Lean, no second reader, N:omega-rest]','(`Omr.leaFM_prv`) [Lean, second reader audit-combined-19, N:omega-rest]')]
for p in ('All four are derivable sentences ','(`Omr.leaFM_iff_fst`) '): L.append(('ROADMAP-DETAILS.md',p+o1,p+n1))
p='the finite lists of the two restriction theorems are not compared '
L.append(('ROADMAP-DETAILS.md',p+o1,p+n1+'. These worlds are the ones with a countable κ, and β has the same value in both'))
o=''
for f,a,b in L:
    c=open(R+f).read().count(a); print(f,c); assert c==1
    o+=f'**{f}**, old (once):\n> {a}\n\nnew:\n> {b}\n\n'
if len(sys.argv)>1:
    s=open(N).read(); assert s.count('\nSUGG\n')==1; open(N,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
