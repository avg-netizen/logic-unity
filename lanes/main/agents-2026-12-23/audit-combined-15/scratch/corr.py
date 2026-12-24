"""corr.py: suggested texts of audit-combined-15; checks that each old text occurs once and writes them into NOTE.md at the mark SUGG"""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
N=R+'lanes/main/agents-2026-12-23/audit-combined-15/NOTE.md'
O='`lanes/main/agents-2026-12-23/omega-column/NOTE.md`'
S='second reader `audit-combined-15`'
L=[('ROADMAP.md','[Lean, no second reader, N:omega-column]','[Lean, second reader audit-combined-15, N:omega-column]'),
('ROADMAP-DETAILS.md','(`Omc.rec_mul`, `Omc.rec_add`) [no second reader, '+O+'].','(`Omc.rec_mul`, `Omc.rec_add`); the images of closed tuples are closed again, for β + ξ, too ['+S+', '+O+'].'),
('ROADMAP-DETAILS.md','(`Omc.minM_iff`, `Omc.minM_fix`) [Lean, no second reader, '+O+']','(`Omc.minM_iff`, `Omc.minM_fix`) [Lean, '+S+', '+O+']'),
('ROADMAP-DETAILS.md','are derivable in RCA₀ [Lean, no second reader, '+O+']','are derivable in RCA₀ [Lean, '+S+', '+O+']'),
('lanes/main/stage-3/EXPOSITION.md','[`WeakBase.Omc.all_mul`†] and for recovery [`WeakBase.Omc.rec_mul`†]','[`WeakBase.Omc.all_mul`] and for recovery by functions that are themselves sets of the model [`WeakBase.Omc.rec_mul`]')]
o=''
for f,a,b in L:
    c=open(R+f).read().count(a); print(f,c); assert c==1
    o+=f'**{f}**, old (once):\n> {a}\n\nnew:\n> {b}\n\n'
if len(sys.argv)>1:
    s=open(N).read(); assert s.count('\nSUGG\n')==1; open(N,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
