"""corr.py: suggested texts of any-base-2; checks that each old text occurs once; with an argument writes them into NOTE.md at the mark SUGG"""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
N=R+'lanes/main/agents-2026-12-23/any-base-2/NOTE.md'
L=[('ROADMAP.md','[hand; Lean in every model of RCA₀ with one more condition on the step, `Bas.tp_wo`, `Bas.change`; second reader without an error, N:any-base, N:audit-combined-16]',
 '[hand, second reader without an error, N:any-base, N:audit-combined-16; Lean in every model of RCA₀, `Bat.tp_WO`, `Bat.change`, and as one sentence with the step as a set variable, derivable in RCA₀ from KT(Σ), `kt_stpWO_prv`; the Lean statements have no second reader, N:any-base-2]'),
('ROADMAP-DETAILS.md','Not in Lean: the parser over T, so the canonical tapes over T are a class there and not a set of the model.',
 'The modules `RoadWeakBaseBat*` do the same without the condition on rows (0,·,·,3,…), so for every T as above: `Bat.nb_all` (B.2 and B.3 of the paper proof), `Bat.unique_reading`, `Bat.change`. There the canonical tapes over T are a set of the model, a linear order, and with KT(Σ) a well-order (`Bat.tp_set`, `Bat.tp_Lin`, `Bat.tp_WO`), because the source of a tape U is bounded by a function of the length of U (`Bat.can_le`). With T as a set variable these are single sentences: RCA₀ derives "for every base step the canonical tapes are a linear order" (`stpLin_prv`), the same with "well-order" from KT(Σ) (`kt_stpWO_prv`), unique reading (`stpUni_prv`), and that the order does not depend on the step (`stpChg_prv`). On ℕ each `Segment T` of the library gives such a step, with the tapes `emitTape (T 5) p` (`Bat.Lib.prt_stB`, `Bat.Lib.seg_can`) [Lean, no second reader; `lanes/main/agents-2026-12-23/any-base-2/NOTE.md`]. Not in Lean: the parser of the paper proof over T; the reader there searches below the bound. Open: whether the condition "the first row begins with 3" is needed.'),
('lanes/main/mixed/EXPOSITION.md','In Lean, in every model of RCA₀ [`Bas.tp_lin`, `Bas.tp_wo`, `Bas.change`], there is one more condition: no row of a base step has the form (0,·,·,3,…). And there the canonical tapes over such a base are a class given by "there is a term", not yet a set of the model, since the parser over other bases is not done.',
 'It is also in Lean, in every model of RCA₀: over every base the canonical tapes are a set of the model and a linear order, and KT(Σ) makes them a well-order [`Bat.tp_Lin`†, `Bat.tp_WO`†, `Bat.change`†]. "For every base" is one sentence there, with the base as a set variable, and RCA₀ derives it from KT(Σ) [`Uni.kt_stpWO_prv`†]. The two conditions on a base are that the number of its rows is constant and not 0, and that its first row begins with 3; every base of the library has both.')]
o=''
for f,a,b in L:
    c=open(R+f).read().count(a); print(f,c); assert c==1
    q=lambda s:'\n'.join('> '+x if x else '>' for x in s.split('\n'))
    o+=f'**{f}**, old (once):\n{q(a)}\n\nnew:\n{q(b)}\n\n'
if len(sys.argv)>1:
    s=open(N).read(); assert s.count('\nSUGG\n')==1; open(N,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
