"""corr.py: suggested texts of any-base; checks that each old text occurs once and writes them into NOTE.md at the mark SUGG"""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
N=R+'lanes/main/agents-2026-12-23/any-base/NOTE.md'
P='`lanes/main/agents-2026-12-23/any-base/'
L=[('ROADMAP.md','with instructions [hand, not read by anyone yet, N:finite-paper].',
 'with instructions [hand, not read by anyone yet, N:finite-paper]. The same holds over every base step whose first row begins with 3 and whose number of rows is constant and not 0: the order of the tapes is the order of the values and does not depend on the step [hand; Lean in every model of RCA₀ with one more condition on the step, `Bas.tp_wo`, `Bas.change`; no second reader, N:any-base].'),
('ROADMAP-DETAILS.md','**Toward a proof in Lean** (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`):',
 '**For every base step, 24 December** ('+P+'PROOF.md`, `NOTE.md`): let T(j) be any rows whose number is ≥ 1 and the same for all places j, with a first row (3,…); every `Segment T` of the library is of this kind. Then each legal source has a canonical tape over T, two sources have the same tape iff their values are equivalent, the tapes are linearly ordered by the values, with KT(Σ) they are a well-order, and the orders over any two such T are isomorphic [hand, no second reader]. In Lean, in every model of RCA₀, for steps that also have no row (0,·,·,3,…): `Bas.unique_reading`, `Bas.prt_iff`, `Bas.tp_lin`, `Bas.tp_wo` (no sequence of the model descends), `Bas.change`, `Bas.carry` [Lean, `RoadWeakBaseBas*`, no second reader]. Not in Lean: the parser over T, so the canonical tapes over T are a class there and not a set of the model.\n\n**Toward a proof in Lean** (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`):'),
('lanes/main/mixed/EXPOSITION.md','For the simplest base there is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal\'s theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀ (section 5).',
 'There is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal\'s theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀; first for the simplest base (section 5), then for every base *(the general case by hand; in Lean, `WeakBase.Bas.tp_wo`†, with one more condition on the base; '+P+'NOTE.md`)*.')]
o=''
for f,a,b in L:
    c=open(R+f).read().count(a); print(f,c); assert c==1
    q=lambda s:'\n'.join('> '+x if x else '>' for x in s.split('\n'))
    o+=f'**{f}**, old (once):\n{q(a)}\n\nnew:\n{q(b)}\n\n'
if len(sys.argv)>1:
    s=open(N).read(); assert s.count('\nSUGG\n')==1; open(N,'w').write(s.replace('\nSUGG\n','\n'+o.rstrip()+'\n'))
