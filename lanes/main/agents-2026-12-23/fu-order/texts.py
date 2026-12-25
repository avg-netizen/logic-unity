"""Proposed texts (fu-order). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
fuSent gets no row in the table of EXPOSITION.md: it is not in the list `Unprov.principles`, to which the text under the table refers."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP-DETAILS.md',"Open: whether the principle implies the case of all these terms, or KT(Σ), in another way.",
 "Open: whether the principle implies the case of all these terms, or KT(Σ), in another way. By hand it is expected that ACA₀ with induction for all formulas derives neither, nor KT(Σ) from the case of all these terms: the three sentences are equivalent to the well-orders of three systems of the same notations, and all of the shorter one lies below one member of the longer one; the separations themselves are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order]."),
('lanes/main/weak-base/EXPOSITION.md',"| KT(Σ) | open | no | no | yes | `pi1_kt` |",
 "| KT(Σ) | a system K, longer than M_Γ [by hand and tested by program, not in Lean; no second reader yet; N:fu-order] | no | no | yes | `pi1_kt` |"),
]
LOGTEXT="""**fu-order** (24 December 2026, Claude Opus 5.6; components 5 and 8) [hand, tested by program; not in Lean, no second reader yet; N:fu-order]. Well-orders in the same notations for `fuSent` (all terms over c, g, h, k, f: system F) and for KT(Σ) (system K). All of M_Γ lies below one member of F, all of F below one member of K. So ntSent ⟹ fuSent and fuSent ⟹ KT(Σ) are expected not to be derivable in ACA₀ with induction for all formulas; this is not carried out."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
