"""Proposed texts (kt-order): only the two lower sides, which are proved in Lean and built. Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP-DETAILS.md',"the separations themselves are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order].",
 "the separations themselves are not carried out [hand, tested by program; not in Lean, no second reader yet; N:nt-order, N:fu-order]. In Lean is one direction for each: RCA₀ derives that Kruskal's theorem for all these terms implies that no sequence in the second system (F) descends (`fu_ft_prv`), and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`) [Lean, no second reader yet; N:kt-order]."),
('lanes/main/weak-base/EXPOSITION.md',"| KT(Σ) | a system K, longer than M_Γ [by hand and tested by program, not in Lean; no second reader yet; N:fu-order] |",
 "| KT(Σ) | a system K, longer than M_Γ [by hand and tested by program; no second reader yet; N:fu-order. In Lean: KT(Σ) implies that K without three of its members has no descending sequence, `kt_kk_prv`; N:kt-order] |"),
]
LOGTEXT="""**kt-order** (24 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:kt-order]. RCA₀ derives fuSent ⟹ "no sequence in F descends" (`Uni.fu_ft_prv`) and ktSent ⟹ "no sequence in K descends" (`Uni.kt_kk_prv`; K without the three members for the constants a₁, a₂, a₃), and M_Γ ⊂ F ⊂ K gives the implications between the well-orders. The converses are by hand only (N:fu-order)."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
