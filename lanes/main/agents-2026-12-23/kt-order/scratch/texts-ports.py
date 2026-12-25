"""Proposed texts (kt-order, the two separations). To be used as ../texts.py ONLY when RoadWeakBaseKtOrdAEnd and RoadWeakBaseKtOrdBEnd have built. Default: checks that each old text occurs exactly once and is not entered yet. --show prints. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP-DETAILS.md',"and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`) [Lean, no second reader yet; N:kt-order].",
 " From the well-orders, not from the sentences: ACA₀ with induction for all formulas does not derive the case of all these terms from the well-order of the first system M_Γ (`Gts.OrdAG.full`), and does not derive KT(Σ) from the well-order of F (`Gts.OrdBG.full`) [Lean, no second reader yet; N:kt-order]. The same from the sentences themselves needs the converses, that the well-orders imply them; these are by hand."),
('lanes/main/weak-base/EXPOSITION.md',"In Lean: KT(Σ) implies that K without three of its members has no descending sequence, `kt_kk_prv`; N:kt-order]",
 ". ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of F, a system between M_Γ and K [`Gts.OrdBG.full`]"),
]
LOGTEXT="""**kt-order, the separations** (24 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:kt-order]. **From the well-orders:** ACA₀ with induction for all formulas derives from the well-order of M_Γ neither the well-order of F nor `fuSent` nor KT(Σ) (`Gts.OrdAG.full`), and from the well-order of F neither that of K (without three members) nor KT(Σ) (`Gts.OrdBG.full`). **From the sentences** this is not proved: ntSent ⟹ fuSent and fuSent ⟹ KT(Σ) would need that the well-orders of M_Γ and F imply `ntSent` and `fuSent`, which is by hand only (N:nt-order, N:fu-order)."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1 or b in t: bad+=1; print('NOT ONCE OR ENTERED',f,t.count(a),b in t,a[:70])
    B[f]=t.replace(a,a+b)
    if '--show' in sys.argv: print(f,'\n AFTER',a,'\n ADD',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
