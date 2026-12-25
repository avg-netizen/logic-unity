"""Proposed texts (nt-order): the well-order of ntSent, and the separation from the well-order of M_l. To be applied only when RoadWeakBaseSepKEnd is in the official build.
Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
When cover-upper is done (RCA0 derives mlSent => covcSent), the hypothesis in text 2 falls away: `Gts.SepKG.full_covc` with that theorem."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'
T=[
('ROADMAP.md',"done for all recognized tapes (`cov_nt_prv`); for the canonical codes alone",
 "done for all recognized tapes (`cov_nt_prv`); this case gives over RCA₀ the well-order of a system M_Γ (`nt_mg`), and ACA₀ with induction for all formulas does not derive the case from the well-order of the shorter system M_ℓ (`Gts.SepKG.full`) [Lean, no second reader yet; N:nt-order]; for the canonical codes alone"),
('ROADMAP-DETAILS.md',"The converse covcSent ⟹ ntSent is open.",
 "For ntSent there is a longer system: RCA₀ derives ntSent ⟹ mgSent, \"no sequence in M_Γ descends\" (`nt_mg`), and mgSent ⟹ mlSent (`mg_ml_prv`). M_Γ is M_ℓ with Γ = ⟨0; G([]), 0; []⟩, the expression that stands for Γ₀, in place of ℓ [Lean, no second reader yet; N:nt-order]. The converse mgSent ⟹ ntSent is by hand [hand, tested by program; not in Lean, no second reader yet; N:nt-order]. ACA₀ with induction for all formulas does not derive mlSent ⟹ ntSent, nor from mlSent the covering of all recognized tapes or KT(Σ) (`Gts.SepKG.full`): with transfinite induction along M_ℓ, for all formulas, it derives mlSent and not mgSent (`Gts.SepKG.tml_mg`) [Lean, no hypothesis; no second reader yet; N:nt-order]. For the converse covcSent ⟹ ntSent one hypothesis is left: if RCA₀ derives mlSent ⟹ covcSent, then ACA₀ with induction for all formulas does not derive covcSent ⟹ ntSent (`Gts.SepKG.full_covc`) [Lean with this hypothesis; the hypothesis is by hand, as said above]."),
(X,"| Covering for recognized tapes; Kruskal's theorem for a class of terms over c, g, h, k, f | open | no | no | yes | `cov_nt_prv` |",
 "| Covering for recognized tapes; Kruskal's theorem for a class of terms over c, g, h, k, f | a system M_Γ, longer than M_ℓ [covering ⟹ well-order in Lean; the converse by hand and tested by program, not in Lean; no second reader yet; N:nt-order]. ACA₀ with induction for all formulas does not derive this covering from the well-order of M_ℓ [`Gts.SepKG.full`] | no | no | yes | `cov_nt_prv`; `nt_mg`: a lower bound |"),
]
LOGTEXT="""**The covering of all recognized tapes is stronger than the well-order of M_ℓ.** RCA₀ derives from it (as `ntSent`) that no sequence descends in M_Γ, which is M_ℓ with Γ₀ in place of φ(ω,0) at stage 2 (`Uni.nt_mg`). ACA₀ with induction for all formulas does not derive it from the well-order of M_ℓ (`Gts.SepKG.full`). For the covering of the canonical codes in place of that well-order one hypothesis is left, mlSent ⟹ covcSent, which is by hand (`Gts.SepKG.full_covc`). Lean, no second reader. N:nt-order."""
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
