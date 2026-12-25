"""Proposed texts (finite-tapes-strength). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',"do not derive the converse implication (`flm_sep`, `flm_sep_pa`) [Lean, no second reader yet; N:finite-tapes-h]. Open: one sentence for all θ together |",
 "do not derive the converse implication (`flm_sep`, `flm_sep_pa`) [Lean, no second reader yet; N:finite-tapes-h]. It is also above the finite form for descents in M_ℓ, `smlSent`: RCA₀ derives `smlSent` from it, and neither of the two systems derives the converse implication (`sml_flm`, `sml_flm_pa`). It gives the finite form for descents in M_Γ, `smgSent` (`flm_smg_prv`) [Lean, no second reader yet; N:finite-tapes-strength]; that `smgSent` gives it back is by hand, in Lean only with a hypothesis on the names of gamma-upper (`smg_flm_of_sys`). Open: one sentence for all θ together |"),
('lanes/main/weak-base/EXPOSITION.md',"through the finite statement on descents in M_ℓ [`tmo_fou`, `sml_tc_prv`, `flm_sml_prv`].",
 "through the finite statement on descents in M_ℓ [`tmo_fou`, `sml_tc_prv`, `flm_sml_prv`]. This finite statement on M_ℓ, `smlSent`, does not give `flmArSent` back: ACA₀ with induction for all formulas and Peano arithmetic do not derive that implication, and in the first system it does not even follow from the infinite statement for M_ℓ or from the covering of the canonical codes [`sml_flm`, `sml_flm_pa`, `sml_flm_inf`]. The system that belongs to `flmArSent` is M_Γ, as for the infinite form: RCA₀ derives from `flmArSent` the finite statement on descents in M_Γ [`flm_smg_prv`]; the way back is proved by hand only [N:finite-tapes-strength; modules `RoadWeakBaseFinGam*.lean`; no second reader yet]."),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',"the finite form for tapes implies the finite statement with h; ACA₀ with induction for all formulas does not derive the converse | `flm_fou_prv`, `flm_sep` |",
 "the finite form for tapes implies the finite statement with h and those for descents in M_ℓ and in M_Γ; ACA₀ with induction for all formulas derives the converse neither from the one with h nor from the one for M_ℓ | `flm_fou_prv`, `flm_sep`, `flm_smg_prv`, `sml_flm` |"),
]
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
