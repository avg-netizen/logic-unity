"""Proposed texts (finite-tapes-exact). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',"It gives the finite form for descents in M_Γ, `smgSent` (`flm_smg_prv`) [Lean, no second reader yet; N:finite-tapes-strength]; that `smgSent` gives it back is by hand, in Lean only with a hypothesis on the names of gamma-upper (`smg_flm_of_sys`). Open:",
 "**It is equivalent over RCA₀ to the finite form for descents in M_Γ, `smgSent`** (`flm_iff_smg`) [Lean, no second reader yet; N:finite-tapes-strength, N:finite-tapes-exact]. Open:"),
('lanes/main/weak-base/EXPOSITION.md',"RCA₀ derives from `flmArSent` the finite statement on descents in M_Γ [`flm_smg_prv`]; the way back is proved by hand only [N:finite-tapes-strength; modules `RoadWeakBaseFinGam*.lean`; no second reader yet].",
 "RCA₀ derives that `flmArSent` is equivalent to the finite statement on descents in M_Γ, `smgSent`: for every k there is n such that no sequence of n members of M_Γ descends in which the i-th has at most k + i symbols [`flm_iff_smg`; N:finite-tapes-strength, N:finite-tapes-exact; modules `RoadWeakBaseFinGam*.lean`, `RoadWeakBaseFinNmLab.lean`; no second reader yet]."),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',"the finite form for tapes implies the finite statement with h and those for descents in M_ℓ and in M_Γ; ACA₀ with induction for all formulas derives the converse neither from the one with h nor from the one for M_ℓ | `flm_fou_prv`, `flm_sep`, `flm_smg_prv`, `sml_flm` |",
 "the finite form for tapes is equivalent over RCA₀ to the finite statement on descents in M_Γ; it implies the finite statement with h and the one for M_ℓ, and ACA₀ with induction for all formulas derives neither converse | `flm_iff_smg`, `flm_fou_prv`, `flm_sep`, `sml_flm` |"),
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
