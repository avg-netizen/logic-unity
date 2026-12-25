"""Proposed texts (finite-tapes-h): the second direction. Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',"Open: one sentence for all θ together; whether the form with h gives the one for tapes (RCA₀ derives the converse, `flm_fou_prv` [Lean, no second reader yet; N:finite-tapes-h]) |",
 "**The finite form for all recognized tapes is stronger again:** RCA₀ derives the form with h from it (`flm_fou_prv`), and ACA₀ with induction for all formulas and Peano arithmetic do not derive the converse implication (`flm_sep`, `flm_sep_pa`) [Lean, no second reader yet; N:finite-tapes-h]. Open: one sentence for all θ together |"),
('lanes/main/weak-base/EXPOSITION.md',"Whether the form with h implies the one for tapes is open.",
 "Nor does it derive `flmArSent` from the form with h, and neither does Peano arithmetic [`flm_sep`, `flm_sep_pa`]; in ACA₀ with this induction it does not even follow from Kruskal's theorem for the terms with h on infinite sequences [`flm_sep_inf`]. The reason is the same, with transfinite induction along the longer system M: that system derives the form with h, and RCA₀ derives from `flmArSent` that it has no contradiction in its coded form, through the finite statement on descents in M_ℓ [`tmo_fou`, `sml_tc_prv`, `flm_sml_prv`]."),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',"the finite form for tapes implies the finite statement with h; that the converse is not derivable is only an unchecked draft | `flm_fou_prv`, `tape_sep` |",
 "the finite form for tapes implies the finite statement with h; ACA₀ with induction for all formulas does not derive the converse | `flm_fou_prv`, `flm_sep` |"),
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
