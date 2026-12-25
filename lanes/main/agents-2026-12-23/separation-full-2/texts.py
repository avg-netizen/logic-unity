"""Proposed texts (separation-full-2, second separation for ACA0 with induction for all formulas). To be applied only when RoadWeakBaseSepHSep is in the official build.
Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
X='lanes/main/weak-base/EXPOSITION.md'; K='lanes/main/agents-2026-12-23/kruskal-text/TEXT.md'
T=[
('ROADMAP.md',"[Lean, no hypothesis left; no second reader yet; N:cover-order, N:separation-cover], for ACA₀ with induction for all formulas not shown;",
 "[Lean, no hypothesis left; no second reader yet; N:cover-order, N:separation-cover]; the same holds for ACA₀ with induction for all formulas (`Gts.SepHG.full`), as does the separation of `foSent` from `gfSent` (`Gts.SepFG.full`) [Lean, no second reader yet; N:separation-full, N:separation-full-2];"),
('ROADMAP-DETAILS.md',"[Lean; no second reader yet; N:cover-order, N:separation-cover]. For ACA₀ with induction for all formulas this is not shown.",
 "[Lean; no second reader yet; N:cover-order, N:separation-cover]. **ACA₀ with induction for all formulas** derives none of these nine implications either (`Gts.SepHG.full`): with transfinite induction along the system M, for all formulas, it derives moSent, foSent and swSent, and not mlSent, \"no sequence in M_ℓ descends\" (`Gts.SepHG.tmo_ml`), which RCA₀ derives from covcSent (`covc_ml`) [Lean; no second reader yet; N:separation-full-2]."),
(X,"no theorem is quoted; no second reader yet]. For ACA₀ with induction for all formulas this is not shown.",
 "no theorem is quoted; no second reader yet]. The same holds for ACA₀ with induction for all formulas [`Gts.SepHG.full` in `RoadWeakBaseSepHSep.lean`; no second reader yet]."),
(K,"five theorems of the table rest in part on modules that the project ascribes to other language models: `Ftm.ftm_nat` (truth of (F)) and `SepG.sep` (the separation) on one such module,",
 "eight theorems of the table rest in part on modules that the project ascribes to other language models: `Ftm.ftm_nat` (truth of (F)), `SepG.sep` (the separation) and `Gts.SepFG.full`, `Gts.SepFG.tco_mo`, `Gts.SepFG.tco_con` (the same with full induction) on one such module,"),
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
