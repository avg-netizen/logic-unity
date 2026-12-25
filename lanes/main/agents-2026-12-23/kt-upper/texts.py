"""Proposed texts (kt-upper, both parts). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP.md',
 "nor does it derive the case of all these terms from that covering (`Gts.OrdAG.full_cov'`) [Lean, no second reader yet; N:gamma-upper];",
 "nor does it derive the case of all these terms from that covering (`Gts.OrdAG.full_cov'`) [Lean, no second reader yet; N:gamma-upper]; KT(Σ) is equivalent over RCA₀ to the well-order of a system K⁺ (`kt_iff_kp`), and does not follow in ACA₀ with induction for all formulas from that of K, which is K⁺ without three of its members (`Gts.OrdCG.full`) [Lean, no second reader yet; N:kt-upper];"),
('ROADMAP-DETAILS.md',
 'and that KT(Σ) implies the same for the third system (K) without three of its members (`kt_kk_prv`); the converse for K is by hand.',
 'and that KT(Σ) is equivalent to the same for the third system, K⁺ (`kt_iff_kp`; the directions: `kt_kp_prv`, `kp_kt_prv`) [Lean, no second reader yet; N:kt-upper]. K is K⁺ without its three members of stage 4; all of K lies below the first of these (`Ktp.kk_w0`), and ACA₀ with induction for all formulas derives neither the well-order of K⁺ nor KT(Σ) from the well-order of K (`Gts.OrdCG.full`), so the three cannot all be left out; whether each is needed is not known [Lean, no second reader yet; N:kt-upper].'),
('lanes/main/weak-base/EXPOSITION.md',
 'a system K, longer than M_Γ [by hand and tested by program; no second reader yet; N:fu-order. In Lean: KT(Σ) implies that K without three of its members has no descending sequence, `kt_kk_prv`; N:kt-order].',
 'a system K⁺, longer than M_Γ: KT(Σ) is equivalent over RCA₀ to "no sequence in K⁺ descends" [`kt_iff_kp`; no second reader yet; N:kt-upper]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of K, which is K⁺ without its three members of stage 4 [`Gts.OrdCG.full`; no second reader yet; N:kt-upper].'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 "| Kruskal's theorem for Σ, the hypothesis of the finite proof | K | Lean (`kt_kk_prv`) | by hand | Lean (`Gts.OrdBG.full_fu`) |",
 "| Kruskal's theorem for Σ, the hypothesis of the finite proof | K⁺ | Lean (`kt_kp_prv`) | Lean (`kp_kt_prv`) | Lean (`Gts.OrdBG.full_fu`) |"),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'In the last row the Lean results are about K without three of its members.',
 'K⁺ is K with three further members, and all of K lies below the first of them (`Ktp.kk_w0`) [Lean]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of K (`Gts.OrdCG.full`) [Lean], so the three cannot all be left out; whether each is needed is not known.'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 'N:fu-order, N:kt-order, N:fu-upper.\n',
 'N:fu-order, N:kt-order, N:fu-upper, N:kt-upper.\n'),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',
 '| | case of all terms over c, g, h, k, f ↔ well-order of F; KT(Σ) → well-order of K without three members | `Uni.fu_iff_ft`, `Uni.kt_kk_prv` | ours | no | none |',
 '| | nor KT(Σ), nor the well-order of K⁺, from the well-order of K | `Gts.OrdCG.full` | ours | no | none |\n| | case of all terms over c, g, h, k, f ↔ well-order of F; KT(Σ) ↔ well-order of K⁺ | `Uni.fu_iff_ft`, `Uni.kt_iff_kp` | ours | no | none |'),
]
LOGTEXT='**kt-upper** (25 December 2026, two Claude agents, Opus 5.6; component 8) [Lean, no second reader yet; N:kt-upper]. RCA₀ derives that KT(Σ) is equivalent to "no sequence in K⁺ descends" (`Uni.kt_iff_kp`; the directions `kt_kp_prv`, `kp_kt_prv`). K⁺ is the system K of `kt-order` with three further members w₀, w₁, w₂ of stage 4. A longer system than K is needed: all of K lies below w₀ (`Ktp.kk_w0`), and ACA₀ with induction for all formulas derives neither the well-order of K⁺ nor KT(Σ) from the well-order of K (`Gts.OrdCG.full`). With this, each row of the ladder in point 7 of the summary has both directions in Lean over RCA₀. Modules `RoadWeakBaseKtUpLow`, `KtUpName`, `KtUpVal`, `KtUpSen`, `KtUpC*`. Not known: whether all three members are needed.'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)
