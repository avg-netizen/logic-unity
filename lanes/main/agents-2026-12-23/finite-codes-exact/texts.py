"""Proposed texts (finite-codes-exact). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
E='lanes/main/weak-base/EXPOSITION.md'
END="[Modules `RoadWeakBaseFinSep*.lean`; N:finite-separation; no second reader yet.]"
LADDER=END+"""

**The finite ladder.** Between the terms with h and all recognized tapes stands a third statement: *for every k there is n such that among any n canonical tapes, the i-th with at most k + i rows, an earlier one is covered by a later one.* RCA₀ derives that it is equivalent to the finite statement on descents in M_ℓ, `smlSent` [`FinCod.flc_iff_sml`]. This gives four finite statements beside four infinite ones:

| | Infinite sequences | Finite form |
|---|---|---|
| 1. Terms over c, g, f | `gfSent` | `ftmSent` |
| 2. Terms over c, g, h, f | `foSent` | `fouSent` |
| 3. Canonical tapes | `covcSent` | `flcArSent` |
| 4. All recognized tapes | `covSent` | `flmArSent` |

In both columns RCA₀ derives each row from the next one, and ACA₀ with induction for all formulas does not derive a row from the one before; for the finite column the same holds for Peano arithmetic [`FinCod.ladder`, `FinCod.ladder_pa`]. The separations of the finite statements do not follow from those of the infinite ones: the assumption is weaker, but so is the conclusion. More is proved, and it contains both: ACA₀ with this induction does not derive a finite statement even from the infinite statement one row before [`FinSep.infinite_sep`, `FinCod.fou_flc_inf`, `sml_flm_inf`].

In plain words: a list that grows slowly cannot avoid a good pair for ever, and the length at which it must fail depends only on k. For one fixed k and n this can be checked by going through finitely many lists; what needs strong axioms is that such an n exists for every k. RCA₀ derives that each of the four finite statements is equivalent to a sentence "for every k there is w with θ(k, w)", θ with bounded quantifiers only [`FinCod.ftm_pi2_prv`, `fou_pi2_prv`, `flc_pi2_prv`, `Pit.flm_pi2_prv`]. For the case of all terms over c, g, h, k, f and for KT(Σ) no finite form has been treated. [Modules `RoadWeakBaseFinCod*.lean`; N:finite-codes-exact; no second reader yet.]"""
T=[
('ROADMAP.md',"(`flm_iff_smg`) [Lean, no second reader yet; N:finite-tapes-strength, N:finite-tapes-exact]. Open:",
 "(`flm_iff_smg`) [Lean, no second reader yet; N:finite-tapes-strength, N:finite-tapes-exact]. **The finite form for the canonical codes, `flcArSent`, is equivalent over RCA₀ to `smlSent`** (`flc_iff_sml`); it lies strictly between the form with h and the one for all recognized tapes, for ACA₀ with induction for all formulas and for Peano arithmetic (`FinCod.ladder`, `ladder_pa`) [Lean, no second reader yet; N:finite-codes-exact]. Open: finite forms for the case of all terms over c, g, h, k, f and for KT(Σ);"),
('ROADMAP.md',"from terms to tapes: open.","from terms to tapes: not derivable in ACA₀ with induction for all formulas (`tape_sep`) [Lean, no second reader yet; N:finite-tapes-h]."),
(E,"Whether the form for terms implies the one for tapes is open.","ACA₀ with induction for all formulas does not derive that the form for terms implies the one for tapes [`tape_sep`; see the next paragraph]."),
(E,END,LADDER),
('lanes/main/agents-2026-12-23/day-summary/SUMMARY.md',"| `flm_iff_smg`, `flm_fou_prv`, `flm_sep`, `sml_flm` | ours | no | none |",
 "| `flm_iff_smg`, `flm_fou_prv`, `flm_sep`, `sml_flm` | ours | no | none |\n| | the finite form for canonical codes is equivalent over RCA₀ to the finite statement on descents in M_ℓ; four finite forms in a row, none derivable from the one before in ACA₀ with induction for all formulas | `FinCod.flc_iff_sml`, `FinCod.ladder` | ours | no | none |"),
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
