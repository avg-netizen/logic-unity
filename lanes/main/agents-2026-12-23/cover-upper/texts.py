"""Proposed texts (cover-upper). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A='lanes/main/agents-2026-12-23/'
X='lanes/main/weak-base/EXPOSITION.md'
D=A+'day-summary/SUMMARY.md'
P=A+'cover-order/PROOF.md'
N=A+'nt-order/NOTE.md'
T=[
('ROADMAP.md',"does not derive the case from the well-order of the shorter system M_ℓ (`Gts.SepKG.full`) [Lean, no second reader yet; N:nt-order]",
 "does not derive the case from the well-order of the shorter system M_ℓ (`Gts.SepKG.full`), nor from the covering of the canonical codes (`Gts.SepKG.full_covc'`) [Lean, no second reader yet; N:nt-order, N:cover-upper]"),
('ROADMAP.md',"for the canonical codes alone the covering gives over RCA₀ the well-order of a system M_ℓ of notations (`covc_ml`) [Lean, no second reader yet; N:cover-lower]; the converse is proved [hand, tested by program; not in Lean, no second reader yet; N:cover-order];",
 "for the canonical codes alone the covering is equivalent over RCA₀ to the well-order of a system M_ℓ of notations (`covc_iff_ml`) [Lean, no second reader yet; N:cover-lower, N:cover-upper];"),
('ROADMAP-DETAILS.md',"The converse mlSent ⟹ covcSent, so that the two are equivalent over RCA₀, is by hand [hand, tested by program; not in Lean, no second reader yet; N:cover-order].",
 "RCA₀ derives the converse mlSent ⟹ covcSent too (`ml_covc`), so the two are equivalent over RCA₀ (`covc_iff_ml`) [Lean, no second reader yet; N:cover-upper]."),
('ROADMAP-DETAILS.md',"For the converse covcSent ⟹ ntSent one hypothesis is left: if RCA₀ derives mlSent ⟹ covcSent, then ACA₀ with induction for all formulas does not derive covcSent ⟹ ntSent (`Gts.SepKG.full_covc`) [Lean with this hypothesis; the hypothesis is by hand, as said above].",
 "So the converse covcSent ⟹ ntSent is not derivable in ACA₀ with induction for all formulas either, nor is covcSent ⟹ mgSent, nor the step from covcSent to the covering of all recognized tapes or to KT(Σ) (`Gts.SepKG.full_covc'`) [Lean, no hypothesis; no second reader yet; N:cover-upper]."),
(X,"| Covering for canonical tapes | a system M_ℓ, longer than M [covering ⟹ well-order in Lean, N:cover-lower; the converse by hand and tested by program, not in Lean, N:cover-order] | no | no | yes | `covc_ml`: a lower bound |",
 "| Covering for canonical tapes | a system M_ℓ, longer than M [no second reader yet; N:cover-lower, N:cover-upper] | no | no | yes | `covc_iff_ml` |"),
(X,"ACA₀ with induction for all formulas does not derive this covering from the well-order of M_ℓ [`Gts.SepKG.full`]",
 "ACA₀ with induction for all formulas does not derive this covering from the well-order of M_ℓ, nor from the covering for canonical tapes [`Gts.SepKG.full`, `Gts.SepKG.full_covc'`]"),
(X,"RCA₀ derives from it the well-order of a somewhat longer system of notations [`covc_ml` in `RoadWeakBaseCovLowMap.lean`; no second reader yet]. The converse, and so the equivalence, is proved by hand and tested by program [N:cover-order; not in Lean, no second reader yet].",
 "RCA₀ derives that the covering of the canonical tapes is equivalent to the well-order of a somewhat longer system of notations [`covc_iff_ml` in `RoadWeakBaseCovUpEndFin.lean`; no second reader yet]. ACA₀ with induction for all formulas derives neither the covering of all recognized tapes nor KT(Σ) from it [`Gts.SepKG.full_covc'` in `RoadWeakBaseCovUpEndSep.lean`; no second reader yet]."),
(D,"**State of this page: 24 December, 21:23.**","**State of this page: 24 December, 21:23; what concerns the covering of the canonical codes: 22:18.**"),
(D,"Four pieces of work are unfinished (list at the end of the next section).","Three pieces of work are unfinished (list at the end of the next section); a fourth, `cover-upper`, was finished at 22:17."),
(D,"| covering of the canonical codes | M_ℓ | Lean (`covc_ml`) | by hand; in Lean but for one lemma, see below | Lean (`Gts.SepHG.full`) |",
 "| covering of the canonical codes | M_ℓ | Lean (`covc_ml`) | Lean (`ml_covc`) | Lean (`Gts.SepHG.full`) |"),
(D,"| covering of all recognized tapes | M_Γ | Lean (`nt_mg`) | by hand | from the well-order of M_ℓ: Lean (`Gts.SepKG.full`); from the covering: as soon as the ⟸ above is in Lean |",
 "| covering of all recognized tapes | M_Γ | Lean (`nt_mg`) | by hand | Lean (`Gts.SepKG.full_covc'`) |"),
(D,"| `cover-upper` | The ⟸ of the third row in point 7, in Lean | In Lean: the terms and tapes behind it, the names with boxes and Lemma 5, that a quotient of a set of labels is smaller and loses nothing (`quo_lt`, `quo_keep`), and that the values are in M_ℓ (`ml_V`). Written, not checked: the first name, and the rest of Lemma 6 (each step makes the name smaller), which is the only hypothesis left |\n",""),
(D,"| | nor the covering of all recognized tapes from the well-order of M_ℓ | `Gts.SepKG.full` | ours | no | none |",
 "| | nor the covering of all recognized tapes from the well-order of M_ℓ, or from the covering of the canonical codes | `Gts.SepKG.full`, `Gts.SepKG.full_covc'` | ours | no | none |"),
(D,"| | covering of the canonical codes → well-order of M_ℓ; covering of all recognized tapes → well-order of M_Γ | `Uni.covc_ml`, `Uni.nt_mg` | ours | no | none |",
 "| | covering of the canonical codes ↔ well-order of M_ℓ | `Uni.covc_iff_ml` | ours | no | none |\n| | covering of all recognized tapes → well-order of M_Γ | `Uni.nt_mg` | ours | no | none |"),
(P,"[by hand; tested by program: `scratch/lowmap.py`, `parse.py`, `labrank.py`, `upper.py`; not in Lean]",
 "[the claim is in Lean since 22:17, no second reader yet; this text: by hand; tested by program: `scratch/lowmap.py`, `parse.py`, `labrank.py`, `upper.py`]"),
(P,"⟺ no sequence in the system M_ℓ of section 1 descends.\n",
 "⟺ no sequence in the system M_ℓ of section 1 descends.\n\n**In Lean:** `Uni.covc_iff_ml` (`RoadWeakBaseCovUpEndFin`), that is, RCA₀ derives covcSent ⟺ mlSent. Sections 2 to 4 (`Uni.ml_covc`): `../cover-upper/NOTE.md` and `NOTE-terms.md`; sections 5 and 6 (`Uni.covc_ml`): `../cover-lower/NOTE.md`. The Lean proof differs from this text in some definitions; those notes say where.\n"),
(P,"- Nothing on `ntSent` beyond ntSent ⟹ covcSent.",
 "- Nothing on `ntSent` beyond ntSent ⟹ covcSent. (The converse is not derivable in ACA₀ with induction for all formulas: `Gts.SepKG.full_covc'` [Lean, no second reader yet].)"),
(A+'handover/LEAN-QUEUE.md',"""1. **mlSent ⟹ covcSent** (`cover-upper/NOTE.md`, section 4; claim `cover-upper`). It settles the strength of covcSent and removes the hypothesis of `Gts.SepKG.full_covc`.
   - Build `RoadWeakBaseCovUpBoxMl`, `RoadWeakBaseCovUpSys` (committed, checked, not built) and `scratch-end/RoadWeakBaseCovUpEndHit` (checked).
   - Check and repair the drafts: `drafts/RoadWeakBaseCovUpBoxTop`, `scratch-end/RoadWeakBaseCovUpEndK2` (Lemma 6, kind 2, and the induction), `drafts/RoadWeakBaseCovUpSys`, `scratch-end/RoadWeakBaseCovUpEndFin` (`Uni.ml_covc`). Print the axioms.
""","""1. **mlSent ⟹ covcSent: done**, 24 December, 22:17 (d0c168f; claim `cover-upper`). `Uni.ml_covc`, `Uni.covc_iff_ml`, `Gts.SepKG.full_covc'` are built on the main machine; axioms propext, Classical.choice, Quot.sound.
"""),
(N,"For `covcSent` in place of `mlSent` one hypothesis is left (`Gts.SepKG.full_covc`).","The same holds for `covcSent` in place of `mlSent` (`Gts.SepKG.full_covc'`) [Lean, no hypothesis; N:cover-upper]."),
(N,"1. **covcSent ⟹ ntSent: shown not derivable only under a hypothesis.** `full_covc` needs that RCA₀ derives mlSent ⟹ covcSent. This is by hand (N:cover-order); Lean is in work (`cover-upper`). With it, `full_covc` gives the result without further work.",
 "1. **covcSent ⟹ ntSent: settled since.** `full_covc` needs that RCA₀ derives mlSent ⟹ covcSent. This is in Lean since 24 December, 22:17 (`Uni.ml_covc`, N:cover-upper); `full_covc'` has no hypothesis."),
(N,"| The same as `full` from covcSent, if RCA₀ derives mlSent ⟹ covcSent: `Gts.SepKG.full_covc` | Lean, with this hypothesis |",
 "| The same as `full` from covcSent: `Gts.SepKG.full_covc'` | Lean, no hypothesis |"),
(N,"| mlSent ⟹ covcSent; mgSent ⟹ ntSent | by hand, not in Lean | N:cover-order; `PROOF.md` |",
 "| mlSent ⟹ covcSent | Lean | `Uni.ml_covc` (N:cover-upper) |\n| mgSent ⟹ ntSent | by hand, not in Lean | `PROOF.md` |"),
(N,"| covcSent ⟹ any of these five | the same, if RCA₀ derives mlSent ⟹ covcSent | `Gts.SepKG.full_covc` |",
 "| covcSent ⟹ any of these five | the same | `Gts.SepKG.full_covc'` |"),
(N,"1. When `cover-upper` is done: put its theorem for the hypothesis of `full_covc`.","1. Done: `full_covc'` (`RoadWeakBaseCovUpEndSep`) is `full_covc` without its hypothesis."),
(A+'nt-order/PROOF.md',"[⟹ Lean `covc_ml`; ⟸ by hand]","[Lean `covc_iff_ml`]"),
(A+'nt-order/PROOF.md',"(b) if RCA₀ derives mlSent ⟹ covcSent, that system does not derive covcSent ⟹ ntSent [Lean `Gts.SepKG.full_covc`]; the hypothesis is by hand (CO).",
 "(b) that system does not derive covcSent ⟹ ntSent either [Lean `Gts.SepKG.full_covc'`]."),
(A+'cover-lower/NOTE.md',"is not proved here. It is by hand only, so the equivalence is too.","is not proved here. It is in Lean since 24 December, 22:17: `Uni.ml_covc`, and `Uni.covc_iff_ml` for the equivalence (N:cover-upper)."),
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
