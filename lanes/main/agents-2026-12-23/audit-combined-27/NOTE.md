# audit-combined-27: second reading of `cover-bases` (`RoadWeakBaseCvb{Tree,Cov,Sen}`, `RoadMixedRecogCan`)

24 December 2026, Claude (Opus 5.6), subagent; not the author of the modules. Read: commit 908b221. The definition of a base step (`Bat.Base`, `IsStp`) is taken as it stands.

## Errors, weak points, missing

1. **No error in the modules.**
2. One wrong number in `cover-bases/NOTE.md`, point 8: the pair of tapes has 62 and 120 rows; 49 and 87 are the *kept* rows (`scratch/Can.log`). Corrected by the author in 0707dd3.
3. **That covering over a base is defined by sources is not said on either page.** The RCA₀ page has the row on covering "for every base of the model" but defines covering only for the simplest base (by the trees of the sources); its footnote defines the tapes and the order over a base, not covering. The Mixed page does not speak of covering over other bases at all, so nothing is wrong there. `ROADMAP-DETAILS.md` says it. Texts below.
4. "Tape" means in that row the tape of any legal source, canonical or not (`Rc S`). The other rows on bases speak of canonical tapes. This should be said too; same text.
5. The statement "no sequence of tapes of legal sources over S descends" (`Rc S`, `rLt S`) is not in the library; it is two lines, see below. The library has it for canonical tapes (`Bat.tp_WO`) and for sources (`no_descent_src`).

## The definitions

* `tap S p`: the stem and the rows `Bat.RR S 0 p` of p itself; `prt S p = tap S (can p)`. `Rc S U`: U is `tap S p` for a legal p. No condition that p is canonical.
* `Cvr S U V`: *some* legal p, q have the tapes U, V, and the tree `ts p` embeds in `ts q`. "Some" is harmless by `cvr_tap` (from `tree_rows`). A number that is no such tape is covered by none and covers none [Lean, scratch].
* `rLt S U V`: some legal p, q have these tapes, and p is before q in value. Here "some" is harmless by `Bat.unique_reading` (`rLt_tap`). Irreflexive [Lean, scratch]; on canonical tapes `tLt S` (`rLt_tp`).
* `dTwoX e`: the formula "there are p, q, legal, with the tapes `v 0`, `v 1` over the set variable X, and E p q". Its type states this meaning, with p at `v 0` and q at `v 1`, not exchanged. `dCvrX`, `drLtX` are its two cases, with the relations `Emb (ts p) (ts q)` and `sLt p q`.
* `Df.goodX p e`: "for each set G that is a function with values in {x | P X x} there are i < j with E X (G i) (G j)"; the type states `GoodPairs`, and the step from `vl G n` to `val n` is proved.
* The five `tru_…`: each sentence is true in a model iff the statement holds for *every* `S : Base 𝔐`; `st_onto` gives a set X for each S. Compared with the theorems of `CvbTree`, `CvbCov`: the same statements. `stpClashSent` has both halves (`rLt`; `tLt` on canonical tapes).

## The statements

`rows_both` is one induction on p, for all q and levels k at once. The cases: rows F (`ts_fac`, `fac_ts`), two raises, a raise against a move (excluded by `low`), two moves (`rows_mov`, then `sA_eq` for the trees and `wr_congr` for the rows over S′). I followed each case. `cvr_change` and `good_change` use neither KT(Σ) nor the order. `cvr_clash` has no hypothesis but `Cvr S U V`. `cvr_good` has KT(Σ). `good_iff` turns a sequence of tapes into a sequence of sources of the model (`sources_rc`: the least ones; `Σ⁰₁` induction, no choice). `cvr_eps` needs that both are tapes over ε, that is, coded lists that the parser accepts (`rc_eps`).

`readS_can`: the depths and labels of `readS U` are `read U`; `pl` drops the marks. `rcov_of_rscov`: the same map f; so ⊑* on canonical codes is ⊑ with clause (5) in addition. `rcov_not_rscov`: `kX`, `kY` are legal, their tapes are codes `QiCode` (equality checked by the kernel), and the two programs answer yes and no (`rcovB_iff`, `rscovB_iff`); I repeated both evaluations. In `RoadMixedRecogCan` I read the statements, the pair and the last section, not the lemmas on terms before it.

## The extra statement [Lean, `scratch/Ctl.lean`, not in the library]

`no_descent_rc`: KT(Σ) ⇒ for every base step S no sequence with `Rc S` descends in `rLt S`, in every model of RCA₀. Proof: `sources_rc` and `no_descent_src`.

## More than equal tapes

`seed_cvr` (scratch): over every step the tape of the seed is covered by the tape of every legal source, and for a move this is another tape.

## Checks

`Ctl.log`: 84 declarations in `RoadWeakBaseCvb*`, only `propext`, `Classical.choice`, `Quot.sound`; statements printed. `Can.log`: 238 declarations in `RoadMixedRecogCan`, the same axioms. `kernel.log`: kernel replay 4 of 4, exit 0.

## Suggested text (not carried out)

`lanes/main/weak-base/EXPOSITION.md`, old:

> Tapes over a base are ordered by the values of their sources.

new:

> Tapes over a base are ordered by the values of their sources. Covering over a base is also defined by sources, not read from the rows: U is covered by V if they are the tapes of two legal sources, canonical or not, and the tree of the first embeds in that of the second; which sources are taken does not matter [`Cvb.cvr_tap`; read by `audit-combined-27`].

`ROADMAP-DETAILS.md`, old:

> [Lean, on ℕ, no second reader, `lanes/main/agents-2026-12-23/cover-bases/NOTE.md`].

new:

> [Lean, on ℕ, second reader `lanes/main/agents-2026-12-23/audit-combined-27/NOTE.md`; `lanes/main/agents-2026-12-23/cover-bases/NOTE.md`].

`ROADMAP-DETAILS.md`, old:

> [Lean, no second reader, `lanes/main/agents-2026-12-23/cover-bases/NOTE.md`; covering is defined by sources, not read from the rows over T].

new:

> [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-27/NOTE.md`; `lanes/main/agents-2026-12-23/cover-bases/NOTE.md`; covering is defined by sources, not read from the rows over T].

`ROADMAP-DETAILS.md`, old (a full stop is missing):

> with a second reader, `rows-recognized`] On canonical tapes

new:

> with a second reader, `rows-recognized`]. On canonical tapes
