# CROSS-ROOT: a canonical tape for the joint class `OrdZ`, and arithmetic on it

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0300-claude-opus56-class-ops`. Modules `RoadCrossRootOps{Term,Tape,Canon,Arith,Ex}`
(sources in `scratch/`). Everything is [Lean] unless marked. **CROSS-ROOT itself stays open.**

## 1. The ranks of `OrdZ` (`OpsTerm`, `OpsTape`)
Terms: `Te Ix`, the terms of `BasesTerm` with the well-formed descriptions (`Ix`, ordered by rank, decided by `cmpG`) as letters: `z`,
`pw e r` = ω^e + r, `ep D r` = D.rank + r. `Nz`: normal; `vl`: the value. A normal term is determined by its value (`Te.val_inj`); this fails
for `Ot`, where `ep D z` and `pw (ep D z) z` are both normal. `toTe t h` is the normal term of `t : Ot` with `h : t.Nf`, same value.
- `Dig x`: `x < powerLimit` (= ε_{ω^ω}), or `x = D.rank + n` with `D.Ok`, `Att D`, `n` a natural number. `InZ t`: every exponent of `t` has `Dig`.
- **`ordZ_ranks : (∃ P, OrdZ P ∧ HasRankRaw P x) ↔ ∃ t, Nz t ∧ InZ t ∧ vl t = x`**. `ot_ranks (h : t.Nf)`: `t.val` is such a rank iff `InZ (toTe t h)`.
- `inzB_iff`: for normal terms `InZ` is decided by a program that reads only the term (`attB_iff`: the same for `Att`).

So the answer to the question is "smaller": besides attained descriptions the exponents must be small or of the form ε + n. For example
ε·ε and ε·ω^ω are not ranks of `OrdZ` for an epsilon number ε ≥ `powerLimit`; if ε is the rank of a well-formed description, they are values of terms.
Reason: assembled blocks stay below `powerLimit`; above it the only step that is not a sum is the ω-pointer, which adds 1 to an exponent.

## 2. Writing and the canonical form (`OpsTape`, `OpsCanon`)
- **`tapeZ_rank (t) : Valid (tapeZ t) ∧ HasRankRaw (tapeZ t) (vl t)`**, for *every* term, also when the rank does not occur in `OrdZ`.
  `tapeZ_iff (n : Nz t) : OrdZ (tapeZ t) ↔ InZ t`. From `Ot`: `tapeO t h`, with `tapeO_rank`, `tapeO_iff`, `tapeO_inj` (`h : t.Nf`).
- `canonZ P p` for `p : OrdZ P`: `canonZ_in` (in `OrdZ`), `canonZ_rank` (same ranks), **`canonZ_iff`** (for ranks `x`, `y` of `P`, `Q`:
  `x = y ↔ canonZ P p = canonZ Q q`), `canonZ_idem`. `canonE P h : Option Pat` for `h : Ends P` answers iff `OrdZ P` (`canonE_class`).
  The proofs `p`, `h` are not used in the run. The reading is the halting search `readF`; no bound for it is computed.

## 3. Sum, product, power (`OpsArith`)
For `p : OrdZ P`, `q : OrdZ Q` with ranks `x`, `y`:
- **`plusZ_rank`, `mulZ_rank`, `powZ_rank`**: `plusZ`, `mulZ`, `powZ` give valid tapes of rank `x+y`, `x*y`, `x^y`, for all pairs.
- `plusZ_in`: the sum is in `OrdZ`. `mulZ_iff`, `powZ_iff`: the product (power) is in `OrdZ` iff `RankIn (x*y)` (`RankIn (x^y)`), i.e. iff
  some tape of `OrdZ` has this rank, iff `inzB` says yes. `ops_canon`: a result that lies in `OrdZ` is its own canonical tape.
- **`mul_rank_iff`**: `RankIn (x*y)` iff `x < powerLimit`, or every exponent `e` of the term of `Q` has `e < ω` or `a+e = e`, `a` the leading
  exponent of `x`. Hence `mul_rank_low` (`x < powerLimit`), `mul_rank_fin` (`y < ω^ω`), both for ranks of `OrdZ`.
- **`pow_rank_big`**: if `RankIn x` and `powerLimit ≤ x`: `RankIn (x^y)` iff `y = 0`, `y = 1`, or `y = D.rank > x` with `D.Ok`, `Att D`.
  `square_out`: then `x*x` is not a rank of `OrdZ`. `pow_rank_low`: `x, y < powerLimit` implies `RankIn (x^y)`.

## 4. Least length: not for this form (`OpsEx`)
`four_short`: a tape of `OrdZ` with 5 rows and rank 4, canonical tape 6 rows. `power_short`: rank ω^ω with 4 rows, canonical tape 5 rows. Both
short tapes are read through unary calls. [computation] (`scratch/R1.lean`, `R2.lean`, search depths 3 to 8, so most tapes were not read): among the
4032 valid tapes with 5 rows two are shorter than the canonical tape, at ranks 4 and ω·2. `../shortest-beyond/NOTE.md` reports ranks 2, 4, 8, 16 with
`3+k` rows by nested copying [computation there]. So a cost by recursion on the term, as for `canonS`, is not plausible for all of `OrdZ` [conj]; a
least length among tapes built without unary calls was not looked at.

## Not covered
- No closed criterion for `x^y` with `x < powerLimit ≤ y`; there only `powZ_iff` with the program `inzB`.
- Whether the tapes `tapeZ t` outside `OrdZ` lie in `OrdK` or `JointInput WideZ`. They are valid and ranked; the present readers of `OrdZ` answer no.
- No running time, no bound for the search, nothing about tapes without a rank.

## Checks
Official build of the five modules: 6291 jobs, EXIT 0 (`scratch/build-summary.log`). Audit (`scratch/OpsAudit.lean`, together with
`RoadCrossRootMain`): 116 theorems, at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`, no existing module changed.
