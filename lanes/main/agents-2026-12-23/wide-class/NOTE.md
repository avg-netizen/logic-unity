# CROSS-ROOT: the class of tapes over the wider blocks (23 December 2026)

Modules `RoadCrossRootWqoX{ar,cls,ops,least,low,fast,out}` (additive; nothing else changed), namespace `Calc.Gen.Wide`. Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** **Result: `OrdW` contains all of `OrdP`, has strictly more ranks, and is closed under sum, product and power without conditions. Its ranks are exactly the values of the terms
that pass `attT`. All of them are ranks of `OrdK`, but as sets of tapes neither of `OrdW`, `OrdC` contains the other.**

## 1. The class (`WqoXcls`)
- `OrdW`: `stem ++ U` for `WideT U`, clear valid tapes, closed under isolated sums, ω-pointers and unary calls backwards (the constructors of `OrdP`, with `WideT` for `BlkM`).
- **`ordP_ordW`**: `OrdP P → OrdW P`. No part of `OrdP` is missing.
- **`decOrdW`**: decidable for `Valid P` and `Ranked P`; `ordW_ends`: the search `askB leafWB` ends there with the right answer.
- `valW_sound`: a term found by the search is the rank, on every tape. `OrdW.found`: on the class every large depth finds it. `termW`, `termW_spec`, `termW_all`: the normal term of the rank, with all epsilon numbers attained.

## 2. Terms (`WqoXar`)
- `NA`: the normal `At`, ordered by value. The terms `Te NA` are the normal terms `Tm` (`toW_spec`, `back_spec`, `back_toW`), so sum, product, power and comparison are the existing programs of `Compose.Te`. `AllQ`: a property of all epsilon numbers in a term
  is kept by them. `att_back`: for `attA` this is `attT`.

## 3. Ranks (`WqoXops`, `WqoXleast`)
- **`ordW_ranks`**: `RankW x ↔ ∃ t : Tm, t.Nf ∧ attT t = true ∧ t.val = x`. `att_iff`: a normal term has a rank of the class as its value if and only if `attT t = true`. `rankW_block`: the ranks of the class are the exponents of the wide blocks.
  `rankW_eps`: the epsilon numbers among them are the values of the normal atoms with `attA`.
- **`rankW_least`**: the ranks are the least set `S` with `CloW S`: 0, ω, the seed `C`; sum, power; `ε_c` for `c` a finite sum of `ω^e` with `e` in `S` and `e < ε₀` or `C ≤ e` (`Sums S c`); the point `c` of the step with stage `i`, position `p`, coefficient `q`, for epsilon numbers
  `p`, `q` in `S` from `C` on and `c` infinite with `Sums S c`; the first point (`c = 0`) if `p`, `q` are printable at stage `i`. In both point steps `q`, and in the first also `c`, must lie below the point. `Pri`, `PriS` define "printable" by ordinals alone; `pri_iff`: this is the test `prA` on terms.
- **`not_eps_closed`**: `ε₀` is a rank and `ε_(ε₀)` is not. So the condition on the digits cannot be dropped.
- `RankW.add`, `RankW.mul`, `RankW.pow`: no conditions.

## 4. Programs on tapes of the class (`WqoXops`)
- **`addW_spec`, `timW_spec`, `powW_spec`**: for `OrdW P`, `OrdW Q` with ranks `x`, `y`, the tapes lie in `OrdW` and have the ranks `x+y`, `x*y`, `x^y`. `opsW_canon`: they are their own canonical tapes.
- **`cmpW_spec`**: exact comparison. **`canonW_iff`**: equal ranks if and only if equal canonical tapes; `canonW_in`, `canonW_rank`, `canonW_idem`. `readW_iff`, `readW_eq`: for `Valid P`, `Ranked P`, one program that gives the canonical tape or says no.
- `canonW_old`: on `OrdP`, `canonP` and `canonW` give tapes of the same rank. They need not be the same tape.
- `tapeT` writes one block per digit (`wT`, `wA`); `tapeT_rank` needs `Nf` and attained epsilon numbers.
- **All these programs read leaves with `rdX`, a search through all trees below a bound. They prove decidability; they are not usable programs and were not run.** (Since 625f42d there are equal programs that run, `../wide-reader/NOTE.md`.)

## 5. Relation to `OrdK` and `OrdC` (`WqoXlow`, `WqoXfast`, `WqoXout`)
- `At.low`, `Tm.low`, **`rankW_height`**: all ranks are below the height (`height_index`, `height_point`: the height is closed under `ε_c` and under the points of all steps). **`rankW_ordK`**: so each is the rank of a tape of `OrdK`, and of one of `OrdC`. Existence, no program.
- **`stubP_out`**: `stubP` (12 rows, `stub` over the product of the block of ω and the seed block) is in `OrdW`, not in `OrdC`.
- **`wideP_out`**: `wideP` (18 rows, closed ε-step over the block of `ε₀` with the letter `C²`) is in `OrdW`, not in `OrdC`; its rank `ε_(ω^(C·2))` is no rank of `OrdP`, and is a rank of `OrdK`.
- **`selfT_outW`**, `zr_outW`: `selfT 0` is in `OrdK`, not in `OrdW`; its rank `zr εF 1` is no rank of `OrdW` (the points of the class have `q ≥ C` and lie above it: `zr_lt_mv`).
- **`ordW_ordC`**: neither of `OrdW`, `OrdC` contains the other; the same for `OrdW`, `OrdK`. **`rank_chain`**: the ranks of `OrdP`, `OrdW`, `OrdK` grow strictly.
- `out_of_run`: one round of the search for `OrdC` refutes. The runs are kernel checks (`decide +kernel`) with the quick readers (`leafCF_eq : leafCF = leafC`); **`leaf_out`** reduces the leaf test to the tests for uncomposed blocks and the shape of a product or power. The module takes 20 s.

## Not covered
- (Done since: a usable reader for wide blocks and programs for `OrdW` that run, `../wide-reader/NOTE.md`.) A program from a tape of `OrdW` to a name or a tape of `OrdK`.
- Which tapes of `OrdW` are in `OrdC` in general. (Done since: a class with both, `OrdA` in `../wide-reader`.) Whether `OrdW` is the least class of its kind with these ranks.
- Left out on purpose, as in the wider blocks: letters with exponent from `ε₀` to below `C`, parts below `C`, two different cuts in one word, uninscribed steps.
- A bound on the length of canonical tapes; that they are shortest.

Runs [computation] (`scratch/WqoXrun*.lean`, interpreter): 19 blocks of 9 to 18 rows with products and powers in bases and letters. The leaf test of `OrdC` says yes for the closed ε-step over the seed with the letters `C`, `ω²`, `C·ω`,
and for the block of `low_new` (a gap block, so its tape is in `OrdK`); for the others the full test or the tests for uncomposed blocks say no.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoXaudit.lean`, 50 constants, at most `propext`, `Classical.choice`, `Quot.sound`.
