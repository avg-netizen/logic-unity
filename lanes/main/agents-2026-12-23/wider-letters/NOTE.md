# CROSS-ROOT: blocks of any rank as letters (23 December 2026)

Modules `RoadCrossRootWqo{Wtm,War,Wix,Wsy,Wbl,Wnew,Watt,Wwri,Wdec,Wrd,Wex}` (additive; nothing else changed), namespace `Calc.Gen.Wide`. Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** **Result: the recursive class is not closed under letters from `BlkM`; the wider class has epsilon ranks that neither the recursive class nor `OrdP` has, and its ranks are described exactly.**

## 1. The class (`WqoWsy`)
- `Bl`, blocks: `leaf U` (a tape of `BlkM`, so also every described tree), `mul`, `pow` (`layer 1`), `slf` (`ready`), `stub`, `row B w`, `big B X w`. `St`, steps: ε, or stage `i` with two blocks as parts.
  `Ww`, words: step, `cat`, closing `cp`, letter `ov a X` with any block `X`, rows to a cut `mk` (one cut, as before).
- `Bl.ex : Bl → Option Tm` computes the exponent `e` of the rank `ω^e`. `Tm`, `At` are terms: sums of `ω^t` and epsilon numbers `sd` (the seed `C`), `ix c` (`ε_c`), `mv i p q c` (point `c` of a step). An index `c` is any term.
- Conditions in `Bl.ex`: parts of steps have epsilon rank from `C` on; the exponent of a letter is not 0, and is below `ε₀` or from `C` on; a row has an amount at least `ω`, and its last piece is in its largest step;
  the base of a row has epsilon rank. `big` is a closed row whose rank does not change up to a part or letter `X` that has epsilon rank and is not smaller than the base (`Ww.hit`).
- A closing has no marker: its step is the largest step of its word (`Ww.top`).

## 2. Ranks
- **`Bl.reads`**: `B.ex = some e → e.Nf ∧ Block B.rows (ω^e.val)`. A letter of rank `ω^e` over a word of amount `c` gives `c·ω^e`.
- **`row_eps`**, `big_eps`: the rank of a `row` or `big` with an answer is an epsilon number, at every closing row.
- `Tm.inj`, `At.inj`: normal terms with the same value are equal. `cmpT_spec`: exact comparison of normal terms. `ex_unique`: the exponent depends on the rows only.
- `old_ex`: a described tree is a leaf with its description as exponent. `old_ranks`: every rank of the recursive class arises.

## 3. New ranks (`WqoWnew`, `WqoWex`)
"New": the rank of a tape of the wider class, not of a tape in `TreeIn`, and not `RankP` (`OrdP`). Not new against `OrdK`: every rank of the wider class is below the height, so a rank of `OrdK`
(`wide_ordK` in `../audit-6/scratch/Wide6.lean`, not in the library).
- **`not_closed`**: the ε-step over the seed with the letter `C·C`, closed: `ε_(ω^(C·2+1))`. **`many_new`**, `newI_mono`: letters `C^(n+2)`, ranks `ε_(ω^(C·(n+2)+1))`, all new and increasing.
- **`letter_new`**: a described tree as a letter is enough: attained `idx c` of rank `ρ` with `ε_ρ ≠ ρ`; the rank is `ε_(ω^(ρ+1))`.
- **`low_new`**: `ε_(ω^ω+1)`, a block of 9 rows, so a tape of 12 with the stem. No letter is new here, but a bare ε-step after a letter below `ε₀`.

## 4. The exact image (`WqoWatt`, `WqoWwri`)
- **`image_iff`**: `(∃ B, B.ex = some t) ↔ t.Nf ∧ attT t = true`. **`wide_ranks`**: the epsilon ranks of the class are exactly the values of the normal atoms with `attA`. `attT`, `attA` are programs on terms; normality (`Nf`) is a condition on the values, and no program for it is given.
  In words: indices are sums of `ω^e` with `e` attained and below `ε₀` or from `C` on; `mv i p q c` needs attained parts, `q` from `C` on, and `c` infinite, or `c = 0` with printable parts (then it is an old description).
- `wT`, `wA` write the block. Outside its leaves such a block has no closing and no `mk`: the infinite amounts are written as sums of open pieces. No bound on the length is proved.
- `canon_iff`, `rank_lt`: two blocks have the same rank if and only if the tapes written for their exponents agree; the order is `cmpT`.

## 5. Unique reading (`WqoWrd`)
- `Ww.good`: a word with `wf` has a good form in `Co` with its rows. So the existing theorems apply: **`wide_reading`** (`Co.Rw`, equal canonical forms), **`wide_pw`** (`Co.pw` returns the canonical form), `wide_peel` (the first step of `nfT` on a row).
- **`step_same`**: steps with keys and the same rows have the same key, stage and rows of the parts.
- **`top_unique`**: two words with `wf` and the same rows (slot above 4) have the same largest step: the counterpart of forced markers.
- **`amount_unique`**: they also have the same amount in that step, over every base that is a block of the class with an epsilon exponent, if both have an amount there.

## 6. Decision (`WqoWdec`)
- `WideT U`: some `B` has the rows `U` and an exponent. **`rdX_iff`**: `rdX U = some t ↔ ∃ B, B.rows = U ∧ B.ex = some t`, on all tapes. `wideT_iff`: `WideT` is decidable.
- **`canX_iff`**: tapes of the class have the same rank if and only if `canX` gives the same tape. `canX_spec`: that tape is in the class, has the same rank, and is its own canonical tape. `cmpX_lt`: comparison of tapes.
- **`rdX` is a finite search through all trees below bounds read off `U`. It proves decidability; it is not a usable program and was not run on examples.**

## Not covered
- A usable reader for the wider class. The amount program `Co.am` and `Co.amount_iff` for general tests `g` have amounts in `Cnf`, which cannot hold the new exponents; they were not redone for `Tm`. `amount_unique` replaces only the uniqueness part.
- The full normal form `nfT` for trees of the wider class (only its bottom, `wide_peel`); the relation between two trees of one tape with different bottoms.
- Letters with exponent from `ε₀` to below `C` and parts of rank below `C`; two different cuts in one word; uninscribed steps; rows with a finite amount (all left out on purpose). Sums (`OrdP` tapes that are not one block) over the wider blocks.

Runs [computation] (`scratch/WqoWrun.lean`, interpreter): `ex` gives the exponents of `newB 0`, `newB 1` (blocks of 18 and 23 rows, without the stem) and of the block of 9 rows. A first run that also read written tapes with `expQ` was stopped at 4.5 GB.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoWideAxioms.lean`, 43 constants, at most `propext`, `Classical.choice`, `Quot.sound`.
