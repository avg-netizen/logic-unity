# I1 R_n reverse-lexicographic splice minima (draft, 2026-12-14)

Source: Gemini blueprint `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-revlex-splice-unit-forest-minima.md`.
Lean: `lean/LogicUnity/CrossRepo/RnRevLexSplice.lean` and `RnRevLexInstances.lean`
(new files. They are not imported in `LogicUnity.lean` and are uncommitted.)
Component 3 (core, isominimal realizations, coverings).

## Overlap check (done first)

- **A2 and A_k are not new as examples.** Up to relabelling, `A_k` is `rootPat` over a serial sum of k unit pairs (hand identification; no Lean equality is proved). `RnRootedMinima.Rooted` (`ef3267b`) already gives these
  shapes pointwise least covers through `minimumMap`/`minimumAbove`. It covers them as grammar
  instances `rootPat (sumPat …)`. It does not cover them as a syntactic class.
- **The pure-R₁ corollary is not new.** `RnTopTargetMinima.isLeast_of_firstOnly` and
  `isLeast_of_diagonalSecond` give the same least cover, since by uniqueness it equals the revlex minimum.
- **Carlson 3-1-3** (`RnCarlson313`) gives least exact copies for **Carlson's own rows** only.
  Transfer to other rows is conditional on `CoreAgreement`.
- **What is new.** This is a property-defined class (`UnitBlocks`) with leastness proved **for every `presents` rows
  with rows 1, 2 allowed** (any `additive`, any further allowed rows). Row-one structure is
  arbitrary apart from the closure conditions below. It need not be a tree, and roots need not reach every later point.
  Instance `forkPat`: `0 <₁ 1,2,4`, `1 <₂ 2`, `3 <₁ 4`. **Hand-checked, not in Lean:** `forkPat` is outside
  `Rooted`. The edge 0→4 crosses every sum cut. Point 0 does not reach 3, so it is not `rootPat`.
  Target 2 does not reach top 4, so it is not a `top` leaf. The edge 3→4 lies above pivot 2, so it is not a `tail` leaf.
  The new general tools are the revlex minimum and the splice law. They work for any coverable diagram.

## PROVED (Lean; axioms propext / Classical.choice / Quot.sound; no sorry/native_decide)

- `revLexMinOf S`: the reverse-lexicographic least element, via `WellFounded.min` of `Pi.Lex` with
  the reversed index order. The blueprint's downward `sInf` recursion is proved as the
  characterization `revLexMinOf_eq_sInf` (also `revLexMin_eq_sInf`); it is not used as the definition.
- `revLexMin`, `revLexMinAbove` and `revLexMinLo` (a finite family of strict anchors `lo : Fin m → Ord`).
  `revLexMin_cov`, `revLexMinAbove_cov` and `revLexMinLo_cov` hold for **every** coverable `Pat2`.
  `revLexMin_min_at` and `revLexMinAbove_min_at` give minimality at an index given the later coordinates.
- `splice_obstruction` (Lemma 1): at the greatest index k with `f k < α k`, there are i ≤ k < j with `P.rel 2 i j` and `α j < f j`.
  This uses `allowed 2` as well as `allowed 1`: backward row-two requirements are excluded by
  `second_index_le`. The blueprint lists only `allowed 1`.
- `revLexMinLo_isLeast_of_noProperSecond` and `revLexMin_isLeast_of_noProperSecond` (pure-R₁ corollary).
- **Main:** `revLexMinLo_isLeast`, `revLexMin_isLeast`, `revLexMinAbove_isLeast` and `revLexMin_unique`.
  They hold for coverable `P` with `UnitBlocks P`, which bundles three conditions:
  - `AdjacentRow2`: a proper row-2 edge i<j has j = i+1.
  - `Row2BlockClosed`: for a proper row-2 pair (i,j), neither i nor j has a row-1 or row-2 requirement to any v > j.
  - `Row1TransAtRow2`: u<i<j, `u <₁ i` and `i <₂ j` imply `u <₁ j`.
- `tuple_reflect`: reflects a finite tuple below the source of a positive row, keeping its full signed atomic
  diagram over parameters `v`. This is a direct wrapper of `finite_diagram_iff`; the parameters are f|<k plus the anchors.
- `minimumMap_eq_revLexMin` and `minimumAbove_eq_revLexMinAbove`: on `UnitBlocks`, the
  independent coordinate minima equal the revlex minimum.
- Instances (each conditional on coverability):
  - `blockPat k` = A_k, through `blockPat_unitBlocks`, `blockPat_isLeast` and `blockPat_isLeastAbove`.
  - `A2_isLeast`, with `A2_rel` checking that the relations are exactly the blueprint's.
  - `forkPat_isLeast`.

Build: `lake env lean` and `lake build LogicUnity.CrossRepo.RnRevLexSplice LogicUnity.CrossRepo.RnRevLexInstances`, both clean.

## Blueprint check

The hand proof is correct and the Lean follows it step for step. There are three formal adjustments:
- In Lemma 1, `allowed 2` is needed for backward edges.
- `Row2BlockClosed` is stated for proper pairs i<j.
- Diagonal and in-pair edges are carried by the signed diagram, with no separate reflexivity lemma.

## Not done / CONJECTURE

- The blueprint claims that `UnitBlocks` contains every Candidate A unit-forest image (Φ in `I1-RN-TOPPOINT-draft.md`). This was **not checked**.
- `P_nested_pair` (`0 <₂ 3`, `1 <₂ 2`) is not formalized.
- Unconditional coverability of `blockPat k` / `forkPat` in pure R₂ is not proved. All the instance theorems assume it.
- Gemini's next question remains open: one theorem combining `UnitBlocks` with crossing tails out of a row-2 source.
