# I1-RN-HARDWALL (draft) — universal hard walls, σ nonattainment, unconditional revlex instances, unconditional RnTopPoint

2026-12-15 · Claude subagent (Lean). Applies three Gemini blueprints in
`_Inbox/gemini/logic-unity/processed/`:
`2026-12-15-rn-universal-hard-wall-and-sigma-nonattainment.md` (§1),
`2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md` §1 (§2),
`2026-12-14-rn-a1-unconditional-calibration-blueprint.md` (§3).
Grades: PROVED = kernel-checked here, standard axioms only (propext, Classical.choice,
Quot.sound), no `sorry`, no `native_decide`. Not committed.

## 1. Universal hard wall and limit exclusion (`RnHardWall.lean`, `RnHardWallSigma.lean`)

Setting: any `presents allowed additive rows` with rows 1..n allowed (pure or additive).

| claim | grade | Lean |
|---|---|---|
| The value V of every valid code is a hard wall (∀ u ≤ V < y, ¬ rows 1 u y) | PROVED | `hardWall_of_valueIs` |
| Gap law: if a hard wall H < V, every optimal cover has a non-top coordinate ≥ H | PROVED (new general law) | `exists_ge_of_hardWall_lt` |
| No strict limit of hard walls is a value (memo Thm 2) | PROVED | `not_valueIs_of_limit_hardWalls` |
| The sup of a strictly increasing ω-sequence of values is not a value (Cor 2a) | PROVED | `not_valueIs_iSup_of_strictMono` |
| σ = sup_n B(n) (`iterationSup`) is the value of no valid `pattern 2` code | PROVED | `iterationSup_not_valueIs` |
| Raw E-continuity obstruction (memo Cor 4) | PROVED, in two forms | `image_ne_iSup` (abstract); `no_E_continuous_value` (the actual next limit source with the retained B(n) assignments) |
| "Order-type continuity is the correct law" (memo §4.3) | not proved: a STRATEGY | — |

Hand check: the memo's Thm 1 and Thm 2 are correct. In Lean, Thm 2 runs through the gap
law. If no coordinate below the top reaches the wall H, the top can be lowered to H: an edge
into the top from below is a row-one edge crossing H, and the top has no edge into earlier
points. This replaces the memo's three-case split. The definition of a limit of walls uses
the strict `α < H < σ`, as the memo's own correction says.

## 2. Unconditional revlex instances (`RnRevLexCodes.lean`)

`blockCode k` (size 2k+1) and `forkCode` (size 5) are the memo's codes. `pattern 2` is
proved by `omega` over the bit-matrix encoding. Each `Pat2` is contained in its code, so
`code_coverable_of_pattern` makes it coverable in every `presents (· ≤ 2) false rows`.
PROVED: `blockPat_isLeast_pure`, `A2_isLeast_pure` and `forkPat_isLeast_pure` (no
coverability premise). The memo's §§2–4 (UnitBlocks table, P_nested_pair, W(2,0) > ε₀·ω^ω)
were not checked.

## 3. Unconditional RnTopPoint (`RnTopPointUnconditionalShift.lean`, `RnTopPointUnconditional.lean`)

**New general law (PROVED), the open-wall shift theorem `iso_of_zero`.** Call X an *open
wall* if no row-one edge enters [X, ∞) from below X; X itself may reach. Let X and Y be open
walls. Suppose that, for every c ≤ B, agreement of the two intervals below c forces the zero
atoms (X, X+c) and (Y, Y+c) to agree. Then [X, X+B] ≅ [Y, Y+B] under X+a ↦ Y+a, for rows 1
and 2. The hard-wall `shift_iff` is the case where the zero atoms are trivial.

Proof: `transfer2` generalizes `lift2`. Low existential witnesses are frozen, and low
universal witnesses are absorbed into a type-invariant predicate, which is defined by one
matrix (`definable`). That predicate is read as a statement over [Y, Y+γ), relativized with
parameter Y. Two companion laws supply the zero atoms. `rows1_of_limit_walls` is the memo's
Ψ map: high points go to H + δ + offset above a hard wall H. `not_rows2_of_pairs_cofinal` is
the Σ₂ sentence ∃x ∀p q ¬(x<p<q ∧ p<₂q).

**Application (PROVED).** W = ε₀·ω² is an open wall because it is a limit of the walls Bw k.
ε₀ is an open wall by `cross_mul 0` below P, and P is a hard wall above. Their zero atoms
agree on [0, w+e]: W ≤₁ W+c by Ψ into Bw k + ε₀, and neither ε₀ nor W is a row-2 source.
Hence `iso_W_e`: **[W, W+w+e] ≅ [ε₀, ε₀·(ω+1)]**. This discharges every literature
hypothesis of `RnTopPoint`:

- `pairsBelow`, from `pair_classification`;
- `pairsFrom`, from the isomorphism and `pairTargets_P`;
- `leastPair`;
- `rows2_A1_pair`: rows 2 (W+w)(W+w+e), the image of the first pair;
- `rows1_A1_root`: rows 1 W (W+w+e+1), by Ψ;
- K₁: rows 1 ε₀ P.

The unconditional theorems are `A1_leastTop_pure` (least top of A1 = ε₀·(ω²+ω+1)+1),
`A1_exact_pure`, `K_/K0_/F_leastTop_pure`, `K0_exact_pure`, `theoremD_top_law_fails_pure`
and `A1_shifted_law_pure`. Bonus from memo Cor 5(5): `not_rows1_W_succ_succ`,
¬ rows 1 W (W+w+e+2).

**On the memo and A-R1033's gap.** The memo's Theorem 1 (W0/W1/W2 by simultaneous
induction) is replaced by the general theorem; W2 and W0 are read off `iso_W_e`. The gap
A-R1033 found (case c = w+e, w < a < w+e) is never needed for the RnTopPoint hypotheses.
PairsFrom only concerns targets < W+w+e. Through the isomorphism, the uniqueness of the
pair at target W+w+e reduces to `pair_first_epoch`, which contains the Lean repair
`not_rows1_interior_P`. That corollary was not stated in Lean. The memo's claim that the
exact reach of W is [W, W+w+e+1] needs right-convexity of rows 1; only the
W+w+e+2 exclusion is proved.

## Files and checks

New: `lean/LogicUnity/CrossRepo/{RnHardWall, RnHardWallSigma, RnRevLexCodes,
RnTopPointUnconditionalShift, RnTopPointUnconditional}.lean` (1,277 lines). Each file was
checked with `lake env lean`, and `lake build` was run on these five modules
(3,512 jobs, clean). `#print axioms` on all 32 headline theorems gives only propext,
Classical.choice and Quot.sound. No existing file was edited.

## Next

- Right-convexity: the exact reach of W.
- A-R1033 Thm 3 (A_n family): apply `iso_of_zero` with X = W_n.
- The next element of 𝒱₂ above σ (memo §4.3 question).
