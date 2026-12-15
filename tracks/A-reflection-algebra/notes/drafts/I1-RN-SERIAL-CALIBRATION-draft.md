# Serial calibration: T_k = ε₀·(ω·k+1), via the hard-wall shift theorem (draft)

2026-12-15 · Track A · **PROVED** (Lean, standard axioms) · Source blueprints:
`_Inbox/gemini/logic-unity/processed/2026-12-14-rn-serial-tk-calibration-blueprint.md`
(Memo 2, not checked by hand before this round) and
`processed/2026-12-14-rn-hard-wall-shift-and-an-family-blueprint.md` Theorem 1 and
Corollary 2 (hand-checked in A-R1033).

Lean (all new, nothing existing edited):

- [`RnSerialCalibrationShift.lean`](../../../../lean/LogicUnity/CrossRepo/RnSerialCalibrationShift.lean): type-definability and the general hard-wall shift theorem (862 lines).
- [`RnSerialCalibrationEpoch.lean`](../../../../lean/LogicUnity/CrossRepo/RnSerialCalibrationEpoch.lean): epoch walls and the pair classification below ε₀·ω².
- [`RnSerialCalibration.lean`](../../../../lean/LogicUnity/CrossRepo/RnSerialCalibration.lean): the serial values, the least cover and exactness.

`lake build` of the three modules passes. Every `#print axioms` lists only `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`, `admit` or `native_decide`.

The only hypothesis is `presents (· ≤ 2) false rows`. Write `e = ε₀`, `w = ε₀·ω`,
`P = w + e = ε₀·(ω+1)`. `HardWall rows H` means `∀ u ≤ H < y, ¬ rows 1 u y`.

## Results (all PROVED, Lean)

| Lean name | Statement |
|---|---|
| `definable` | **Type-definability (general law).** On any domain `D` of assignments, a predicate of the first `N` slots that is invariant under the atomic `{≤, rows 1, rows 2}`-type is defined on `D` by one `Matrix`. The matrix is a finite disjunction of complete atomic diagrams. |
| `shift_iff` | **Hard-wall shift theorem (A-R1033 Thm 1).** If `H` is a hard wall, then for all `a ≤ β`: `rows k (H+a) (H+β) ↔ rows k a β`, k = 1, 2. |
| `hardWall_zero`, `hardWall_add` | 0 is a wall, and walls are closed under `+` (Cor 2(1)). |
| `hardWall_P` | `P = ε₀·(ω+1)` is a wall. Proof: the parameter-free Σ₁ sentence "a proper `<₂`-pair exists" is false below `P`, the least target (A-R1032), and true above `P`. |
| `hardWall_Bw`, `Bw_succ_eq`, `A_eq` | `Bw 0 = 0` and `Bw (k+1) = Bw k + P = ε₀·(ω·(k+1)+1)` are walls. `Bw k + w = ε₀·ω·(k+1)`. |
| `epoch_copy` | Each `[Bw k, Bw k + β]` is an exact row-1/row-2 copy of `[0, β]`. |
| `pair_Bw'` | `rows 2 (ε₀·(ω·(k+1))) (ε₀·(ω·(k+1)+1))` for every k. |
| `pair_first_epoch` | The only proper pair with target `≤ P` is `(w, P)`. This includes the case `w < a < P` that A-R1033 flagged. |
| `pair_classification` | Every proper pair with target `< ε₀·ω²` is `(ε₀·ω·(k+1), ε₀·(ω·(k+1)+1))` for some k. |
| `source_ge_of_rows1`, `pair_cases` | No row-1 edge crosses ε₀·ω² (it is a limit of walls). So every other proper pair lies entirely at or above ε₀·ω². |
| `T_eq` | **`value k 0 = ε₀·(ω·k+1)` for all k ≥ 1** (Astra's `RnCompositionalCode.value`). |
| `V_eq` (`value_eq`) | `value k n = ε₀·(ω·k+1) + n`. |
| `mu_realizes`, `mu_least`, `muCode_isLeast` | The explicit vector `(Bw j + e, Bw j + w, Bw (j+1))_{j<k}, (Bw k + 1, …, Bw k + n)` is a positive cover and lies pointwise below every positive cover. On the original carrier this is `IsLeast {f \| covers rows 2 (serialCode k n) f}`. |
| `mu_exact`, `muCode_exact` | The same vector is an exact signed realization (`RnRow1Exactness.ExactThrough rows 2`). The serial family has no gap between positive and exact covers. |

This closes the numerical identification of T_k for k ≥ 2, which A-R1032,
`I1-RN-COMPOSITIONAL-CORRESPONDENCE.md` and `I1-RN-FIRST-PAIR-INTEGRATION.md`
listed as open. Hence the serial correspondence rank ε₀·k+n ↦ T_k+n is now
numerically explicit: ε₀·k+n ↦ ε₀·(ω·k+1)+n. Its complete value quotient ω² is
realized as the ordinals ε₀·(ω·k+1)+n.

## Proof route (differs from Memo 2)

Memo 2 re-derives each epoch by its own transfinite induction (Lemma 2) and its
own `tailMap` pair witness (Lemma 3). The Lean proof instead proves A-R1033's
general shift theorem once. The serial results then follow from the wall at `P`
and closure under addition.

The Σ₂ step of the shift theorem does not use the memo's CNF split. It uses
**type-definability**:

- `lift2` (offsets ⇒ shifted points). Freeze the low (≤ H) existential witnesses.
  Absorb the low universal witnesses into a predicate of the high offsets. The
  predicate is type-invariant by `sameType_shift` (wall + IH; zero offsets are
  detected through an extra zero parameter), so it is one matrix. Transfer that
  matrix with `rows k a β`.
- `lower2` (shifted points ⇒ offsets). Relativize to `≥ H`, with `H` as an extra
  parameter. Invariance is checked by `sameType_unshift`.
- Σ₁ is the case `[m, 0]` of the two-block form (`sigma_one_eq`, `sigma_m0`).

## Hand check of Memo 2 (every step)

- §1 setup and the arithmetic `B_k + ε₀·ω = A_{k+1}`, `B_k + ε₀(ω+1) = B_{k+1}`:
  **correct** (`A_eq`, `Bw_succ_eq`).
- Lemma 1 (wall at B_k via "k disjoint proper pairs"): **correct**. It is not used
  here, because walls come from `hardWall_P` + `hardWall_add`.
- Lemma 2, E1 and the E2 cases `c < P` and `c = P, a < w`: **correct**.
  **E2 case `c = P`, `w < a < P`: the cited justification is wrong, but the claim
  is true.** `source_add_epsilon_le_of_min_target` (in the repo:
  `source_add_epsilon_le_minimal_target`) gives `a + ε₀ ≤ c`. For `a = w + δ`
  with `δ < ε₀`, that is `w + ε₀ ≤ w + ε₀`, so there is no contradiction. This is
  the gap A-R1033 recorded. Repair (`not_rows1_interior_P`): `rows 1 a P` gives
  `PureR1.R1 (w+δ) (w+e)` (agreement below `P`), then `R1 δ ε₀` (reached-tail
  locality from `reach_omega`), which contradicts `no_pureR1_predecessor_epsilon`.
  The same repair supplies the uniqueness of `(w, P)` in `[0, P]`.
- Lemma 3 (`(k+1)`-th pair): **correct in outline**. It is superseded by
  `pair_Bw`, which shifts the A-R1032 witness through the wall.
- Theorem 4 exact realization: **correct**. Lean `mu_exact` uses the walls at
  `Bw (j+1)` and `Bw k`, the diagonal below `P`, `pair_first_epoch`, and
  "successors reach nothing" (`not_rows1_succ`).
- Theorem 4 minimality, including the "CHECK THIS EDGE CASE" step: **correct**.
  Lean argues through `pair_classification`/`pair_cases` instead (`pair_lower`).
  The case `j = 0` (`f(0) > 0`) comes from the wall at 0, not from
  `RnEpsilonLowerBound`.
- No step's claim is false. The halting condition (T_k for all k ≥ 1, V(k,n),
  pair classification below ε₀·ω²) is reached.

## Not done

- A-R1033 Thm 3 (the `A n` family at ε₀·(ω^{n+1}+ω+1)+n) and the unconditional
  `RnTopPoint` (Memo 3 with the repair) are not formalized. `shift_iff`,
  `hardWall_add` and `source_ge_of_rows1` are the general inputs they need.
- Memo 2's closing question (the frontier at ε₀·ω²) is not examined.
