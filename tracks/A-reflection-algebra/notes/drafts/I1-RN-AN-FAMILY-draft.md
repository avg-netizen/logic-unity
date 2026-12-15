# I1-RN-AN-FAMILY (draft) — the A_n family calibrated for every n, and its placement below W(2,0)

2026-12-15 · Claude subagent (Lean). Applies A-R1033 (hand check of Gemini
`processed/2026-12-14-rn-hard-wall-shift-and-an-family-blueprint.md`, Thm 3) and §4 of
`processed/2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md`.
Grades: PROVED = kernel-checked here, standard axioms only (propext, Classical.choice,
Quot.sound), no `sorry`, no `native_decide`. Not committed. Setting throughout:
`presents (· ≤ 2) false rows` alone.

Lean: `lean/LogicUnity/CrossRepo/RnAnFamily{Laws,Code,,Placement}.lean` (1,055 lines; the
four modules build with `lake build`, 3,510 jobs). No existing file was edited.

## 1. Verdict on the memos

No claim in the checked range is false. Two adjustments:

* **Indexing.** Write W_0 = ε₀ and W_{n+1} = (W_n + w + e + n)·ω. Then W_n = ε₀·ω^{n+1} for
  n ≥ 1 (Gemini's formula) and the induction starts at n = 0. There A 0 = K, whose value is
  ε₀·(ω+1) = W_0 + w + e. Gemini's formula would give ε₀·(ω·2+1) at n = 0. That case is
  outside the memo's n ≥ 1, so the formula is not wrong.
* **Step 3 of Thm 3 (lower bound) is replaced by a general law.** A-R1033's three-case
  analysis is replaced by one translation (block law below). The interior repair that
  A-R1033 recorded is not needed. Interior points of [W, W+w+e] fail to reach W+w+e+1
  because, under the open-wall step, that reach becomes reach from ε₀+a past P, which the
  hard wall P excludes.

## 2. General laws (`RnAnFamilyLaws.lean`)

| claim | grade | Lean |
|---|---|---|
| Translating labels down by a hard wall K ≤ them keeps rows 1, 2 | PROVED | `shift_down` |
| H·k is a hard wall for every hard wall H | PROVED | `hardWall_mul` |
| **Block law.** H hard wall, Q kept by hard-wall translation, no Q-labelling with top ≤ H ⇒ every Q-labelling with root ≤₁ top has root ≥ H·ω | PROVED | `ge_mul_omega` |
| A non-successor is never a row-2 source of a successor | PROVED | `not_rows2_succ_target` |
| X > 0 with hard walls H cofinal below it, H + P < X ⇒ X is an open wall and [X, X+w+e] ≅ [ε₀, P] (via `iso_of_zero`) | PROVED | `isoE_of_walls` |
| From that iso: pair targets from X are ≥ X+w+e, sources above X are ≥ X+w, X+w <₂ X+w+e, interior points stop before X+w+e+1, X is not a row-2 source up to X+w+e+n | PROVED | `pf_of_iso`, `src_of_iso`, `pair_of_iso`, `interior_of_iso`, `nr2_of_iso` |

## 3. The A_n calibration (`RnAnFamilyCode.lean`, `RnAnFamily.lean`)

`anCode n` is the original order-two code of A n: points 0..n+2, edges 0 ≤₁ all, 1 ≤₁ 2,
1 <₂ 2 (`anCode_pattern`). `val n = W n + w + e + n`.

**Induction invariant `Level n`.** W n is an open wall. [W n, W n+w+e] ≅ [ε₀, P]. W n reaches
W n + c in row 1 for c ≤ w+e+n and is not a row-2 source there. Every cover of A n has
root ≥ W n. val n is a hard wall. Step n → n+1: the walls val n·k give `isoE_of_walls`.
`iso_of_zero` with X = W(n+1), Y = W n gives [W(n+1), W(n+1)+D n] ≅ [W n, val n]. Its zero
atoms come from `rows1_of_limit_walls` (δ = W n) and the two no-row-2 laws. The reach to
+D(n+1) follows from `rows1_of_limit_walls`. The root bound is the block law at H = val n:
a translated cover of A(n+1) would have root ≥ W n, pair target ≥ W n+w+e, and top
≥ val n + 1. The hard wall at val(n+1) is `RnHardWall.hardWall_of_valueIs`.

| claim (all n) | grade | Lean |
|---|---|---|
| Invariant holds for every n | PROVED | `level` |
| valueIs rows 2 (anCode n) (val n) | PROVED | `an_valueIs` |
| (W n, W n+w, W n+w+e, W n+w+e+1, …, W n+w+e+n) is the pointwise least positive cover | PROVED | `an_isLeast` |
| It is an exact signed realization through row 2 (`ExactThrough`) | PROVED | `an_exact` |
| val n is a hard wall; ¬ W n ≤₁ val n + 1 | PROVED | `an_hardWall`, `an_horizon` |
| W(n+1) = ε₀·ω^{n+2} | PROVED | `W_succ_eq` |
| val(n+1) = ε₀·(ω^{n+2}+ω+1)+(n+1), i.e. A-R1033's ε₀·(ω^{n+1}+ω+1)+n for n ≥ 1 | PROVED | `val_succ_eq` |
| val 0 = ε₀·(ω+1) (K); val 1 = ε₀·ω²+ε₀·ω+ε₀+1 (= `A1_leastTop_pure`) | PROVED | `val_zero`, `val_one` |
| val strictly increasing; sup_n val n = ε₀·ω^ω | PROVED | `val_strictMono`, `val_isLUB`, `iSup_val` |

## 4. Placement (`RnAnFamilyPlacement.lean`)

| claim | grade | Lean |
|---|---|---|
| V(k,n) < A(1) for all k ≥ 1, n | PROVED | `serial_lt_val_one` |
| Every cover of the two-unit shared-root prefix (points 0..6) has root ≥ W m for every m | PROVED | `scov_root` |
| ε₀·ω^ω < W(k,n) = `RnSharedRootCode.value k n` for all k ≥ 2, n | PROVED | `sup_lt_shared` |
| V(k,n) < A(1) < A(2) < … < ε₀·ω^ω = sup A(n) < W(k',n'), k' ≥ 2 | PROVED | `placement` |
| W(2,0) < W(3,0) < … < B(1) < … < σ < C(2,0) (rest of memo §4) | not checked here | — |

`scov_root` follows Gemini's §4 argument, again through the block law. A translated cover
would put two proper pairs inside [W m, val m]. The second source lies in
(W m+w+e, W m+w+e+m], so it is a successor and reaches nothing.

## 5. Open

The exact root of W(2,0) and the numerical value of W(k,0) for k ≥ 2 are still not
computed. This note shows only that the value lies above ε₀·ω^ω. A-R1033's next question
asks whether the nested pattern N(3)·N(4) calibrates at ε₀·(ω^ω+ω+1)+ω+1. That question
is untouched here.
