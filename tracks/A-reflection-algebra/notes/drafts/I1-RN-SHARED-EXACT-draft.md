# I1-RN-SHARED-EXACT (draft): the relative-wall shift (B1), and W(k,n) reduced to the least root

2026-12-15 · Claude subagent (Lean). Continues A-R1050 (`I1-RN-SHARED-CALIBRATION-draft.md`).
Wound down at the main thread's request: the exact W(k,n) target is paused (κ-index law).
Grades: PROVED = kernel-checked here, standard axioms only (propext, Classical.choice,
Quot.sound), no `sorry`, no `native_decide`. CONJECTURE = hand argument only. Not committed.
Setting: `presents (· ≤ 2) false rows` alone. No existing file was edited.

## 1. B1: the relative-wall shift (PROVED, `RnSharedExactShift.lean`, built)

| claim | grade | Lean |
|---|---|---|
| `ConstAbove X β`: every u < X has constant row-1/row-2 atoms on [X, X+β) (generalizes `OpenWall`) | def | `ConstAbove` |
| Open-wall transfer, step and shift theorem hold with `ConstAbove` in place of `OpenWall` | PROVED | `transferC`, `const_step`, `iso_of_zeroC` |
| An open wall X that reaches all of [X, y), X+1 < y, is not a row-2 source of y (Σ₂ sentence "some point reaches everything above it") | PROVED | `not_rows2_of_reach` |
| **B1.** X open wall, [X, X+P] ≅ [ε₀, P], X reaches every point below X+P+1+B ⇒ [X+P+1, X+P+1+B] ≅ [1, 1+B] (rows 1, 2) | PROVED | `relative_shift` |

Why K = X+P itself is the wrong wall: points of (ε₀, ε₀·ω] reach P, so interior points of
(X, K] do reach K; none reaches K+1 (`interior_of_iso`). K+1 is a relative wall: below it, only
X has true atoms above, and they are constant (row 1 true, row 2 false by `not_rows2_of_reach`).
Hypotheses are OpenWall + first-epoch iso + reach, not `Walls`.

## 2. Reduction of W(k,n) to the least root (PROVED, `RnSharedExactCover.lean`, built)

`rootMin k` = least g 0 over labellings 0<…<3k with g 0 ≤₁ g(3k) and pairs g(3q+2) <₂ g(3q+3).

| claim | grade | Lean |
|---|---|---|
| The least root is an open wall | PROVED | `openWall_rootMin` |
| An open wall reaching past a pair reaches X+P; then [X, X+P] ≅ [ε₀, P] | PROVED | `reach_P`, `epoch_iso` |
| Inside the reach of such X, a pair (x,y), X<x, y > X+Bw j ⇒ y ≥ X+Bw(j+1) (B1 + A-R1040 `pair_lower`) | PROVED | `tail_pair_lower`, `pairs_lower` |
| **W(k,n) = R_k + ε₀·(ω·k+1) + n for all k ≥ 1, n**; least cover = R_k, then A-R1040's serial cover translated by R_k, then the tail | PROVED | `value_eq_rootMin`, `value_eq_rootMin'` |

This proves the structural half of A-R1050's conjecture (step (a) of its hand derivation).

`RnSharedExactRoot.lean` (built):

| claim | grade | Lean |
|---|---|---|
| R_k is the least X with X ≤₁ X + ε₀·(ω·k+1) (k ≥ 1) | PROVED | `rootMin_isLeast`, `rootMin_isLeast'` |
| R_1 = ε₀, so W(1,n) = ε₀ + ε₀·(ω+1) + n | PROVED | `rootMin_one`, `value_one` |
| R_k ≤ R_{k+1} | PROVED | `rootMin_mono` |

So the rest of the conjecture is now one reach statement:
IsLeast {X | X ≤₁ X + ε₀·(ω·k+1)} (ε₀^k).

## 3. Open (CONJECTURE, blocked)

R_k = ε₀^k for k ≥ 2 (A-R1050's step (b)–(c), the tail root hierarchy, B2). Known: R_k ≥
ε₀·ω^(ω²) (A-R1050). Hand analysis: the upper bound needs, for every γ < ε₀, roots below ε₀² that
reach δ+P+γ (finite-reflection of pure-R₁ tail configurations into smaller roots, via
`endpoint_semantic` and `pure_locality`). The lower bound needs a least-realization theory for
pure-R₁ tail patterns. Upper and lower bounds are intertwined, as in A-R1045's `Level` induction:
hard walls near X_e need exact reach. Not attempted further.

## 4. Build

`lake build` of the three modules `RnSharedExact{Shift,Cover,Root}` succeeds. `#print axioms`
gives the standard three. There is no `sorry` and no `native_decide`.
