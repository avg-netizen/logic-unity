# Lane OpusA / A-reflection — report (2026-12-10, ~14:15 CST)

*Transcribed by the main session from the subagent's final message (the harness did not let
the subagent write this file). Content as delivered, lightly formatted.*

## Summary

For each pattern below, from the definition `OriginalProblems.Patterns.presents` (no
oracle), every realization satisfies a ≥ the rank of its translated rows, which is also the
oracle's value; each family is joined to the application-side theorem in one two-sided
statement.

| pattern | bound proved |
|---|---|
| a ≤₁ a·k | φ(k−1, 0) |
| a ≤₁ b, b indecomposable | φ(ω, 0) |
| a ≤₁ b + a·m | φ(ω+m, 0) |
| any single-arc shape τ | φ(−1+τ, 0) |
| gadget a ≤₁ c, b ≤₁ c, c = b + a | Γ₀ |
| gadget row top = b + a·j | veblenWith f₁ j 0 (j = 2: φ(1,1,0)) |

Only the lower bound is proved; that these ordinals are realized (e.g. R 1 ε₀ (ε₀·2)) is the
oracle's result (EXECUTED, A-R20/35/36), not a theorem. Both sides use the same Lean terms
(`veblen`, `gamma`, `veblenWith (scale 1)`), so no ϑ↔φ reading is needed for the proved half.

## Setting

`presents allowed true R` makes R 1 a b mean: a ≤ b and every existential formula over ≤,
=, the graph of +, and the allowed rows (row 1 included) with parameters below a holds below
a iff below b — Carlson's additive ≤₁ (R₁⁺), defined recursively. All theorems assume only
`hR : presents allowed true R` and `h1 : allowed 1`; they hold for (· ≤ 1), for
fun _ => True, and for `Proofs.N27.canon (· ≤ 1) true` (exists by N27).

## Files (`lean/LogicUnity/Lanes/OpusA/`, namespace `LogicUnity.Lanes.OpusA`, ~1,900 lines)

ReachEps, ReachVeblen, ReachOmega, ReachShape, ReachGadget, ReachGamma, ReachGammaJ,
BridgeReflect, BridgeShape, BridgeGamma. `lake build LogicUnity.Lanes.OpusA.BridgeGamma
LogicUnity.Lanes.OpusA.BridgeShape` builds all ten; every `#print axioms` is exactly
[propext, Classical.choice, Quot.sound]; no `sorry`, `native_decide`, `axiom`.

## PROVED (implicit hypotheses hR, h1)

- ReachEps: `row1_mono`; `pull` (Σ₁ reflection step); `principal_of_reach`,
  `not_succ_of_reach`, `mul_omega0_lt_of_reach`, `reach_closure`;
  `omega0_opow_eq_of_reach_double : 0 < a → R 1 a (a+a) → ω^a = a`;
  `epsilon_zero_le_of_reach_double : … → veblen 1 0 ≤ a`.
- ReachVeblen: `veblen_eq_self_of_reach_mul m : 0 < a → R 1 a (a*↑(m+2)) → veblen ↑m a = a`;
  `veblen_zero_le_of_reach_mul`; `veblen_omega_le_of_reach_principal : 0<a → a<b →
  IsPrincipal (·+·) b → R 1 a b → veblen ω 0 ≤ a`.
- ReachOmega: `veblen_omega_add_le_of_reach m : … R 1 a (b + a*↑m) → veblen (ω+↑m) 0 ≤ a`.
- ReachShape: `levelG`, `veblen_le_of_reach_shape : ξ≠0 → ξ<ω^ω → 0<a → a*(1+ξ) ≤ top →
  R 1 a top → veblen ξ 0 ≤ a`, `exists_shape`.
- BridgeShape: `veblen_le_of_single_arc` (the literal single-arc pattern);
  `bridge_shape_limit`, `bridge_shape_zero` (two-sided: rows of rank φ(τ,0) / φ(1+τ,0)
  and the matching reflection lower bound).
- BridgeReflect: `bridge_arc_mul m`, `bridge_arc_principal`, `bridge_arc_omega_add m`;
  `canon_*` versions for `canon (· ≤ 1) true`.
- ReachGadget: `hg_all`, `veblen_eq_self_of_gadget`, `gamma_zero_le_of_gadget` (Γ₀ ≤ a).
- ReachGamma: `gamma_eq_self_of_gadget_two : 0<a → a<b → R 1 a (b+a+a) → R 1 b (b+a) →
  gamma a = a`. ReachGammaJ: `levelJ_all`.
- BridgeGamma: `bridge_gamma0` (rows of rank Γ₀ and the gadget gives Γ₀ ≤ a),
  `bridge_gamma_fix`, `bridge_gadget_row m` (rows of rank veblenWith f₁ (m+1) 0 and the
  matching lower bound), `canon_gamma_zero_le_of_gadget`.

## How the proofs work

(1) `pull`: a quantifier-free statement witnessed below c with parameters below a is
witnessed below a when a ≤₁ c. (2) Main invariant: if x ≤₁ x·τ + ξ with ξ ≤ x, then x is
closed under φ(o, η) ↦ φ(o, η + ω^ξ′) for ξ′ < ξ (transfinite induction). (3) With + alone
"w ≥ u·τ" is expressible only for τ < ω^ω; a partner v > u with v ≤₁ v + (θ+1) forces
u·ω^(ω^θ) < v, which gives every level θ < a — the Γ₀ result.

## CONJECTURE

Upper bounds (least realizations equal the oracle values). Obstruction: needs a complete
description of ≤₁ below the target. Smallest test: least α with α <₁ α+1 is ω^ω.
`levelG` beyond ω^ω without partners may be false.

## Next

ω^ω ≤₁ ω^ω+1 as the first upper bound, then ε₀ ≤₁ ε₀·2; the b·k family (φ(k,0,0)) and Λ
(need "second-order partners"); c = b+a+a (large Veblen).
