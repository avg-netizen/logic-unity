# I-1 / R_n — The actual pure-R₂ first pair (draft)

Date: 2026-12-14. Status: draft; Lean kernel-checked, uncommitted.
Component: Candidate A / pure-R₂ calibration (component 8; feeds 3 and 6).
Source: the Gemini blueprint
`_Inbox/gemini/logic-unity/processed/2026-12-14-rn-first-pair-witness-blueprint.md`,
checked step by step and formalized here. Every step of its hand proof is
correct; two steps are proved by shorter routes (below).

## Result (PROVED, Lean)

For every `rows : Rows` with `presents (· ≤ 2) false rows`:

```lean
theorem firstPair_witness_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e)   -- = rows 2 (ε₀·ω) (ε₀·ω + ε₀)
```

This was the only numerical obligation left open in
`I1-RN-SHARP-TARGET-BOUND.md`. It has no premise besides `hR`. The axioms are
`propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide`.

Corollaries, proved through the existing conditional interfaces of
`RnSharpTargetBound`:

| Theorem | Statement |
|---|---|
| `hasStrictSecond_of_presents` | some proper row-two pair exists |
| `firstPair_eq_of_presents` | `firstSource = ε₀·ω` and `firstTarget = ε₀·(ω+1)` |
| `firstSource_eq_epsilon_mul_omega`, `firstTarget_eq_epsilon_mul_omega_succ` | the two halves separately |
| `unit_wrapping_calibration_unconditional` | for every `n`, `wrap n pEp` has U-rank ε₀ and no empty unit, and the least top of `pairWithRoots (n+1)` is ε₀·ω+ε₀ |

Together with the sharp lower bounds, this gives the following. The pointwise
least pure-R₂ pair is exactly `ε₀·ω <₂ ε₀·(ω+1)`. The finite ordinary
Candidate A wrapper calibration is now unconditional.

## Pure-R₁ laws proved on the way (PROVED, Lean, semantic `PureR1.R1`)

1. **ε₀-universality** (`epsilon_reaches`): `ε₀ ≤ β → R1 ε₀ β`.
2. **(A_k)** (`reach_mul`): `ε₀·(k+1) ≤ β → R1 (ε₀·(k+1)) β`.
3. **(B_k)** (`cross_mul`): if `u < ε₀·(k+1) ≤ y`, then `R1 u y ↔ ∃ j ≥ 1, u = ε₀·j`.
4. **(A_ω)** (`reach_omega`), **(B_ω)** (`cross_omega`): the same two laws at ε₀·ω.
5. `pure_locality`: reached-tail locality written for `PureR1.R1` itself.
6. `block_transfer`: a general block-exchange law. Take a split at `c`, two
   reaching roots `L1, L2 ≥ c`, an offset map `ρ`, and equal crossing behaviour.
   Then the map that is the identity below `c` and sends `L1+o` to `L2+ρ(o)`
   preserves `≤` and `R1`.
7. `pure_sigma2`: ε₀·ω is Σ₂-elementary in ε₀·ω+ε₀ in the pure-R₁ language,
   using the literal `sigma` prefix syntax of `OriginalProblems.Patterns`.

## Proof outline and comparison with the blueprint

**Step 1 (ε₀-universality).** The blueprint's argument is correct. Its open
question gets a definite answer: the calculator's `extract_finset` cannot be
reused. Its `Forest.Realizes` contains the diagonal atom `ArithmeticR1 x x`,
which needs a notation, so every point must lie below ε₀. The module therefore
re-proves extraction for the semantic relation, as `extract_sorted_R1` and
`extract_finset_R1` (about 90 lines). It uses only `R1_between` and `R1_trans`,
with no bound on the points. It also proves `realizesR1_rel_iff`: two
semantic realizations of one forest agree on all atoms. The old points below
ε₀ get a common endpoint bound `c < ε₀` (`endpoint_bound_finset`, via
`endpoint_semantic`). The greedy labels above a note for `c` realize the
forest below ε₀ (`bridge_level1_semantic`). Crossing atoms are false on both
sides: in the source by `no_pureR1_predecessor_epsilon`, in the image because
of the endpoint bound.

**Step 2 (A_k, B_k).** (B_k) follows the blueprint. For (A_{k+1}) the module
does not use the blueprint's three-part reflection map. It uses a direct
route: `R1 (ε₀·k) β` gives reached-tail locality at root ε₀·k. Then
`R1 (ε₀·k+ε₀) β ↔ R1 ε₀ (β−ε₀·k)`, and the right-hand side holds by Step 1.

**Step 3 (A_ω, B_ω).** These follow the blueprint. For (A_ω), a finite set below
β has its part below ε₀·ω inside some ε₀·(k+1). Reflection through
`R1 (ε₀·(k+1)) β` fixes that part and lands below ε₀·ω.

**Step 4 (Σ₂ back-and-forth).** The blueprint's argument is correct, including
the backward direction. There, universal witnesses in `[ε₀·N, ε₀·ω)` can have
offsets at or above ε₀, and they are folded below ε₀ by `R1 ε₀ γ`. In Lean,
both directions are instances of `block_transfer`:

- Forward: `c = L2 = ε₀·M` and `L1 = ε₀·ω`, with `ρ = id`.
- Backward: `c = L1 = ε₀·N` and `L2 = ε₀·ω`, with `ρ` the finite-reflection
  map of `R1 ε₀ γ` on the offset set, which contains 0.

`eval_transfer` lifts the atom equivalences to matrices. Prefix lengths 0 and 1
come directly from `R1 (ε₀·ω) (ε₀·ω+ε₀)`. The lift to `rows` uses
`pairTargets_epsilon_mul_omega_succ`, `second_diagonal_of_pairTargets`,
`first_agreement_canon`, and `sigma_translate` with `eraseSecond_eval`.

No step of the blueprint is false. The sibling memo's numerical slip
(`endpoint(ω²)`) plays no role here.

## Files (new only; no existing file edited)

- `lean/LogicUnity/CrossRepo/RnFirstPairWitnessBase.lean`: semantic forest
  extraction and ε₀-universality.
- `lean/LogicUnity/CrossRepo/RnFirstPairWitnessBlocks.lean`: locality, (A_k),
  (B_k), (A_ω), (B_ω).
- `lean/LogicUnity/CrossRepo/RnFirstPairWitness.lean`: matrix transfer, block
  exchange, the Σ₂ step, the witness, and the corollaries.

Namespace: `LogicUnity.CrossRepo.RnFirstPairWitness`.

## Verification (EXECUTED)

`lake build LogicUnity.CrossRepo.RnFirstPairWitness` completes with no
warnings or errors in the three new modules. The module rebuild is focused,
not a full-project build. `#print axioms` on `firstPair_witness_of_presents`,
`hasStrictSecond_of_presents`, `firstPair_eq_of_presents`,
`unit_wrapping_calibration_unconditional`, `epsilon_reaches` and the block laws
reports only `[propext, Classical.choice, Quot.sound]`. A grep of the three
files finds no `sorry`, `admit`, `native_decide` or `axiom`. The new modules are
not yet imported by `LogicUnity.lean` or by an audit gate. A follow-up should
add them, since this lane does not edit existing files.

## What this does not settle

This is the first pure-R₂ pair only. Several questions stay open: individual
ancestor minima beyond the stated wrappers, unrestricted II-3, general
comparison of original codes, limit-row encoders, and the core/coverings
machinery. The sharp-target note's "remaining obligation" is now discharged. The
I1-PROGRAMME component-8 row and the sharp-target note can cite this module once
it is committed.
