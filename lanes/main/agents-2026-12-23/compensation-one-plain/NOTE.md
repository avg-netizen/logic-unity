# Compensation for n = 1 from plain definitions; the record `Wilken2007SkolemBridge`

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `compensation-one-plain`. The proof of the theorem is in `../compensation-one/`. Everything marked [Lean] uses only propext, Classical.choice and Quot.sound and has no hypotheses.

## 1. The statements

`RoadCompensOnePlain` has statements only. To read it one needs sections 1 and 3 of `RoadOrderThreePlain` (≤ₖ, isominimal sets, the core), sections 1 to 3 of `RoadStrengthPlain` (matrices, order types, 1^∞), and mathlib. All five are proved together as `CompensOne.compensOne` in `RoadCompensOnePlainProof` [Lean].

| Statement | Content |
|---|---|
| `OneInfUnique` | there is exactly one ordinal 1^∞ |
| `CoreIs` | the core of R₁⁺ is the set of all ordinals below 1^∞ |
| `LeastUnbounded` | 1^∞ is the least ordinal that is ≤₁ every later one in R₁⁺ |
| `SameTypes` | the core of R₁⁺, the core of pure R₂ and the standard matrices with at most two rows all have order type 1^∞ |
| `Compensation` | the cores of R₁⁺ and of pure R₂ are isomorphic as orders; no ordinal is named |

The core is the one by isomorphisms of closed finite sets (Carlson 2009). The other two forms (`CovCore`, `LeastCore`) are not treated for these orders. New on the way: the pure core of the plain definition is `canonicalCore n false` for every n (`core_pure`); with addition lane F has it (`core_eq`).

The type of the matrices is lane C's `RoadTwo.type_two`; the type of the core of R₂ is `Lineages.two_type`.

## 2. The record has no instance

`Wilken2007SkolemBridge` in `RnWilken2007Assignment` cannot be filled: **from an instance one gets a contradiction** (`RoadCompensOneBridge.bridge_empty` [Lean]).

- The reason: the fields `assign` and `assign_pwLeast` ask for a least covering of every `RelPattern`. But this type requires nothing of the relation for addition above the point t. So it has members without any covering, for instance three points 0, 1, x where 0 + x = x is said to be false (`badPattern`, `no_covering`).
- So the two theorems that assume the record, `thm_3_2_of_bridge` and `cor_5_1_of_bridge`, say nothing as they stand. No other module uses the record. The parts of that file without the record are not affected.
- This is a fault of the formalization. I say nothing here about Wilken's own definition.

Field by field:

| Field | State |
|---|---|
| `oneInf_eq_mu` | proved, `RoadCompensOne.mu_eq` |
| `describing_pattern` | proved, `RoadCompensOneBridge.inCore_of_lt` with `mu_eq` |
| `assign`, `assign_pwLeast` | cannot hold for all `RelPattern`s |
| `assign_lh`, `assign_relMin1` | they speak about `assign`, so they have no meaning without it |

**Corollary 5.1 no longer needs the record**: `inCore_iff` [Lean] says that x lies in a finite set with no smaller copy for (0, +, <, ≤₁) exactly if x < 1^∞. Here neither the set nor its copies need to be closed under terms of sums, so this is another notion of core than in `CoreIs`, with the same result. The proof: take a least set of `compensation-one` around x and add the tails of the normal forms. For a smaller copy g, the leading terms of the values of g form a covering, so they are at least the old points, and g is the identity.

Not done: Theorem 3.2 (a least exact covering for each pattern over a fixed initial part). It would need a corrected `RelPattern`, with laws for sums above t or with the condition that some covering exists.

## 3. Headers

Changed, comments only: `RnWilken2007SkolemHull`, `RoadPatMatAddOne`, `RoadCompens` now point to `RoadCompensOne`. The three and all modules that depend on them are rebuilt. Not changed:

- The header of `RnWilken2007Assignment`, item 4, should say that the record has no instance and point to `RoadCompensOneBridge`. No module imports this one except `RoadCompensOneBridge`.
- The header of `RoadTwoEnd` says of `Upper 1` "known from the literature, not proved here". True, but it could point to `RoadCompensOne.upper_one`.

## Files

`lean/LogicUnity/CrossRepo/`: `RoadCompensOnePlain`, `RoadCompensOnePlainProof`, `RoadCompensOneBridge`. Axioms from the build: `scratch/axioms.log`.
