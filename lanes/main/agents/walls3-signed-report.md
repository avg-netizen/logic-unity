# WALLS3: the signed statement at a least counterexample — the type of the top (Claude lane, Opus 5.5, 2026-12-18)

**Outcome: none of (a), (b), (c) fully reached.** `HardWallConverseN 3` is neither proved nor
refuted. What this round adds is a proved general law (all limit hard walls, not only the least
counterexample). It turns the signed obstruction at a limit `H₀` into a *positive* cofinality
failure of one specific shape. It also explains the `n = 2` case in the same terms. The successor
case of `H₀` is not touched.

## Files

- `lean/LogicUnity/CrossRepo/Walls3LaneTopType.lean`: 416 lines, new. Built with
  `lanes/main/lb.sh Walls3LaneTopType`: 0 errors. It contains no `sorry`, no `native_decide`
  and no `axiom`.
- This report.

No existing file was edited. The inbox file `Walls3AbsorbedPointwiseLeast.lean` was not needed and
was not copied.

## Axioms

All 12 `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`:
`rowOne_succ_of_typeRealized`, `rowOne_succ_iff_typeRealized`, `hardWall_type_not_realized`,
`realizesTopType_of_tailedCofinal_three`, `rowOne_succ_of_tailedCofinal_three`,
`rowOne_succ_of_rowThreeCofinal_three`, `rowOne_succ_of_noRowTwoPred`,
`rowOne_succ_of_rowOnePred_cofinal_two`, `hardWall_three_top_shape`,
`leastNonPosWall_three_top_shape`, `hardWallConverseN_three_of_top_cofinal`.

## The idea

At a least counterexample `H₀` with root `δ`, `rows 1 δ H₀` already holds. So every finite
configuration strictly below `H₀` reflects isomorphically below `δ` (fixing `X < δ`). A signed
obstruction to `rows 1 δ (H₀+1)` can therefore only come from the one point `H₀`, through its
quantifier-free type over finitely many points below it. Write `P_k(H) = {u < H : u ≤_k H}`. These
sets are nested chains (`P₃ ⊆ P₂ ⊆ P₁`), and by row coherence the type of `H` over `F` is fixed
by which points of `F` lie in which `P_k`.

To realize that type at some `z < H` above `F`:

- **Negative half.** This is free past a bound. If `y ∉ P_k`, the `k`-targets of `y` stop below
  `H` (the cofinal-gap lemmas already in the repo: rows 1 and 2 without a tail; rows 3 with the
  tail `z ≤₁ H`).
- **Positive half.** This comes from coherence along the tail `z ≤₁ H`, which gives
  `y ≤₂ H ⇒ y ≤₂ z` (`row_respects_previous`). Row 3 needs one more ingredient: `q ≤₃ z` for
  the largest `q ∈ F ∩ P₃`.

## Theorems (namespace `LogicUnity.CrossRepo.Walls3LaneTopType`; `rows` presents pure `R_n`)

| Name | Statement in words | Hypotheses |
|---|---|---|
| `rowOne_succ_iff_typeRealized` (and `rowOne_succ_of_typeRealized`) | `rows 1 H (H+1)` iff, for every finite `X < H`, some `z < H` above `X` has the same rows `1..n` type over `X` as `H` | `1 ≤ n` |
| `hardWall_type_not_realized` | A hard wall's one-point type over some finite set below it is not realized below it | `1 ≤ n` |
| `rowOne_succ_of_tailedCofinal_three` (core: `realizesTopType_of_tailedCofinal_three`) | **Positive law for `R_3`.** Let `H > 0`. Suppose (T1) the `z ≤₁ H` are cofinal in `H`, and (T3) for every `q <₃ H` the `z` with `z ≤₁ H ∧ q ≤₃ z` are cofinal in `H`. Then `rows 1 H (H+1)`. Neither hypothesis contains a negated atom | `n = 3` |
| `rowOne_succ_of_rowThreeCofinal_three` | If `P₃(H) ≠ ∅`, then (T1) is automatic (via `third_target_rowOne_cofinal`), and (T3) alone gives `rows 1 H (H+1)` | `n = 3` |
| `rowOne_succ_of_noRowTwoPred` | A limit `H > 0` with no `rows 2`-predecessor has `rows 1 H (H+1)` | `n ≥ 2` |
| `rowOne_succ_of_rowOnePred_cofinal_two` | **The `n = 2` law.** If `z ≤₁ H` is cofinal in `H > 0`, then `rows 1 H (H+1)` | `n = 2` |
| `hardWall_three_top_shape` | **Shape of a limit hard wall in `R_3`.** `H` has a `rows 2`-predecessor, and either **(B)** `P₃(H) = ∅` and `P₁(H)` is bounded below `H`, or **(A)** some `q <₃ H` and `β ∈ [q, H)` have no `z ∈ (β, H)` with `z ≤₁ H ∧ q ≤₃ z` (`H` is a least tailed `≤₃`-target of `q` above `β`) | `HardWall rows H`, `Order.IsSuccLimit H`, `n = 3` |
| `leastNonPosWall_three_top_shape` | For a least non-positive hard wall `H₀` of pure `R_3` that is a successor limit: the root data of `leastNonPosWall_root_shape` (`δ` `Min1`, values cofinal below `δ`, `IsLh δ H₀`, `CoverReflects δ (H₀+1)`), plus `p ∈ [δ, H₀)` with `p <₂ H₀`, plus (B) with `β ∈ [δ, H₀)` or (A) with `δ ≤ q ≤ β < H₀` | `IsLeastNonPosWall rows 3 H₀`, `Order.IsSuccLimit H₀` |
| `hardWallConverseN_three_of_top_cofinal` | If every least counterexample below `coreBoundN 3` (canonical rows) is a successor limit satisfying (T1) and (T3), then `HardWallConverseN 3` | — |

## What survives from `n = 2`, and what `n = 3` adds

- The repo proves the `n = 2` case through Carlson's explicit model (`everyFinsetHasIsoCopyN_two`).
  That route is not a general argument. The general part that survives is
  `rowOne_succ_of_rowOnePred_cofinal_two`: in `R_2`, the tail `z ≤₁ H` alone carries every
  `≤₂`-predecessor of `H`. So in `R_2` a limit hard wall must have `P₁(H)` bounded below `H` and
  `P₂(H) ≠ ∅`. This matches the existing law that a least proper `≤₂`-target `b` has
  `¬ rows 1 b (b+1)`.
- At `n = 3`, row 3 is the only new demand. The tail does not carry `≤₃`-predecessors, and
  "`q ≤₃ z` cofinally with tail" is exactly (T3). So the new way a limit hard wall can arise in
  `R_3` is (A): `H` is a least tailed `≤₃`-target. The bounded-`P₁` case (B) is the `R_2`-like
  one.
- For WALLS3 this means the signed configuration that refutes `δ ≤₁ H₀+1` is, at a limit `H₀`,
  always explained by a positive "least target" demand on the top. That demand is (A), on a
  `q ∈ [δ, H₀)`, or (B). No negative atom is needed to describe it.

## Not proved / where it stops

1. **The successor case.** If `H₀ = γ+1`, then `P₂ = P₃ = ∅`, and every `y ∈ P₁(H₀)` has
   `lh₁(y) = H₀`. The one-point realization with the lower points fixed is impossible, so all of
   `P₁(H₀)` must move. The method gives nothing here. I found no proof that a least counterexample
   is a limit. The repo's earlier eliminations also keep the successor case alive
   (`threePt_3_1_0_forces_succ_top`).
2. **Cases (A) and (B) at a least counterexample.** I could not rule them out. I see no
   contradiction with `CoverReflects δ (H₀+1)`, since coverings move `q` (or `p`) below `δ`
   and lose the leastness. I also see none with `rows 1 δ H₀`, since leastness is relative to
   `H₀` itself, which cannot be reflected.
3. The shape theorem is one-directional. I did not prove that (A) or (B) forces
   `¬ rows 1 H (H+1)`. For (A) a converse would need to express `z ≤₁ H` without `H` as a
   parameter, which I did not see how to do.

## The single remaining statement

> **At a least non-positive hard wall `H₀` of pure `R_3` (below `coreBoundN 3`, root `δ`):
> `H₀` is a successor limit, `≤₁`-predecessors of `H₀` are cofinal in `H₀`, and for every
> `q ∈ [δ, H₀)` with `q <₃ H₀` the points `z <₁ H₀` with `q ≤₃ z` are cofinal in `H₀`.**

By `hardWallConverseN_three_of_top_cofinal` this implies `HardWallConverseN 3`. It is positive,
with no negated row atom. By `leastNonPosWall_three_top_shape` it fails exactly when `H₀` is a
successor or of shape (A) or (B). Recommended next target: shape (A), a least tailed
`≤₃`-target `q <₃ H₀` with `q ≥ δ`. Specifically, show that such a top is the least
realization of a *positive* demand whose witnesses can be pinned by values below `δ`. That
would contradict `H₀ ∉ PosMinSet`. The successor case needs its own top-block analysis. For
`H₀ = λ+m`, the obstruction is the points whose `lh₁` falls in `[λ, λ+m)`.
