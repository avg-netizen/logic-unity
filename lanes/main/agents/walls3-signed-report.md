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

---

## Addendum 2026-12-18 23:19 CST — round 2 (continuation claim `2026-12-18-2310-claude-lane-walls3-close.md`)

**Outcome: target not closed, and no checked impossibility argument either.** Neither stop
condition of the continuation brief is met. I am releasing the claim because I have run out of
ideas that I can turn into checked steps; the last section says what I think is missing.

### New file

`lean/LogicUnity/CrossRepo/Walls3LaneMin1Source.lean` (131 lines, new). Built with
`lanes/main/lb.sh Walls3LaneMin1Source`: 0 errors. It contains no `sorry`, no `native_decide`
and no `axiom`. All three `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`.

### Proved

| Name | Statement | Hypotheses |
|---|---|---|
| `not_min1_of_rowTwo` | **A `≤₁`-minimal point is never a proper `≤₂`-source**: `κ < c`, `rows 2 κ c` ⇒ `¬ Min1 (rows 1) κ` | pure `R_n`, `n ≥ 2` |
| `leastNonPosWall_rowTwo_pred_ge_mul_omega` | At a least non-positive hard wall `H₀`, with `δ = prevWallSup rows H₀`, every `q < H₀` with `rows 2 q H₀` satisfies `δ·ω ≤ q` | `IsLeastNonPosWall rows n H₀`, `n ≥ 2` |
| `leastNonPosWall_rowThree_pred_ge_mul_omega` | The same for `rows 3`-predecessors | `n ≥ 3` |

Proof of the first law. Take the parameter-free `Σ₂` sentence "some point `≤₁`-reaches every
point above it" (blocks `[1,1]`, matrix `¬(x ≤ t ∧ ¬ x ≤₁ t)`).
- It holds below `c`, with witness `κ`, because `κ ≤₁ c` gives `κ ≤₁ t` for all `t ∈ [κ, c)`.
- By `κ ≤₂ c` it then holds below `κ`.
- Its witness `x < κ` reaches cofinally below the limit `κ`, so `x ≤₁ κ`, and `κ` is not `Min1`.

Proof of the second law, by induction on `q`.
- **`q < δ`:** this contradicts `Min1 δ`, since `q ≤₁ H₀` gives `q ≤₁ δ`.
- **`q = δ`:** this is the first law.
- **`q ∈ (δ, δ·ω)`:** the `Min1`-shift `x ↦ δ + x` (`min1_shift_iff_N_all`), together with
  `δ + H₀ = H₀` (`leastNonPosWall_absorb_sup`), gives `rows 2 (q - δ) H₀` with `q - δ < q`.

Consequences, combined with `leastNonPosWall_three_top_shape` from round 1:
- The `rows 2`-predecessor `p`, and the `q` of shape (A), lie in the absorbed band `[δ·ω, H₀)`.
- `δ` itself is never a `≤₂`- or `≤₃`-predecessor of `H₀`.

Two further facts follow on paper from the same `Σ₂` transfer. They are not in Lean.
- Each `p ∈ P₂(H₀)` has root `δ`.
- `P₁(p)` is cofinal in `p`.

### What I tried and where each attempt stops (on paper, not in Lean)

- **Shape (A) by `Σ₃` transfer along `P₃(H₀)`.** Let `q*` be the least `q ∈ P₃(H₀)` with the
  (A) property; the property is upward closed in `P₃`. Then the (A) sentence for `q*`
  (`∃β ∀z ∃t`, `Σ₃` with parameter `q*`) transfers to every larger `q₁ ∈ P₃(H₀)`. So `q₁` is
  again a least tailed `≤₃`-target of `q*`. This gives no contradiction: `q₁ ≤₁ q₁ + 1` while
  `¬ H₀ ≤₁ H₀ + 1`, and the round-1 shape theorem is one-directional, so it cannot separate
  them.
- **Shape (B) by `Σ₂` transfer to `p`.** The defining property of (B), "`P₁(H₀)` is bounded",
  is `Σ₃`, so `p ≤₂ H₀` cannot move it. `p` realizes the type of `H₀` over `[0, p)` except
  for the `≤₃`-atoms into `p`. That covers only finite sets below `sup P₂(H₀) < H₀`.
- **Successor `H₀ = λ + m`.**
  - `λ + m - 1` is not a hard wall; otherwise it would be a value and so would `H₀`.
  - `δ + λ = λ`.
  - By the `δ`-shift, `P₁(H₀) ∩ (δ, δ·ω) ⊆ {δ·j}`.
  - The obstruction is the points `u` with `lh₁(u) ∈ [λ, λ+m]`. These cannot stay fixed, so
    every route needs a global move of `P₁(H₀)`. I found no law that supplies one.
- **`least_min1_reach_posMinSet` with `r = H₀`.** `δ` is the least `Min1` point `M` with
  `rows 1 M (M + H₀)`. If `M < δ` did this, `M + H₀ = H₀` would give `M ≤₁ H₀`, hence `M ≤₁ δ`. But
  `r = H₀ = δ + H₀` is the very point in question, so the lemma's hypothesis `r ∈ PosMinSet`
  is circular.

### What is missing (my judgment, not a checked theorem)

Each remaining case needs a *positive* demand whose least realization is `H₀`. Equivalently, a
configuration in `[δ·ω, H₀]` that no covering moves below `δ`. The repo's general laws do not
produce one. These laws are: shifts by hard walls and `Min1` points, row coherence, cofinal
gaps, `Σ_k` transfer along predecessors, and the round-1 and round-2 laws above. All of them
transport or reflect configurations; none fixes a point in the unpinned band.

The `n = 2` case is closed in the repo by importing an explicit description of `R₂` below its
core: Carlson's coordinates `RnCarlson313` and their agreement with Wilken's `R₂`
(`RnCoreConverse313`). The corresponding input for `n = 3` would settle the target. Concretely,
that means a description of `canon (· ≤ 3)` on `[δ·ω, H₀]` above `T·ω^ω`. Most narrowly:

> for a limit hard wall `H < coreBoundN 3` whose root `δ` is a `Min1` limit of values, a
> characterization of the predecessor sets `P₂(H)`, `P₃(H)` (the `p`, `q` of shapes (A)/(B))
> in terms of values below `δ`, and the analogous description of the successor block
> `λ, …, λ+m`.

I could not show that this input is *necessary*. That is, I have no proof that the repo's
definitions alone cannot settle the target; they determine the answer in principle. So the
stop is a judgment that further rounds of the present method will not close WALLS3, not a
checked independence result.

### Remaining open statement (unchanged in form, sharpened in location)

At a least non-positive hard wall `H₀` of pure `R_3` with root `δ`, one of the following must be
shown impossible:
- `H₀` is a successor;
- shape (A) holds with `q ∈ [δ·ω, H₀)`;
- shape (B) holds with its `rows 2`-predecessors in `[δ·ω, H₀)`.

By `hardWallConverseN_three_of_top_cofinal`, excluding all three proves `HardWallConverseN 3`.

---

## Addendum 2026-12-18 23:23 CST — round 3 (resumed claim; route: an explicit `n = 3` description)

**Outcome: target not closed. No new Lean file this round.**

### What the requested route consumes

The coordinator's route is the `n = 3` counterpart of what closed `n = 2`. That counterpart is
an explicit description of pure `R₃` (the `≤₂`/`≤₃`-predecessor sets of limit hard walls with a
`Min1` root, and successor blocks) on the region where a counterexample can lie. Each step below
cites a Lean theorem or a repo catalogue entry.

1. **How `n = 2` was closed.** `hardWallConverseN_two` and `everyFinsetHasIsoCopyN_two`
   (`Walls3IsoCoreDownwardCofinal`, line 675) import a *complete* description of pure `R₂` below
   `coreBound`. That description is Carlson's coordinates `RnCarlson313.coord`, together with
   their agreement with Wilken's `R₂` (`RnCoreConverse313.agreement`). The proof is not a general
   argument: it reads the answer off the coordinates.
2. **Where a counterexample must be.**
   - A least counterexample satisfies `T·ω² ≤ root(H₀)`, where `T` is the first proper row-3
     target (`walls3_counterexample_root_ge_mul_omega_sq`, `Walls3Min1ShiftBarrier`, line
     1565). It is pushed further, past `T·ω^ω`, by `Walls3OmegaPowOmegaClosure` (A-R1599).
   - It lies below `coreBoundN 3`.
3. **What the repo describes explicitly.**
   - The repo's explicit description of pure `R₃` stops at `coreBound·ω^(ω²)`: there are no
     proper `<₃`-sources there, and `R₃` agrees with `R₂` (`RnBeyondCoreOmegaPowOmegaSq`, A-R1132).
     So `T > coreBound·ω^(ω²)`.
   - The repo does not locate `T` itself. The DotWallsPositiveCode memo (A-R1470) says it works
     "without identifying T numerically".
   - The literature locates the least `<₃`-pair (Wilken 2020, cited in A-R1083 as
     `υ_{ω²} <₃ υ_{ω²+2}`), but not the region above it.
4. **The catalogue's status of that description.**
   `projects/inverse/logic-lineages/OPEN-PROBLEMS.md`, row II-7 ("Describe pure simultaneous R3
   and its noninitial core"), is marked **OPEN globally**. The fragments it lists have no
   ordinal valuation (decorated stars, marked coordinates, "without an ambient valuation"), so
   they cannot place hard walls. Row I-2 records, from Wilken 2021's introduction, that order 3
   is "unanalysed".

**Conclusion (checked in the sense above).** The requested route needs, as input, a description
of pure `R₃` on `[T·ω², coreBoundN 3)` sharp enough to compute `P₂`, `P₃` and `lh₁` at hard
walls. That is part of catalogue problem II-7, which is open in the literature and absent from
the repo; neither the repo nor the cited literature supplies it. Formalizing the existing
literature (Wilken's first `<₃`-pair) would not reach the region. Every counterexample lies above
`T·ω²`, past everything the literature describes.

**What this does not show.** It does not show that every route needs II-7. A proof by general
laws, which would avoid any description, is not ruled out. Rounds 1–2 were that kind of attempt
and produced checked laws (the top-type law, the shape theorem, `not_min1_of_rowTwo`, the
`[δ·ω, H₀)` band) without closing the target. I have no checked argument that general laws
cannot close it. In the strict sense, stop condition (2) of the brief is therefore met only for
the requested route, not for the target as a whole.

### Status

I am releasing the claim. Two options are open:
- WALLS3 can be re-scoped as dependent on II-7, at least on `[T·ω², coreBoundN 3)`.
- A fresh general-law attempt on shapes (A) and (B) and on the successor case can be started.

Choosing between them is the user's decision.
