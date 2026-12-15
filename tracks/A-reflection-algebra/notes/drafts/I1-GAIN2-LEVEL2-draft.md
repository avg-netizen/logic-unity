# I1 gain 2 against Λ₂(0): the head-chain family has supremum exactly D₁(Λ₁)(1) (draft)

2026-12-14 · Claude subagent (Lean). Lane: "decide gain 2 against Λ 2 0". Continues A-R1022
(`LevelReach*`) and A-R1023 (`Gain2Nested*`). Candidate A calibration (component 8).

New file only: `lean/LogicUnity/CrossRepo/Gain2Level2Upper.lean` (463 lines; imports
`Gain2NestedPosition`). `lake build LogicUnity.CrossRepo.Gain2Level2Upper`: 4,086 jobs, OK.
No `sorry`, `admit`, `native_decide` or `decide`. Every printed theorem depends only on
`propext, Classical.choice, Quot.sound`. No existing file was edited.

Grades: PROVED = kernel-checked here; CONJECTURE = not checked.

Notation: f0 α = F_α(0); diagonal F a = veblenWith F a 0; Gam F = deriv (diagonal F) (the
Γ-points over F); Gm 0 = id, Gm (n+1) = Dg (Gm n) = Gam (f0 ∘ Gm n) (A-R1023's head-chain
levels, `X_lifts`); Λ 1 = deriv f0; D the depth hierarchy (`DepthHierarchy.D`, D 0 = diagonal,
D (i+1) = Sx (D i)).

## Outcome

* **(b) for the Gm family: PROVED, sharper than conjectured, and exact.**

      sup_n Gm n 0 = Wd = D 1 (Λ 1) 1 = Lv diagonal f0 ω 0  ≤ gain 2,
      Wd < nextType (Λ 1) 0 ≤ Λ 2 0.

  (`gain2_level2_position`.) Wd is the least common fixed point of the finite diagonal
  iterates diagonal^[k] f0 (equivalently over Λ 1). Every point closed over Λ 1 lies in the
  range of every Gm n (`gain2_level2_upper`, the blocking lemma A-R1023 named).
  A-R1023's conjecture ("at most the first point closed over Λ 1") holds with room to spare: the
  family stops at the *second value of the first depth step* over Λ 1, far below closure over Λ 1.
* **New lower bound, PROVED:** gain 2 ≥ Wd = D 1 (Λ 1) 1 (`Wd_le_gain`). It identifies
  A-R1023's sup_n Gm n 0 exactly.
* **(b) for y (n+1): not proved.** It needs an upper-bound semantics of the chains `X n`
  (the Gain2Body / Gain2Upper lanes). CONJECTURE: y (n+1) < Wd for every n, so sup_n y n = Wd.
* **(a): no descendant found** that passes Wd. The precise requirement is below.

So gain 2 vs Λ 2 0 is **not decided**. The A-R1023 family is now located exactly and is far
below Λ 2 0. Any proof of gain 2 ≥ Λ 2 0 needs a descendant outside it, of the kind described in §3.

## 1. General laws (PROVED, any normal F with F 0 > 0)

* `vW_range_mono`: range A ⊆ range B ⟹ range vW_A(o) ⊆ range vW_B(o) for every o.
  `vW_deriv_range` of A-R1023 is the case A = deriv B. `diag_fix_mono`, `Gam_range_mono`,
  `Gam_iter_range_mono` follow.
* `vW_deriv_shift`: veblenWith (deriv f) a = veblenWith f (1 + a).
* `omega_le_of_fixed`: such an F has no finite fixed points. So, by the shift,
  `Gam_deriv`: Gam (deriv f) = Gam f.
* **`Gam_iter`**: Gam^[n+1] f = deriv (diagonal^[n+1] f). Iterating Γ-point enumeration is
  iterating the diagonal once more and taking fixed points once.
* `down_diag`, `down_iter`: fixed points of diagonal^[j] F are fixed by every diagonal^[i] F
  with i ≤ j.

## 2. The head chains (PROVED)

* `range_Gm_sub`, `f0_fix_Gm`: points of Gm (n+1) are fixed by f0 and by Gm n. So
  **`f0_comp_Gm`**: f0 ∘ Gm (n+1) = Gm (n+1). The f0 in A-R1023's recursion is inert after
  the first step.
* **`Gm_eq_Gam`**: Gm (n+1) = Gam^[n+1] f0. Hence:
  * `Gm_eq_deriv_f0`: Gm (n+1) = deriv (diagonal^[n+1] f0);
  * `Gm_eq_deriv_Λ1`: Gm (n+1) = deriv (diagonal^[n+1] (Λ 1)), using Gam (Λ 1) = Gam f0.
* `mem_Gm_of_diag`: a common fixed point of all diagonal^[k] (Λ 1) is in every range Gm n.
  `diag_of_closed`: a point closed over Λ 1 is fixed by D 1 (Λ 1) = Sx diagonal (Λ 1), hence
  (`Sx_fixed_iff`, `Lv_nat`) by every diagonal^[k] (Λ 1).
* `sup_Gm_eq` (general): if Gm (n+1) = deriv (diagonal^[n+1] F) for every n, with F calibrated,
  then sup_n Gm n 0 = Lv diagonal F ω 0. The proof uses monotonicity of n ↦ Gm n 0, normality
  at the supremum (`map_iSup`) and `Lv_least_common`.
* `Wd_lt_nextType`: nextType (Λ 1) 0 is fixed by Sx diagonal (Λ 1) and Wd = Sx diagonal (Λ 1) 1,
  so strictness of Sx gives Wd < nextType (Λ 1) 0. `nextType_le_Λ2` comes from `lift_sub_nextType`.

Reading: one stem head with point-dependent depth δ(x) ≥ x is **one application of `diagonal`
at the type level** (`lifts_diag`). n+1 heads give diagonal^[n+1] and its fixed points, nothing
more. The family's supremum is the ω-th diagonal iterate, i.e. D 1 evaluated at 1.

## 3. What a descendant must do to pass Wd, and to reach Λ 2 0 (CONJECTURE)

* **Passing Wd = D 1 f0 1** needs Lv diagonal f0 (ω·a) for some a ≥ 2. That means a stem with
  at least ω type-level diagonal steps: a number of point-dependent copy heads that depends on
  the point, or a list construct that iterates the head transformer X ↦ deepStem (δ x) X 0
  transfinitely.

  In every Step0 descendant of `block` the term is finite, so the stem's head count is
  syntactic (d m has 2^m copies). List nesting only raises δ, which by `deep_lifts` adds Veblen
  levels (α ↦ α + ω^β), i.e. stays inside one diagonal step. Neither mechanism supplies this.
* **Reaching nextType (Λ 1) 0, hence Λ 2 0,** needs D i (Λ 1) for every i < w at the type level.
  That is, the head-iteration count must itself run through the depth hierarchy. The existing
  depth argument δ(x) of `deepStem` indexes the depth hierarchy over F₀ at the *operator* level
  (`kfop`, `om`/`kf` restart at `action 0`). A descendant reaching Λ 2 0 would need a
  point-dependent depth that indexes *head iterations* (type-level D) instead.

  This is the precise form of A-R1023's "base restarted over a level-1 point". By §2 even
  restarting over Λ 1 changes nothing for finitely many heads (Gam (Λ 1) = Gam f0). What
  matters is the transfinite head count, not the base.
* Whether such a descendant exists among Step0 descendants of `block` is the open lower-side
  question. Whether it cannot exist, i.e. gain 2 ≤ Wd, or < nextType (Λ 1) 0, is the open
  upper-side question. The upper side needs, at minimum, the upper-bound form of `deep_lifts`:
  depth β over a lifter along Lw L0 α lifts *at most* along Lw L0 (α + ω^β).

## 4. Updated position

PROVED chain:

    Λ 1 0 < Γ(f0) = Gm 1 0 ≤ Gm 2 0 ≤ … ≤ sup_n Gm n 0 = Wd = D 1 (Λ 1) 1 ≤ gain 2,
    Wd < nextType (Λ 1) 0 ≤ Λ 2 0 ≤ towerMinimum 2 < howardThreshold.

Open both ways: gain 2 vs Λ 2 0, vs sup_n Λ n 0, and vs BHO.
