import LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Universal `covBy`-Obstruction to
# Single-Point `resetAt` and Contiguous `covBy`-Block Reset (`resetCovBlock`) Reduction

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`Covers S_I S_I` / `PosCovers S_I^+ S_I^+`) unconditionally in ZFC on arbitrary
well-orders `[LinearOrder Ω] [WellFoundedLT Ω]`.

## Main results

1. **Universal all-step `covBy`-obstruction to single-point `resetAt q f`:**
   - `not_fact_map_resetAt_of_covBy_to_q`: for any `l ≥ 1`, `q ⋖ p`, `i + l + 2 < ys.length`,
     `ys[i] ⋖ ys[i + 1] ≤ q`, `ys[i + l] = q`, `ys[i + l + 1] = p`, and any `f` strictly
     monotone on `F ⊇ ys` fixing `< q` with `q < f q`, `¬ Fact (ys.map (resetAt q f)) l`.
   - `not_fact_map_resetAt_of_covBy_step_one`: specialization to `l = 1` (`r ⋖ q ⋖ p`,
     `i + 3 < ys.length`, `ys[i] = r`, `ys[i + 1] = q`, `ys[i + 2] = p`).
   - `fact_map_resetAt_forces_fix_of_covBy_to_q`: if `resetAt q f` preserves such a `Fact`,
     then `f q = q` (single-point reset cannot repair a genuinely moving copy).

2. **Contiguous `covBy`-block `InCovBlock q F` and block reset `resetCovBlock q F f`:**
   - `InCovBlock q F`: finite contiguous `covBy`-chain inside `F` starting at `q`.
   - `inCovBlock_downward_closed` (convexity in `F ∩ Ici q`), `inCovBlock_le_map`
     (`u ≤ f u` for all `u ∈ InCovBlock q F` when `f r = r` and `f` is strictly monotone on `F`).
   - `resetCovBlock_strictMono_fix_bound`: strict monotonicity on `F`, fixes `< p` (and all of
     `InCovBlock q F`), and `< B`-bounded automatically from `∀ x ∈ F, f x < B`.

3. **Complete `dropLast` fixity for step-1 `Fact`s containing `r ⋖ q`:**
   - `fact_step_one_dropLast_in_covBlock`: every `y ∈ ys.dropLast` of a `Fact ys 1` containing
     `r` and `q` satisfies `y < q ∨ InCovBlock q F y`.
   - `map_resetCovBlock_dropLast_eq_self_of_step_one_covBy` and
     `map_resetCovBlock_eq_dropLast_append_of_step_one_covBy`: `resetCovBlock q F f` fixes
     `ys.dropLast` verbatim and acts on `ys` as a pure top-lift (and as the identity whenever
     `ys.getLast ∈ InCovBlock q F`).

4. **Block-crossing successor-insertion reductions (and exact `↔` for all finite `covBy`-successors):**
   - `finSuccAbove_posCovers_of_block_reset`, `succInsert_pos_of_block_reset`,
     `finSuccAbove_covers_of_block_reset`, `succInsert_signed_of_block_reset`: unconditional
     reductions of `PosCovers t B` / `Covers t B` (for every finite `covBy`-successor `t` of `q`)
     to `resetCovBlock q F f` on `IsBlockCrossingFactAt q F ys l`.
   - `finSuccAbove_posCovers_iff_block_reset`, `finSuccAbove_covers_iff_block_reset`: exact (`↔`)
     characterizations under `[NoMaxOrder Ω]`.
   - `blockCrossing_step_one_covBy_is_top_lift`: every block-crossing step-1 `Fact` containing
     `r ⋖ q` is a pure top-lift `ys.dropLast ++ [f (ys.getLast hne)]`.

5. **Upper-sliding separation of `InCovBlock q F`:**
   - `inCovBlock_lt_of_slideUpper` & `exists_posCopy_separating_covBlock_of_slideUpper`:
     under `SlideUpperPos q d`, every finite `F ⊇ {r, q}` admits a `PosCopy q F f` below `d`
     separating `InCovBlock q F` strictly below `f q`.

6. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreCovBlockReset

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreSignedRestart
open LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Universal All-Step `covBy`-Obstruction to Single-Point `resetAt q f` -/

section SinglePointResetObstruction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Universal all-step `covBy`-obstruction to single-point `resetAt q f`:**
if `l ≥ 1`, `q ⋖ p`, `i + l + 2 < ys.length`, `ys[i] ⋖ ys[i + 1] ≤ q`, `ys[i + l] = q`,
and `ys[i + l + 1] = p`, then for ANY `f` strictly monotone on `F ⊇ ys` fixing `< q` with
`q < f q`, the single-point reset `ys.map (resetAt q f)` is NEVER a `Fact` at step `l`. -/
theorem not_fact_map_resetAt_of_covBy_to_q {q p : Ω} {ys : List Ω} {l i : ℕ}
    {F : Finset Ω} {f : Ω → Ω}
    (hqp : q ⋖ p) (hl : 1 ≤ l) (hi : i + l + 2 < ys.length)
    (hcov : ys[i]'(by omega) ⋖ ys[i + 1]'(by omega))
    (hi1_le : ys[i + 1]'(by omega) ≤ q)
    (hil : ys[i + l]'(by omega) = q)
    (hil1 : ys[i + l + 1]'(by omega) = p)
    (hsub : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hq_lt : q < f q) :
    ¬ Fct (ys.map (resetAt q f)) l := by
  classical
  intro hf_map
  have hlen_map : (ys.map (resetAt q f)).length = ys.length := List.length_map ..
  have hi_map : i + l + 2 < (ys.map (resetAt q f)).length := by omega
  have hi_lt_q : ys[i]'(by omega) < q := hcov.lt.trans_le hi1_le
  have hmap_i : (ys.map (resetAt q f))[i]'(by omega) = ys[i]'(by omega) := by
    rw [List.getElem_map, resetAt_of_ne q f hi_lt_q.ne,
      hfix _ (hsub _ (List.getElem_mem _)) hi_lt_q]
  have hmap_i1 : (ys.map (resetAt q f))[i + 1]'(by omega) = ys[i + 1]'(by omega) := by
    rw [List.getElem_map]
    rcases hi1_le.lt_or_eq with hlt | heq
    · rw [resetAt_of_ne q f hlt.ne, hfix _ (hsub _ (List.getElem_mem _)) hlt]
    · rw [heq, resetAt_self]
  have hcov_map : (ys.map (resetAt q f))[i]'(by omega) ⋖
      (ys.map (resetAt q f))[i + 1]'(by omega) := by
    rw [hmap_i, hmap_i1]; exact hcov
  have hshift := covBy_shift_of_fact hf_map hi_map hcov_map
  have hmap_il : (ys.map (resetAt q f))[i + l]'(by omega) = q := by
    rw [List.getElem_map, hil, resetAt_self]
  have hmap_il1 : (ys.map (resetAt q f))[i + 1 + l]'(by omega) = f p := by
    have hidx : i + 1 + l = i + l + 1 := by omega
    rw [List.getElem_map]
    simp only [hidx, hil1]
    exact resetAt_of_ne q f hqp.lt.ne'
  rw [hmap_il, hmap_il1] at hshift
  have hqF : q ∈ F := hil ▸ hsub _ (List.getElem_mem (by omega))
  have hpF : p ∈ F := hil1 ▸ hsub _ (List.getElem_mem (by omega))
  have hp_le_fq : p ≤ f q := by
    by_contra hnot
    exact hqp.2 hq_lt (not_le.mp hnot)
  have hp_lt_fp : p < f p := hp_le_fq.trans_lt (hmono q hqF p hpF hqp.lt)
  exact hshift.2 hqp.lt hp_lt_fp

/-- **Step-1 specialization (`l = 1`):** for `r ⋖ q ⋖ p`, if `r, q, p` sit strictly below the
top of `ys` (`i + 3 < ys.length`, `ys[i] = r`, `ys[i + 1] = q`, `ys[i + 2] = p`) and `q < f q`,
then `¬ Fact (ys.map (resetAt q f)) 1`. -/
theorem not_fact_map_resetAt_of_covBy_step_one {r q p : Ω} {ys : List Ω} {i : ℕ}
    {F : Finset Ω} {f : Ω → Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hi : i + 3 < ys.length)
    (hzi : ys[i]'(by omega) = r)
    (hzi1 : ys[i + 1]'(by omega) = q)
    (hzi2 : ys[i + 2]'(by omega) = p)
    (hsub : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hq_lt : q < f q) :
    ¬ Fct (ys.map (resetAt q f)) 1 :=
  not_fact_map_resetAt_of_covBy_to_q hqp le_rfl (by omega)
    (by rw [hzi, hzi1]; exact hrq) hzi1.le hzi1 hzi2 hsub hmono hfix hq_lt

/-- **Contrapositive rigidity:** if `f` is a `PosCopy q F f` (with `r ⋖ q ⋖ p`, `r ∈ F`)
and `resetAt q f` preserves a `Fact ys l` of the above shape, then `f` must already fix `q`. -/
theorem fact_map_resetAt_forces_fix_of_covBy_to_q {r q p : Ω} {ys : List Ω} {l i : ℕ}
    {F : Finset Ω} {f : Ω → Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hrF : r ∈ F) (hl : 1 ≤ l) (hi : i + l + 2 < ys.length)
    (hcov : ys[i]'(by omega) ⋖ ys[i + 1]'(by omega))
    (hi1_le : ys[i + 1]'(by omega) ≤ q)
    (hil : ys[i + l]'(by omega) = q)
    (hil1 : ys[i + l + 1]'(by omega) = p)
    (hsub : ∀ y ∈ ys, y ∈ F)
    (cf : PosCopy q F f)
    (hpres : Fct (ys.map (resetAt q f)) l) :
    f q = q := by
  have hqF : q ∈ F := hil ▸ hsub _ (List.getElem_mem (by omega))
  have hfr : f r = r := cf.2.1 r hrF hrq.lt
  have hqf : q ≤ f q := by
    by_contra hnot
    exact hrq.2 (hfr ▸ cf.1 r hrF q hqF hrq.lt) (not_le.mp hnot)
  rcases hqf.eq_or_lt with heq | hlt
  · exact heq.symm
  · exact (not_fact_map_resetAt_of_covBy_to_q hqp hl hi hcov hi1_le hil hil1
      hsub cf.1 cf.2.1 hlt hpres).elim

end SinglePointResetObstruction

/-! ### 2. Contiguous `covBy`-Block `InCovBlock q F` and Block Reset `resetCovBlock q F f` -/

section CovBlockReset

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The maximal contiguous `covBy`-chain inside `F` starting at `q`. -/
inductive InCovBlock (q : Ω) (F : Finset Ω) : Ω → Prop
  | base (hq : q ∈ F) : InCovBlock q F q
  | step {x y : Ω} (hx : InCovBlock q F x) (hy : y ∈ F) (hcov : x ⋖ y) : InCovBlock q F y

theorem inCovBlock_mem {q : Ω} {F : Finset Ω} {x : Ω} (h : InCovBlock q F x) : x ∈ F := by
  induction h with
  | base hq => exact hq
  | step _ hy _ => exact hy

theorem inCovBlock_ge {q : Ω} {F : Finset Ω} {x : Ω} (h : InCovBlock q F x) : q ≤ x := by
  induction h with
  | base _ => exact le_rfl
  | step _ _ hcov ih => exact ih.trans hcov.lt.le

/-- When `r ⋖ q`, every element of `InCovBlock q F` is itself a successor (`∃ v, v ⋖ x`). -/
theorem inCovBlock_exists_covBy_pred {r q : Ω} (hrq : r ⋖ q) {F : Finset Ω} {x : Ω}
    (h : InCovBlock q F x) : ∃ v : Ω, v ⋖ x := by
  cases h with
  | base _ => exact ⟨r, hrq⟩
  | step _ _ hcov => exact ⟨_, hcov⟩

/-- Convexity / downward closure of `InCovBlock q F` above `q`: if `y ∈ InCovBlock q F`
and `q ≤ x ≤ y`, then `x ∈ InCovBlock q F` (in particular `x ∈ F` automatically). -/
theorem inCovBlock_downward_closed {q : Ω} {F : Finset Ω} {x y : Ω}
    (hy : InCovBlock q F y) (hqx : q ≤ x) (hxy : x ≤ y) :
    InCovBlock q F x := by
  induction hy with
  | base hq =>
    have : x = q := le_antisymm hxy hqx
    subst this; exact InCovBlock.base hq
  | @step u v hu hv hcov ih =>
    rcases hxy.eq_or_lt with rfl | hlt
    · exact InCovBlock.step hu hv hcov
    · have hxu : x ≤ u := by
        by_contra hnot
        exact hcov.2 (not_le.mp hnot) hlt
      exact ih hxu

/-- Contrapositive form: any `x` below some `y ∈ InCovBlock q F` that is NOT in
`InCovBlock q F` must satisfy `x < q`. -/
theorem lt_q_of_not_inCovBlock_of_lt {q : Ω} {F : Finset Ω} {x y : Ω}
    (hxnot : ¬ InCovBlock q F x) (hy : InCovBlock q F y) (hxy : x < y) :
    x < q := by
  by_contra hnot
  exact hxnot (inCovBlock_downward_closed hy (not_lt.mp hnot) hxy.le)

/-- Every element of `InCovBlock q F` satisfies `x ≤ f x` for any strictly monotone `f` on `F`
with `f r = r` (`r ⋖ q`, `r ∈ F`). -/
theorem inCovBlock_le_map {r q : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hrq : r ⋖ q) (hrF : r ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfr : f r = r) {x : Ω} (hx : InCovBlock q F x) : x ≤ f x := by
  induction hx with
  | base hq =>
    by_contra hnot
    exact hrq.2 (hfr ▸ hmono r hrF q hq hrq.lt) (not_le.mp hnot)
  | @step u v hu hv hcov ih =>
    have hlt : u < f v := ih.trans_lt (hmono u (inCovBlock_mem hu) v hv hcov.lt)
    by_contra hnot
    exact hcov.2 hlt (not_le.mp hnot)

/-- Block reset of `f` on `F` at `q`: fix the entire contiguous `covBy`-block `InCovBlock q F`,
and act by `f` everywhere else. -/
noncomputable def resetCovBlock (q : Ω) (F : Finset Ω) (f : Ω → Ω) (x : Ω) : Ω := by
  classical
  exact if InCovBlock q F x then x else f x

theorem resetCovBlock_of_in {q : Ω} {F : Finset Ω} {f : Ω → Ω} {x : Ω}
    (hx : InCovBlock q F x) : resetCovBlock q F f x = x := by
  classical
  simp [resetCovBlock, hx]

theorem resetCovBlock_of_not_in {q : Ω} {F : Finset Ω} {f : Ω → Ω} {x : Ω}
    (hx : ¬ InCovBlock q F x) : resetCovBlock q F f x = f x := by
  classical
  simp [resetCovBlock, hx]

theorem resetCovBlock_self {q : Ω} {F : Finset Ω} {f : Ω → Ω} (hq : q ∈ F) :
    resetCovBlock q F f q = q :=
  resetCovBlock_of_in (InCovBlock.base hq)

theorem resetCovBlock_eq_self_of_lt {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hfix : ∀ x ∈ F, x < q → f x = x) {x : Ω} (hxF : x ∈ F) (hxq : x < q) :
    resetCovBlock q F f x = x := by
  have hnot : ¬ InCovBlock q F x := fun h => not_lt_of_ge (inCovBlock_ge h) hxq
  rw [resetCovBlock_of_not_in hnot, hfix x hxF hxq]

/-- **Order-preservation, `< p`-fixing, and automatic `< B`-bounding of `resetCovBlock q F f`:**
no separate `q < B` or limit assumption on `B` is needed, because `x ≤ f x < B` holds
automatically on `InCovBlock q F`. -/
theorem resetCovBlock_strictMono_fix_bound {r q p B : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hrF : r ∈ F) (hqF : q ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hlt : ∀ x ∈ F, f x < B) :
    (∀ x ∈ F, ∀ y ∈ F, x < y → resetCovBlock q F f x < resetCovBlock q F f y) ∧
    (∀ x ∈ F, x < p → resetCovBlock q F f x = x) ∧
    (∀ x ∈ F, resetCovBlock q F f x < B) := by
  have hfr : f r = r := hfix r hrF hrq.lt
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxb : InCovBlock q F x <;> by_cases hyb : InCovBlock q F y
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_in hyb]; exact hxy
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_not_in hyb]
      exact (inCovBlock_le_map hrq hrF hmono hfr hxb).trans_lt (hmono x hx y hy hxy)
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_in hyb]
      have hxq : x < q := lt_q_of_not_inCovBlock_of_lt hxb hyb hxy
      rw [hfix x hx hxq]
      exact hxy
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_not_in hyb]
      exact hmono x hx y hy hxy
  · intro x hx hxp
    have hxq : x ≤ q := by
      by_contra hnot
      exact hqp.2 (not_le.mp hnot) hxp
    rcases hxq.lt_or_eq with hltq | rfl
    · exact resetCovBlock_eq_self_of_lt hfix hx hltq
    · exact resetCovBlock_self hqF
  · intro x hx
    by_cases hxb : InCovBlock q F x
    · rw [resetCovBlock_of_in hxb]
      exact (inCovBlock_le_map hrq hrF hmono hfr hxb).trans_lt (hlt x hx)
    · rw [resetCovBlock_of_not_in hxb]
      exact hlt x hx

/-- `resetCovBlock q F f` is the identity on every list `ys ⊆ F` whose elements are all
`< q` or in `InCovBlock q F`. -/
theorem map_resetCovBlock_eq_self_of_lt_or_in {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hfix : ∀ x ∈ F, x < q → f x = x) {ys : List Ω}
    (hsub : ∀ y ∈ ys, y ∈ F)
    (hall : ∀ y ∈ ys, y < q ∨ InCovBlock q F y) :
    ys.map (resetCovBlock q F f) = ys := by
  conv_rhs => rw [← List.map_id ys]
  refine List.map_congr_left fun y hy => ?_
  rcases hall y hy with hlt | hin
  · exact resetCovBlock_eq_self_of_lt hfix (hsub y hy) hlt
  · exact resetCovBlock_of_in hin

/-- `resetCovBlock q F f` agrees with `f` on every list disjoint from `InCovBlock q F`. -/
theorem map_resetCovBlock_eq_map_of_disjoint {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    {ys : List Ω} (hdisj : ∀ y ∈ ys, ¬ InCovBlock q F y) :
    ys.map (resetCovBlock q F f) = ys.map f :=
  List.map_congr_left fun y hy => resetCovBlock_of_not_in (hdisj y hy)

end CovBlockReset

/-! ### 3. Complete `dropLast` Fixity for Step-1 `Fact`s Containing `r ⋖ q` -/

section StepOneDropLastFixity

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Step-1 `dropLast` rigidity:** if `Fact ys 1` holds with `ys ⊆ F`, `r ⋖ q`, `r ∈ ys`,
and `q ∈ ys`, then EVERY element `y ∈ ys.dropLast` satisfies `y < q ∨ InCovBlock q F y`. -/
theorem fact_step_one_dropLast_in_covBlock {r q : Ω} {F : Finset Ω} {ys : List Ω}
    (hrq : r ⋖ q) (hsub : ∀ y ∈ ys, y ∈ F) (hf : Fct ys 1)
    (hr_mem : r ∈ ys) (hq_mem : q ∈ ys) :
    ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
  have hsh := fact_shape hf
  have hpw : ys.Pairwise (· < ·) := hsh.1
  obtain ⟨ir, hir, hyr⟩ := List.getElem_of_mem hr_mem
  obtain ⟨iq, hiq, hyq⟩ := List.getElem_of_mem hq_mem
  have hir_lt_iq : ir < iq := by
    by_contra hnot
    rcases (not_lt.mp hnot).eq_or_lt with rfl | hgt
    · exact hrq.lt.ne (hyr.symm.trans hyq)
    · have := List.pairwise_iff_getElem.mp hpw iq ir hiq hir hgt
      rw [hyq, hyr] at this
      exact lt_asymm hrq.lt this
  have hiq_eq : iq = ir + 1 := by
    by_contra hne
    have hstep : ir + 1 < iq := by omega
    have h1 := List.pairwise_iff_getElem.mp hpw ir (ir + 1) hir (by omega) (by omega)
    have h2 := List.pairwise_iff_getElem.mp hpw (ir + 1) iq (by omega) hiq hstep
    rw [hyr] at h1; rw [hyq] at h2
    exact hrq.2 h1 h2
  have hys_ir1 : ys[ir + 1]'(by omega) = q := by
    simpa [hiq_eq] using hyq
  have hcov0 : ys[ir]'(by omega) ⋖ ys[ir + 1]'(by omega) := by
    rw [hyr, hys_ir1]; exact hrq
  have htail_in : ∀ k : ℕ, (hk : ir + 1 + k < ys.length - 1) →
      InCovBlock q F (ys[ir + 1 + k]'(by omega)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : ys[ir + 1 + 0]'(by omega) = q := by
        simpa [hiq_eq] using hyq
      rw [hmem]
      exact InCovBlock.base (hsub q hq_mem)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hbound : ir + (k + 1) * 1 + 2 < ys.length := by omega
      have hshift := covBy_iter_shift_of_fact hf (k + 1) hbound hcov0
      have hcov_step : ys[ir + 1 + k]'(by omega) ⋖ ys[ir + 1 + (k + 1)]'(by omega) := by
        convert hshift using 2 <;> omega
      exact InCovBlock.step hprev (hsub _ (List.getElem_mem (by omega))) hcov_step
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [List.getElem_dropLast hj]
  rw [List.length_dropLast] at hj
  by_cases hj_lt : j < iq
  · left
    have := List.pairwise_iff_getElem.mp hpw j iq (by omega) hiq hj_lt
    rwa [hyq] at this
  · right
    have hj_ge : ir + 1 ≤ j := by omega
    have hEq : ir + 1 + (j - (ir + 1)) = j := by omega
    have hin := htail_in (j - (ir + 1)) (by omega)
    simpa [hEq] using hin

/-- `resetCovBlock q F f` fixes `ys.dropLast` verbatim for every `Fact ys 1` containing
`r` and `q` (`r ⋖ q`). -/
theorem map_resetCovBlock_dropLast_eq_self_of_step_one_covBy {r q : Ω} {F : Finset Ω}
    {f : Ω → Ω} {ys : List Ω}
    (hrq : r ⋖ q) (hsub : ∀ y ∈ ys, y ∈ F)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hf : Fct ys 1) (hr_mem : r ∈ ys) (hq_mem : q ∈ ys) :
    ys.dropLast.map (resetCovBlock q F f) = ys.dropLast :=
  map_resetCovBlock_eq_self_of_lt_or_in hfix
    (fun y hy => hsub y (List.dropLast_subset ys hy))
    (fact_step_one_dropLast_in_covBlock hrq hsub hf hr_mem hq_mem)

/-- **Pure top-lift action on step-1 `Fact`s containing `r ⋖ q`:**
`ys.map (resetCovBlock q F f) = ys.dropLast ++ [resetCovBlock q F f (ys.getLast hne)]`. -/
theorem map_resetCovBlock_eq_dropLast_append_of_step_one_covBy {r q : Ω} {F : Finset Ω}
    {f : Ω → Ω} {ys : List Ω}
    (hrq : r ⋖ q) (hsub : ∀ y ∈ ys, y ∈ F)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hf : Fct ys 1) (hr_mem : r ∈ ys) (hq_mem : q ∈ ys) (hne : ys ≠ []) :
    ys.map (resetCovBlock q F f) = ys.dropLast ++ [resetCovBlock q F f (ys.getLast hne)] := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.map_append, List.map_singleton,
    map_resetCovBlock_dropLast_eq_self_of_step_one_covBy hrq hsub hfix hf hr_mem hq_mem]

/-- When the top of a step-1 `Fact ys 1` containing `r ⋖ q` also lies in `InCovBlock q F`,
`resetCovBlock q F f` is literally the identity on `ys`. -/
theorem map_resetCovBlock_eq_self_of_step_one_covBy_top_in {r q : Ω} {F : Finset Ω}
    {f : Ω → Ω} {ys : List Ω}
    (hrq : r ⋖ q) (hsub : ∀ y ∈ ys, y ∈ F)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hf : Fct ys 1) (hr_mem : r ∈ ys) (hq_mem : q ∈ ys) (hne : ys ≠ [])
    (htop : InCovBlock q F (ys.getLast hne)) :
    ys.map (resetCovBlock q F f) = ys := by
  rw [map_resetCovBlock_eq_dropLast_append_of_step_one_covBy hrq hsub hfix hf hr_mem hq_mem hne,
    resetCovBlock_of_in htop, List.dropLast_append_getLast hne]

end StepOneDropLastFixity


/-! ### 4. Block-Crossing Successor-Insertion Reductions -/

section BlockCrossingResetReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Local helper: strict monotonicity on `F ⊇ ys` preserves and reflects `Shape`. -/
private lemma shape_map_of_strictMono_local {F : Finset Ω} {g : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hg : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y) (hys : ∀ y ∈ ys, y ∈ F) :
    Shape (ys.map g) l ↔ Shape ys l := by
  constructor
  · intro hsh
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hm := List.pairwise_iff_getElem.mp hsh.1 i j (by simpa using hi) (by simpa using hj) hij
      rw [List.getElem_map, List.getElem_map] at hm
      by_contra hnot
      rcases (not_lt.mp hnot).eq_or_lt with heq | hgt
      · exact lt_irrefl _ (heq ▸ hm)
      · exact lt_asymm hm (hg _ (hys _ (List.getElem_mem hj)) _ (hys _ (List.getElem_mem hi)) hgt)
    · simpa using hsh.2
  · intro hsh
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.getElem_map, List.getElem_map]
      exact hg _ (hys _ (List.getElem_mem (by simpa using hi)))
        _ (hys _ (List.getElem_mem (by simpa using hj)))
        (List.pairwise_iff_getElem.mp hsh.1 i j (by simpa using hi) (by simpa using hj) hij)
    · simpa using hsh.2

/-- A nontrivial list `ys` is **block-crossing at `(q, F)`** when `l + 2 ≤ ys.length` and `ys`
simultaneously meets `< q`, `InCovBlock q F`, and `(F ∩ Ioi q) \ InCovBlock q F`. -/
def IsBlockCrossingFactAt (q : Ω) (F : Finset Ω) (ys : List Ω) (l : ℕ) : Prop :=
  l + 2 ≤ ys.length ∧
    (∃ x ∈ ys, x < q) ∧
    (∃ u ∈ ys, InCovBlock q F u) ∧
    (∃ y ∈ ys, ¬ InCovBlock q F y ∧ q < y)

/-- **Local helper:** any nontrivial `Fact ys l` (`l + 2 ≤ ys.length`) containing an element of
`InCovBlock q F` (with `r ⋖ q` and `ys ⊆ F`) must contain an element `< q`. -/
private lemma exists_lt_of_nontrivial_mem_covBlock {r q : Ω} {F : Finset Ω} {ys : List Ω} {l : ℕ}
    (hrq : r ⋖ q) (hfy : Fct ys l) (hlen : l + 2 ≤ ys.length)
    {u : Ω} (hu_mem : u ∈ ys) (hu_in : InCovBlock q F u) :
    ∃ x ∈ ys, x < q := by
  by_contra hno
  push Not at hno
  have hsh := fact_shape hfy
  have hpos : 0 < ys.length := by omega
  have h0_mem : ys[0]'hpos ∈ ys := List.getElem_mem hpos
  have h0_ge_q : q ≤ ys[0]'hpos := hno _ h0_mem
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu_mem
  have h0_le_u : ys[0]'hpos ≤ ys[iu]'hiu := by
    by_cases hiu0 : iu = 0
    · subst hiu0; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsh.1 0 iu hpos hiu (by omega)).le
  have h0_in : InCovBlock q F (ys[0]'hpos) :=
    inCovBlock_downward_closed hu_in h0_ge_q h0_le_u
  obtain ⟨w, hw⟩ := inCovBlock_exists_covBy_pred hrq h0_in
  exact not_covBy_head_of_fact hfy hlen w hw

/-- Monotonicity of `InCovBlock q F` in the ambient finset `F`. -/
theorem inCovBlock_mono {q : Ω} {F₁ F₂ : Finset Ω} (hsub : F₁ ⊆ F₂) {u : Ω}
    (hu : InCovBlock q F₁ u) : InCovBlock q F₂ u := by
  induction hu with
  | base hq => exact InCovBlock.base (hsub hq)
  | step _ hb hcov ih => exact InCovBlock.step ih (hsub hb) hcov

/-- Finite `covBy`-chain strictly above `q`: `FinSuccAbove q t` holds iff `t` is reached from
`q` by finitely many (`≥ 1`) `covBy` steps. -/
inductive FinSuccAbove (q : Ω) : Ω → Prop
  | cov {t : Ω} (h : q ⋖ t) : FinSuccAbove q t
  | step {u t : Ω} (hu : FinSuccAbove q u) (hut : u ⋖ t) : FinSuccAbove q t

theorem finSuccAbove_lt {q t : Ω} (h : FinSuccAbove q t) : q < t := by
  induction h with
  | cov hqt => exact hqt.lt
  | step _ hut ih => exact ih.trans hut.lt

/-- Every `t` with `FinSuccAbove q t` is the immediate successor of the top of a finite
`covBy`-chain `C` starting at `q` that covers the entire interval `[q, t)`. -/
theorem finSuccAbove_exists_chain {q t : Ω} (h : FinSuccAbove q t) :
    ∃ C : Finset Ω, ∃ m ∈ C,
      InCovBlock q C m ∧ m ⋖ t ∧ ∀ x, q ≤ x → x < t → x ∈ C := by
  classical
  induction h with
  | cov hqt =>
    refine ⟨{q}, q, Finset.mem_singleton_self q,
      InCovBlock.base (Finset.mem_singleton_self q), hqt, ?_⟩
    intro x hqx hxt
    have hxq : x = q := le_antisymm (by
      by_contra hnot
      exact hqt.2 (not_le.mp hnot) hxt) hqx
    simp [hxq]
  | step hu hut ih =>
    rename_i u t'
    obtain ⟨C, m, hmC, hm_in, hmu, hcov_u⟩ := ih
    refine ⟨insert u C, u, Finset.mem_insert_self u C, ?_, hut, ?_⟩
    · exact InCovBlock.step (inCovBlock_mono (Finset.subset_insert u C) hm_in)
        (Finset.mem_insert_self u C) hmu
    · intro x hqx hxt
      have hxu : x ≤ u := by
        by_contra hnot
        exact hut.2 (not_le.mp hnot) hxt
      rcases hxu.eq_or_lt with rfl | hlt
      · exact Finset.mem_insert_self x C
      · exact Finset.mem_insert_of_mem (hcov_u x hqx hlt)

/-- **Positive block-reset successor-insertion reduction (all finite `covBy`-successors):**
if every finite `F ⊇ {r, q}` admits a `PosCopy q F f` below `B` whose `resetCovBlock q F f`
preserves `Fact` on block-crossing lists `IsBlockCrossingFactAt q F ys l`, then `PosCovers t B`
holds for EVERY `t` with `FinSuccAbove q t` (in particular for `q ⋖ p`). No separate `q < B`
or limit assumption on `B` is needed. -/
theorem finSuccAbove_posCovers_of_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
          Fct ys l → Fct (ys.map (resetCovBlock q F f)) l) :
    ∀ t, FinSuccAbove q t → PosCovers t B := by
  classical
  intro t ht F₀
  obtain ⟨C, m, hmC, hm_in, hmt, hcov_t⟩ := finSuccAbove_exists_chain ht
  let F : Finset Ω := insert r (C ∪ F₀)
  have hrF : r ∈ F := Finset.mem_insert_self _ _
  have hCF : C ⊆ F := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left F₀ hx)
  have hF₀F : F₀ ⊆ F := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right C hx)
  have hqC : q ∈ C := hcov_t q le_rfl (finSuccAbove_lt ht)
  have hqF : q ∈ F := hCF hqC
  obtain ⟨f, cf, hlt, hreset_blk⟩ := h F hrF hqF
  have hfr : f r = r := cf.2.1 r hrF hrq.lt
  have hmono_g : ∀ x ∈ F, ∀ y ∈ F, x < y → resetCovBlock q F f x < resetCovBlock q F f y := by
    intro x hx y hy hxy
    by_cases hxb : InCovBlock q F x <;> by_cases hyb : InCovBlock q F y
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_in hyb]; exact hxy
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_not_in hyb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (cf.1 x hx y hy hxy)
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_in hyb]
      have hxq : x < q := lt_q_of_not_inCovBlock_of_lt hxb hyb hxy
      rw [cf.2.1 x hx hxq]; exact hxy
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_not_in hyb]
      exact cf.1 x hx y hy hxy
  have hlt_g : ∀ x ∈ F, resetCovBlock q F f x < B := by
    intro x hx
    by_cases hxb : InCovBlock q F x
    · rw [resetCovBlock_of_in hxb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (hlt x hx)
    · rw [resetCovBlock_of_not_in hxb]
      exact hlt x hx
  have hm_in_F : InCovBlock q F m := inCovBlock_mono hCF hm_in
  refine ⟨resetCovBlock q F f, ⟨?_, ?_, ?_⟩, fun x hx => hlt_g x (hF₀F hx)⟩
  · intro x hx y hy hxy
    exact hmono_g x (hF₀F hx) y (hF₀F hy) hxy
  · intro x hx hxt
    by_cases hxq : x < q
    · exact resetCovBlock_eq_self_of_lt cf.2.1 (hF₀F hx) hxq
    · have hqx : q ≤ x := not_lt.mp hxq
      have hxC : x ∈ C := hcov_t x hqx hxt
      have hxm : x ≤ m := by
        by_contra hnot
        exact hmt.2 (not_le.mp hnot) hxt
      have hxin : InCovBlock q F x :=
        inCovBlock_downward_closed hm_in_F hqx hxm
      exact resetCovBlock_of_in hxin
  · intro ys l hys hfy
    have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys y hy)
    by_cases hlen : l + 2 ≤ ys.length
    · by_cases hblk : ∃ u ∈ ys, InCovBlock q F u
      · by_cases hall : ∀ y ∈ ys, y < q ∨ InCovBlock q F y
        · rw [map_resetCovBlock_eq_self_of_lt_or_in cf.2.1 hysF hall]; exact hfy
        · push Not at hall
          obtain ⟨y, hy_mem, hy_ge, hy_notin⟩ := hall
          have hq_lt_y : q < y := by
            rcases hy_ge.eq_or_lt with rfl | hltq
            · exact (hy_notin (InCovBlock.base hqF)).elim
            · exact hltq
          obtain ⟨u, hu_mem, hu_in⟩ := hblk
          have hlt_ex : ∃ x ∈ ys, x < q :=
            exists_lt_of_nontrivial_mem_covBlock hrq hfy hlen hu_mem hu_in
          exact hreset_blk ys l hysF ⟨hlen, hlt_ex, ⟨u, hu_mem, hu_in⟩, ⟨y, hy_mem, hy_notin, hq_lt_y⟩⟩ hfy
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF hfy
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map (resetCovBlock q F f)).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_local hmono_g hysF).mpr (fact_shape hfy)

/-- **Positive block-reset successor-insertion reduction at `r ⋖ q ⋖ p`:**
specialization of `finSuccAbove_posCovers_of_block_reset` to `t = p`. -/
theorem succInsert_pos_of_block_reset {r q p B : Ω} (hrq : r ⋖ q) (hqp : q ⋖ p)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
          Fct ys l → Fct (ys.map (resetCovBlock q F f)) l) :
    PosCovers p B :=
  finSuccAbove_posCovers_of_block_reset hrq h p (FinSuccAbove.cov hqp)

/-- **Signed block-reset successor-insertion reduction (all finite `covBy`-successors):**
signed analogue of `finSuccAbove_posCovers_of_block_reset`. -/
theorem finSuccAbove_covers_of_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
          (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l)) :
    ∀ t, FinSuccAbove q t → Covers t B := by
  classical
  intro t ht F₀
  obtain ⟨C, m, hmC, hm_in, hmt, hcov_t⟩ := finSuccAbove_exists_chain ht
  let F : Finset Ω := insert r (C ∪ F₀)
  have hrF : r ∈ F := Finset.mem_insert_self _ _
  have hCF : C ⊆ F := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left F₀ hx)
  have hF₀F : F₀ ⊆ F := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right C hx)
  have hqC : q ∈ C := hcov_t q le_rfl (finSuccAbove_lt ht)
  have hqF : q ∈ F := hCF hqC
  obtain ⟨f, cf, hlt, hreset_blk⟩ := h F hrF hqF
  have hfr : f r = r := cf.2.1 r hrF hrq.lt
  have hmono_g : ∀ x ∈ F, ∀ y ∈ F, x < y → resetCovBlock q F f x < resetCovBlock q F f y := by
    intro x hx y hy hxy
    by_cases hxb : InCovBlock q F x <;> by_cases hyb : InCovBlock q F y
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_in hyb]; exact hxy
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_not_in hyb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (cf.1 x hx y hy hxy)
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_in hyb]
      have hxq : x < q := lt_q_of_not_inCovBlock_of_lt hxb hyb hxy
      rw [cf.2.1 x hx hxq]; exact hxy
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_not_in hyb]
      exact cf.1 x hx y hy hxy
  have hlt_g : ∀ x ∈ F, resetCovBlock q F f x < B := by
    intro x hx
    by_cases hxb : InCovBlock q F x
    · rw [resetCovBlock_of_in hxb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (hlt x hx)
    · rw [resetCovBlock_of_not_in hxb]
      exact hlt x hx
  have hm_in_F : InCovBlock q F m := inCovBlock_mono hCF hm_in
  refine ⟨resetCovBlock q F f, ⟨?_, ?_, ?_⟩, fun x hx => hlt_g x (hF₀F hx)⟩
  · intro x hx y hy hxy
    exact hmono_g x (hF₀F hx) y (hF₀F hy) hxy
  · intro x hx hxt
    by_cases hxq : x < q
    · exact resetCovBlock_eq_self_of_lt cf.2.1 (hF₀F hx) hxq
    · have hqx : q ≤ x := not_lt.mp hxq
      have hxC : x ∈ C := hcov_t x hqx hxt
      have hxm : x ≤ m := by
        by_contra hnot
        exact hmt.2 (not_le.mp hnot) hxt
      have hxin : InCovBlock q F x :=
        inCovBlock_downward_closed hm_in_F hqx hxm
      exact resetCovBlock_of_in hxin
  · intro ys l hys
    have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys y hy)
    by_cases hlen : l + 2 ≤ ys.length
    · by_cases hblk : ∃ u ∈ ys, InCovBlock q F u
      · by_cases hall : ∀ y ∈ ys, y < q ∨ InCovBlock q F y
        · rw [map_resetCovBlock_eq_self_of_lt_or_in cf.2.1 hysF hall]
        · push Not at hall
          obtain ⟨y, hy_mem, hy_ge, hy_notin⟩ := hall
          have hq_lt_y : q < y := by
            rcases hy_ge.eq_or_lt with rfl | hltq
            · exact (hy_notin (InCovBlock.base hqF)).elim
            · exact hltq
          obtain ⟨u, hu_mem, hu_in⟩ := hblk
          by_cases hlt_ex : ∃ x ∈ ys, x < q
          · exact hreset_blk ys l hysF
              ⟨hlen, hlt_ex, ⟨u, hu_mem, hu_in⟩, ⟨y, hy_mem, hy_notin, hq_lt_y⟩⟩
          · push Not at hlt_ex
            constructor
            · intro hfy
              obtain ⟨x, hx_mem, hxq⟩ :=
                exists_lt_of_nontrivial_mem_covBlock hrq hfy hlen hu_mem hu_in
              exact (not_lt_of_ge (hlt_ex x hx_mem) hxq).elim
            · intro hfy_map
              have hsh_ys : Shape ys l :=
                (shape_map_of_strictMono_local hmono_g hysF).mp (fact_shape hfy_map)
              have hpos : 0 < ys.length := by omega
              have h0_mem : ys[0]'hpos ∈ ys := List.getElem_mem hpos
              have h0_ge_q : q ≤ ys[0]'hpos := hlt_ex _ h0_mem
              obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu_mem
              have h0_le_u : ys[0]'hpos ≤ ys[iu]'hiu := by
                by_cases hiu0 : iu = 0
                · subst hiu0; exact le_rfl
                · exact (List.pairwise_iff_getElem.mp hsh_ys.1 0 iu hpos hiu (by omega)).le
              have h0_in : InCovBlock q F (ys[0]'hpos) :=
                inCovBlock_downward_closed hu_in h0_ge_q h0_le_u
              obtain ⟨w, hw⟩ := inCovBlock_exists_covBy_pred hrq h0_in
              have hhead_eq : (ys.map (resetCovBlock q F f))[0]'(by simpa using hpos) =
                  ys[0]'hpos := by
                rw [List.getElem_map, resetCovBlock_of_in h0_in]
              have hw_map : w ⋖ (ys.map (resetCovBlock q F f))[0]'(by simpa using hpos) := by
                rwa [hhead_eq]
              exact (not_covBy_head_of_fact hfy_map (by simpa using hlen) w hw_map).elim
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map (resetCovBlock q F f)).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort, fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_local hmono_g hysF).symm

/-- **Signed block-reset successor-insertion reduction at `r ⋖ q ⋖ p`:**
specialization of `finSuccAbove_covers_of_block_reset` to `t = p`. -/
theorem succInsert_signed_of_block_reset {r q p B : Ω} (hrq : r ⋖ q) (hqp : q ⋖ p)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
          (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l)) :
    Covers p B :=
  finSuccAbove_covers_of_block_reset hrq h p (FinSuccAbove.cov hqp)

/-- Local helper: in a well-order with `[NoMaxOrder Ω]`, every element `m` has an immediate
`covBy`-successor. -/
private lemma exists_covBy_of_noMaxOrder [NoMaxOrder Ω] (m : Ω) : ∃ t, m ⋖ t := by
  classical
  obtain ⟨b, hmb⟩ := exists_gt m
  let S : Set Ω := {z | m < z}
  have hne : S.Nonempty := ⟨b, hmb⟩
  refine ⟨WellFounded.min wellFounded_lt S hne, ?_, ?_⟩
  · exact WellFounded.min_mem wellFounded_lt S hne
  · intro c hmc hct
    exact wellFounded_lt.not_lt_min S (show c ∈ S from hmc) hct

/-- Local helper: if `InCovBlock q F m` and `m ⋖ t`, then `FinSuccAbove q t`. -/
private lemma finSuccAbove_of_inCovBlock_covBy {q m t : Ω} {F : Finset Ω}
    (hm : InCovBlock q F m) (hmt : m ⋖ t) : FinSuccAbove q t := by
  induction hm generalizing t with
  | base _ => exact FinSuccAbove.cov hmt
  | step _ _ hab ih => exact FinSuccAbove.step (ih hab) hmt

/-- **Exact (`↔`) positive block-reset characterization of all finite `covBy`-successors
above `q` (under `[NoMaxOrder Ω]`):**
`∀ t, FinSuccAbove q t → PosCovers t B` holds iff every finite `F ⊇ {r, q}` admits a
`PosCopy q F f` below `B` whose `resetCovBlock q F f` preserves `Fact` on block-crossing lists. -/
theorem finSuccAbove_posCovers_iff_block_reset [NoMaxOrder Ω] {r q B : Ω} (hrq : r ⋖ q) :
    (∀ t, FinSuccAbove q t → PosCovers t B) ↔
      ∀ F : Finset Ω, r ∈ F → q ∈ F →
        ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
          ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
            Fct ys l → Fct (ys.map (resetCovBlock q F f)) l := by
  classical
  constructor
  · intro hcov F hrF hqF
    let S : Finset Ω := F.filter (InCovBlock q F)
    have hS_ne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqF, InCovBlock.base hqF⟩⟩
    let m : Ω := S.max' hS_ne
    have hmS : m ∈ S := Finset.max'_mem S hS_ne
    have hm_in : InCovBlock q F m := (Finset.mem_filter.mp hmS).2
    obtain ⟨t, hmt⟩ := exists_covBy_of_noMaxOrder m
    have hqt : FinSuccAbove q t := finSuccAbove_of_inCovBlock_covBy hm_in hmt
    obtain ⟨f, cf, hlt⟩ := hcov t hqt F
    have hfix_blk : ∀ u, InCovBlock q F u → f u = u := by
      intro u hu
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨inCovBlock_mem hu, hu⟩
      have hum : u ≤ m := Finset.le_max' S u huS
      exact cf.2.1 u (inCovBlock_mem hu) (hum.trans_lt hmt.lt)
    have hreset_eq : ∀ x, resetCovBlock q F f x = f x := by
      intro x
      by_cases hx : InCovBlock q F x
      · rw [resetCovBlock_of_in hx, hfix_blk x hx]
      · exact resetCovBlock_of_not_in hx
    refine ⟨f, posCopy_mono_param (finSuccAbove_lt hqt).le cf, hlt, fun ys l hys _ hfy => ?_⟩
    have hmap : ys.map (resetCovBlock q F f) = ys.map f :=
      List.map_congr_left fun x _ => hreset_eq x
    rw [hmap]
    exact cf.2.2 ys l hys hfy
  · exact finSuccAbove_posCovers_of_block_reset hrq

/-- **Exact (`↔`) signed block-reset characterization of all finite `covBy`-successors
above `q` (under `[NoMaxOrder Ω]`):** -/
theorem finSuccAbove_covers_iff_block_reset [NoMaxOrder Ω] {r q B : Ω} (hrq : r ⋖ q) :
    (∀ t, FinSuccAbove q t → Covers t B) ↔
      ∀ F : Finset Ω, r ∈ F → q ∈ F →
        ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
          ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsBlockCrossingFactAt q F ys l →
            (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l) := by
  classical
  constructor
  · intro hcov F hrF hqF
    let S : Finset Ω := F.filter (InCovBlock q F)
    have hS_ne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqF, InCovBlock.base hqF⟩⟩
    let m : Ω := S.max' hS_ne
    have hmS : m ∈ S := Finset.max'_mem S hS_ne
    have hm_in : InCovBlock q F m := (Finset.mem_filter.mp hmS).2
    obtain ⟨t, hmt⟩ := exists_covBy_of_noMaxOrder m
    have hqt : FinSuccAbove q t := finSuccAbove_of_inCovBlock_covBy hm_in hmt
    obtain ⟨f, cf, hlt⟩ := hcov t hqt F
    have hfix_blk : ∀ u, InCovBlock q F u → f u = u := by
      intro u hu
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨inCovBlock_mem hu, hu⟩
      have hum : u ≤ m := Finset.le_max' S u huS
      exact cf.2.1 u (inCovBlock_mem hu) (hum.trans_lt hmt.lt)
    have hreset_eq : ∀ x, resetCovBlock q F f x = f x := by
      intro x
      by_cases hx : InCovBlock q F x
      · rw [resetCovBlock_of_in hx, hfix_blk x hx]
      · exact resetCovBlock_of_not_in hx
    refine ⟨f, ⟨cf.1, fun x hx hxq => cf.2.1 x hx (hxq.trans (finSuccAbove_lt hqt)), cf.2.2⟩,
      hlt, fun ys l hys _ => ?_⟩
    have hmap : ys.map (resetCovBlock q F f) = ys.map f :=
      List.map_congr_left fun x _ => hreset_eq x
    rw [hmap]
    exact cf.2.2 ys l hys
  · exact finSuccAbove_covers_of_block_reset hrq

/-- **Block-crossing step-1 `Fact`s containing `r ⋖ q` are pure top-lifts:**
if `Fact ys 1` is block-crossing at `(q, F)` with `r ∈ ys` and `q ∈ ys`, then `ys.getLast`
lies strictly outside `InCovBlock q F` and `ys.map (resetCovBlock q F f) = ys.dropLast ++ [f (ys.getLast hne)]`. -/
theorem blockCrossing_step_one_covBy_is_top_lift {r q : Ω} {F : Finset Ω} {f : Ω → Ω}
    {ys : List Ω} (hrq : r ⋖ q) (hsub : ∀ y ∈ ys, y ∈ F)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hf : Fct ys 1) (hr_mem : r ∈ ys) (hq_mem : q ∈ ys)
    (hbc : IsBlockCrossingFactAt q F ys 1) (hne : ys ≠ []) :
    ¬ InCovBlock q F (ys.getLast hne) ∧
      ys.map (resetCovBlock q F f) = ys.dropLast ++ [f (ys.getLast hne)] := by
  obtain ⟨_, _, _, ⟨y, hy_mem, hy_notin, hq_lt_y⟩⟩ := hbc
  have hdl := fact_step_one_dropLast_in_covBlock hrq hsub hf hr_mem hq_mem
  have hy_eq_last : y = ys.getLast hne := by
    have hmem_split : y ∈ ys.dropLast ++ [ys.getLast hne] := by
      rwa [List.dropLast_append_getLast hne]
    rcases List.mem_append.mp hmem_split with hy_dl | hy_sing
    · rcases hdl y hy_dl with hltq | hin
      · exact (lt_asymm hq_lt_y hltq).elim
      · exact (hy_notin hin).elim
    · exact List.mem_singleton.mp hy_sing
  have hlast_notin : ¬ InCovBlock q F (ys.getLast hne) := hy_eq_last ▸ hy_notin
  refine ⟨hlast_notin, ?_⟩
  rw [map_resetCovBlock_eq_dropLast_append_of_step_one_covBy hrq hsub hfix hf hr_mem hq_mem hne,
    resetCovBlock_of_not_in hlast_notin]

end BlockCrossingResetReduction

/-! ### 5. Upper-Sliding Separation of `InCovBlock q F` -/

section SlideUpperCovBlockSeparation

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Under `SlideUpperPos q d`, every element of the finite contiguous `covBy`-block
`InCovBlock q F` lies strictly below `d`. -/
theorem inCovBlock_lt_of_slideUpper {q d : Ω} {F : Finset Ω} {u : Ω}
    (hsu : SlideUpperPos q d) (hu : InCovBlock q F u) : u < d := by
  classical
  induction hu with
  | base _ => exact hsu.1
  | @step a b _ _ hab ih =>
    obtain ⟨g, _, ha_lt_gq, hlt_d⟩ := hsu.2 {q} a ih
    have hgq_lt : g q < d := hlt_d q (Finset.mem_singleton_self q) hsu.1
    have hb_le_gq : b ≤ g q := by
      by_contra hnot
      exact hab.2 ha_lt_gq (not_le.mp hnot)
    exact hb_le_gq.trans_lt hgq_lt

/-- Under `SlideUpperPos q d`, every finite `F` containing `q` admits a `PosCopy q F g`
below `d` that pushes `q` strictly above the entire contiguous `covBy`-block `InCovBlock q F`. -/
theorem exists_posCopy_separating_covBlock_of_slideUpper {q d : Ω} {F : Finset Ω}
    (hsu : SlideUpperPos q d) (hqF : q ∈ F) :
    ∃ g, PosCopy q F g ∧
      (∀ u, InCovBlock q F u → u < g q) ∧
      (∀ x ∈ F, x < d → g x < d) := by
  classical
  let S : Finset Ω := F.filter (InCovBlock q F)
  have hS_ne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqF, InCovBlock.base hqF⟩⟩
  let m : Ω := S.max' hS_ne
  have hmS : m ∈ S := Finset.max'_mem S hS_ne
  have hm_in : InCovBlock q F m := (Finset.mem_filter.mp hmS).2
  have hm_lt_d : m < d := inCovBlock_lt_of_slideUpper hsu hm_in
  obtain ⟨g, cg, hm_lt_gq, hlt_d⟩ := hsu.2 F m hm_lt_d
  refine ⟨g, cg, ?_, hlt_d⟩
  intro u hu
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨inCovBlock_mem hu, hu⟩
  exact (Finset.le_max' S u huS).trans_lt hm_lt_gq

end SlideUpperCovBlockSeparation

/-! ### 6. `R1Calculator` Kernel Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd1 : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqAddOmega : ONote := ONote.oadd oTwo 1 oOmega
private def oOmegaSqAddOmegaAdd1 : ONote := ONote.oadd oTwo 1 oOmegaAdd1
private def oOmegaSqAddOmegaAdd2 : ONote := ONote.oadd oTwo 1 oOmegaAdd2
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaEndPlus : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccEndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` checks (`by decide`) at `ω`, `ω + 1`, `ω + 2`, `ω + 3`,
`ω²`, `ω² + ω`, `ω² + ω + 1`, `ω^ω`, and `ω^(ω + 1)`. -/
theorem r1check_covblock_landmarks :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaAdd1 = oOmegaAdd1 ∧
    endpoint oOmegaAdd2 = oOmegaAdd2 ∧
    endpoint oOmegaAdd3 = oOmegaAdd3 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    endpoint oOmegaSqAddOmega = oOmegaSqAddOmegaAdd1 ∧
    endpoint oOmegaSqAddOmegaAdd1 = oOmegaSqAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaSqAddOmega, by decide⟩ ⟨oOmegaSqAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSqAddOmega, by decide⟩ ⟨oOmegaSqAddOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEndPlus, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccEnd ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreCovBlockReset

#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.not_fact_map_resetAt_of_covBy_to_q
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.not_fact_map_resetAt_of_covBy_step_one
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.fact_map_resetAt_forces_fix_of_covBy_to_q
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_mem
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_ge
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_exists_covBy_pred
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_downward_closed
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.lt_q_of_not_inCovBlock_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_le_map
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.resetCovBlock_of_in
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.resetCovBlock_of_not_in
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.resetCovBlock_self
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.resetCovBlock_eq_self_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.resetCovBlock_strictMono_fix_bound
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.map_resetCovBlock_eq_self_of_lt_or_in
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.map_resetCovBlock_eq_map_of_disjoint
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.fact_step_one_dropLast_in_covBlock
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.map_resetCovBlock_dropLast_eq_self_of_step_one_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.map_resetCovBlock_eq_dropLast_append_of_step_one_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.map_resetCovBlock_eq_self_of_step_one_covBy_top_in
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_mono
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_exists_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_posCovers_of_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.succInsert_pos_of_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_covers_of_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.succInsert_signed_of_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_posCovers_iff_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.finSuccAbove_covers_iff_block_reset
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.blockCrossing_step_one_covBy_is_top_lift
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.inCovBlock_lt_of_slideUpper
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.exists_posCopy_separating_covBlock_of_slideUpper
#print axioms LogicUnity.CrossRepo.ImageCoreCovBlockReset.r1check_covblock_landmarks
