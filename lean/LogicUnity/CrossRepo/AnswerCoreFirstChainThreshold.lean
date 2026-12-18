/-
  AnswerCoreFirstChainThreshold.lean

  Decides Step 1 of A-R1567 (`ROADMAP.md` Later `HEIGHT COMPARISONS`, `A = C`):
  Does `FirstChartBeyondCycle R` equal `nativeChainIndex 1` (the index `α₁` of
  the least 3-point `<₂`-chain host)?

  Answer: NO — `FirstChartBeyondCycle R < nativeChainIndex 1` strictly (unconditional ZFC).

  Main results (all Lean-checked, zero sorry, standard axioms only):
  1. `beyondCycleCode` (5-point order-2 pattern) and its canonical value
     `beyondCycleValue` / index `beyondCycleBase`.
  2. `beyondCycleBase_eq_firstChartBeyondCycle`:
     `beyondCycleBase = FirstChartBeyondCycle R`.
  3. `firstChartBeyondCycle_muVal_eq`:
     at `β := FirstChartBeyondCycle R`, `muVal R β = (ω : O)^(β * ω + 1)`.
  4. `firstChartBeyondCycle_lhVal_eq`:
     at `β := FirstChartBeyondCycle R`,
     `lhVal β = beyondCycleValue` and
     `lhVal β = nuVal R β ((ω : O)^(β * ω + 1)) + β * (β * ω + 2)`.
  5. `firstChartBeyondCycle_lt_nativeChainIndex_one`:
     `FirstChartBeyondCycle R < nativeChainIndex 1` (deciding Step 1 of A-R1567
     negatively).
  6. `wall_succ_grid_of_wall_in_cell`, `second_cycle_wall`, and
     `no_relative_rowTwo_second_cycle_limit`:
     `Wall (rel1 α) (α * (α * ω + 2))` and `¬ rel2 α x y` for all
     `x < y ≤ α * (α * ω^2)`, raising the uniform relative `<₂`-barrier by a
     full factor of `ω`.
-/

import LogicUnity.CrossRepo.DotWilkenHeightBeyondCycles
import LogicUnity.CrossRepo.DotWilkenHeightChainExponent
import LogicUnity.CrossRepo.DotWilkenHeightForkNormalization

namespace LogicUnity.CrossRepo.AnswerCoreFirstChainThreshold

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Wilken2021
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one
  on_grid rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel1_refl rel1_spec
  proper_rel1_dvd Cover)
open LogicUnity.CrossRepo.RnGammaZero
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnCarlsonRecurrence
open LogicUnity.CrossRepo.RnKappaIndex (laws root Min1 IsLh Wall)
open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1 rows_le rows_refl)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight

/-! ### 1. The 5-point order-2 pattern `beyondCycleCode` -/

/-- Valid 5-point order-2 code witnessing a chart beyond the first cycle limit `α·ω`:
- Row 1: `i = j ∨ i = 0 ∨ (i = 1 ∧ (j = 2 ∨ j = 3))`
- Row 2: `i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4))` -/
@[irreducible] def beyondCycleCode : ℕ :=
  encodeMatrix 2 5 (fun r i j =>
    match r with
    | 1 => decide (i = j ∨ i = 0 ∨ (i = 1 ∧ (j = 2 ∨ j = 3)))
    | _ => decide (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4))))

theorem beyondCycleCode_size : size beyondCycleCode = 5 := by
  unfold beyondCycleCode; exact size_encodeMatrix _ _ _

theorem beyondCycleCode_first {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel beyondCycleCode 1 i j ↔ (i = j ∨ i = 0 ∨ (i = 1 ∧ (j = 2 ∨ j = 3))) := by
  unfold beyondCycleCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem beyondCycleCode_second {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel beyondCycleCode 2 i j ↔ (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4))) := by
  unfold beyondCycleCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- `beyondCycleCode` is a valid order-2 pattern (`pattern 2 beyondCycleCode`). -/
theorem beyondCycleCode_pattern : pattern 2 beyondCycleCode := by
  refine ⟨by rw [beyondCycleCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [beyondCycleCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel beyondCycleCode 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, beyondCycleCode_first hx hx, beyondCycleCode_first hx hy,
      beyondCycleCode_first hy hz, beyondCycleCode_first hx hz, hz0]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp
  · simp only [show 1 + 1 = 2 from rfl, beyondCycleCode_second hx hx,
      beyondCycleCode_second hx hy, beyondCycleCode_second hy hz, beyondCycleCode_second hx hz,
      beyondCycleCode_first hx hy, beyondCycleCode_first hy hz]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp

/-- Canonical unmarked value `V(beyondCycleCode)` and its `valueIndex`. -/
noncomputable def beyondCycleValue : O := canonicalValue 2 beyondCycleCode

theorem beyondCycleValue_mem : beyondCycleValue ∈ canonicalRange 2 :=
  ⟨beyondCycleCode, beyondCycleCode_pattern, rfl⟩

noncomputable def beyondCycleCanon : canonicalRange 2 :=
  ⟨beyondCycleValue, beyondCycleValue_mem⟩

noncomputable def beyondCycleBase : O := valueIndex beyondCycleCanon

theorem beyondCycleValue_spec {R : Rows} (hR : presents (· ≤ 2) false R) :
    valueIs R 2 beyondCycleCode beyondCycleValue := by
  rw [beyondCycleValue, ← codeValue_eq_canonical hR beyondCycleCode_pattern]
  exact codeValue_valueIs hR beyondCycleCode_pattern

/-- The 5-point configuration corresponding to `beyondCycleCode`. -/
def BeyondCyclePat (R : Rows) (p0 p1 p2 p3 p4 : O) : Prop :=
  p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
    R 2 p0 p1 ∧ R 2 p0 p2 ∧ R 2 p0 p4 ∧ R 1 p1 p3

theorem beyondCycleValue_le_of_pat {R : Rows} (hR : presents (· ≤ 2) false R)
    {p0 p1 p2 p3 p4 : O} (h : BeyondCyclePat R p0 p1 p2 p3 p4) :
    beyondCycleValue ≤ p4 := by
  classical
  have T : valueIs R 2 beyondCycleCode beyondCycleValue := beyondCycleValue_spec hR
  let F : Fin (size beyondCycleCode) → O := fun i =>
    if i.val = 0 then p0 else if i.val = 1 then p1 else
    if i.val = 2 then p2 else if i.val = 3 then p3 else p4
  have h01 := h.1
  have h12 := h.2.1
  have h23 := h.2.2.1
  have h34 := h.2.2.2.1
  have h2_01 := h.2.2.2.2.1
  have h2_02 := h.2.2.2.2.2.1
  have h2_04 := h.2.2.2.2.2.2.1
  have h1_13 := h.2.2.2.2.2.2.2
  have h1_04 : R 1 p0 p4 := rows2_rows1 hR h2_04
  have h1_01 : R 1 p0 p1 := rows2_rows1 hR h2_01
  have h1_02 : R 1 p0 p2 := rows2_rows1 hR h2_02
  have h1_03 : R 1 p0 p3 :=
    (laws hR).between h1_04 (h01.trans (h12.trans h23)).le h34.le
  have h1_12 : R 1 p1 p2 := (laws hR).between h1_13 h12.le h23.le
  have strict : StrictMono F := by
    intro i j ij
    have I : i.val < 5 := i.isLt.trans_le beyondCycleCode_size.le
    have J : j.val < 5 := j.isLt.trans_le beyondCycleCode_size.le
    have hij : i.val < j.val := ij
    dsimp only [F]
    split_ifs <;> first
      | exact h01 | exact h12 | exact h23 | exact h34
      | exact h01.trans h12 | exact h01.trans (h12.trans h23)
      | exact h01.trans (h12.trans (h23.trans h34))
      | exact h12.trans h23 | exact h12.trans (h23.trans h34)
      | exact h23.trans h34 | omega
  have cv : covers R 2 beyondCycleCode F := by
    refine ⟨strict, ?_⟩
    intro k hk i j e
    have I : i.val < 5 := i.isLt.trans_le beyondCycleCode_size.le
    have J : j.val < 5 := j.isLt.trans_le beyondCycleCode_size.le
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (strict.monotone (show i.val ≤ j.val from e))
    · rcases (beyondCycleCode_first I J).1 e with eq | e0 | ⟨e1, e2 | e3⟩
      · have q : i = j := Fin.ext eq; subst j; exact rows_refl hR (by decide) (by decide) _
      · dsimp only [F]
        have hi0 : i.val = 0 := e0
        rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 by omega) with
          hj0 | hj1 | hj2 | hj3 | hj4
        · simp [hi0, hj0]; exact rows_refl hR (by decide) (by decide) _
        · simp [hi0, hj1]; exact h1_01
        · simp [hi0, hj2]; exact h1_02
        · simp [hi0, hj3]; exact h1_03
        · simp [hi0, hj4]; exact h1_04
      · simp [F, e1, e2]; exact h1_12
      · simp [F, e1, e3]; exact h1_13
    · rcases (beyondCycleCode_second I J).1 e with eq | ⟨e0, e1 | e2 | e4⟩
      · have q : i = j := Fin.ext eq; subst j; exact rows_refl hR (by decide) (by decide) _
      · simp [F, e0, e1]; exact h2_01
      · simp [F, e0, e2]; exact h2_02
      · simp [F, e0, e4]; exact h2_04
  have maxp : IsGreatest (Set.range F) p4 := by
    refine ⟨⟨⟨4, by rw [beyondCycleCode_size]; decide⟩, by simp [F]⟩, ?_⟩
    rintro y ⟨i, rfl⟩
    dsimp only [F]
    split_ifs <;> first
      | exact (h01.trans (h12.trans (h23.trans h34))).le
      | exact (h12.trans (h23.trans h34)).le
      | exact (h23.trans h34).le
      | exact h34.le
      | exact le_rfl
  exact T.2 ⟨F, cv, maxp⟩

theorem exists_beyondCycle_of_value {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∃ p0 p1 p2 p3 p4 : O, BeyondCyclePat R p0 p1 p2 p3 p4 ∧ p4 = beyondCycleValue := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ := beyondCycleValue_spec hR
  let i0 : Fin (size beyondCycleCode) := ⟨0, by rw [beyondCycleCode_size]; decide⟩
  let i1 : Fin (size beyondCycleCode) := ⟨1, by rw [beyondCycleCode_size]; decide⟩
  let i2 : Fin (size beyondCycleCode) := ⟨2, by rw [beyondCycleCode_size]; decide⟩
  let i3 : Fin (size beyondCycleCode) := ⟨3, by rw [beyondCycleCode_size]; decide⟩
  let i4 : Fin (size beyondCycleCode) := ⟨4, by rw [beyondCycleCode_size]; decide⟩
  have h01 : f i0 < f i1 := hf_mono (show i0 < i1 by decide)
  have h12 : f i1 < f i2 := hf_mono (show i1 < i2 by decide)
  have h23 : f i2 < f i3 := hf_mono (show i2 < i3 by decide)
  have h34 : f i3 < f i4 := hf_mono (show i3 < i4 by decide)
  have h2_01 : R 2 (f i0) (f i1) :=
    hf_rel 2 (by decide) i0 i1 ((beyondCycleCode_second (by decide) (by decide)).2 (by decide))
  have h2_02 : R 2 (f i0) (f i2) :=
    hf_rel 2 (by decide) i0 i2 ((beyondCycleCode_second (by decide) (by decide)).2 (by decide))
  have h2_04 : R 2 (f i0) (f i4) :=
    hf_rel 2 (by decide) i0 i4 ((beyondCycleCode_second (by decide) (by decide)).2 (by decide))
  have h1_13 : R 1 (f i1) (f i3) :=
    hf_rel 1 (by decide) i1 i3 ((beyondCycleCode_first (by decide) (by decide)).2 (by decide))
  have pat : BeyondCyclePat R (f i0) (f i1) (f i2) (f i3) (f i4) :=
    ⟨h01, h12, h23, h34, h2_01, h2_02, h2_04, h1_13⟩
  exact ⟨f i0, f i1, f i2, f i3, f i4, pat,
    (hf_max ⟨i4, rfl⟩).antisymm (beyondCycleValue_le_of_pat hR pat)⟩

/-! ### 2. Realization of `BeyondCyclePat` at any chart beyond the first cycle limit -/

/-- Whenever `(ω : O)^(α * ω) < muVal R α` at an epsilon index `α < A`, the
exponent `ξ₀ := (ω : O)^(α * ω + 1)` lies in `≤ muVal R α` and its `ν`-block
hosts a realization of `BeyondCyclePat R` topped at `nuVal R α ξ₀ + kappaVal R α * (α * ω + 2)`. -/
theorem exists_beyondCycle_at_beyond_cycle {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O)^α = α) (high : (ω : O)^(α * ω) < muVal R α) :
    let ξ0 := (ω : O)^(α * ω + 1)
    ξ0 ≤ muVal R α ∧
      ∃ p0 p1 p2 p3 : O,
        BeyondCyclePat R p0 p1 p2 p3 (nuVal R α ξ0 + kappaVal R α * (α * ω + 2)) ∧
        nuVal R α ξ0 + kappaVal R α * (α * ω + 2) ≤ lh2 R (nuVal R α ξ0) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨η, _, E⟩ := muVal_exists_opow hR aa ep
  have hη : α * ω < η :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp (high.trans_eq E)
  let ξ0 : O := (ω : O)^(α * ω + 1)
  have dom : ξ0 ≤ muVal R α := by
    rw [E]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (Order.add_one_le_of_lt hη)
  let v := nuVal R α ξ0
  let k := kappaVal R α
  have top_le : v + k * (α * ω + 2) ≤ lh2 R v := by
    rcases dom.lt_or_eq with nt | et
    · have cap0 := powerCap_cycle_limit_exact hR aa ep high
      have cap1 : powerCap R α (α * ω + 1) = α * (α * ω + 3) := by
        rw [powerCap_succ hR aa ep nt, cap0, ← mul_add_one, add_assoc]
        norm_num
      have I : powerWidthIdx R α (α * ω + 1) = α * ω + 3 :=
        mul_left_cancel₀ p.ne' cap1
      have wid : nuWidth R α ξ0 = k * (α * ω + 3) := by
        rw [← powerWidthIdx_mul hR aa ep nt, I]
      have K := nuWidth_endpoint hR aa ep nt
      rw [wid, nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt] at K
      change v + k * (α * ω + 3) = lh2 R v + k at K
      have dv := (nuVal_mem_nuSet hR a1 aa ai nt.le).2.1
      obtain ⟨vm, _, dm⟩ := nuVal_le_lh2_le_lhVal hR a1 aa ai nt.le
      obtain ⟨i, J⟩ := on_grid kp dv dm vm
      change lh2 R v = v + k * i at J
      rw [J, add_assoc, ← mul_add_one] at K
      have H : α * ω + 3 = i + 1 := mul_left_cancel₀ kp.ne' (add_left_cancel K)
      have hi : i = α * ω + 2 := by
        have H' : (α * ω + 2) + 1 = i + 1 := by
          rw [add_assoc]
          have : (2 : O) + 1 = 3 := by norm_num
          rw [this]; exact H
        exact (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using H')).symm
      rw [J, hi]
    · obtain ⟨d, _, C⟩ := terminal_succ_cap hR aa ep et
      rw [powerCap_cycle_limit_exact hR aa ep high] at C
      have leCap : α * (α * ω + 2) ≤ terminalCap R α (α * ω + 1) := by
        rw [C]; exact le_self_add
      have vL := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
      have L : liftChart R α v (α * (α * ω + 2)) ≤ lhVal α :=
        (chart_adjunction hR aa ep vL).2 leCap
      rw [← add_zero (α * (α * ω + 2)), lift_mul_add p, kappaVal_zero hR, add_zero] at L
      have memBar : v + k * (α * ω + 2) ∈ blockJBar R α ξ0 := by
        have hlt : ¬ (ξ0 < muVal R α) := et.not_lt
        simp only [blockJBar, hlt, ↓reduceIte]
        exact ⟨le_self_add, L⟩
      have dv := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
      have dvdTop : k ∣ v + k * (α * ω + 2) := dvd_add dv (dvd_mul_right _ _)
      have r2 : R 2 v (v + k * (α * ω + 2)) :=
        (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2 ⟨memBar, dvdTop⟩
      exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai dom).1 r2).1.2
  have top_le_lhVal : v + k * (α * ω + 2) ≤ lhVal α :=
    top_le.trans (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
  have memBar_of_le {x : O} (hx1 : v ≤ x) (hx2 : x ≤ v + k * (α * ω + 2)) :
      x ∈ blockJBar R α ξ0 := by
    have topBar : v + k * (α * ω + 2) ∈ blockJBar R α ξ0 :=
      blockJ_subset_blockJBar hR a1 aa ai dom ⟨le_self_add, top_le⟩
    exact bar_down topBar hx1 hx2
  let p0 := v
  let p1 := v + k * (α * ω)
  let p2 := v + k * (α * ω + 1)
  let p3 := v + k * (α * ω + 1) + 1
  let p4 := v + k * (α * ω + 2)
  have awp : 0 < α * ω := mul_pos p Ordinal.omega0_pos
  have h01 : p0 < p1 := lt_add_of_pos_right _ (mul_pos kp awp)
  have h12 : p1 < p2 := (add_lt_add_iff_left v).2 ((mul_lt_mul_iff_right₀ kp).2 (lt_add_one _))
  have h23 : p2 < p3 := lt_add_one _
  have h34 : p3 < p4 := by
    change v + k * (α * ω + 1) + 1 < v + k * (α * ω + 2)
    have h2 : α * ω + 2 = (α * ω + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
    rw [h2, mul_add_one k (α * ω + 1), ← add_assoc]
    exact (add_lt_add_iff_left _).2 (native_kappa_gt_one hR aa ep)
  have dv := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have r2_01 : R 2 p0 p1 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le h01.le (h12.trans (h23.trans h34)).le, dvd_add dv (dvd_mul_right _ _)⟩
  have r2_02 : R 2 p0 p2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le (h01.trans h12).le (h23.trans h34).le, dvd_add dv (dvd_mul_right _ _)⟩
  have r2_04 : R 2 p0 p4 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le (h01.trans (h12.trans (h23.trans h34))).le le_rfl,
      dvd_add dv (dvd_mul_right _ _)⟩
  -- Now prove `R 1 p1 p3` via `relative_first_cycle_limit_exact_lh` and `chart_order_reduction_bar`
  have r1_13 : R 1 p1 p3 := by
    obtain ⟨_, Hlh, _⟩ := relative_first_cycle_limit_exact_lh ep
    rw [relative_first_cycle_limit_ordinal ep] at Hlh
    have hrel : rel1 α (α * (α * ω)) (α * (α * ω + 1) + 1) := by
      have h1 : rel1 α (α * (α * ω)) (α * (α * ω) + α + 1) := Hlh.1
      simpa only [mul_add_one] using h1
    have lift1 : liftChart R α v (α * (α * ω)) = p1 := by
      rw [← add_zero (α * (α * ω)), lift_mul_add p, kappaVal_zero hR, add_zero]
    have hk1 : kappaVal R 1 = 1 := by
      have h1A : (0 : O) + 1 < A := by simpa using a1.trans aa
      simpa only [zero_add, lhVal_zero] using kappaVal_succ hR h1A
    have lift3 : liftChart R α v (α * (α * ω + 1) + 1) = p3 := by
      have dr := div_rem_unique a1 (rfl : α * (α * ω + 1) + 1 = α * (α * ω + 1) + 1)
      have hmod : (α * (α * ω + 1) + 1) % α = 1 := dr.2.symm
      unfold liftChart
      rw [← dr.1, hmod, hk1]
    have bar3 : liftChart R α v (α * (α * ω + 1) + 1) ∈ blockJBar R α ξ0 := by
      rw [lift3]
      exact memBar_of_le (h01.trans (h12.trans h23)).le h34.le
    have red := (chart_order_reduction_bar hR aa ep dom (mul_pos p awp) bar3
      (bar_inside_core hR aa ep dom bar3)).1
    have := red.1 hrel
    rwa [lift1, lift3] at this
  exact ⟨dom, p0, p1, p2, p3, ⟨h01, h12, h23, h34, r2_01, r2_02, r2_04, r1_13⟩, top_le⟩

/-! ### 3. Relative row-one reach below the first cycle limit `α · ω` -/

/-- Every nonzero grid point `α * g` strictly below `α * (α * ω)` reaches at
most `α * (g + 1)` under `rel1 α`. -/
theorem relative_reach_le_succ_below_cycle_limit {α g t : O}
    (ep : (ω : O)^α = α) (gp : 0 < g) (gb : g < α * ω)
    (r : rel1 α (α * g) t) : t ≤ α * (g + 1) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  rcases Ordinal.zero_or_succ_or_isSuccLimit g with z | ⟨q, z⟩ | lim
  · exact (gp.ne' z).elim
  · -- `g = q + 1`: prove `t = α * g` (no proper outgoing `rel1 α` from a successor multiple).
    have eq_t : t = α * g := by
      rcases (rel1_le r).lt_or_eq with lt | eq
      · exfalso
        rw [← z, Order.succ_eq_add_one] at lt r
        let x := α * (q + 1)
        let X : Finset O := {α * q, α * q + 1}
        let Y : Finset O := {x}
        have hq1 : α * q + 1 < x := by
          change α * q + 1 < α * (q + 1)
          rw [mul_add_one]
          exact (add_lt_add_iff_left _).2 a1
        have hX : ∀ a ∈ X, a < x := by
          intro a ha
          rcases (by simpa [X] using ha : a = α * q ∨ a = α * q + 1) with rfl | rfl
          · exact (lt_add_one _).trans hq1
          · exact hq1
        have hY : ∀ b ∈ Y, x ≤ b ∧ b < t := by
          intro b hb
          rcases (by simpa [Y] using hb : b = x) with rfl
          exact ⟨le_rfl, lt⟩
        have hF0 : fOp α 0 (α * q + 1) = α * q := by
          rw [fOp_of_mul_add a1, if_neg one_ne_zero]
        have hC : IsRhoClosed α (↑(X ∪ Y) : Set O) := by
          apply (lemma_2_2_3_f0 p).2
          intro u hu
          have hu' : u = α * q ∨ u = α * q + 1 ∨ u = x := by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
              Finset.mem_singleton, X, Y] at hu
            tauto
          rcases hu' with rfl | rfl | rfl
          · rw [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right _ _)]
            simp [X, Y]
          · rw [hF0]; simp [X, Y]
          · rw [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right _ _)]
            exact Finset.mem_union_right _ (by simp [Y, x])
        obtain ⟨gMap, G, B⟩ := (rel1_spec.1 r).2 X Y hX hY hC
        have m1 : α * q + 1 ∈ X := by simp [X]
        have mx : x ∈ Y := by simp [Y]
        have fix1 : gMap (α * q + 1) = α * q + 1 := G.2 (α * q + 1) m1
        have mono : gMap (α * q + 1) < gMap x :=
          G.1.2.1.1 (Finset.mem_union_left _ m1) (Finset.mem_union_right _ mx) hq1
        have ltX : gMap x < x := B.2.1 x mx
        have dvdG : α ∣ gMap x := by
          have rem := (cover_pin_rem p G (Finset.mem_union_right _ mx)).2
          exact (rem_eq_zero_iff_dvd p).1 (rem.trans ((rem_eq_zero_iff_dvd p).2 (dvd_mul_right _ _)))
        rw [fix1] at mono
        have lo : α * q < gMap x := (lt_add_one _).trans mono
        have hi : gMap x < α * q + α := by simpa only [x, mul_add_one] using ltX
        exact no_grid_between_successive p lo hi dvdG
      · exact eq.symm
    rw [eq_t]
    exact (mul_le_mul_iff_right₀ p).2 le_self_add
  · obtain ⟨_, on | off⟩ := relative_cycle_limit_cell ep lim gb
    · exact on.2.2 r
    · obtain ⟨s, sa, Hlh, _⟩ := off
      exact (Hlh.2 r).trans (by rw [mul_add_one]; exact (add_le_add_iff_left _).2 sa.le)

/-! ### 4. Normalization of the canonical `BeyondCyclePat` realization -/

private theorem firstBeyondCycle_component {R : Rows} (hR : presents (· ≤ 2) false R)
    {p0 p1 p2 p3 p4 α : O} (pat : BeyondCyclePat R p0 p1 p2 p3 p4)
    (H : ∀ q0 q1 q2 q3 q4, BeyondCyclePat R q0 q1 q2 q3 q4 → p4 ≤ q4)
    (aa : α < A) (K : kappaVal R α ≤ p0) (L : p4 ≤ lhVal α) :
    (ω : O)^α = α := by
  have kc : kappaVal R α < p0 := K.lt_of_ne (fun e =>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (e ▸ (kappaVal_spec hR aa).1) pat.1 pat.2.2.2.2.1)
  have ap : 0 < α := by
    by_contra! e
    have z := nonpos_iff_eq_zero.1 e
    simp only [z, lhVal_zero] at L
    exact (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1))).not_ge (L.trans zero_le)
  obtain ⟨γ, β, E, pow⟩ := exists_add_opow_last α ap
  by_contra! he
  have B : β < α := by
    have w := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans pow
    refine w.lt_of_ne (fun n => he ?_)
    rw [← n]
    exact (pow.trans_eq n.symm).antisymm (Ordinal.right_le_opow β Ordinal.one_lt_omega0)
  have wall : lhVal α = kappaVal R α + lhVal β := by
    rw [E]; exact lhVal_add_opow hR (E ▸ aa)
  let k := kappaVal R α
  let q0 := p0 - k; let q1 := p1 - k; let q2 := p2 - k; let q3 := p3 - k; let q4 := p4 - k
  have e0 : k + q0 = p0 := Ordinal.add_sub_cancel_of_le kc.le
  have e1 : k + q1 = p1 := Ordinal.add_sub_cancel_of_le (kc.trans pat.1).le
  have e2 : k + q2 = p2 := Ordinal.add_sub_cancel_of_le (kc.trans (pat.1.trans pat.2.1)).le
  have e3 : k + q3 = p3 :=
    Ordinal.add_sub_cancel_of_le (kc.trans (pat.1.trans (pat.2.1.trans pat.2.2.1))).le
  have e4 : k + q4 = p4 :=
    Ordinal.add_sub_cancel_of_le
      (kc.trans (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1)))).le
  have q0p : 0 < q0 := pos_iff_ne_zero.2 (fun h => kc.ne (by simpa only [h, add_zero] using e0))
  have q01 : q0 < q1 := (add_lt_add_iff_left k).1 (e0.trans_lt (pat.1.trans_eq e1.symm))
  have q12 : q1 < q2 := (add_lt_add_iff_left k).1 (e1.trans_lt (pat.2.1.trans_eq e2.symm))
  have q23 : q2 < q3 := (add_lt_add_iff_left k).1 (e2.trans_lt (pat.2.2.1.trans_eq e3.symm))
  have q34 : q3 < q4 := (add_lt_add_iff_left k).1 (e3.trans_lt (pat.2.2.2.1.trans_eq e4.symm))
  have q4B : q4 ≤ lhVal β := (add_le_add_iff_left k).1 (e4.trans_le (L.trans_eq wall))
  have cmp (u v : O) (up : 0 < u) (uv : u ≤ v) :=
    min1_shift_iff hR (kappaVal_spec hR aa).1 up uv
  have r2_01 := (cmp q0 q1 q0p q01.le).2
  have r2_02 := (cmp q0 q2 q0p (q01.trans q12).le).2
  have r2_04 := (cmp q0 q4 q0p (q01.trans (q12.trans (q23.trans q34))).le).2
  have r1_13 := (cmp q1 q3 (q0p.trans q01) (q12.trans q23).le).1
  rw [e0, e1] at r2_01; rw [e0, e2] at r2_02; rw [e0, e4] at r2_04; rw [e1, e3] at r1_13
  exact (kc.trans (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1)))).not_ge
    ((H q0 q1 q2 q3 q4 ⟨q01, q12, q23, q34, r2_01.1 pat.2.2.2.2.1, r2_02.1 pat.2.2.2.2.2.1,
      r2_04.1 pat.2.2.2.2.2.2.1, r1_13.1 pat.2.2.2.2.2.2.2⟩).trans
      (q4B.trans (lhVal_lt_kappaVal_of_lt hR B aa).le))

private theorem eps_beyondCycle_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {p0 p1 p2 p3 p4 α : O} (pat : BeyondCyclePat R p0 p1 p2 p3 p4)
    (H : ∀ q0 q1 q2 q3 q4, BeyondCyclePat R q0 q1 q2 q3 q4 → p4 ≤ q4)
    (aa : α < A) (ep : (ω : O)^α = α) (K : kappaVal R α ≤ p0) :
    kappaVal R α ∣ p0 ∧ kappaVal R α ∣ p1 ∧ kappaVal R α ∣ p2 ∧ kappaVal R α ∣ p4 := by
  let k := kappaVal R α
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  suffices cd : k ∣ p0 from
    ⟨cd, dvd_of_rowTwo_dvd hR a1 aa ai cd pat.2.2.2.2.1,
      dvd_of_rowTwo_dvd hR a1 aa ai cd pat.2.2.2.2.2.1,
      dvd_of_rowTwo_dvd hR a1 aa ai cd pat.2.2.2.2.2.2.1⟩
  by_contra nc
  let u := k * (p0 / k)
  have uv : u < p0 := (Ordinal.mul_div_le p0 k).lt_of_ne (fun e => nc ⟨p0 / k, e.symm⟩)
  have upper : p4 < u + k := by
    by_contra! le
    have mid : p0 ≤ u + k := by
      rw [← Ordinal.div_add_mod p0 k]
      exact (add_le_add_iff_left _).2 (Ordinal.mod_lt p0 kp.ne').le
    have r := (laws hR).between (rows2_rows1 hR pat.2.2.2.2.2.2.1) mid le
    have kd : k ∣ u + k := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    exact nc (dvd_of_rowOne_dvd hR a1 aa ai kd r)
  let q0 := p0 - u; let q1 := p1 - u; let q2 := p2 - u; let q3 := p3 - u; let q4 := p4 - u
  have e0 : u + q0 = p0 := Ordinal.add_sub_cancel_of_le uv.le
  have e1 : u + q1 = p1 := Ordinal.add_sub_cancel_of_le (uv.trans pat.1).le
  have e2 : u + q2 = p2 := Ordinal.add_sub_cancel_of_le (uv.trans (pat.1.trans pat.2.1)).le
  have e3 : u + q3 = p3 :=
    Ordinal.add_sub_cancel_of_le (uv.trans (pat.1.trans (pat.2.1.trans pat.2.2.1))).le
  have e4 : u + q4 = p4 :=
    Ordinal.add_sub_cancel_of_le
      (uv.trans (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1)))).le
  have q0p : 0 < q0 := pos_iff_ne_zero.2 (fun h => uv.ne (by simpa only [h, add_zero] using e0))
  have q01 : q0 < q1 := (add_lt_add_iff_left u).1 (e0.trans_lt (pat.1.trans_eq e1.symm))
  have q12 : q1 < q2 := (add_lt_add_iff_left u).1 (e1.trans_lt (pat.2.1.trans_eq e2.symm))
  have q23 : q2 < q3 := (add_lt_add_iff_left u).1 (e2.trans_lt (pat.2.2.1.trans_eq e3.symm))
  have q34 : q3 < q4 := (add_lt_add_iff_left u).1 (e3.trans_lt (pat.2.2.2.1.trans_eq e4.symm))
  have q4k : q4 < k := (add_lt_add_iff_left u).1 (e4.trans_lt upper)
  have cmp := smallInterval_recurrence hR a1 aa ai (p0 / k)
  have r2_01 := (cmp q0 q1 q0p q01.le (q12.trans (q23.trans (q34.trans q4k))).le).2
  have r2_02 := (cmp q0 q2 q0p (q01.trans q12).le (q23.trans (q34.trans q4k)).le).2
  have r2_04 := (cmp q0 q4 q0p (q01.trans (q12.trans (q23.trans q34))).le q4k.le).2
  have r1_13 := (cmp q1 q3 (q0p.trans q01) (q12.trans q23).le (q34.trans q4k).le).1
  change (R 2 (u + q0) (u + q1) ↔ R 2 q0 q1) at r2_01
  change (R 2 (u + q0) (u + q2) ↔ R 2 q0 q2) at r2_02
  change (R 2 (u + q0) (u + q4) ↔ R 2 q0 q4) at r2_04
  change (R 1 (u + q1) (u + q3) ↔ R 1 q1 q3) at r1_13
  rw [e0, e1] at r2_01; rw [e0, e2] at r2_02; rw [e0, e4] at r2_04; rw [e1, e3] at r1_13
  exact (q4k.trans_le (K.trans (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1))).le)).not_ge
    (H q0 q1 q2 q3 q4 ⟨q01, q12, q23, q34, r2_01.1 pat.2.2.2.2.1, r2_02.1 pat.2.2.2.2.2.1,
      r2_04.1 pat.2.2.2.2.2.2.1, r1_13.1 pat.2.2.2.2.2.2.2⟩)

/-- Any grid-aligned realization of `BeyondCyclePat` inside a `ν`-block at an
epsilon index `α < A` forces `(ω : O)^(α * ω) < muVal R α`. -/
theorem beyondCycle_requires_beyond_cycle_limit {R : Rows} (hR : presents (· ≤ 2) false R)
    {p0 p1 p2 p3 p4 α ξ : O} (pat : BeyondCyclePat R p0 p1 p2 p3 p4)
    (aa : α < A) (ep : (ω : O)^α = α) (dom : ξ ≤ muVal R α)
    (M : p4 ∈ blockJBar R α ξ)
    (d1 : kappaVal R α ∣ p1) (d2 : kappaVal R α ∣ p2) (d4 : kappaVal R α ∣ p4) :
    (ω : O)^(α * ω) < muVal R α := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  have C : v ≤ p0 := le_of_not_gt (fun h =>
    native_no_external_second_bar hR aa ep dom h M pat.2.2.2.2.2.2.1)
  have V := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have v2 := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai dom).1
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2 ⟨M, d4⟩)
  obtain ⟨g1, eg1⟩ := on_grid kp V d1 (C.trans pat.1.le)
  obtain ⟨g2, eg2⟩ := on_grid kp V d2 (C.trans (pat.1.trans pat.2.1).le)
  obtain ⟨g4, eg4⟩ := on_grid kp V d4 (bar_left M)
  change p1 = v + k * g1 at eg1
  change p2 = v + k * g2 at eg2
  change p4 = v + k * g4 at eg4
  have g1p : 0 < g1 := by
    by_contra! h
    have z := nonpos_iff_eq_zero.1 h
    rw [z, mul_zero, add_zero] at eg1
    exact (C.trans_lt pat.1).ne eg1.symm
  have g12 : g1 < g2 := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (eg1.symm.trans_lt (pat.2.1.trans_eq eg2)))
  have g24 : g2 < g4 := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (eg2.symm.trans_lt ((pat.2.2.1.trans pat.2.2.2.1).trans_eq eg4)))
  -- Map `p1` and `p2 + 1` down via `liftChart R α v`
  have lift (l : O) : liftChart R α v (α * l) = v + k * l := by
    rw [← add_zero (α * l), lift_mul_add p, kappaVal_zero hR, add_zero]
  have L1 : liftChart R α v (α * g1) = p1 := (lift g1).trans eg1.symm
  have hk1 : kappaVal R 1 = 1 := by
    have h1A : (0 : O) + 1 < A := by simpa using a1.trans aa
    simpa only [zero_add, lhVal_zero] using kappaVal_succ hR h1A
  let t := α * g2 + 1
  have Lt : liftChart R α v t = p2 + 1 := by
    have dr := div_rem_unique a1 (rfl : α * g2 + 1 = α * g2 + 1)
    have hmod : (α * g2 + 1) % α = 1 := dr.2.symm
    unfold liftChart t
    rw [← dr.1, hmod, hk1, eg2]
  have p21_le_p3 : p2 + 1 ≤ p3 := Order.add_one_le_of_lt pat.2.2.1
  have p21M : p2 + 1 ∈ blockJBar R α ξ :=
    bar_down M (C.trans (pat.1.trans (pat.2.1.trans (lt_add_one p2))).le)
      (p21_le_p3.trans pat.2.2.2.1.le)
  have p21C := bar_inside_core hR aa ep dom p21M
  have r1_p21 : R 1 p1 (p2 + 1) :=
    (laws hR).between pat.2.2.2.2.2.2.2 (pat.2.1.trans (lt_add_one p2)).le p21_le_p3
  have r1t : rel1 α (α * g1) t := by
    have red := (chart_order_reduction_bar hR aa ep dom (mul_pos p g1p) (Lt.symm ▸ p21M)
      (Lt.symm ▸ p21C)).1
    exact red.2 (by rwa [L1, Lt])
  have lt2t : α * g2 < t := lt_add_one _
  have ge_cycle : α * ω ≤ g1 := by
    by_contra! h
    have reach := relative_reach_le_succ_below_cycle_limit ep g1p h r1t
    have le2 : α * (g1 + 1) ≤ α * g2 :=
      (mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt g12)
    exact (le2.trans_lt lt2t).not_ge reach
  have g4_ge : α * ω + 2 ≤ g4 := by
    have h1 : α * ω + 1 ≤ g2 := (add_le_add ge_cycle le_rfl).trans (Order.add_one_le_of_lt g12)
    have h2 : (α * ω + 1) + 1 ≤ g4 := (add_le_add h1 le_rfl).trans (Order.add_one_le_of_lt g24)
    simpa only [add_assoc, one_add_one_eq_two] using h2
  -- Show `g4 ≤ α * ω + 1` whenever `muVal R α ≤ (ω : O)^(α * ω)` — contradiction!
  by_contra! bound
  have small : g4 ≤ α * ω + 1 := by
    rcases dom.lt_or_eq with nt | et
    · rcases eq_zero_or_pos ξ with rfl | pos
      · have L := lh2_nuVal_zero hR a1 aa ai
        have J : p4 ≤ lh2 R v := v2.1.2
        rw [eg4] at J
        change nuVal R α 0 + kappaVal R α * g4 ≤ lh2 R (nuVal R α 0) at J
        rw [nuVal_zero hR a1 aa ai] at J L
        rw [L] at J
        have gz : g4 = 0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ kp).1
          ((add_le_add_iff_left (kappaVal R α)).1 (by rw [mul_zero, add_zero]; exact J)))
        rw [gz]; exact zero_le
      · have W := opow_logend pos.ne'
        have l := tEnd_le pos.ne'
        change (lastSplit ξ).2 ≤ ξ at l
        rw [← W] at l
        have T := l.trans_lt (nt.trans_le bound)
        have B' := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp T
        have cap := powerCap_first_cycles hR aa ep B' (l.trans_lt nt)
        have L := native_lh2_from_powerCap_at_exponent hR aa ep nt pos rfl cap
        have J := v2.1.2
        change p4 ≤ lh2 R v at J
        rw [eg4, L] at J
        have le := (mul_le_mul_iff_right₀ kp).1 ((add_le_add_iff_left _).1 J)
        exact le.trans (B'.trans (lt_add_one _)).le
    · obtain ⟨η, _, E⟩ := muVal_exists_opow hR aa ep
      have ηle : η ≤ α * ω :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_iff_le.mp (E.symm.trans_le bound)
      have TJ : lowerChart R α v (lhVal α) < α * (α * ω + 2) := by
        change lowerChart R α (nuVal R α ξ) (lhVal α) < α * (α * ω + 2)
        rw [et, E]
        rcases ηle.lt_or_eq with lt | eq
        · exact (terminalCap_first_cycles hR aa ep lt E.symm).trans_le
            ((mul_le_mul_iff_right₀ p).2 (add_le_add lt.le le_rfl))
        · exact eq ▸ (terminalCap_cycle_limit_exact_bounds hR aa ep (eq ▸ E.symm)).2
      have V' := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
      have L : lhVal α < liftChart R α v (α * (α * ω + 2)) := by
        by_contra! u
        exact TJ.not_ge ((chart_adjunction hR aa ep V').1 u)
      rw [lift] at L
      have U := (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
      have lt : g4 < α * ω + 2 := (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
        (eg4.symm.trans_lt (v2.1.2.trans_lt (U.trans_lt L))))
      exact Order.le_of_lt_succ
        (by simpa only [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using lt)
  have hlt : α * ω + 1 < α * ω + 2 := (add_lt_add_iff_left _).2 one_lt_two
  exact (small.trans_lt hlt).not_ge g4_ge

/-! ### 5. Exact characterization of `FirstChartBeyondCycle R` and separation from `nativeChainIndex 1` -/

/-- Exact canonical code identification of `FirstChartBeyondCycle R`. -/
theorem beyondCycleBase_eq_firstChartBeyondCycle {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    beyondCycleBase = FirstChartBeyondCycle R := by
  let α := beyondCycleBase
  let β := FirstChartBeyondCycle R
  have aa : α < A := valueIndex_lt_answer beyondCycleCanon
  have wall : lhVal α = beyondCycleValue := lhVal_valueIndex beyondCycleCanon
  obtain ⟨p0, p1, p2, p3, p4, pat, ep4⟩ := exists_beyondCycle_of_value hR
  have L : p4 ≤ lhVal α := (ep4.trans wall.symm).le
  have K : kappaVal R α ≤ p0 := by
    rw [kappaVal_eq_root_lhVal R aa, wall, ← ep4]
    exact RnKappaIndex.root_le_of (rows2_rows1 hR pat.2.2.2.2.2.2.1)
  have H (q0 q1 q2 q3 q4 : O) (g : BeyondCyclePat R q0 q1 q2 q3 q4) : p4 ≤ q4 :=
    ep4.trans_le (beyondCycleValue_le_of_pat hR g)
  have ep := firstBeyondCycle_component hR pat H aa K L
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  obtain ⟨ξ, dom, J⟩ := (mem_compI_iff_exists_blockJBar hR a1 aa ai).1
    ⟨K.trans (pat.1.trans (pat.2.1.trans (pat.2.2.1.trans pat.2.2.2.1))).le, L⟩
  have ⟨_, d1, d2, d4⟩ := eps_beyondCycle_grid hR pat H aa ep K
  have high := beyondCycle_requires_beyond_cycle_limit hR pat aa ep dom J d1 d2 d4
  have le1 : β ≤ α := (firstChartBeyondCycle_spec hR).2 ⟨aa, ep, high⟩
  -- Reverse inequality `α ≤ β` from the realization at `β`:
  obtain ⟨ba, bep, bhigh⟩ := (firstChartBeyondCycle_spec hR).1
  obtain ⟨b1, bi⟩ := admissible_epsilon bep
  obtain ⟨bdom, q0, q1, q2, q3, qpat, qle⟩ :=
    exists_beyondCycle_at_beyond_cycle hR ba bep bhigh
  have val_le : beyondCycleValue ≤ lhVal β :=
    (beyondCycleValue_le_of_pat hR qpat).trans
      (qle.trans (nuVal_le_lh2_le_lhVal hR b1 ba bi bdom).2.1)
  have le2 : α ≤ β := by
    by_contra! hlt
    have lt := lhVal_lt_kappaVal_of_lt hR hlt aa
    have kl : kappaVal R α ≤ lhVal α := (laws hR).le (kappaVal_spec hR aa).2.1.1
    exact (val_le.trans_lt (lt.trans_le kl)).ne wall.symm
  exact le2.antisymm le1

/-- Exact `μ`-value and `lhVal` at `β := FirstChartBeyondCycle R`. -/
theorem firstChartBeyondCycle_muVal_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    let β := FirstChartBeyondCycle R
    muVal R β = (ω : O)^(β * ω + 1) ∧
      lhVal β = beyondCycleValue ∧
      lhVal β = nuVal R β ((ω : O)^(β * ω + 1)) + β * (β * ω + 2) := by
  let β := FirstChartBeyondCycle R
  obtain ⟨ba, bep, bhigh⟩ := (firstChartBeyondCycle_spec hR).1
  obtain ⟨b1, bi⟩ := admissible_epsilon bep
  have kap : kappaVal R β = β := (firstChartBeyondCycle_is_native_wall hR).1
  have wall : lhVal β = beyondCycleValue := by
    change lhVal (FirstChartBeyondCycle R) = beyondCycleValue
    rw [← beyondCycleBase_eq_firstChartBeyondCycle hR]
    exact lhVal_valueIndex beyondCycleCanon
  obtain ⟨bdom, q0, q1, q2, q3, qpat, qle⟩ :=
    exists_beyondCycle_at_beyond_cycle hR ba bep bhigh
  have le1 : beyondCycleValue ≤ nuVal R β ((ω : O)^(β * ω + 1)) + kappaVal R β * (β * ω + 2) :=
    beyondCycleValue_le_of_pat hR qpat
  have le2 : nuVal R β ((ω : O)^(β * ω + 1)) + kappaVal R β * (β * ω + 2) ≤ lhVal β :=
    qle.trans (nuVal_le_lh2_le_lhVal hR b1 ba bi bdom).2.1
  have eq_lh : lhVal β = nuVal R β ((ω : O)^(β * ω + 1)) + kappaVal R β * (β * ω + 2) :=
    (wall.trans_le le1).antisymm le2
  have eq_mu : muVal R β = (ω : O)^(β * ω + 1) := by
    refine bdom.antisymm' ?_
    by_contra! lt
    have lt_lh : lh2 R (nuVal R β ((ω : O)^(β * ω + 1))) < lhVal β :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (zero_lt_one.trans (native_kappa_gt_one hR ba bep)))
        ((nuVal_succ_eq_lh2_add_kappa hR b1 ba bi lt).symm.trans_le
          (nuVal_mem_nuSet hR b1 ba bi (Order.add_one_le_of_lt lt)).1.2)
    exact lt_lh.not_ge (eq_lh.trans_le qle)
  rw [kap] at eq_lh
  exact ⟨eq_mu, wall, eq_lh⟩

/-- **Main Decision Theorem (Step 1 of `A-R1567`):**
`FirstChartBeyondCycle R` is strictly smaller than `nativeChainIndex 1`
(the index `α₁` of the least 3-point `<₂`-chain host). -/
theorem firstChartBeyondCycle_lt_nativeChainIndex_one {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    FirstChartBeyondCycle R < nativeChainIndex 1 := by
  let β := FirstChartBeyondCycle R
  let α1 := nativeChainIndex 1
  have le : β ≤ α1 := by
    have aa := nativeChainIndex_lt_A 1
    obtain ⟨ep1, _, f, sm, edge, last⟩ := terminal_data_for_native_chain hR 0
    obtain ⟨a1, ai⟩ := admissible_epsilon ep1
    have p := zero_lt_one.trans a1
    let v := nuVal R α1 (muVal R α1)
    let k := kappaVal R α1
    have hdvd : ∀ i : Fin 2, ∃ q, f i = α1 * q :=
      fun i => (relative_chain_positive_grid p sm edge i).2
    choose g eq_f using hdvd
    have gS : StrictMono g := by
      intro i j ij
      exact (mul_lt_mul_iff_right₀ p).1 (by rw [← eq_f i, ← eq_f j]; exact sm ij)
    have gB (i : Fin 2) : v + k * g i ≤ lh2 R v := by
      have fle : f i ≤ lowerChart R α1 v (lhVal α1) :=
        last ▸ sm.monotone (Fin.le_last i)
      have vL := (nuVal_mem_nuSet hR a1 aa ai le_rfl).1.2
      have L := (chart_adjunction hR aa ep1 vL).2 fle
      rw [eq_f i, ← add_zero (α1 * g i), lift_mul_add p, kappaVal_zero hR, add_zero] at L
      have bar : v + k * g i ∈ blockJBar R α1 (muVal R α1) := by
        simp only [blockJBar, lt_irrefl, ↓reduceIte]
        exact ⟨le_self_add, L⟩
      have dv := (nuVal_mem_nuSet hR a1 aa ai le_rfl).2.1
      have r2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai le_rfl).2
        ⟨bar, dvd_add dv (dvd_mul_right _ _)⟩
      exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai le_rfl).1 r2).1.2
    have gR (i j : Fin 2) (ij : i ≤ j) : rel2 α1 (α1 * g i) (α1 * g j) := by
      rw [← eq_f i, ← eq_f j]; exact edge i j ij
    exact (firstChartBeyondCycle_spec hR).2
      ⟨aa, ep1, native_long_grid_chain_requires_beyond_cycle_limit hR aa ep1 le_rfl g gS gB gR⟩
  refine le.lt_of_ne ?_
  intro eq
  obtain ⟨η, hlim, hμ, _⟩ := canonical_long_terminal_is_limit hR 0
  have hβ := (firstChartBeyondCycle_muVal_eq hR).1
  change muVal R β = (ω : O)^(β * ω + 1) at hβ
  change (ω : O)^η = muVal R α1 at hμ
  have eq_pow : (ω : O)^η = (ω : O)^(β * ω + 1) := by
    rw [hμ, ← eq, hβ]
  have eq_exp : η = β * ω + 1 :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective eq_pow
  exact (hlim.add_one_lt ((lt_add_one (β * ω)).trans_eq eq_exp.symm)).ne eq_exp.symm

/-! ### 6. Second-cycle wall `α * (α * ω + 2)` and raised `rel2`-barrier `α * (α * ω^2)` -/

/-- Any `Wall (rel1 ρ)` lying strictly inside a cell `(ρ * q, ρ * (q + 1))`
lifts to a `Wall (rel1 ρ)` at the right grid endpoint `ρ * (q + 1)`. -/
theorem wall_succ_grid_of_wall_in_cell {ρ q w : O} (h1 : 1 < ρ)
    (hw1 : ρ * q < w) (hw2 : w < ρ * (q + 1)) (W : Wall (rel1 ρ) w) :
    Wall (rel1 ρ) (ρ * (q + 1)) := by
  have p := zero_lt_one.trans h1
  intro x hx y hy r
  by_cases xw : x ≤ w
  · exact W x xw y (hw2.trans hy) r
  · have wx : w < x := lt_of_not_ge xw
    have xy : x < y := hx.trans_lt hy
    have dx : ρ ∣ x := proper_rel1_dvd p xy r
    have xeq : x = ρ * (q + 1) := by
      refine hx.antisymm (not_lt.mp fun hlt => ?_)
      have hi : x < ρ * q + ρ := by simpa only [mul_add_one] using hlt
      exact no_grid_between_successive p (hw1.trans wx) hi dx
    rw [xeq] at r
    let X : Finset O := {ρ * q, w}
    let Y : Finset O := {ρ * (q + 1)}
    have hX : ∀ a ∈ X, a < ρ * (q + 1) := by
      intro a ha
      rcases (by simpa [X] using ha : a = ρ * q ∨ a = w) with rfl | rfl
      · exact hw1.trans hw2
      · exact hw2
    have hY : ∀ b ∈ Y, ρ * (q + 1) ≤ b ∧ b < y := by
      intro b hb
      rcases (by simpa [Y] using hb : b = ρ * (q + 1)) with rfl
      exact ⟨le_rfl, hy⟩
    have hFw : fOp ρ 0 w = ρ * q := by
      let r0 := w - ρ * q
      have ew : ρ * q + r0 = w := Ordinal.add_sub_cancel_of_le hw1.le
      have r0p : 0 < r0 := pos_iff_ne_zero.2 (fun h => hw1.ne (by simpa only [h, add_zero] using ew))
      have r0lt : r0 < ρ := (add_lt_add_iff_left (ρ * q)).1
        (ew.trans_lt (by simpa only [mul_add_one] using hw2))
      rw [← ew, fOp_of_mul_add r0lt, if_neg r0p.ne']
    have hC : IsRhoClosed ρ (↑(X ∪ Y) : Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro u hu
      have hu' : u = ρ * q ∨ u = w ∨ u = ρ * (q + 1) := by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, X, Y] at hu
        tauto
      rcases hu' with rfl | rfl | rfl
      · rw [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right _ _)]; simp [X, Y]
      · rw [hFw]; simp [X, Y]
      · rw [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right _ _)]; simp [X, Y]
    obtain ⟨g, G, B⟩ := (rel1_spec.1 r).2 X Y hX hY hC
    have mw : w ∈ X := by simp [X]
    have mx : ρ * (q + 1) ∈ Y := by simp [Y]
    have fixw : g w = w := G.2 w mw
    have mono : g w < g (ρ * (q + 1)) :=
      G.1.2.1.1 (Finset.mem_union_left _ mw) (Finset.mem_union_right _ mx) hw2
    have ltX : g (ρ * (q + 1)) < ρ * (q + 1) := B.2.1 _ mx
    have dvdG : ρ ∣ g (ρ * (q + 1)) := by
      have rem := (cover_pin_rem p G (Finset.mem_union_right _ mx)).2
      exact (rem_eq_zero_iff_dvd p).1 (rem.trans ((rem_eq_zero_iff_dvd p).2 (dvd_mul_right _ _)))
    rw [fixw] at mono
    exact no_grid_between_successive p (hw1.trans mono)
      (by simpa only [mul_add_one] using ltX) dvdG

/-- The second repeating period `d₂ := α * (α * ω + 2)` is a `Wall (rel1 α)`. -/
theorem second_cycle_wall {α : O} (ep : (ω : O)^α = α) :
    Wall (rel1 α) (α * (α * ω + 2)) := by
  have a1 := (admissible_epsilon ep).1
  obtain ⟨_, _, W⟩ := relative_first_cycle_limit_exact_lh ep
  rw [relative_first_cycle_limit_ordinal ep] at W
  have eqw : α * (α * ω) + α + 1 = α * (α * ω + 1) + 1 := by rw [mul_add_one]
  rw [eqw] at W
  have eq2 : α * (α * ω + 2) = α * ((α * ω + 1) + 1) := by rw [add_assoc, one_add_one_eq_two]
  rw [eq2]
  have hlt : α * (α * ω + 1) + 1 < α * ((α * ω + 1) + 1) := by
    rw [mul_add_one α (α * ω + 1)]
    exact (add_lt_add_iff_left _).2 a1
  exact wall_succ_grid_of_wall_in_cell a1 (lt_add_one _) hlt W

private theorem no_relative_rowTwo_second_period {α x y : O} (ep : (ω : O)^α = α)
    (xy : x < y) (bound : y ≤ α * (α * ω + 2)) : ¬ rel2 α x y := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  intro r
  have d : α ∣ y := by
    by_contra n
    let j := y / α
    have yz : α * j + y % α = y := Ordinal.div_add_mod y α
    have rem : 0 < y % α := pos_iff_ne_zero.2 fun h =>
      n ⟨j, by simpa only [h, add_zero] using yz.symm⟩
    exact no_rel2_in_cell p xy ((lt_add_of_pos_right _ rem).trans_eq yz)
      (yz.symm.trans_lt ((add_lt_add_iff_left _).2 (Ordinal.mod_lt _ p.ne'))) r
  obtain ⟨j, rfl⟩ := d
  have jle : j ≤ α * ω + 2 := (mul_le_mul_iff_right₀ p).1 bound
  have jle' : j ≤ (α * ω + 1) + 1 := by simpa only [add_assoc, one_add_one_eq_two] using jle
  rcases jle'.lt_or_eq with lt2 | eq2
  · have jle1 : j ≤ α * ω + 1 := Order.le_of_lt_succ lt2
    rcases jle1.lt_or_eq with lt1 | eq1
    · have jle0 : j ≤ α * ω := Order.le_of_lt_succ lt1
      have bd : α * j ≤ (α * (α + 1)) * ω := by
        rw [relative_first_cycle_limit_ordinal ep]
        exact (mul_le_mul_iff_right₀ p).2 jle0
      exact no_relative_rowTwo_cycle_limit ep xy bd r
    · rw [eq1] at xy r
      exact no_proper_rel2_into_succ_multiple p xy r
  · rw [eq2] at xy r
    exact no_proper_rel2_into_succ_multiple p xy r

private theorem no_relative_rowTwo_finite_second_cycles {α x y : O} (ep : (ω : O)^α = α)
    (n : ℕ) (xy : x < y) (bound : y ≤ (α * (α * ω + 2)) * (n : O)) : ¬ rel2 α x y := by
  let d := α * (α * ω + 2)
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  induction n with
  | zero => rw [Nat.cast_zero, mul_zero] at bound; exact fun _ => xy.not_ge (bound.trans zero_le)
  | succ n ih =>
    let e := d * (n : O)
    rw [Nat.cast_succ, mul_add_one] at bound
    intro r
    by_cases s : y ≤ e
    · exact ih s r
    · have ey := lt_of_not_ge s
      have W := relative_wall_nat_repeat p (dvd_mul_right _ _) (second_cycle_wall ep) n
      by_cases t : x ≤ e
      · exact W x t y ey (rel2_le_rel1 r)
      · have X := Ordinal.add_sub_cancel_of_le (lt_of_not_ge t).le
        have Y := Ordinal.add_sub_cancel_of_le ey.le
        have ed : α ∣ e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have R := relative_grid_restart p ed W
        exact no_relative_rowTwo_second_period ep
          ((add_lt_add_iff_left e).1 (X.trans_lt (xy.trans_eq Y.symm)))
          ((add_le_add_iff_left e).1 (Y.trans_le bound))
          ((R _ _).2.1 (by rwa [X, Y]))

private theorem second_cycle_limit_ordinal {α : O} (ep : (ω : O)^α = α) :
    (α * (α * ω + 2)) * ω = α * (α * (ω : O)^(2 : O)) := by
  have a1 := (admissible_epsilon ep).1
  have h2 : (α * ω + 2) * ω = α * ω * ω := by
    refine le_antisymm ?_ (mul_le_mul_left le_self_add ω)
    have hlt : α * ω + 2 < α * ω * 2 := by
      have hmul : α * ω * 2 = α * ω + α * ω := by
        rw [← one_add_one_eq_two, mul_add, mul_one]
      rw [hmul]
      exact (add_lt_add_iff_left _).2 ((Ordinal.natCast_lt_omega0 2).trans_le
        (le_mul_of_one_le_left zero_le a1.le))
    have h2w : (2 : O) * ω = ω := by
      simpa using Ordinal.natCast_mul_omega0 (by decide : 0 < 2)
    calc (α * ω + 2) * ω ≤ (α * ω * 2) * ω := mul_le_mul_left hlt.le ω
      _ = α * ω * (2 * ω) := mul_assoc _ _ _
      _ = α * ω * ω := by rw [h2w]
  have hw2 : (ω : O)^(2 : O) = ω * ω := by
    rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
  rw [mul_assoc, h2, mul_assoc, hw2]

/-- Raised relative `<₂`-barrier: no proper `rel2 α` edge exists up to `α * (α * ω^2)`. -/
theorem no_relative_rowTwo_second_cycle_limit {α x y : O} (ep : (ω : O)^α = α)
    (xy : x < y) (bound : y ≤ α * (α * (ω : O)^(2 : O))) : ¬ rel2 α x y := by
  let d := α * (α * ω + 2)
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have dp : 0 < d := mul_pos p (zero_le.trans_lt (lt_add_of_pos_right _ zero_lt_two))
  rw [← second_cycle_limit_ordinal ep] at bound
  have cofinal : ∀ z < d * ω, ∃ n : ℕ, z < d * (n : O) := by
    intro z hz
    have h := (Ordinal.lt_mul_iff_div_lt dp.ne').1 hz
    obtain ⟨n, e⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt h)
    exact ⟨n, (Ordinal.lt_mul_iff_div_lt dp.ne').2 ((lt_add_one _).trans_eq e)⟩
  intro r
  rcases bound.lt_or_eq with lt | eq
  · obtain ⟨n, N⟩ := cofinal y lt
    exact no_relative_rowTwo_finite_second_cycles ep n xy N.le r
  · obtain ⟨n, N⟩ := cofinal x (xy.trans_eq eq)
    have E : d * (n : O) < y :=
      eq.symm ▸ (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 n)
    exact relative_wall_nat_repeat p (dvd_mul_right _ _) (second_cycle_wall ep) n
      _ N.le _ E (rel2_le_rel1 r)

#print axioms beyondCycleCode_pattern
#print axioms beyondCycleValue_le_of_pat
#print axioms exists_beyondCycle_of_value
#print axioms exists_beyondCycle_at_beyond_cycle
#print axioms relative_reach_le_succ_below_cycle_limit
#print axioms beyondCycle_requires_beyond_cycle_limit
#print axioms beyondCycleBase_eq_firstChartBeyondCycle
#print axioms firstChartBeyondCycle_muVal_eq
#print axioms firstChartBeyondCycle_lt_nativeChainIndex_one
#print axioms wall_succ_grid_of_wall_in_cell
#print axioms second_cycle_wall
#print axioms no_relative_rowTwo_second_cycle_limit

end LogicUnity.CrossRepo.AnswerCoreFirstChainThreshold
