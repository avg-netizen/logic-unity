import LogicUnity.CrossRepo.Gain2CalibNest

/-! **Position of the calibrated lower bounds against `nextType (Λ 1) 0`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CALIB-draft.md`).

* `D_base_mono`: every depth `D a` is monotone in its (calibrated) base, pointwise.
* `D_fix_closed`: a point closed over `Λ 1` is a fixed point of every `D a f0`, `a` below it.
* **`Domega_lt_nextType`**: `D ω f0 0 < nextType (Λ 1) 0`.
* `P1_le_Domega`: `P1 ≤ D ω f0 0`.
* **`gain2_calib_position`**: the chain
  `Wd < P1 ≤ ptOmegaValue < nestValue 2`, `ptValue < ptOmegaValue`,
  `P1 ≤ D ω f0 0 ≤ ⨆ m nestValue m ≤ gain 2`, `D ω f0 0 < nextType (Λ 1) 0 ≤ Λ 2 0`. -/
namespace LogicUnity.CrossRepo.Gain2CalibPosition

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit calibrationG Sx)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nextType mem_range_nextType)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (f0 f0_normal)
open LogicUnity.CrossRepo.LevelReachOps (Λ Λ_fine)
open LogicUnity.CrossRepo.Gain2CalibPsi (derivFamily_le_of_le veblenWith_le_of_le le_deriv cal_f0 P1
  P1_least)
open LogicUnity.CrossRepo.Gain2CalibUp (D_normal)
open LogicUnity.CrossRepo.Gain2CalibNest (nestValue)

private abbrev O := Ordinal.{0}

/-- Monotonicity of an operator in a calibrated base. -/
def BaseMono (S : (O → O) → (O → O)) : Prop :=
  ∀ F f G g, Calibrates F f → Calibrates G g → (∀ x, F x ≤ G x) → ∀ x, S F x ≤ S G x

theorem lv_base_mono {S E : (O → O) → (O → O)} (G0 : LogicUnity.Lanes.OpusA4.Good S E)
    (h : BaseMono S) {F f G g : O → O} (cF : Calibrates F f) (cG : Calibrates G g)
    (le : ∀ x, F x ≤ G x) : ∀ β x, Lv S F β x ≤ Lv S G β x := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro x; rw [Lv_zero, Lv_zero]; exact le x
  | add_one β ih =>
    intro x; rw [Lv_succ, Lv_succ]
    exact h _ _ _ _ (calibrationG G0 cF β).1 (calibrationG G0 cG β).1 ih x
  | limit l hl ih =>
    intro x; rw [Lv_limit _ _ hl, Lv_limit _ _ hl]
    exact derivFamily_le_of_le (fun j : Set.Iio l => (calibrationG G0 cF j.1).1.normal.monotone)
      (fun j : Set.Iio l => (calibrationG G0 cG j.1).1.normal) (fun (j : Set.Iio l) y => ih j.1 j.2 y) x

/-- **Every depth is monotone in its base.** -/
theorem D_base_mono : ∀ a, BaseMono (DepthHierarchy.D a) := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [DepthHierarchy.D_zero]
    intro F f G g cF cG le x
    exact veblenWith_le_of_le cF.normal.monotone cG.normal le x 0
  | add_one a ih =>
    rw [DepthHierarchy.D_succ]
    intro F f G g cF cG le x
    exact lv_base_mono (DepthHierarchy.good_depth a) ih cF cG le (ω*x) 0
  | limit l hl ih =>
    intro F f G g cF cG le x
    rw [DepthHierarchy.D_limit hl, DepthHierarchy.D_limit hl]
    exact derivFamily_le_of_le
      (fun j : Set.Iio l => ((DepthHierarchy.good_depth j.1).cal cF).normal.monotone)
      (fun j : Set.Iio l => ((DepthHierarchy.good_depth j.1).cal cG).normal)
      (fun (j : Set.Iio l) y => ih j.1 j.2 _ _ _ _ cF cG le y) x

theorem f0_le_Λ1 (x : O) : f0 x ≤ Λ 1 x := by
  rw [Gain2Level2Upper.Λ1_eq]; exact le_deriv f0_normal x

/-- A point closed over `Λ 1` is fixed by every `D a f0`, `a` below it. -/
theorem D_fix_closed {w : O} (hw : ClosedOver (Λ 1) w) {a : O} (ha : a < w) :
    DepthHierarchy.D a f0 w = w :=
  le_antisymm ((D_base_mono a _ _ _ _ cal_f0 (Λ_fine 1).cal f0_le_Λ1 w).trans_eq (hw.2 a ha))
    (D_normal a).strictMono.le_apply

/-- **The best lower bound is below `nextType (Λ 1) 0`.** -/
theorem Domega_lt_nextType : DepthHierarchy.D ω f0 0 < nextType (Λ 1) 0 := by
  set w := nextType (Λ 1) 0
  have cl : ClosedOver (Λ 1) w := (mem_range_nextType (Λ_fine 1).cal w).1 ⟨0, rfl⟩
  have wpos : (0 : O) < w := by rw [← cl.1]; exact opow_pos _ omega0_pos
  have ωw : (ω : O) < w := by
    have le : (ω : O) ≤ w := by
      calc (ω : O) = ω^(1 : O) := (opow_one _).symm
        _ ≤ ω^w := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 wpos)
        _ = w := cl.1
    refine lt_of_le_of_ne le fun e => ?_
    have h := cl.1
    rw [← e] at h
    have : (ω : O)^(1 : O) < ω^ω := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
    rw [opow_one, h] at this
    exact lt_irrefl _ this
  calc DepthHierarchy.D ω f0 0 < DepthHierarchy.D ω f0 w := (D_normal ω).strictMono wpos
    _ = w := D_fix_closed cl ωw

theorem P1_le_Domega : P1 ≤ DepthHierarchy.D ω f0 0 := by
  have h := (DepthHierarchy.depth_omega_least cal_f0).1 1
  rw [← DepthHierarchy.D_nat] at h
  exact P1_least.2 (by simpa using h)

/-- **The position of the lower side of gain 2.** -/
theorem gain2_calib_position :
    Gain2Level2Upper.Wd < P1 ∧ P1 ≤ Gain2PtOmegaWitness.ptOmegaValue ∧
      Gain2HeadCountWitness.ptValue < Gain2PtOmegaWitness.ptOmegaValue ∧
      Gain2PtOmegaWitness.ptOmegaValue < nestValue 2 ∧
      P1 ≤ DepthHierarchy.D ω f0 0 ∧ DepthHierarchy.D ω f0 0 ≤ ⨆ m, nestValue m ∧
      (⨆ m, nestValue m) ≤ BOCutSeries.gain 2 ∧
      DepthHierarchy.D ω f0 0 < nextType (Λ 1) 0 ∧ nextType (Λ 1) 0 ≤ Λ 2 0 :=
  ⟨Gain2CalibPsi.Wd_lt_P1, Gain2CalibPsi.P1_le_ptOmegaValue, Gain2CalibPsi.ptValue_lt_ptOmegaValue,
    Gain2CalibNest.ptOmegaValue_lt_nest, P1_le_Domega, Gain2CalibNest.Domega_le_nest,
    Gain2DepthWitness.gain_two_ge_nest, Domega_lt_nextType, Gain2Level2Upper.nextType_le_Λ2⟩

end LogicUnity.CrossRepo.Gain2CalibPosition

#print axioms LogicUnity.CrossRepo.Gain2CalibPosition.D_base_mono
#print axioms LogicUnity.CrossRepo.Gain2CalibPosition.Domega_lt_nextType
#print axioms LogicUnity.CrossRepo.Gain2CalibPosition.gain2_calib_position
