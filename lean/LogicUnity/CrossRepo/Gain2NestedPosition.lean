import LogicUnity.CrossRepo.Gain2NestedDiag
import LogicUnity.CrossRepo.LevelReach

/-! **Position of the bound `Γ(f0) ≤ gain 2` against the reach levels `Λ n`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NESTED-draft.md`).

The level-reach lane (`LevelReach*`) proves that `Λ n 0` is the least epsilon reaching
`x^(x+n)`, and `sup_n Λ n 0 ≤ towerMinimum 2 < howardThreshold`. Here:

* `vW_deriv_range`: the Veblen hierarchy over `deriv f` has ranges inside those over `f`;
  so `veblenWith f o ≤ veblenWith (deriv f) o` pointwise.
* **`GammaF0_le_Λ2`**: every point closed over `Λ 1 = deriv f0` is a Γ-point over `f0`; in
  particular `Γ(f0) ≤ Λ 2 0`.
* **`gain2_nested_position`**: `Λ 1 0 < Γ(f0) ≤ Λ 2 0 ≤ towerMinimum 2 < howardThreshold`,
  and `Γ(f0) ≤ gain 2`. -/
namespace LogicUnity.CrossRepo.Gain2NestedPosition

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo DepthHierarchy Gain2ClosedTypes TransfiniteClosedTypes
open LogicUnity.CrossRepo.LevelReachOps LogicUnity.CrossRepo.LevelReach
open LogicUnity.CrossRepo.Gain2NestedDiag

private abbrev O := Ordinal.{0}

/-- Ranges of the Veblen hierarchy over `deriv f` lie inside those over `f`. -/
theorem vW_deriv_range {f : O → O} (hf : Order.IsNormal f) :
    ∀ o : O, Set.range (veblenWith (deriv f) o) ⊆ Set.range (veblenWith f o) := by
  have hg : Order.IsNormal (deriv f) := isNormal_deriv f
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro x ⟨y,rfl⟩
    by_cases ho : o = 0
    · subst ho
      simp only [veblenWith_zero]
      exact ⟨deriv f y,deriv_fp hf y⟩
    · refine (mem_range_veblenWith hf ho).2 fun b hb => ?_
      have fx := (mem_range_veblenWith hg ho).1 ⟨y,rfl⟩ b hb
      have le := le_of_range_sub (isNormal_veblenWith hf b).strictMono
        (isNormal_veblenWith hg b).strictMono (ih b hb) (veblenWith (deriv f) o y)
      rw [fx] at le
      exact le_antisymm le (right_le_veblenWith hf b _)

/-- A point closed over `Λ 1` is a Γ-point over `f0`. -/
theorem gamma_of_closed {w : O} (hw : ClosedOver (Λ 1) w) : veblenWith f0 w 0 = w := by
  have hf : Order.IsNormal f0 := f0_normal
  have wpos : 0<w := by rw [← hw.1]; exact opow_pos _ omega0_pos
  have d := hw.2 0 wpos
  rw [D_zero] at d
  change veblenWith (Λ 1) w 0 = w at d
  have e : Λ 1 = deriv f0 := Λ_one
  rw [e] at d
  have le := le_of_range_sub (isNormal_veblenWith hf w).strictMono
    (isNormal_veblenWith (isNormal_deriv f0) w).strictMono (vW_deriv_range hf w) 0
  rw [d] at le
  exact le_antisymm le (left_le_veblenWith hf (Gain2NestedLevels.f0_pos 0) w 0)

/-- **`Γ(f0) ≤ Λ 2 0`**: the bound lies below level 2 of the row-one reach test. -/
theorem GammaF0_le_Λ2 : GammaF0 ≤ Λ 2 0 := by
  have hw : Λ 2 0 ∈ Set.range (nextType (Λ 1)) := lift_sub_nextType 2 (Λ_fine 1) ⟨0,rfl⟩
  exact GammaF0_least (gamma_of_closed ((mem_range_nextType (Λ_fine 1).cal _).1 hw))

theorem Λ1_lt_GammaF0 : Λ 1 0<GammaF0 := by
  rw [Λ_one]
  exact (Ordinal.le_iSup (fun n : ℕ => TransfiniteClosedTypesGain.Lv n 0) 1).trans_lt
    sup_Lv_lt_GammaF0

/-- **Position.** -/
theorem gain2_nested_position :
    Λ 1 0<GammaF0 ∧ GammaF0 ≤ Λ 2 0 ∧ Λ 2 0 ≤ towerMinimum 2 ∧
      towerMinimum 2<howardThreshold ∧ GammaF0 ≤ BOCutSeries.gain 2 :=
  ⟨Λ1_lt_GammaF0,GammaF0_le_Λ2,Λ_le_towerMinimum 2,towerMinimum_two_lt_howard,GammaF0_le_gain⟩

end LogicUnity.CrossRepo.Gain2NestedPosition

#print axioms LogicUnity.CrossRepo.Gain2NestedPosition.vW_deriv_range
#print axioms LogicUnity.CrossRepo.Gain2NestedPosition.GammaF0_le_Λ2
#print axioms LogicUnity.CrossRepo.Gain2NestedPosition.gain2_nested_position
