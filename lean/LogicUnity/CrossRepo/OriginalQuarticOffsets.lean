import LogicUnity.CrossRepo.OriginalQuarticBoundary

/-! Original three-partner diagrams at one leading quartic, including
every ordinary offset and the literal raw rank. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def quarticBase : O→O := Sd 2 (scale 0)

private theorem quartic_cal : Calibrates quarticBase (B 3 (action 0)) := cal_level 2 1

private theorem quartic_fixed_eps {a : O} (fixed : quarticBase a=a) : (ω : O)^a=a :=
  quartic_cal.epsilon a fixed

private theorem quartic_source_base (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedWeightTop 2 1 1 a) ↔ a∈Set.range (veblenWith quarticBase 1) := by
  rw [veblenWith_one quartic_cal.normal,mem_range_deriv quartic_cal.normal]
  have E : nestedWeightTop 2 1 1 a=nestedPower a 2+a := by simp [nestedWeightTop]
  rw [E]
  have ep := (presented_epsilon_power_row_iff hR ea 2 (c:=nestedPower a 2+a)).mpr ⟨le_self_add,le_rfl⟩
  exact ⟨fun h=>(original_quartic_reach_iff hR ea).mp
      (rowOne_between hR le_rfl (epsilon_lt_nestedPower ea 2).le le_self_add h),
    fun h=>rowOne_transitive hR le_rfl ((original_quartic_reach_iff hR ea).mpr h) ep⟩

theorem original_quartic_source_phase (hR : presents (· ≤ 1) true R) {a u : O}
    (ea : (ω : O)^a=a) (up : 0<u) (ua : u≤a) :
    R 1 a (nestedPower a 2+a*u) ↔ a∈Set.range (veblenWith quarticBase u) := by
  simpa only [nestedWeightTop,Nat.cast_one,mul_one] using
    first_weight_phase_iff hR 2 quartic_cal.normal quartic_fixed_eps (quartic_source_base hR) u up a ea ua

noncomputable def threePartnerOffsetRank (x : ℕ) : O→O := veblenWith quarticBase (1+(x:O))

private theorem gamma_eps {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0<a := veblen_pos.trans_eq g
  rw [←veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0:O)

private theorem quartic_offset_eps (x : ℕ) (i : O) :
    (ω : O)^(threePartnerOffsetRank x i)=threePartnerOffsetRank x i := by
  apply quartic_fixed_eps
  have H := veblenWith_veblenWith_of_lt quartic_cal.normal
    (show 0<(1:O)+(x:O) from zero_lt_one.trans_le le_self_add) i
  rwa [veblenWith_zero] at H

private theorem quartic_offset_top (hR : presents (· ≤ 1) true R) (x : ℕ) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a 2) 0 x) ↔ a∈Set.range (threePartnerOffsetRank x) := by
  have E : (1:O)+(x:O)=((1+x:ℕ):O) := by simp only [Nat.cast_add,Nat.cast_one]
  have uA : (1:O)+(x:O)<a := E.symm ▸
    (natCast_lt_omega0 (1+x)).trans (omega_lt_of_epsilon ea)
  simpa only [nestedTop,threePartnerOffsetRank] using original_quartic_source_phase hR ea
    (zero_lt_one.trans_le le_self_add) uA.le

theorem presented_three_partner_offsets_iff (hR : presents (· ≤ 1) true R)
    (x : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 2 0 x a b) ↔ a∈Set.range (threePartnerOffsetRank x) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,reach⟩
    exact (quartic_offset_top hR x (gamma_eps g)).mp reach
  · rintro ⟨i,rfl⟩
    let a := threePartnerOffsetRank x i
    have ea := quartic_offset_eps x i
    have reach := (quartic_offset_top hR x ea).mpr (show a∈Set.range (threePartnerOffsetRank x) from ⟨i,rfl⟩)
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    have lower : a*a≤nestedTop a (nestedPower a 2) 0 x := by
      change a*a≤nestedPower a 2+a*(1+(x:O))
      rw [←sq]
      exact le_self_add.trans ((epsilon_nestedPower_separated ea (show 0<2 by decide)).le.trans le_self_add)
    have R2 := rowOne_between hR le_rfl (square_lt ea).le lower reach
    exact ⟨mem_range_gamma.mp ((rowOne_square_iff_gamma hR ea).mp R2),reach⟩

theorem original_three_partner_offsets_bridge (hR : presents (· ≤ 1) true R) (x : ℕ) :
    let a := threePartnerOffsetRank x 0
    HasRankRaw (gadgetLevelRows 2 1 x) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 2 0 x a b} a ∧
      IsLeast {b : Fin 3→O | SignedNestedGadgetAt (R 1) 2 0 x a b}
        (fun i=>nestedPower a i) := by
  let a := threePartnerOffsetRank x 0
  have raw : HasRankRaw (gadgetLevelRows 2 1 x) a := raw_gadget_level 2 1 x
  obtain ⟨b,sign⟩ := (presented_three_partner_offsets_iff hR x).mpr
    (show a∈Set.range (threePartnerOffsetRank x) from ⟨0,rfl⟩)
  have canon := (presented_nested_signed_minimizer hR (by decide) (fun _ h=>h) sign.toNestedGadgetAt).1
  refine ⟨raw,⟨⟨_,sign⟩,?_⟩,⟨canon,?_⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (presented_three_partner_offsets_iff hR x).mp hz
    exact (isNormal_veblenWith quartic_cal.normal _).monotone zero_le
  · intro z hz i
    exact (presented_nested_normalization hR (by decide) hz.toNestedGadgetAt).2.1 i

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_quartic_source_phase
#print axioms LogicUnity.CrossRepo.original_three_partner_offsets_bridge
