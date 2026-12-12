import LogicUnity.CrossRepo.AnchoredDoubleOmegaCoefficientPhase

/-! The exact limit at two successor-power anchors gives a still
stronger native lower bound on the Logic Lineages IV-6 predicate. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def ownDoubleOmegaLimitMinimum : O :=
  ownDoubleOmegaLimitRange omegaTimesTwoSuccRange 0

private theorem ownDoubleOmegaLimitMinimum_eps (hR : presents (·≤1) true R) :
    (ω:O)^ownDoubleOmegaLimitMinimum=ownDoubleOmegaLimitMinimum := by
  let a := ownDoubleOmegaLimitMinimum
  let S := anchoredDoubleOmegaStep
  let f := omegaTimesTwoSuccRange
  have hS : DiagonalStep S := anchoredDoubleOmegaStep_diagonal
  have hf : EpsilonBase f := omegaTimesTwoSuccRange_base hR
  have fix : higherCarryDiag S f a=a := deriv_fp (higherCarryDiag_normal hS hf) 0
  have H := upperStage_eps hS hf a 0
  change (ω:O)^(higherCarryDiag S f a)=higherCarryDiag S f a at H
  rwa [fix] at H

theorem ownDoubleOmegaLimitMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2+1)+a^(ω*2+1))}
      ownDoubleOmegaLimitMinimum := by
  have ea := ownDoubleOmegaLimitMinimum_eps hR
  refine ⟨⟨ea,(original_omega_times_two_successor_double_anchor hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,ha⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_successor_double_anchor hR ea).mp ha
  exact (isNormal_deriv _).monotone zero_le

theorem double_omega_tailMinimum_lt_ownDoubleOmegaLimit (hR : presents (·≤1) true R) :
    omegaTimesTwoSuccessorDoubleTailMinimum<ownDoubleOmegaLimitMinimum := by
  let a := ownDoubleOmegaLimitMinimum
  let S := anchoredDoubleOmegaStep
  let f := omegaTimesTwoSuccRange
  have hS : DiagonalStep S := anchoredDoubleOmegaStep_diagonal
  have hf : EpsilonBase f := omegaTimesTwoSuccRange_base hR
  have ap : 0<a := epsilon_pos (ownDoubleOmegaLimitMinimum_eps hR)
  have base := epsilonBase_step hS hf
  have fix : higherCarryDiag S f a=a := deriv_fp (higherCarryDiag_normal hS hf) 0
  have low := (rangeHierarchy_stages hS base.normal base.positive a).2.2 0 ap 0
  rw [rangeHierarchy_zero] at low
  change rangeHierarchy S (S f) a 0=a at fix
  have same : S f a=a := fix ▸ low
  have ss := base.normal.strictMono ap
  rw [same] at ss
  change anchoredDoubleOmegaStep f 0<a at ss
  rwa [anchoredDoubleOmegaStep,if_pos hf] at ss

theorem ownDoubleOmegaLimitMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    ownDoubleOmegaLimitMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : a^(ω*2+1)<b := by
    have Q := (multipleSuccessorPower_lt_next ep 2 1).trans
      (omegaMultiplePower_lt_epsilon ep eb ab 3)
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using Q
  have lo : a≤a^(ω*2+1) := by
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (epsilon_lt_multipleSuccessorPower ep (k:=2) (by decide) 1).le
  exact (ownDoubleOmegaLimitMinimum_least hR).2
    ⟨ep,rowOne_between hR le_rfl (lo.trans le_self_add) (principal H H).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ownDoubleOmegaLimitMinimum_le_of_iv6
#print axioms LogicUnity.CrossRepo.double_omega_tailMinimum_lt_ownDoubleOmegaLimit
