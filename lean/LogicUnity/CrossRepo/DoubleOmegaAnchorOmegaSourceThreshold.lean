import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSourceOffset

/-! An exact derivative above the protected omega source block. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem two_anchor_omega_source_endpoint (hR : presents (·≤1) true R) :
    CofinalEndpoint R (doubleOmegaCopiesOmegaSource 2) twoAnchorOmegaSourceRange 0 := by
  refine ⟨isNormal_derivFamily _,?_,?_,?_,?_⟩
  · intro i
    let a := twoAnchorOmegaSourceRange i
    have F : ∀ j, twoAnchorSourcesRange j a=a :=
      (mem_range_derivFamily (fun j=>(two_anchor_sources_endpoint hR j).normal)).mp ⟨i,rfl⟩
    have h := (two_anchor_sources_endpoint hR 0).eps a
    rw [F 0] at h
    exact h
  · intro a ea _
    have low := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    exact low.le.trans (show doubleOmegaAnchor a≤doubleOmegaCopiesOmegaSource 2 a from by
      simp only [doubleOmegaCopiesOmegaSource,doubleOmegaCopies,Nat.cast_two,
        show (2:O)=1+1 by norm_num,mul_add,mul_one]
      exact le_self_add.trans le_self_add)
  · intro a ea _
    exact two_anchor_omega_source_iff hR ea
  · intro a r ea _ ra
    rw [double_omega_omega_source_short_succ_iff hR (by decide) ea ra]
    constructor
    · intro H p pa
      obtain ⟨d,pd,da,rd,ed,reach⟩ := H p pa
      exact ⟨d,pd,da,epsilon_pos ed,rd,ed,reach⟩
    · intro H p pa
      obtain ⟨d,pd,da,_,rd,ed,reach⟩ := H p pa
      exact ⟨d,pd,da,rd,ed,reach⟩

noncomputable def twoAnchorOmegaPlusSourceMinimum : O := deriv twoAnchorOmegaSourceRange 0

theorem two_anchor_omega_plus_source_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopiesOmegaSource 2 a+a) ↔ a∈Set.range (deriv twoAnchorOmegaSourceRange) :=
  ((two_anchor_omega_source_endpoint hR).whole_source hR ea (epsilon_pos ea)).trans
    (mem_range_deriv (two_anchor_omega_source_endpoint hR).normal).symm

theorem twoAnchorOmegaPlusSourceMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopiesOmegaSource 2 a+a)}
      twoAnchorOmegaPlusSourceMinimum := by
  let a := twoAnchorOmegaPlusSourceMinimum
  have F : twoAnchorOmegaSourceRange a=a := deriv_fp (two_anchor_omega_source_endpoint hR).normal 0
  have ep := (two_anchor_omega_source_endpoint hR).eps a
  rw [F] at ep
  refine ⟨⟨ep,(two_anchor_omega_plus_source_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,rx⟩
  obtain ⟨i,rfl⟩ := (two_anchor_omega_plus_source_iff hR ex).mp rx
  exact (isNormal_deriv _).monotone zero_le

theorem two_omegaSourceMinimum_lt_omega_plus_source (hR : presents (·≤1) true R) :
    twoAnchorOmegaSourceMinimum<twoAnchorOmegaPlusSourceMinimum := by
  let a := twoAnchorOmegaPlusSourceMinimum
  have F : twoAnchorOmegaSourceRange a=a := deriv_fp (two_anchor_omega_source_endpoint hR).normal 0
  have pos := epsilon_pos (twoAnchorOmegaPlusSourceMinimum_least hR).1.1
  have H := (two_anchor_omega_source_endpoint hR).normal.strictMono pos
  change twoAnchorOmegaSourceMinimum<twoAnchorOmegaSourceRange a at H
  rwa [F] at H

theorem twoAnchorOmegaPlusSourceMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorOmegaPlusSourceMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have step : a+1<b := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit eb).isSuccPrelimit.succ_lt ab
  have J : a*ω<b := by
    rw [epsilon_mul_omega_as_power ep]
    exact ((isNormal_opow one_lt_omega0).strictMono step).trans_eq eb
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopiesOmegaSource 2 a+a<b := by
    rw [doubleOmegaCopiesOmegaSource,A2]
    exact principal (principal (principal H H) J) ab
  have lo : a≤doubleOmegaCopiesOmegaSource 2 a+a :=
    ((two_anchor_omega_source_endpoint hR).lower ep (epsilon_pos ep)).trans le_self_add
  exact (twoAnchorOmegaPlusSourceMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_omegaSourceMinimum_lt_omega_plus_source
#print axioms LogicUnity.CrossRepo.twoAnchorOmegaPlusSourceMinimum_le_of_iv6
