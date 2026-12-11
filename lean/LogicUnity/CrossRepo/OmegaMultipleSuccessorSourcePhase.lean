import LogicUnity.CrossRepo.OmegaMultipleSuccessorOffsets
import LogicUnity.CrossRepo.OriginalOmegaTimesTwoSuccessor

/-! The exact source interval after each calibrated finite successor
of an outer omega multiple. The base's outgoing cap is a, not a+1. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_add_lt_source {a u : O} (ea : (ω : O)^a=a) (ua : u<a) :
    (1:O)+u<a := by
  apply lt_of_le_of_lt _ ((epsilon_is_limit ea).isSuccPrelimit.succ_lt ua)
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]
    exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

noncomputable def multipleSuccessorSourceTop (k j : ℕ) (u a : O) : O :=
  multipleSuccessorPower a k j+a*(1+u)

theorem multiple_successor_base_buffer (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) {k j : ℕ} (kp : 2≤k) (jp : 0<j) :
    R 1 a (multipleSuccessorPower a k j+a) ↔ R 1 a (multipleSuccessorPower a k j) := by
  have h := (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le
  refine ⟨fun reach=>rowOne_between hR le_rfl h le_self_add reach,fun reach=>?_⟩
  apply rowOne_transitive hR le_rfl reach
  exact (multipleSuccessorPower_exact_row hR ea (by omega : 0<k) j).mpr
    ⟨le_self_add,by simp [multipleSuccessorPowerEnd,Nat.ne_of_gt jp]⟩

theorem multiple_successor_source_chart (hR : presents (·≤1) true R) {k j : ℕ} (kp : 2≤k) (jp : 0<j) :
    SourceOffsetChart R 1 (multipleSuccessorSourceTop k j) (multipleSuccessorSourceTop k j) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp ((isNormal_mul_right (epsilon_pos ea)).comp (isNormal_add_right _))
  · intro a ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans le_self_add
  · intro a _ ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans le_self_add
  · intro a u ea _ _
    simp only [multipleSuccessorSourceTop,←add_assoc,mul_add,mul_one]
  · intro a u r ea ua ra
    have lp : (1:O)≤1+u := le_self_add
    have room : multipleSuccessorPowerEnd a k j≤
        multipleSuccessorPolynomialTop k j (fun x=>x*(1+u)) 0 a := by
      simp only [multipleSuccessorPowerEnd,Nat.ne_of_gt jp,if_false,multipleSuccessorPolynomialTop,add_zero]
      exact add_le_add_right (by simpa only [mul_one] using mul_le_mul_right lp a) _
    have qa : (1:O)+u<a := one_add_lt_source ea ((le_max_right _ _).trans_lt ua)
    have H := multiple_successor_higher_succ_iff hR kp jp
      ((ProtectedPowerTail.source hR 0 (1+u)).toHigherOmegaTail 0)
      ea qa (show (0:O)≤1 from zero_le) room ra
    have E {e : O} (ee : (ω : O)^e=e) : (1:O)+u<e ↔ max 1 u<e := by
      constructor
      · intro h; exact max_lt (lp.trans_lt h) (le_add_self.trans_lt h)
      · intro h; exact one_add_lt_source ee ((le_max_right _ _).trans_lt h)
    simp only [multipleSuccessorPolynomialTop,add_zero] at H
    constructor
    · intro h p pa
      obtain ⟨e,pe,ea',ue,re,ee,reach⟩ := H.mp h p pa
      exact ⟨e,pe,ea',E ee |>.mp ue,re,ee,reach⟩
    · intro h
      apply H.mpr
      intro p pa
      obtain ⟨e,pe,ea',ue,re,ee,reach⟩ := h p pa
      exact ⟨e,pe,ea',E ee |>.mpr ue,re,ee,reach⟩

theorem multiple_successor_source_phase (hR : presents (·≤1) true R) {k j : ℕ} (kp : 2≤k) (jp : 0<j)
    {f : O→O} (hf : EpsilonBase f) (eps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (multipleSuccessorPower a k j) ↔ a∈Set.range f))
    {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (multipleSuccessorSourceTop k j u a) ↔ a∈Set.range (veblenWith f u) := by
  have V (u i : O) : (ω : O)^(veblenWith f u i)=veblenWith f u i := by
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]; exact eps i
    · have H := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := (multiple_successor_source_chart hR kp jp).phase hR hf.normal
    (Or.inl (show (0:O)=0 from rfl)) (fun u i=>by simpa only [zero_add] using V u i)
    (fun {b} eb _=>by
      rw [veblenWith_zero]
      simpa only [multipleSuccessorSourceTop,add_zero,mul_one] using
        (multiple_successor_base_buffer hR eb kp jp).trans (base eb))
    u a ea (one_lt_omega0.trans (omega_lt_of_epsilon ea)) ua
  simpa only [zero_add] using H

theorem omegaTimesTwoSuccRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω : O)^(omegaTimesTwoSuccRange i)=omegaTimesTwoSuccRange i := by
  have fp := deriv_fp (omegaTimesTwoSuccDiag_normal hR) i
  change omegaTimesTwoSuccDiag (omegaTimesTwoSuccRange i)=omegaTimesTwoSuccRange i at fp
  have H := coeff_stage_eps hR (omegaTimesTwoSuccRange i) 0
  change (ω:O)^omegaTimesTwoSuccDiag (omegaTimesTwoSuccRange i)=
    omegaTimesTwoSuccDiag (omegaTimesTwoSuccRange i) at H
  rwa [fp] at H

theorem omegaTimesTwoSuccRange_base (hR : presents (·≤1) true R) : EpsilonBase omegaTimesTwoSuccRange :=
  ⟨isNormal_deriv _,epsilon_pos (omegaTimesTwoSuccRange_eps hR 0),
    fun a fp=>fp ▸ omegaTimesTwoSuccRange_eps hR a⟩

theorem original_omega_times_two_successor_line (hR : presents (·≤1) true R)
    {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (a^(ω*2+1)+a*(1+u)) ↔ a∈Set.range (veblenWith omegaTimesTwoSuccRange u) := by
  have H := multiple_successor_source_phase hR (k:=2) (j:=1) (by decide) (by decide)
    (omegaTimesTwoSuccRange_base hR) (omegaTimesTwoSuccRange_eps hR)
    (fun {b} eb=>by simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      original_omega_times_two_successor_iff hR eb) ea ua
  simpa only [multipleSuccessorSourceTop,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using H

theorem original_omega_times_two_successor_square (hR : presents (·≤1) true R)
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (a^(ω*2+1)+a*a) ↔ diagonal omegaTimesTwoSuccRange a=a := by
  have H := original_omega_times_two_successor_line hR ea (u:=a) le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,
    range_self_diagonal (omegaTimesTwoSuccRange_base hR)] at H
  exact H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_line
#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_square
