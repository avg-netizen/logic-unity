import LogicUnity.CrossRepo.HigherOmegaPolynomialOffsets

/-! Exact old source offsets above any protected successor
omega-power, starting from its genuine outgoing buffer. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem higher_one_add_lt {a u : O} (ea : (ω : O)^a=a) (ua : u<a) :
    (1:O)+u<a := by
  apply lt_of_le_of_lt _ ((epsilon_is_limit ea).isSuccPrelimit.succ_lt ua)
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]
    exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

noncomputable def higherOmegaSourceTop (n : ℕ) (u a : O) : O :=
  higherOmegaPower a n+a*(1+u)

theorem higherOmega_base_buffer (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) {n : ℕ} (np : n≠0) :
    R 1 a (higherOmegaPower a n+a) ↔ R 1 a (higherOmegaPower a n) := by
  have h := (epsilon_lt_higherOmegaPower ea n).le
  refine ⟨fun reach=>rowOne_between hR le_rfl h le_self_add reach,fun reach=>?_⟩
  apply rowOne_transitive hR le_rfl reach
  exact (higherOmegaPower_exact_row hR ea n).mpr
    ⟨le_self_add,by simp [higherOmegaPowerEnd,np]⟩

private theorem higher_scaleTail_one : scaleTail (1:O)=0 := by
  simp [scaleTail,powerTail]

theorem higherOmega_source_chart (hR : presents (·≤1) true R) {n : ℕ} (np : n≠0) :
    SourceOffsetChart R 1 (higherOmegaSourceTop n) (higherOmegaSourceTop n) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp ((isNormal_mul_right (epsilon_pos ea)).comp (isNormal_add_right _))
  · intro a ea _ _
    exact (epsilon_lt_higherOmegaPower ea n).le.trans le_self_add
  · intro a _ ea _ _
    exact (epsilon_lt_higherOmegaPower ea n).le.trans le_self_add
  · intro a u ea _ _
    simp only [higherOmegaSourceTop,←add_assoc,mul_add,mul_one]
  · intro a u r ea ua ra
    have lp : (1:O)≤1+u := le_self_add
    have L : max (1+u) 1=1+u := max_eq_left lp
    have room : higherOmegaPowerEnd a n≤higherOmegaPolynomialTop n 1 (fun x=>x*(1+u)) 0 a := by
      simp only [higherOmegaPowerEnd,np,if_false,higherOmegaPolynomialTop,mul_one,add_zero]
      exact add_le_add_right (by simpa only [mul_one] using mul_le_mul_right lp a) _
    have cr : higherOmegaPower a n*1+scaleTail 1≤higherOmegaPolynomialTop n 1 (fun x=>x*(1+u)) 0 a := by
      simp only [higherOmegaPolynomialTop,higher_scaleTail_one,add_zero]; exact le_self_add
    have qa : (1:O)+u<a := higher_one_add_lt ea ((le_max_right _ _).trans_lt ua)
    have H := higher_omega_polynomial_succ_iff hR n (ProtectedPowerTail.source hR 0 (1+u))
      ea (L.symm ▸ qa) zero_lt_one (show (0:O)≤max (1+u) 1 from zero_le) room cr ra
    have E {e : O} (ee : (ω : O)^e=e) : (1:O)+u<e ↔ max 1 u<e := by
      constructor
      · intro h
        exact max_lt (lp.trans_lt h) (le_add_self.trans_lt h)
      · intro h
        exact higher_one_add_lt ee ((le_max_right _ _).trans_lt h)
    simp only [L,higherOmegaPolynomialTop,mul_one,add_zero] at H
    constructor
    · intro h p pa
      obtain ⟨e,pe,ea',ue,re,ee,reach⟩ := H.mp h p pa
      exact ⟨e,pe,ea',E ee |>.mp ue,re,ee,reach⟩
    · intro h
      apply H.mpr
      intro p pa
      obtain ⟨e,pe,ea',ue,re,ee,reach⟩ := h p pa
      exact ⟨e,pe,ea',E ee |>.mpr ue,re,ee,reach⟩

/-- The protected source interval lifts an arbitrary calibrated
base range to a Veblen phase, even with an ordinal offset index. -/
theorem higherOmega_source_phase (hR : presents (·≤1) true R) {n : ℕ} (np : n≠0)
    {f : O→O} (hf : EpsilonBase f)
    (eps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (higherOmegaPower a n) ↔ a∈Set.range f))
    {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (higherOmegaSourceTop n u a) ↔ a∈Set.range (veblenWith f u) := by
  have V (u i : O) : (ω : O)^(veblenWith f u i)=veblenWith f u i := by
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]; exact eps i
    · have H := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := (higherOmega_source_chart hR np).phase hR hf.normal
    (Or.inl (show (0:O)=0 from rfl)) (fun u i=>by simpa only [zero_add] using V u i)
    (fun {b} eb _=>by
      rw [veblenWith_zero]
      simpa only [higherOmegaSourceTop,add_zero,mul_one] using (higherOmega_base_buffer hR eb np).trans (base eb))
    u a ea (one_lt_omega0.trans (omega_lt_of_epsilon ea)) ua
  simpa only [zero_add] using H

noncomputable def omegaSuccessorPowerRange : O→O := deriv omegaCoefficientDiagonal

theorem omegaSuccessorPowerRange_epsilon (hR : presents (·≤1) true R) (i : O) :
    (ω : O)^(omegaSuccessorPowerRange i)=omegaSuccessorPowerRange i := by
  have fp := deriv_fp (omegaCoefficientDiagonal_normal hR) i
  change omegaCoefficientRange (omegaSuccessorPowerRange i) 0=omegaSuccessorPowerRange i at fp
  exact fp ▸ omegaCoefficientRange_epsilon hR (omegaSuccessorPowerRange i) 0

theorem omegaSuccessorPowerRange_epsilonBase (hR : presents (·≤1) true R) :
    EpsilonBase omegaSuccessorPowerRange :=
  ⟨isNormal_deriv _,epsilon_pos (omegaSuccessorPowerRange_epsilon hR 0),
    fun a fp=>fp ▸ omegaSuccessorPowerRange_epsilon hR a⟩

theorem original_omega_succ_source_phase (hR : presents (·≤1) true R)
    {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (a^(ω+1)+a*(1+u)) ↔ a∈Set.range (veblenWith omegaSuccessorPowerRange u) := by
  have H := higherOmega_source_phase hR (by decide : (1:ℕ)≠0)
    (omegaSuccessorPowerRange_epsilonBase hR) (omegaSuccessorPowerRange_epsilon hR)
    (fun {b} eb=>by
      rw [higherOmegaPower,Nat.cast_one,omegaSuccessorPowerRange,mem_range_deriv (omegaCoefficientDiagonal_normal hR)]
      exact original_omega_successor_power_iff hR eb) ea ua
  simpa only [higherOmegaSourceTop,higherOmegaPower,Nat.cast_one] using H

theorem original_omega_succ_plus_square (hR : presents (·≤1) true R)
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (a^(ω+1)+a*a) ↔ diagonal omegaSuccessorPowerRange a=a := by
  have H := original_omega_succ_source_phase hR ea (u:=a) le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,
    range_self_diagonal (omegaSuccessorPowerRange_epsilonBase hR)] at H
  exact H

noncomputable def omegaSuccessorSquareMinimum : O := nfp (diagonal omegaSuccessorPowerRange) 0

theorem omegaSuccessorSquareMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^(ω+1)+a*a)} omegaSuccessorSquareMinimum := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  have normal : IsNormal (diagonal omegaSuccessorPowerRange) :=
    isNormal_veblenWith_zero hf.normal hf.positive
  have fp : diagonal omegaSuccessorPowerRange omegaSuccessorSquareMinimum=omegaSuccessorSquareMinimum :=
    nfp_fp normal 0
  have ep : (ω : O)^omegaSuccessorSquareMinimum=omegaSuccessorSquareMinimum := by
    have h : omegaSuccessorSquareMinimum∈Set.range omegaSuccessorPowerRange :=
      fp ▸ veblenWith_mem_range (o:=omegaSuccessorSquareMinimum) (a:=0) hf.normal
    obtain ⟨i,hi⟩ := h
    exact hi ▸ omegaSuccessorPowerRange_epsilon hR i
  exact ⟨⟨ep,(original_omega_succ_plus_square hR ep).mpr fp⟩,
    fun a ha=>nfp_le_fp normal.monotone zero_le ((original_omega_succ_plus_square hR ha.1).mp ha.2).le⟩

theorem omegaSuccessorPowerMinimum_lt_omegaSuccessorSquareMinimum (hR : presents (·≤1) true R) :
    omegaSuccessorPowerMinimum<omegaSuccessorSquareMinimum := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  obtain ⟨e,r⟩ := (omegaSuccessorSquareMinimum_least hR).1
  have fp := (original_omega_succ_plus_square hR e).mp r
  have gt := (veblenWith_zero_strictMono hf.normal hf.positive) (epsilon_pos e)
  change veblenWith omegaSuccessorPowerRange 0 0<diagonal omegaSuccessorPowerRange omegaSuccessorSquareMinimum at gt
  rw [veblenWith_zero,fp,omegaSuccessorPowerRange,deriv_zero_right] at gt
  exact gt

theorem omegaSuccessorSquareMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaSuccessorSquareMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have ap : a^(ω+1)<b := by
    have H := higherOmegaPower_inside hR ep 1
    simp only [higherOmegaPower,Nat.cast_one] at H
    exact H.trans_le ((nextEpsLevel_isLeast hR a 0).2 ⟨eb,ab⟩)
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have sq : a*a<b := by
    have exp := principal ab ab
    have H := ((isNormal_opow one_lt_omega0).strictMono exp).trans_eq eb
    rwa [opow_add,ep] at H
  have lo : a≤a^(ω+1)+a*a := by
    have h := epsilon_lt_higherOmegaPower ep 1
    simp only [higherOmegaPower,Nat.cast_one] at h
    exact h.le.trans le_self_add
  exact (omegaSuccessorSquareMinimum_least hR).2 ⟨ep,
    rowOne_between hR le_rfl lo (principal ap sq).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_succ_source_phase
#print axioms LogicUnity.CrossRepo.original_omega_succ_plus_square

#print axioms LogicUnity.CrossRepo.omegaSuccessorSquareMinimum_le_of_iv6
