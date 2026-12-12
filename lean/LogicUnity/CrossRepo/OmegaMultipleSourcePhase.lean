import LogicUnity.CrossRepo.OmegaMultipleOffsets

/-! Exact ordinal source carries at a calibrated finite multiple
of the omega exponent, with the actual one-unit buffer at the
initial source coefficient. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaMultipleSourceTop (k : ℕ) (u a : O) : O :=
  omegaMultiplePower a k+a*(1+u)

noncomputable def omegaMultipleSourceBuffered (k : ℕ) (u a : O) : O :=
  omegaMultiplePolynomialTop k (fun x=>x*(1+u)) (omegaSourceBuffer u) a

private theorem shift_lt {a u : O} (ea : (ω:O)^a=a) (ua : u<a) :
    (1:O)+u<a :=
  (ea ▸ isPrincipal_add_omega0_opow a : IsPrincipal (·+·) a)
    (one_lt_omega0.trans (omega_lt_of_epsilon ea)) ua

private theorem buf_le (u : O) : omegaSourceBuffer u≤1 := by
  unfold omegaSourceBuffer
  split <;> simp

private theorem source_buf_room (k : ℕ) {a : O} (ea : (ω:O)^a=a) (u : O) :
    omegaMultiplePower a k+(a+1)≤omegaMultipleSourceBuffered k u a := by
  by_cases zero : u=0
  · subst u
    simp [omegaMultipleSourceBuffered,omegaMultiplePolynomialTop,omegaSourceBuffer,add_assoc]
  · have h2 : (1:O)+1≤1+u := by
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (lt_add_of_pos_right _ (pos_of_ne_zero zero))
    have a1 : (1:O)≤a := Order.one_le_iff_pos.mpr (epsilon_pos ea)
    have Q : a+1≤a*(1+u) := by
      calc a+1≤a+a := add_le_add_right a1 _
        _=a*(1+1) := by rw [mul_add,mul_one]
        _≤a*(1+u) := mul_le_mul_right h2 _
    exact (add_le_add_right Q _).trans le_self_add

theorem omegaMultiple_base_buffer (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) {k : ℕ} (kp : 0<k) :
    (R 1 a (omegaMultiplePower a k+a+1) ↔ R 1 a (omegaMultiplePower a k)) ∧
      (R 1 a (omegaMultiplePower a k+a) ↔ R 1 a (omegaMultiplePower a k)) := by
  have low := (omegaMultiplePower_gt_source ea kp).le
  have cap := omegaMultiplePower_exact_row hR (b:=omegaMultiplePower a k+(a+1)) ea kp
  have edge : R 1 (omegaMultiplePower a k) (omegaMultiplePower a k+a+1) := by
    rw [add_assoc]
    exact cap.mpr ⟨le_self_add,le_rfl⟩
  exact ⟨⟨fun h=>rowOne_between hR le_rfl low (le_self_add.trans le_self_add) h,
    fun h=>rowOne_transitive hR le_rfl h edge⟩,
    ⟨fun h=>rowOne_between hR le_rfl low le_self_add h,
    fun h=>rowOne_between hR le_rfl (low.trans le_self_add) le_self_add
      (rowOne_transitive hR le_rfl h edge)⟩⟩

theorem omegaMultiple_source_chart (hR : presents (·≤1) true R) {k : ℕ} (kp : 0<k) :
    SourceOffsetChart R 0 (omegaMultipleSourceTop k) (omegaMultipleSourceBuffered k) := by
  have lb {a : O} (ea : (ω:O)^a=a) (u : O) : a≤omegaMultipleSourceTop k u a :=
    (omegaMultiplePower_gt_source ea kp).le.trans le_self_add
  refine ⟨?_,fun ea _ u=>lb ea u,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp ((isNormal_mul_right (epsilon_pos ea)).comp (isNormal_add_right 1))
  · intro a u ea _ _
    exact (lb ea u).trans le_self_add
  · intro a u ea _ _
    by_cases uz : u=0
    · subst u
      have H := omegaMultiple_base_buffer hR ea kp
      simpa [omegaMultipleSourceBuffered,omegaMultiplePolynomialTop,omegaSourceBuffer,omegaMultipleSourceTop]
        using H.1.trans H.2.symm
    · simp [omegaMultipleSourceBuffered,omegaMultiplePolynomialTop,omegaSourceBuffer,omegaMultipleSourceTop,uz]
  · intro a u ea _ _
    have drop : omegaSourceBuffer u+a=a := by
      rw [←ea]
      exact add_omega0_opow (ea.symm ▸ (buf_le u).trans_lt
        (one_lt_omega0.trans (omega_lt_of_epsilon ea)))
    simp only [omegaMultipleSourceBuffered,omegaMultiplePolynomialTop,omegaMultipleSourceTop,←add_assoc,add_assoc,
      mul_add,mul_one]
    rw [drop]
  · intro a u r ea ua ra
    have ha := (le_max_right 0 u).trans_lt ua
    have H := omega_multiple_polynomial_succ_iff hR kp (ProtectedPowerTail.source hR 0 (1+u))
      ea (shift_lt ea ha) (buf_le u) (source_buf_room k ea u) ra
    simp only [max_eq_right zero_le,omegaMultipleSourceBuffered] at *
    constructor
    · intro h p pa
      obtain ⟨d,dp,da,du,dr,de,re⟩ := H.mp h p pa
      exact ⟨d,dp,da,le_add_self.trans_lt du,dr,de,re⟩
    · intro h
      apply H.mpr
      intro p pa
      obtain ⟨d,dp,da,du,dr,de,re⟩ := h p pa
      exact ⟨d,dp,da,shift_lt de du,dr,de,re⟩

theorem omegaMultiple_source_phase (hR : presents (·≤1) true R) {k : ℕ} (kp : 0<k)
    {f : O→O} (hf : EpsilonBase f) (eps : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (omegaMultiplePower a k) ↔ a∈Set.range f))
    {a u : O} (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (omegaMultipleSourceTop k u a) ↔ a∈Set.range (veblenWith f u) := by
  have V (u i : O) : (ω:O)^(veblenWith f u i)=veblenWith f u i := by
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]; exact eps i
    · have H := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := (omegaMultiple_source_chart hR kp).phase hR hf.normal
    (Or.inl (show (0:O)=0 from rfl)) (fun j i=>by simpa only [zero_add] using V j i)
    (fun {b} eb _=>by
      rw [veblenWith_zero]
      simpa only [omegaMultipleSourceTop,add_zero,mul_one] using (omegaMultiple_base_buffer hR eb kp).2.trans (base eb))
    u a ea (epsilon_pos ea) ua
  simpa only [zero_add] using H

theorem omegaTimesTwoRange_epsilon (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(omegaTimesTwoRange i)=omegaTimesTwoRange i := by
  have H : omegaSuccessorPowerRange (omegaTimesTwoRange i)=omegaTimesTwoRange i :=
    derivFamily_fp (i:=0) (f:=finiteOmegaPowerRange)
      (finiteOmegaPowerRange_base hR 0).normal i
  have E := omegaSuccessorPowerRange_epsilon hR (omegaTimesTwoRange i)
  rwa [H] at E

theorem omegaTimesTwoRange_base (hR : presents (·≤1) true R) : EpsilonBase omegaTimesTwoRange :=
  ⟨isNormal_derivFamily _,epsilon_pos (omegaTimesTwoRange_epsilon hR 0),
    fun a e=>e ▸ omegaTimesTwoRange_epsilon hR a⟩

theorem original_omega_times_two_source_phase (hR : presents (·≤1) true R)
    {a u : O} (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (a^(ω*2)+a*(1+u)) ↔ a∈Set.range (veblenWith omegaTimesTwoRange u) := by
  exact omegaMultiple_source_phase hR (k:=2) (by decide)
    (omegaTimesTwoRange_base hR) (omegaTimesTwoRange_epsilon hR)
    (fun {_} ep=>original_omega_times_two_iff hR ep) ea ua

theorem original_omega_times_two_square (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2)+a*a) ↔ diagonal omegaTimesTwoRange a=a := by
  have H := original_omega_times_two_source_phase hR ea (u:=a) le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,range_self_diagonal (omegaTimesTwoRange_base hR)] at H
  exact H

noncomputable def omegaTimesTwoSquareMinimum : O := nfp (diagonal omegaTimesTwoRange) 0

theorem omegaTimesTwoSquareMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2)+a*a)} omegaTimesTwoSquareMinimum := by
  let a := omegaTimesTwoSquareMinimum
  have fbase := omegaTimesTwoRange_base hR
  have N : IsNormal (diagonal omegaTimesTwoRange) :=
    isNormal_veblenWith_zero fbase.normal fbase.positive
  have fix : diagonal omegaTimesTwoRange a=a := nfp_fp N 0
  have ep : (ω:O)^a=a := fbase.epsilon _
    (diagonal_deriv_fixes_base fbase.normal fbase.positive ((mem_range_deriv N).mpr fix))
  refine ⟨⟨ep,(original_omega_times_two_square hR ep).mpr fix⟩,?_⟩
  rintro b ⟨bep,r⟩
  exact nfp_le_fp N.monotone zero_le ((original_omega_times_two_square hR bep).mp r).le

theorem omegaTimesTwoMinimum_lt_square (hR : presents (·≤1) true R) :
    omegaTimesTwoRange 0<omegaTimesTwoSquareMinimum := by
  let a := omegaTimesTwoSquareMinimum
  obtain ⟨ep,r⟩ := (omegaTimesTwoSquareMinimum_least hR).1
  have ap := epsilon_pos ep
  have eq := (original_omega_times_two_square hR ep).mp r
  have fbase := omegaTimesTwoRange_base hR
  have H := veblenWith_veblenWith_of_lt fbase.normal ap 0
  rw [veblenWith_zero] at H
  change omegaTimesTwoRange (diagonal omegaTimesTwoRange a)=diagonal omegaTimesTwoRange a at H
  rw [eq] at H
  exact (fbase.normal.strictMono ap).trans_eq H

theorem omegaTimesTwoSquareMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaTimesTwoSquareMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have low : a<a^(ω*2) := omegaMultiplePower_gt_source ep (k:=2) (by decide)
  have hi : a^(ω*2)<b := omegaMultiplePower_lt_epsilon ep eb ab 2
  have hsq : a*a<b := by
    have eq : a*a=(ω:O)^(a+a) := by rw [opow_add,ep]
    rw [eq]
    exact ((isNormal_opow one_lt_omega0).strictMono (principal ab ab)).trans_eq eb
  exact (omegaTimesTwoSquareMinimum_least hR).2
    ⟨ep,rowOne_between hR le_rfl (low.le.trans le_self_add) (principal hi hsq).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_source_phase
#print axioms LogicUnity.CrossRepo.original_omega_times_two_square

#print axioms LogicUnity.CrossRepo.omegaTimesTwoSquareMinimum_le_of_iv6
