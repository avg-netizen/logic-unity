import LogicUnity.CrossRepo.GenericEpsilonCoefficientChart
import LogicUnity.CrossRepo.OmegaMultipleSourcePhase

/-! Finite lower-power carries and the first omega-tail above
a calibrated finite multiple of the omega exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.omegaMultipleTop {d D : ℕ} (C : PowerContext d D) (k : ℕ) (a : O) : O :=
  omegaMultiplePower a k+C.prefix a

private noncomputable def omegaMultipleContextSource {D : ℕ} (C : PowerContext 0 D) (k : ℕ) (u a : O) : O :=
  C.omegaMultipleTop k a+a*u

private theorem omega_multiple_context_extend {d D : ℕ} (C : PowerContext (d+1) D) (k : ℕ) (c a : O) :
    (C.extend c).omegaMultipleTop k a=C.omegaMultipleTop k a+nestedPower a d*c := by
  simp only [PowerContext.omegaMultipleTop,PowerContext.prefix,add_assoc]

private theorem omega_multiple_context_source_chart (hR : presents (· ≤ 1) true R) {k : ℕ} (kp : 0<k) {D : ℕ}
    (C : PowerContext 0 D) (ne : C.floor≠0) :
    SourceOffsetChart R C.floor (omegaMultipleContextSource C k) (omegaMultipleContextSource C k) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (omegaMultiplePower_gt_source ea kp).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (omegaMultiplePower_gt_source ea kp).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    simp only [omegaMultipleContextSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have trace := PowerTail.protected hR (C.plug (.source u))
    have P : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at trace
    have room : omegaMultiplePower a k+(a+1)≤omegaMultiplePolynomialTop k (fun b=>C.prefix b+b*u) 0 a := by
      rw [omegaMultiplePolynomialTop,add_zero]
      exact add_le_add_right ((prefix_sentinel_room C ea ne).trans le_self_add) (omegaMultiplePower a k)
    have H := omega_multiple_polynomial_succ_iff hR kp P ea fa (buf:=0) zero_le room ra
    simpa only [omegaMultiplePolynomialTop,omegaMultipleContextSource,PowerContext.omegaMultipleTop,add_zero,add_assoc] using H

/-- Fill an arbitrary finite lower-power interval above the
omega-power, under any already calibrated positive normal base. -/
theorem PowerContext.omegaMultipleCarry (hR : presents (· ≤ 1) true R) {k : ℕ} (kp : 0<k) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (C.floor=0 → start=0) →
      (∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.omegaMultipleTop k a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.omegaMultipleTop k a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps empty base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.omegaMultipleTop k a+a*a) ↔ diagonal f a=a
    by_cases z : C.floor=0
    · obtain rfl : start=0 := empty z
      have E (x : O) : C.omegaMultipleTop k x=omegaMultiplePower x k := by
        simp only [PowerContext.omegaMultipleTop,C.prefix_eq_zero z,add_zero]
      have F (i : O) : (ω:O)^f i=f i := by simpa only [zero_add,veblenWith_zero] using eps 0 i
      have H := omegaMultiple_source_phase hR kp hf F
        (fun {x} ex=>by
          have K := base ex (by simpa only [z] using epsilon_pos ex)
          simpa only [E,veblenWith_zero] using K) ea (u:=a) le_rfl
      rw [range_self_diagonal hf,omegaMultipleSourceTop,one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at H
      rwa [E]
    · have H := (omega_multiple_context_source_chart hR kp C z).phase hR hf.normal st eps
        (fun {b} eb fb=>by simpa only [omegaMultipleContextSource,mul_zero,add_zero] using base eb fb)
        a a ea fa le_rfl
      simpa only [omegaMultipleContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps empty base a ea fa
    let Y (u b : O) := C.omegaMultipleTop k b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).omegaMultipleTop k x=C.omegaMultipleTop k x := by
        rw [omega_multiple_context_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps (fun z=>empty (F.symm ▸ z))
        (fun {x} ex fx=>by simpa only [E] using base ex (F ▸ fx)) eb (F.symm ▸ fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v vp bv b eb fb vb
      have F : (C.extend v).floor=max C.floor v := rfl
      have E (x : O) : (C.extend v).omegaMultipleTop k x=Y v x := omega_multiple_context_extend C k v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift (generic_coefficient_stage_eps n hf v)
        (fun zero=>False.elim (vp.not_ge ((le_max_right C.floor v).trans_eq (F.symm.trans zero))))
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun c=>(epsilonBase_Lv n hf c).normal)
      (fun j _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf j))
      (floor:=C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>(omegaMultiplePower_gt_source eb kp).le.trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem original_multiple_plus_finite_power (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 0<k) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (omegaMultiplePower a k) ↔ a∈Set.range f))
    (d : ℕ) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (omegaMultiplePower a k+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.omegaMultipleTop k x=omegaMultiplePower x k := by
    simp [C,PowerContext.omegaMultipleTop,PowerContext.prefix]
  have VE (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]; exact fe i
    · have H := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.omegaMultipleCarry hR kp d hf (Or.inl (show (0:O)=0 from rfl)) VE
    (fun _=>rfl) (fun {x} ex _=>by rw [E,veblenWith_zero]; exact base ex)
    ea (epsilon_pos ea)
  rwa [E] at H

theorem original_multiple_plus_omega_tail (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 0<k) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (omegaMultiplePower a k) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (omegaMultiplePower a k+a^ω) ↔ a∈Set.range (omegaCarryRange f) :=
  (higher_omega_tail_boundary_from_finite hR ea (omegaMultiplePower_gt_source ea kp).le
    (fun d=>original_multiple_plus_finite_power hR kp hf fe base d ea)).trans
      (omegaCarryRange_iff hf a).symm

theorem original_omega_times_two_plus_omega (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2)+a^ω) ↔ a∈Set.range (omegaCarryRange omegaTimesTwoRange) :=
  original_multiple_plus_omega_tail hR (k:=2) (by decide)
    (omegaTimesTwoRange_base hR) (omegaTimesTwoRange_epsilon hR)
    (fun {_} ep=>original_omega_times_two_iff hR ep) ea

noncomputable def omegaTimesTwoOmegaTailMinimum : O := omegaCarryRange omegaTimesTwoRange 0

theorem omegaTimesTwoOmegaTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2)+a^ω)} omegaTimesTwoOmegaTailMinimum := by
  have H := omegaCarryRange_epsilonBase (omegaTimesTwoRange_base hR)
  have ep : (ω:O)^omegaTimesTwoOmegaTailMinimum=omegaTimesTwoOmegaTailMinimum := H.2 0
  refine ⟨⟨ep,(original_omega_times_two_plus_omega hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,ra⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_plus_omega hR ea).mp ra
  exact H.1.normal.monotone zero_le

theorem omegaTimesTwoSquareMinimum_lt_omegaTail (hR : presents (·≤1) true R) :
    omegaTimesTwoSquareMinimum<omegaTimesTwoOmegaTailMinimum := by
  let a := omegaTimesTwoOmegaTailMinimum
  let f := omegaTimesTwoRange
  have hf : EpsilonBase f := omegaTimesTwoRange_base hR
  obtain ⟨ep,r⟩ := (omegaTimesTwoOmegaTailMinimum_least hR).1
  have ae : (ω:O)^a=a := ep
  have w : ω*a=a := by
    calc ω*a=(ω:O)^1*ω^a := by rw [opow_one,ae]
      _ = (ω:O)^(1+a) := (opow_add ω 1 a).symm
      _ = a := by rw [one_add_of_omega0_le (omega_lt_of_epsilon ae).le,ae]
  have fp : Sd 1 f a=a := (omegaCarryRange_iff hf _).mp ((original_omega_times_two_plus_omega hR ep).mp r) 1
  have diag : rangeHierarchy (higherDerivative 0) f a 0=a := by
    change Sd (0+1) f a=a at fp
    rwa [Sd_succ_eq_rangeHierarchy 0 hf,w] at fp
  have absorb := (rangeHierarchy_stages (higherDerivative_step 0) hf.normal hf.positive a).2.2
    1 (one_lt_omega0.trans (omega_lt_of_epsilon ae)) 0
  rw [diag,←zero_add (1:O),rangeHierarchy_succ,rangeHierarchy_zero] at absorb
  have D : deriv (diagonal f) a=a := absorb
  have L := (isNormal_deriv (diagonal f)).strictMono (epsilon_pos ae)
  rw [D,deriv_zero_right] at L
  exact L

theorem omegaTimesTwoOmegaTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaTimesTwoOmegaTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have low : a<a^(ω*2) := omegaMultiplePower_gt_source ep (k:=2) (by decide)
  have hi : a^(ω*2)<b := omegaMultiplePower_lt_epsilon ep eb ab 2
  exact (omegaTimesTwoOmegaTailMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    (low.le.trans le_self_add) (principal hi (epsilon_omega_power_lt_next_epsilon ep eb ab)).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_multiple_plus_omega_tail
#print axioms LogicUnity.CrossRepo.original_omega_times_two_plus_omega

#print axioms LogicUnity.CrossRepo.omegaTimesTwoOmegaTailMinimum_le_of_iv6
