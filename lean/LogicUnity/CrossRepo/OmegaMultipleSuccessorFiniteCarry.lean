import LogicUnity.CrossRepo.GenericEpsilonCoefficientChart
import LogicUnity.CrossRepo.OmegaMultipleSuccessorSourcePhase
import LogicUnity.CrossRepo.HigherOmegaTailBoundary

/-! Finite lower-power carries and the first omega-tail above
a calibrated finite successor of an outer omega multiple. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.multipleSuccessorTop {d D : ℕ} (C : PowerContext d D) (k j : ℕ) (a : O) : O :=
  multipleSuccessorPower a k j+C.prefix a

private noncomputable def multipleSuccessorContextSource {D : ℕ} (C : PowerContext 0 D) (k j : ℕ) (u a : O) : O :=
  C.multipleSuccessorTop k j a+a*u

private theorem multiple_successor_context_extend {d D : ℕ} (C : PowerContext (d+1) D) (k j : ℕ) (c a : O) :
    (C.extend c).multipleSuccessorTop k j a=C.multipleSuccessorTop k j a+nestedPower a d*c := by
  simp only [PowerContext.multipleSuccessorTop,PowerContext.prefix,add_assoc]

private theorem multiple_successor_context_source_chart (hR : presents (· ≤ 1) true R) {k j : ℕ} (kp : 2≤k) (jp : 0<j) {D : ℕ}
    (C : PowerContext 0 D) (ne : C.floor≠0) :
    SourceOffsetChart R C.floor (multipleSuccessorContextSource C k j) (multipleSuccessorContextSource C k j) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    simp only [multipleSuccessorContextSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have trace := PowerTail.protected hR (C.plug (.source u))
    have P : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at trace
    have room : multipleSuccessorPowerEnd a k j≤
        multipleSuccessorPolynomialTop k j (fun b=>C.prefix b+b*u) 0 a := by
      rw [multipleSuccessorPowerEnd,if_neg (Nat.ne_of_gt jp),multipleSuccessorPolynomialTop,add_zero]
      exact add_le_add_right (le_self_add.trans ((prefix_sentinel_room C ea ne).trans le_self_add)) _
    have H := multiple_successor_higher_succ_iff hR kp jp (P.toHigherOmegaTail 0) ea fa (buf:=0) zero_le room ra
    simpa only [multipleSuccessorPolynomialTop,multipleSuccessorContextSource,PowerContext.multipleSuccessorTop,add_zero,add_assoc] using H

/-- Fill an arbitrary finite lower-power interval above the
omega-power, under any already calibrated positive normal base. -/
theorem PowerContext.multipleSuccessorCarry (hR : presents (· ≤ 1) true R) {k j : ℕ} (kp : 2≤k) (jp : 0<j) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (C.floor=0 → start=0) →
      (∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.multipleSuccessorTop k j a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.multipleSuccessorTop k j a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps empty base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.multipleSuccessorTop k j a+a*a) ↔ diagonal f a=a
    by_cases z : C.floor=0
    · obtain rfl : start=0 := empty z
      have E (x : O) : C.multipleSuccessorTop k j x=multipleSuccessorPower x k j := by
        simp only [PowerContext.multipleSuccessorTop,C.prefix_eq_zero z,add_zero]
      have F (i : O) : (ω:O)^f i=f i := by simpa only [zero_add,veblenWith_zero] using eps 0 i
      have H := multiple_successor_source_phase hR kp jp hf F
        (fun {x} ex=>by
          have K := base ex (by simpa only [z] using epsilon_pos ex)
          simpa only [E,veblenWith_zero] using K) ea (u:=a) le_rfl
      rw [range_self_diagonal hf,multipleSuccessorSourceTop,one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at H
      rwa [E]
    · have H := (multiple_successor_context_source_chart hR kp jp C z).phase hR hf.normal st eps
        (fun {b} eb fb=>by simpa only [multipleSuccessorContextSource,mul_zero,add_zero] using base eb fb)
        a a ea fa le_rfl
      simpa only [multipleSuccessorContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps empty base a ea fa
    let Y (u b : O) := C.multipleSuccessorTop k j b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).multipleSuccessorTop k j x=C.multipleSuccessorTop k j x := by
        rw [multiple_successor_context_extend,mul_zero,add_zero]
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
      have E (x : O) : (C.extend v).multipleSuccessorTop k j x=Y v x := multiple_successor_context_extend C k j v x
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
      (fun q _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf q))
      (floor:=C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>(epsilon_lt_multipleSuccessorPower eb (by omega : 0<k) j).le.trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem original_multiple_successor_plus_finite_power (hR : presents (·≤1) true R)
    {k j : ℕ} (kp : 2≤k) (jp : 0<j) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (multipleSuccessorPower a k j) ↔ a∈Set.range f))
    (d : ℕ) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a k j+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.multipleSuccessorTop k j x=multipleSuccessorPower x k j := by
    simp [C,PowerContext.multipleSuccessorTop,PowerContext.prefix]
  have VE (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]; exact fe i
    · have H := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.multipleSuccessorCarry hR kp jp d hf (Or.inl (show (0:O)=0 from rfl)) VE
    (fun _=>rfl) (fun {x} ex _=>by rw [E,veblenWith_zero]; exact base ex)
    ea (epsilon_pos ea)
  rwa [E] at H

theorem original_multiple_successor_plus_omega_tail (hR : presents (·≤1) true R)
    {k j : ℕ} (kp : 2≤k) (jp : 0<j) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (multipleSuccessorPower a k j) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a k j+a^ω) ↔ a∈Set.range (omegaCarryRange f) :=
  (higher_omega_tail_boundary_from_finite hR ea (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le
    (fun d=>original_multiple_successor_plus_finite_power hR kp jp hf fe base d ea)).trans
      (omegaCarryRange_iff hf a).symm

theorem original_omega_times_two_successor_plus_omega (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2+1)+a^ω) ↔ a∈Set.range (omegaCarryRange omegaTimesTwoSuccRange) := by
  have H := original_multiple_successor_plus_omega_tail hR (k:=2) (j:=1) (by decide) (by decide)
    (omegaTimesTwoSuccRange_base hR) (omegaTimesTwoSuccRange_eps hR)
    (fun {b} eb=>by simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      original_omega_times_two_successor_iff hR eb) ea
  simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using H

noncomputable def omegaTimesTwoSuccessorTailMinimum : O :=
  omegaCarryRange omegaTimesTwoSuccRange 0

theorem omegaTimesTwoSuccessorTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2+1)+a^ω)} omegaTimesTwoSuccessorTailMinimum := by
  have H := omegaCarryRange_epsilonBase (omegaTimesTwoSuccRange_base hR)
  have ep : (ω:O)^omegaTimesTwoSuccessorTailMinimum=omegaTimesTwoSuccessorTailMinimum := H.2 0
  refine ⟨⟨ep,(original_omega_times_two_successor_plus_omega hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,ra⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_successor_plus_omega hR ea).mp ra
  exact H.1.normal.monotone zero_le

theorem omegaTimesTwoSuccessorMinimum_lt_omega_tail (hR : presents (·≤1) true R) :
    omegaTimesTwoSuccRange 0<omegaTimesTwoSuccessorTailMinimum := by
  let a := omegaTimesTwoSuccessorTailMinimum
  let f := omegaTimesTwoSuccRange
  have hf : EpsilonBase f := omegaTimesTwoSuccRange_base hR
  have ap := epsilon_pos (omegaTimesTwoSuccessorTailMinimum_least hR).1.1
  have H := (omegaCarryRange_iff hf a).mp ⟨0,rfl⟩ 0
  change diagonal f a=a at H
  have F := veblenWith_veblenWith_of_lt hf.normal ap (0:O)
  rw [veblenWith_zero] at F
  change f (diagonal f a)=diagonal f a at F
  rw [H] at F
  exact (hf.normal.strictMono ap).trans_eq F

theorem omegaTimesTwoSuccessorTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaTimesTwoSuccessorTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : a^(ω*2+1)<b := by
    have Q := (multipleSuccessorPower_lt_next ep 2 1).trans
      (omegaMultiplePower_lt_epsilon ep eb ab 3)
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using Q
  have P : a^ω<b := by
    simpa only [omegaMultiplePower_one] using omegaMultiplePower_lt_epsilon ep eb ab 1
  have lo : a≤a^(ω*2+1) := by
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (epsilon_lt_multipleSuccessorPower ep (k:=2) (by decide) 1).le
  exact (omegaTimesTwoSuccessorTailMinimum_least hR).2
    ⟨ep,rowOne_between hR le_rfl (lo.trans le_self_add) (principal H P).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_plus_omega
#print axioms LogicUnity.CrossRepo.omegaTimesTwoSuccessorTailMinimum_le_of_iv6
