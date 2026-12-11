import LogicUnity.CrossRepo.OmegaCoefficientOffsets

/-! Relative successor carries above an arbitrary fixed old
coefficient of the omega-power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.omegaCoeffTop {d D : ℕ} (C : PowerContext d D) (c a : O) : O :=
  a^ω*c+C.prefix a

private noncomputable def omegaCoeffContextSource {D : ℕ} (C : PowerContext 0 D) (c u a : O) : O :=
  C.omegaCoeffTop c a+a*u

private noncomputable def omegaCoeffBuffer {D : ℕ} (C : PowerContext 0 D) (c u : O) : O :=
  if C.floor=0 ∧ u=0 then scaleTail c else 0

private noncomputable def omegaCoeffContextBuffered {D : ℕ} (C : PowerContext 0 D) (c u a : O) : O :=
  omegaCoeffContextSource C c u a+omegaCoeffBuffer C c u

private theorem omega_coeff_context_extend {d D : ℕ} (C : PowerContext (d+1) D) (c q a : O) :
    (C.extend q).omegaCoeffTop c a=C.omegaCoeffTop c a+nestedPower a d*q := by
  simp only [PowerContext.omegaCoeffTop,PowerContext.prefix,add_assoc]

private theorem omega_coeff_base_le {a c : O} (cp : 0<c) :
    a^ω≤a^ω*c := by
  simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (a^ω)

private theorem omega_coeff_marker_room {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) :
    a^ω+(a+1)≤a^ω*c := by
  have le : a+1≤a^ω := Order.succ_eq_add_one a ▸ Order.succ_le_of_lt (epsilon_lt_omega_power ea)
  have c2 : (1:O)+1≤c := Order.succ_eq_add_one (1:O) ▸ Order.succ_le_of_lt hc
  calc
    a^ω+(a+1) ≤ a^ω+a^ω := add_le_add_right le _
    _ = a^ω*(1+1) := by rw [mul_add,mul_one]
    _ ≤ a^ω*c := mul_le_mul_right c2 _

private theorem omega_coeff_buffer_le {D : ℕ} (C : PowerContext 0 D) (c u : O) :
    omegaCoeffBuffer C c u≤c := by
  unfold omegaCoeffBuffer
  split
  · exact scaleTail_le c
  · exact zero_le

private theorem omega_coeff_scale_room {D : ℕ} (C : PowerContext 0 D) {a c u : O}
    (ea : (ω : O)^a=a) (ca : c<a) :
    a^ω*c+scaleTail c≤omegaCoeffContextBuffered C c u a := by
  by_cases empty : C.floor=0 ∧ u=0
  · simp only [omegaCoeffContextBuffered,omegaCoeffContextSource,omegaCoeffBuffer,
      PowerContext.omegaCoeffTop,if_pos empty,C.prefix_eq_zero empty.1,empty.1,empty.2,true_and,if_true,mul_zero,add_zero]
    rfl
  · simp only [omegaCoeffContextBuffered,omegaCoeffContextSource,omegaCoeffBuffer,
      PowerContext.omegaCoeffTop,if_neg empty,add_zero,add_assoc]
    apply add_le_add_right
    have cl := (scaleTail_le c).trans ca.le
    by_cases un : u=0
    · have Cn : C.floor≠0 := fun e=>empty ⟨e,un⟩
      exact cl.trans (le_self_add.trans ((prefix_sentinel_room C ea Cn).trans le_self_add))
    · have h : a≤a*u := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero un)) a
      exact cl.trans (h.trans le_add_self)

private theorem omega_coeff_context_source_chart (hR : presents (·≤1) true R) {D : ℕ}
    (C : PowerContext 0 D) {c : O} (hc : 1<c) :
    SourceOffsetChart R (max c C.floor) (omegaCoeffContextSource C c) (omegaCoeffContextBuffered C c) := by
  have cpos := zero_lt_one.trans hc
  have B {a : O} (ea : (ω : O)^a=a) : a≤a^ω*c :=
    (epsilon_lt_omega_power ea).le.trans (omega_coeff_base_le cpos)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (B ea).trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (B ea).trans (le_self_add.trans (le_self_add.trans le_self_add))
  · intro a u ea fa _
    by_cases empty : C.floor=0 ∧ u=0
    · simp only [omegaCoeffContextBuffered,omegaCoeffContextSource,omegaCoeffBuffer,
        PowerContext.omegaCoeffTop,if_pos empty,C.prefix_eq_zero empty.1,empty.1,empty.2,true_and,if_true,mul_zero,add_zero]
      exact omega_coefficient_buffer_iff hR ea hc ((le_max_left _ _).trans_lt fa)
    · simp only [omegaCoeffContextBuffered,omegaCoeffBuffer,if_neg empty,add_zero]
  · intro a u ea fa _
    have sm := (omega_coeff_buffer_le C c u).trans_lt ((le_max_left _ _).trans_lt fa)
    have ab : omegaCoeffBuffer C c u+a=a := by
      have H : omegaCoeffBuffer C c u+(ω:O)^a=(ω:O)^a := add_omega0_opow (by rwa [ea])
      simpa only [ea] using H
    simp only [omegaCoeffContextBuffered,omegaCoeffContextSource,add_assoc,ab,mul_add,mul_one]
  · intro a u r ea fa ra
    have eq : max (max C.floor u) c=max (max c C.floor) u := by
      rw [max_comm _ c,max_assoc]
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have E (b : O) : omegaCoefficientPolynomialTop c (fun z=>C.prefix z+z*u) (omegaCoeffBuffer C c u) b =
        omegaCoeffContextBuffered C c u b := by
      simp only [omegaCoefficientPolynomialTop,omegaCoeffContextBuffered,omegaCoeffContextSource,
        PowerContext.omegaCoeffTop,add_assoc]
    have room : a^ω+(a+1)≤omegaCoeffContextBuffered C c u a :=
      (omega_coeff_marker_room ea hc).trans (le_self_add.trans (le_self_add.trans le_self_add))
    have H := omega_coefficient_polynomial_succ_iff hR trace ea (eq.symm ▸ fa) cpos
      ((omega_coeff_buffer_le C c u).trans (le_max_right _ _))
      (E a ▸ room) (E a ▸ omega_coeff_scale_room C ea
        ((le_max_left c C.floor).trans_lt ((le_max_left _ _).trans_lt fa))) ra
    simpa only [eq,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.omegaCoeffCarry (hR : presents (·≤1) true R) {c : O} (hc : 1<c) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.omegaCoeffTop c a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.omegaCoeffTop c a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.omegaCoeffTop c a+a*a) ↔ diagonal f a=a
    have H := (omega_coeff_context_source_chart hR C hc).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [omegaCoeffContextSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [omegaCoeffContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u b : O) := C.omegaCoeffTop c b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → max c C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).omegaCoeffTop c x=C.omegaCoeffTop c x := by
        rw [omega_coeff_context_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v _ bv b eb fb vb
      have F : max c (C.extend v).floor=max (max c C.floor) v := by
        change max c (max C.floor v)=_
        rw [max_assoc]
      have E (x : O) : (C.extend v).omegaCoeffTop c x=Y v x := omega_coeff_context_extend C c v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift (generic_coefficient_stage_eps n hf v)
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun q=>(epsilonBase_Lv n hf q).normal)
      (fun j _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf j))
      (floor:=max c C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>((epsilon_lt_omega_power eb).le.trans
        (omega_coeff_base_le (zero_lt_one.trans hc))).trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.omegaCoeffCarry
