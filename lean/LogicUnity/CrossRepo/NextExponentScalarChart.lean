import LogicUnity.CrossRepo.NextExponentScalarReflection

/-! Carry the complete lower hierarchy below a proper old coefficient
of the next exponent, retaining its true buffer only at the empty tail. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.nextDoubleCoeffTop {d D N : ℕ} (C : PowerContext d D)
    (j : ℕ) (q c w : O) (p : OmegaPolynomial N) (a : O) : O :=
  nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+C.prefix a

private noncomputable def nextDoubleCoeffSource {D N : ℕ} (C : PowerContext 0 D)
    (j : ℕ) (q c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  C.nextDoubleCoeffTop j q c w p a+a*u

private noncomputable def nextDoubleCoeffBuffer {D N : ℕ} (C : PowerContext 0 D)
    (q c w : O) (p : OmegaPolynomial N) (u : O) : O :=
  if c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0 then scaleTail q else 0

private noncomputable def nextDoubleCoeffBuffered {D N : ℕ} (C : PowerContext 0 D)
    (j : ℕ) (q c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  nextDoubleCoeffSource C j q c w p u a+nextDoubleCoeffBuffer C q c w p u

private theorem next_double_coeff_extend {d D N : ℕ} (C : PowerContext (d+1) D)
    (j : ℕ) (q c w : O) (p : OmegaPolynomial N) (z a : O) :
    (C.extend z).nextDoubleCoeffTop j q c w p a=C.nextDoubleCoeffTop j q c w p a+nestedPower a d*z := by
  simp only [PowerContext.nextDoubleCoeffTop,PowerContext.prefix,add_assoc]

private theorem next_double_tail_room {D N : ℕ} (C : PowerContext 0 D)
    (c w : O) (p : OmegaPolynomial N) {a u : O} (ea : (ω:O)^a=a)
    (nonzero : ¬(c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0)) :
    a≤doubleOmegaScalar c a+(omegaMultiplePower a 2*w+(p.eval a+(C.prefix a+a*u))) := by
  by_cases cz : c=0
  · have rest : ¬(w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0) := fun h=>nonzero ⟨cz,h⟩
    exact (scalar_double_tail_room C w p ea rest).trans le_add_self
  · have H : doubleOmegaAnchor a≤doubleOmegaScalar c a := by
      simpa only [doubleOmegaScalar,mul_one] using
        mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero cz)) _
    exact (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1).le.trans
      (H.trans le_self_add)

private theorem next_double_coeff_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q)
    (c w : O) (p : OmegaPolynomial N) :
    SourceOffsetChart R (max (max (max (max q c) w) p.floor) C.floor)
      (nextDoubleCoeffSource C j q c w p) (nextDoubleCoeffBuffered C j q c w p) := by
  have L {a : O} (ea : (ω:O)^a=a) (u : O) : a≤nextDoubleCoeffSource C j q c w p u a :=
    (nextExponentScalar_low (j:=j) ea (zero_lt_one.trans q1)).le.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))
  have cap {a : O} (h : max (max (max (max q c) w) p.floor) C.floor<a) : q<a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))).trans_lt h
  have E (u a : O) (z : c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0) :
      nextDoubleCoeffSource C j q c w p u a=nextExponentScalar j q a := by
    simp only [nextDoubleCoeffSource,PowerContext.nextDoubleCoeffTop,z.1,z.2.1,z.2.2.2.2,
      p.eval_eq_zero_of_floor a z.2.2.1,C.prefix_eq_zero z.2.2.2.1,doubleOmegaScalar,mul_zero,add_zero]
  refine ⟨?_,fun ea _ u=>L ea u,fun ea _ _=>(L ea _).trans le_self_add,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea fa _
    by_cases z : c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · simpa only [nextDoubleCoeffBuffered,nextDoubleCoeffBuffer,if_pos z,E u a z] using
        nextExponentScalar_buffer_iff (j:=j) hR ea q1 (cap fa)
    · simp only [nextDoubleCoeffBuffered,nextDoubleCoeffBuffer,if_neg z,add_zero]
  · intro a u ea fa _
    have sl : nextDoubleCoeffBuffer C q c w p u≤q := by
      unfold nextDoubleCoeffBuffer
      split
      · exact scaleTail_le q
      · exact zero_le
    have Z : nextDoubleCoeffBuffer C q c w p u+a=a := by
      have H : nextDoubleCoeffBuffer C q c w p u+(ω:O)^a=(ω:O)^a :=
        add_omega0_opow (by rw [ea]; exact sl.trans_lt (cap fa))
      simpa only [ea] using H
    simp only [nextDoubleCoeffBuffered,nextDoubleCoeffSource,add_assoc,Z,mul_add,mul_one]
  · intro a u r ea fa ra
    by_cases z : c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · have F : max (max (max (max (max q c) w) p.floor) C.floor) u=q := by
        simp only [z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,max_eq_left zero_le]
      simpa only [nextDoubleCoeffBuffered,nextDoubleCoeffBuffer,if_pos z,
          E u _ z,F] using next_exponent_scalar_buffered_step hR ji q1 ea (F ▸ fa) ra
    · have P := PowerTail.protected hR (C.plug (.source u))
      have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
        have V : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
          funext b
          exact C.plug_eval _ b
        rwa [V,C.plug_floor] at P
      have T := ((p.protect hR trace).prepend_second_power hR w).prepend_anchor hR c
      have fb : max q (max c (max w (max p.floor (max C.floor u))))<a := by
        simpa only [max_assoc] using fa
      have room {b : O} (eb : (ω:O)^b=b)
          (f : max q (max c (max w (max p.floor (max C.floor u))))<b) :
          scaleTail q≤doubleOmegaScalar c b+(omegaMultiplePower b 2*w+(p.eval b+(C.prefix b+b*u))) :=
        ((scaleTail_le q).trans ((le_max_left _ _).trans_lt f).le).trans
          (next_double_tail_room C c w p eb z)
      simpa only [nextDoubleCoeffBuffered,nextDoubleCoeffBuffer,if_neg z,add_zero,
        nextDoubleCoeffSource,PowerContext.nextDoubleCoeffTop,max_assoc,add_assoc] using
        next_exponent_scalar_short_succ hR ji T q1 room ea fb ra

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.nextDoubleCoeffCarry (hR : presents (·≤1) true R)
    {N : ℕ} {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q) (c w : O) (p : OmegaPolynomial N) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max (max (max q c) w) p.floor) C.floor<a →
        (R 1 a (C.nextDoubleCoeffTop j q c w p a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max (max (max q c) w) p.floor) C.floor<a →
        (R 1 a (C.nextDoubleCoeffTop j q c w p a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.nextDoubleCoeffTop j q c w p a+a*a) ↔ diagonal f a=a
    have H := (next_double_coeff_source_chart hR C ji q1 c w p).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [nextDoubleCoeffSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [nextDoubleCoeffSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.nextDoubleCoeffTop j q c w p x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max (max (max q c) w) p.floor) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : max (max (max (max q c) w) p.floor) (C.extend 0).floor=max (max (max (max q c) w) p.floor) C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).nextDoubleCoeffTop j q c w p x=C.nextDoubleCoeffTop j q c w p x := by
        rw [next_double_coeff_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max (max (max q c) w) p.floor) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max (max (max q c) w) p.floor) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max (max (max q c) w) p.floor) (C.extend v).floor=max (max (max (max (max q c) w) p.floor) C.floor) v := by
        simp only [PowerContext.floor,max_assoc]
      have E (x : O) : (C.extend v).nextDoubleCoeffTop j q c w p x=Y v x := next_double_coeff_extend C j q c w p v x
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
      (fun q _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf q))
      (floor:=max (max (max (max q c) w) p.floor) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>((nextExponentScalar_low (j:=j) eb (zero_lt_one.trans q1)).le).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem next_double_coeff_poly_omega_tail (hR : presents (·≤1) true R) {N : ℕ} {j : ℕ} {q : O}
    (ji : 2≤j) (q1 : 1<q) (c w : O) (p : OmegaPolynomial N) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω:O)^(f i)=f i)
    (baseH : ∀ {a : O}, (ω:O)^a=a → max (max (max q c) w) p.floor<a →
      (R 1 a (nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a) ↔ a∈Set.range f)) {a : O}
    (ea : (ω:O)^a=a) (pa : max (max (max q c) w) p.floor<a) :
    R 1 a (nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have eps (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact fe i
    · have E := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at E
      exact hf.epsilon _ E
  have finite (d : ℕ) : R 1 a (nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
    have K := PowerContext.nextDoubleCoeffCarry hR ji q1 c w p d (PowerContext.hole d) hf
      (Or.inl (show (0:O)=0 from rfl)) eps
      (fun {x} ex low=>by
        rw [veblenWith_zero]
        simpa [PowerContext.nextDoubleCoeffTop,PowerContext.prefix] using baseH ex ((le_max_left _ _).trans_lt low))
      ea (by simpa [PowerContext.floor] using pa)
    simpa [PowerContext.nextDoubleCoeffTop,PowerContext.prefix] using K
  have lo : a≤nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a :=
    (nextExponentScalar_low (j:=j) ea (zero_lt_one.trans q1)).le.trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  exact (higher_omega_tail_boundary_from_finite hR ea lo finite).trans (omegaCarryRange_iff hf a).symm


noncomputable def nextSecondBand (j : ℕ) (q c w a : O) : O :=
  nextExponentScalar j q a+doubleOmegaScalar c a+omegaMultiplePower a 2*w

theorem nextSecondBand_low (j : ℕ) {q : O} (q1 : 1<q) (c w : O) {a : O} (ea : (ω:O)^a=a) :
    a≤nextSecondBand j q c w a :=
  (nextExponentScalar_low (j:=j) ea (zero_lt_one.trans q1)).le.trans (le_self_add.trans le_self_add)

theorem next_second_band_seed (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {q : O} (q1 : 1<q) (c w : O) :
    HasRelativeAnchoredUpperCarry R (nextSecondBand j q c w) (max (max q c) w) 0 := by
  intro cs f hf fe base a ea ca
  let p := UpperBand.polynomial 0 cs
  have F : p.floor=UpperBand.floor cs := UpperBand.polynomial_floor _ _
  have H := next_double_coeff_poly_omega_tail hR ji q1 c w p hf fe
    (fun {x} ex fx=>base ex (by rwa [←F])) ea (by rwa [F])
  simpa only [nextSecondBand,p,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
    finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

theorem next_second_band_whole (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {q : O} (q1 : 1<q) (c w : O) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max (max q c) w<a →
      (R 1 a (nextSecondBand j q c w a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max (max q c) w<a) :
    R 1 a (nextSecondBand j q c w a+omegaMultiplePower a 2) ↔
      a∈Set.range (anchoredDoubleOmegaRange f) := by
  have H := relative_anchored_double_omega_power hR (nextSecondBand_low j q1 c w)
    (next_second_band_seed hR ji q1 c w) hf fe base ea ca
  simpa only [omegaMultiplePower,Nat.cast_two] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.next_second_band_whole
