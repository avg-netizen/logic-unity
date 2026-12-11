import LogicUnity.CrossRepo.DoubleOmegaScalarPreAnchorTail
import LogicUnity.CrossRepo.RelativeAnchoredUpperCarry

/-! Carry the lower hierarchy below an infinite proper coefficient of
the anchor, with a separate buffer exactly at the empty tail. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem double_omega_scalar_low {c a : O} (ea : (ω:O)^a=a) (cw : ω≤c) :
    a≤doubleOmegaScalar c a := by
  have A : a<doubleOmegaAnchor a :=
    epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have B : doubleOmegaAnchor a≤doubleOmegaScalar c a := by
    simpa only [doubleOmegaScalar,mul_one] using
      mul_le_mul_right (one_lt_omega0.le.trans cw) (doubleOmegaAnchor a)
  exact A.le.trans B

noncomputable def PowerContext.scalarDoubleCoeffTop {d D N : ℕ} (C : PowerContext d D)
    (c w : O) (p : OmegaPolynomial N) (a : O) : O :=
  doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+C.prefix a

private noncomputable def scalarDoubleCoeffSource {D N : ℕ} (C : PowerContext 0 D)
    (c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  C.scalarDoubleCoeffTop c w p a+a*u

private noncomputable def scalarDoubleCoeffBuffer {D N : ℕ} (C : PowerContext 0 D)
    (c w : O) (p : OmegaPolynomial N) (u : O) : O :=
  if w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0 then scaleTail c else 0

private noncomputable def scalarDoubleCoeffBuffered {D N : ℕ} (C : PowerContext 0 D)
    (c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  scalarDoubleCoeffSource C c w p u a+scalarDoubleCoeffBuffer C c w p u

private theorem scalar_double_coeff_extend {d D N : ℕ} (C : PowerContext (d+1) D)
    (c w : O) (p : OmegaPolynomial N) (q a : O) :
    (C.extend q).scalarDoubleCoeffTop c w p a=C.scalarDoubleCoeffTop c w p a+nestedPower a d*q := by
  simp only [PowerContext.scalarDoubleCoeffTop,PowerContext.prefix,add_assoc]

private theorem scalar_double_tail_room {D N : ℕ} (C : PowerContext 0 D)
    (w : O) (p : OmegaPolynomial N) {a u : O} (ea : (ω:O)^a=a)
    (nonzero : ¬(w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0)) :
    a≤omegaMultiplePower a 2*w+(p.eval a+(C.prefix a+a*u)) := by
  by_cases wz : w=0
  · by_cases pz : p.floor=0
    · by_cases Cz : C.floor=0
      · have h : a≤a*u := by
          simpa only [mul_one] using
            mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero
              (fun uz=>nonzero ⟨wz,pz,Cz,uz⟩))) a
        exact h.trans (le_add_self.trans (le_add_self.trans le_add_self))
      · exact (le_self_add.trans (prefix_sentinel_room C ea Cz)).trans
          (le_self_add.trans (le_add_self.trans le_add_self))
    · exact (p.source_lt_eval_of_floor ea pz).le.trans (le_self_add.trans le_add_self)
  · have h : omegaMultiplePower a 2≤omegaMultiplePower a 2*w := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero wz)) _
    exact (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ))).le.trans (h.trans le_self_add)

private theorem scalar_double_coeff_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) {c : O} (cw : ω≤c) (w : O) (p : OmegaPolynomial N) :
    SourceOffsetChart R (max (max (max c w) p.floor) C.floor)
      (scalarDoubleCoeffSource C c w p) (scalarDoubleCoeffBuffered C c w p) := by
  have L {a : O} (ea : (ω:O)^a=a) (u : O) : a≤scalarDoubleCoeffSource C c w p u a :=
    (double_omega_scalar_low ea cw).trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have cap {a : O} (h : max (max (max c w) p.floor) C.floor<a) : c<a :=
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h))
  have E (u a : O) (z : w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0) :
      scalarDoubleCoeffSource C c w p u a=doubleOmegaScalar c a := by
    simp only [scalarDoubleCoeffSource,PowerContext.scalarDoubleCoeffTop,z.1,z.2.2.2,
      p.eval_eq_zero_of_floor a z.2.1,C.prefix_eq_zero z.2.2.1,mul_zero,add_zero]
  refine ⟨?_,fun ea _ u=>L ea u,fun ea _ _=>(L ea _).trans le_self_add,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea fa _
    by_cases z : w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · simpa only [scalarDoubleCoeffBuffered,scalarDoubleCoeffBuffer,if_pos z,E u a z] using
        doubleOmegaScalar_buffer_iff hR ea (one_lt_omega0.trans_le cw) (cap fa)
    · simp only [scalarDoubleCoeffBuffered,scalarDoubleCoeffBuffer,if_neg z,add_zero]
  · intro a u ea fa _
    have sl : scalarDoubleCoeffBuffer C c w p u≤c := by
      unfold scalarDoubleCoeffBuffer
      split
      · exact scaleTail_le c
      · exact zero_le
    have Z : scalarDoubleCoeffBuffer C c w p u+a=a := by
      have H : scalarDoubleCoeffBuffer C c w p u+(ω:O)^a=(ω:O)^a :=
        add_omega0_opow (by rw [ea]; exact sl.trans_lt (cap fa))
      simpa only [ea] using H
    simp only [scalarDoubleCoeffBuffered,scalarDoubleCoeffSource,add_assoc,Z,mul_add,mul_one]
  · intro a u r ea fa ra
    by_cases z : w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · have F : max (max (max (max c w) p.floor) C.floor) u=c := by
        simp only [z.1,z.2.1,z.2.2.1,z.2.2.2,max_eq_left zero_le]
      simpa only [scalarDoubleCoeffBuffered,scalarDoubleCoeffBuffer,if_pos z,
          E u _ z,F] using double_omega_scalar_buffered_step hR cw ea (F ▸ fa) ra
    · have P := PowerTail.protected hR (C.plug (.source u))
      have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
        have V : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
          funext b
          exact C.plug_eval _ b
        rwa [V,C.plug_floor] at P
      have T := (p.protect hR trace).prepend_second_power hR w
      have fb : max c (max w (max p.floor (max C.floor u)))<a := by
        simpa only [max_assoc] using fa
      have room {b : O} (eb : (ω:O)^b=b)
          (f : max c (max w (max p.floor (max C.floor u)))<b) :
          scaleTail c≤omegaMultiplePower b 2*w+(p.eval b+(C.prefix b+b*u)) :=
        ((scaleTail_le c).trans ((le_max_left _ _).trans_lt f).le).trans
          (scalar_double_tail_room C w p eb z)
      simpa only [scalarDoubleCoeffBuffered,scalarDoubleCoeffBuffer,if_neg z,add_zero,
        scalarDoubleCoeffSource,PowerContext.scalarDoubleCoeffTop,max_assoc,add_assoc] using
        double_omega_scalar_short_succ hR T cw room ea fb ra

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.scalarDoubleCoeffCarry (hR : presents (·≤1) true R)
    {N : ℕ} {c : O} (cw : ω≤c) (w : O) (p : OmegaPolynomial N) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max (max c w) p.floor) C.floor<a →
        (R 1 a (C.scalarDoubleCoeffTop c w p a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max (max c w) p.floor) C.floor<a →
        (R 1 a (C.scalarDoubleCoeffTop c w p a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.scalarDoubleCoeffTop c w p a+a*a) ↔ diagonal f a=a
    have H := (scalar_double_coeff_source_chart hR C cw w p).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [scalarDoubleCoeffSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [scalarDoubleCoeffSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.scalarDoubleCoeffTop c w p x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max (max c w) p.floor) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : max (max (max c w) p.floor) (C.extend 0).floor=max (max (max c w) p.floor) C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).scalarDoubleCoeffTop c w p x=C.scalarDoubleCoeffTop c w p x := by
        rw [scalar_double_coeff_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max (max c w) p.floor) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max (max c w) p.floor) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max (max c w) p.floor) (C.extend v).floor=max (max (max (max c w) p.floor) C.floor) v := by
        simp only [PowerContext.floor,max_assoc]
      have E (x : O) : (C.extend v).scalarDoubleCoeffTop c w p x=Y v x := scalar_double_coeff_extend C c w p v x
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
      (floor:=max (max (max c w) p.floor) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>(double_omega_scalar_low eb cw).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem scalar_double_coeff_poly_omega_tail (hR : presents (·≤1) true R) {N : ℕ} {c : O}
    (cw : ω≤c) (w : O) (p : OmegaPolynomial N) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω:O)^(f i)=f i)
    (baseH : ∀ {a : O}, (ω:O)^a=a → max (max c w) p.floor<a →
      (R 1 a (doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a) ↔ a∈Set.range f)) {a : O}
    (ea : (ω:O)^a=a) (pa : max (max c w) p.floor<a) :
    R 1 a (doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have eps (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact fe i
    · have E := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at E
      exact hf.epsilon _ E
  have finite (d : ℕ) : R 1 a (doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
    have K := PowerContext.scalarDoubleCoeffCarry hR cw w p d (PowerContext.hole d) hf
      (Or.inl (show (0:O)=0 from rfl)) eps
      (fun {x} ex low=>by
        rw [veblenWith_zero]
        simpa [PowerContext.scalarDoubleCoeffTop,PowerContext.prefix] using baseH ex ((le_max_left _ _).trans_lt low))
      ea (by simpa [PowerContext.floor] using pa)
    simpa [PowerContext.scalarDoubleCoeffTop,PowerContext.prefix] using K
  have lo := (double_omega_scalar_low ea cw).trans (le_self_add.trans (le_self_add :
    doubleOmegaScalar c a+omegaMultiplePower a 2*w≤doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a))
  exact (higher_omega_tail_boundary_from_finite hR ea lo finite).trans (omegaCarryRange_iff hf a).symm


noncomputable def scalarSecondBand (c w a : O) : O :=
  doubleOmegaScalar c a+omegaMultiplePower a 2*w

theorem scalarSecondBand_low {c : O} (cw : ω≤c) (w : O) {a : O} (ea : (ω:O)^a=a) :
    a≤scalarSecondBand c w a := (double_omega_scalar_low ea cw).trans le_self_add

theorem scalar_second_band_seed (hR : presents (·≤1) true R) {c : O} (cw : ω≤c) (w : O) :
    HasRelativeAnchoredUpperCarry R (scalarSecondBand c w) (max c w) 0 := by
  intro cs f hf fe base a ea ca
  let p := UpperBand.polynomial 0 cs
  have F : p.floor=UpperBand.floor cs := UpperBand.polynomial_floor _ _
  have H := scalar_double_coeff_poly_omega_tail hR cw w p hf fe
    (fun {x} ex fx=>base ex (by rwa [←F])) ea (by rwa [F])
  simpa only [scalarSecondBand,p,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
    finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

theorem scalar_second_band_whole (hR : presents (·≤1) true R) {c : O} (cw : ω≤c)
    (w : O) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max c w<a → (R 1 a (scalarSecondBand c w a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max c w<a) :
    R 1 a (scalarSecondBand c w a+omegaMultiplePower a 2) ↔
      a∈Set.range (anchoredDoubleOmegaRange f) := by
  have H := relative_anchored_double_omega_power hR (scalarSecondBand_low cw w)
    (scalar_second_band_seed hR cw w) hf fe base ea ca
  simpa only [omegaMultiplePower,Nat.cast_two] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.scalar_double_coeff_source_chart

#print axioms LogicUnity.CrossRepo.scalar_second_band_whole
