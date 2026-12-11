import LogicUnity.CrossRepo.OmegaMultipleFiniteCarry
import LogicUnity.CrossRepo.OmegaMultipleHigherOffsets

/-! Exact finite carries below arbitrary lower omega bands,
while preserving an outer multiple of the omega exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.omegaMultiplePolyTop {d D N : ℕ} (C : PowerContext d D) (p : OmegaPolynomial N) (k : ℕ) (a : O) : O :=
  omegaMultiplePower a k+p.eval a+C.prefix a

private noncomputable def omegaMultiplePolySource {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N) (k : ℕ) (u a : O) : O :=
  C.omegaMultiplePolyTop p k a+a*u

private theorem omega_multiple_poly_extend {d D N : ℕ} (C : PowerContext (d+1) D) (p : OmegaPolynomial N) (k : ℕ) (q a : O) :
    (C.extend q).omegaMultiplePolyTop p k a=C.omegaMultiplePolyTop p k a+nestedPower a d*q := by
  simp only [PowerContext.omegaMultiplePolyTop,PowerContext.prefix,add_assoc]

private theorem omega_multiple_poly_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) {k : ℕ} (kp : 2≤k) (pn : p.floor≠0) :
    SourceOffsetChart R (max p.floor C.floor) (omegaMultiplePolySource C p k) (omegaMultiplePolySource C p k) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  · intro a u ea _ _
    exact (omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  · intro a u _ _ _
    simp only [omegaMultiplePolySource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have extended := p.protect hR trace
    have E (a : O) : omegaMultiplePolynomialTop k
          (fun z=>p.eval z+(C.prefix z+z*u)) 0 a =
        omegaMultiplePolySource C p k u a := by
      simp only [omegaMultiplePolynomialTop,omegaMultiplePolySource,PowerContext.omegaMultiplePolyTop,add_zero,add_assoc]
    have base : a+1≤p.eval a := by
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (p.source_lt_eval_of_floor ea pn)
    have room : omegaMultiplePower a k+(a+1)≤omegaMultiplePolySource C p k u a := by
      simp only [omegaMultiplePolySource,PowerContext.omegaMultiplePolyTop]
      exact (add_le_add_right base _).trans (le_self_add.trans le_self_add)
    have H := omega_multiple_higher_succ_iff hR kp extended ea (by simpa only [max_assoc] using fa)
      zero_le (E a ▸ room) ra
    simpa only [max_assoc,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.omegaMultiplePolyCarry (hR : presents (·≤1) true R)
    {N : ℕ} (p : OmegaPolynomial N) {k : ℕ} (kp : 2≤k) (pn : p.floor≠0) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max p.floor C.floor<a →
        (R 1 a (C.omegaMultiplePolyTop p k a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max p.floor C.floor<a →
        (R 1 a (C.omegaMultiplePolyTop p k a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.omegaMultiplePolyTop p k a+a*a) ↔ diagonal f a=a
    have H := (omega_multiple_poly_source_chart hR C p kp pn).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [omegaMultiplePolySource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [omegaMultiplePolySource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.omegaMultiplePolyTop p k x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max p.floor C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).omegaMultiplePolyTop p k x=C.omegaMultiplePolyTop p k x := by
        rw [omega_multiple_poly_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max p.floor C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max p.floor C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max p.floor (C.extend v).floor=max (max p.floor C.floor) v := by
        change max p.floor (max C.floor v)=_
        simp only [max_assoc]
      have E (x : O) : (C.extend v).omegaMultiplePolyTop p k x=Y v x := omega_multiple_poly_extend C p k v x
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
      (floor:=max p.floor C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>
        (omegaMultiplePower_gt_source eb (by omega : 0<k)).le.trans
          (le_self_add.trans (le_self_add.trans le_self_add)))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.omegaMultiplePolyCarry
