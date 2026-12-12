import LogicUnity.CrossRepo.HigherOmegaTailBoundary
import LogicUnity.CrossRepo.OmegaCoefficientPolynomial

/-! Exact finite carries below a protected polynomial in arbitrarily
many earlier omega-power bands. This supplies the bottom clause for
successor carries in an enclosing multi-band polynomial. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.polynomialOmegaTop {d D N : ℕ} (C : PowerContext d D) (p : OmegaPolynomial N) (b a : O) : O :=
  higherOmegaPower a N*b+p.eval a+C.prefix a

private noncomputable def polynomialContextSource {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N) (b u a : O) : O :=
  C.polynomialOmegaTop p b a+a*u

private theorem polynomial_omega_extend {d D N : ℕ} (C : PowerContext (d+1) D) (p : OmegaPolynomial N) (b q a : O) :
    (C.extend q).polynomialOmegaTop p b a=C.polynomialOmegaTop p b a+nestedPower a d*q := by
  simp only [PowerContext.polynomialOmegaTop,PowerContext.prefix,add_assoc]

private theorem polynomial_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) {b : O} (bp : 0<b) (pn : p.floor≠0)
    (Npos : N≠0) :
    SourceOffsetChart R (max (max b p.floor) C.floor) (polynomialContextSource C p b) (polynomialContextSource C p b) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    have lb : higherOmegaPower a N≤higherOmegaPower a N*b := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a N)
    exact (epsilon_lt_higherOmegaPower ea N).le.trans
      (lb.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u ea _ _
    have lb : higherOmegaPower a N≤higherOmegaPower a N*b := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a N)
    exact (epsilon_lt_higherOmegaPower ea N).le.trans
      (lb.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u _ _ _
    simp only [polynomialContextSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have eq : max (max p.floor (max C.floor u)) b=max (max (max b p.floor) C.floor) u := by
      simp only [max_assoc,max_left_comm,max_comm]
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have extended := p.protect hR trace
    have E (a : O) : higherOmegaPolynomialTop N b
          (fun z=>p.eval z+(C.prefix z+z*u)) 0 a =
        polynomialContextSource C p b u a := by
      simp only [higherOmegaPolynomialTop,polynomialContextSource,PowerContext.polynomialOmegaTop,mul_one,add_zero,add_assoc]
    have base : a≤p.eval a := (p.source_lt_eval_of_floor ea pn).le
    have room : higherOmegaPowerEnd a N≤polynomialContextSource C p b u a := by
      have lb : higherOmegaPower a N≤higherOmegaPower a N*b := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a N)
      simp only [higherOmegaPowerEnd,if_neg Npos,polynomialContextSource,PowerContext.polynomialOmegaTop]
      exact (add_le_add lb base).trans (le_self_add.trans le_self_add)
    have cap : higherOmegaPower a N*b+scaleTail b≤polynomialContextSource C p b u a := by
      have ba : b<a := (le_max_left b p.floor).trans_lt ((le_max_left _ _).trans_lt
        ((le_max_left _ _).trans_lt fa))
      have l := (scaleTail_le b).trans (ba.le.trans base)
      simp only [polynomialContextSource,PowerContext.polynomialOmegaTop]
      exact (add_le_add_right l _).trans (le_self_add.trans le_self_add)
    have H := higher_omega_band_succ_iff hR N extended ea (eq.symm ▸ fa) bp
      zero_le (E a ▸ room) (E a ▸ cap) ra
    simpa only [eq,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.polynomialOmegaCarry (hR : presents (·≤1) true R)
    {N : ℕ} (p : OmegaPolynomial N) {b : O} (bp : 0<b) (pn : p.floor≠0)
    (Npos : N≠0) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max b p.floor) C.floor<a →
        (R 1 a (C.polynomialOmegaTop p b a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max b p.floor) C.floor<a →
        (R 1 a (C.polynomialOmegaTop p b a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.polynomialOmegaTop p b a+a*a) ↔ diagonal f a=a
    have H := (polynomial_source_chart hR C p bp pn Npos).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [polynomialContextSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [polynomialContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.polynomialOmegaTop p b x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max b p.floor) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).polynomialOmegaTop p b x=C.polynomialOmegaTop p b x := by
        rw [polynomial_omega_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max b p.floor) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max b p.floor) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max b p.floor) (C.extend v).floor=max (max (max b p.floor) C.floor) v := by
        change max (max b p.floor) (max C.floor v)=_
        simp only [max_assoc]
      have E (x : O) : (C.extend v).polynomialOmegaTop p b x=Y v x := polynomial_omega_extend C p b v x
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
      (floor:=max (max b p.floor) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>by
        have lb : higherOmegaPower x N≤higherOmegaPower x N*b := by
          simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower x N)
        exact (epsilon_lt_higherOmegaPower eb N).le.trans
          (lb.trans (le_self_add.trans (le_self_add.trans le_self_add))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.polynomialOmegaCarry
