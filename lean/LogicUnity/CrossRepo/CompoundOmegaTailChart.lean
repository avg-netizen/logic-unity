import LogicUnity.CrossRepo.HigherOmegaTailBoundary

/-! Finite carries after an omega-power coefficient protected by
the next omega-power. The two powers are copied separately. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.compoundOmegaTop {d D : ℕ} (C : PowerContext d D) (b c a : O) : O :=
  higherOmegaPower a 1*b+higherOmegaPower a 0*c+C.prefix a

private noncomputable def compoundContextSource {D : ℕ} (C : PowerContext 0 D) (b c u a : O) : O :=
  C.compoundOmegaTop b c a+a*u

private theorem compound_omega_extend {d D : ℕ} (C : PowerContext (d+1) D) (b c q a : O) :
    (C.extend q).compoundOmegaTop b c a=C.compoundOmegaTop b c a+nestedPower a d*q := by
  simp only [PowerContext.compoundOmegaTop,PowerContext.prefix,add_assoc]

private theorem compound_source_chart (hR : presents (·≤1) true R) {D : ℕ}
    (C : PowerContext 0 D) {b c : O} (bp : 0<b) (cp : 0<c) :
    SourceOffsetChart R (max (max b c) C.floor) (compoundContextSource C b c) (compoundContextSource C b c) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    have lb : higherOmegaPower a 1≤higherOmegaPower a 1*b := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a 1)
    exact (epsilon_lt_higherOmegaPower ea 1).le.trans
      (lb.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u ea _ _
    have lb : higherOmegaPower a 1≤higherOmegaPower a 1*b := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a 1)
    exact (epsilon_lt_higherOmegaPower ea 1).le.trans
      (lb.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u _ _ _
    simp only [compoundContextSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have oneC : (1:O)≤c := Order.one_le_iff_pos.mpr cp
    have eq : max (max c (max C.floor u)) b=max (max (max b c) C.floor) u := by
      simp only [max_assoc,max_left_comm,max_comm]
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have extended := (trace.toHigherOmegaTail 0).grow hR c
    have E (a : O) : higherOmegaPolynomialTop 1 b
          (fun z=>higherOmegaPower z 0*c+(C.prefix z+z*u)) 0 a =
        compoundContextSource C b c u a := by
      simp only [higherOmegaPolynomialTop,compoundContextSource,PowerContext.compoundOmegaTop,mul_one,add_zero,add_assoc]
    have base : higherOmegaPower a 0≤higherOmegaPower a 0*c := by
      simpa only [mul_one] using mul_le_mul_right oneC (higherOmegaPower a 0)
    have room : higherOmegaPowerEnd a 1≤compoundContextSource C b c u a := by
      have lb : higherOmegaPower a 1≤higherOmegaPower a 1*b := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a 1)
      simp only [higherOmegaPowerEnd,if_neg (show (1:ℕ)≠0 by decide),compoundContextSource,PowerContext.compoundOmegaTop]
      exact (add_le_add lb ((epsilon_lt_higherOmegaPower ea 0).le.trans base)).trans
        (le_self_add.trans le_self_add)
    have cap : higherOmegaPower a 1*b+scaleTail b≤compoundContextSource C b c u a := by
      have ba : b<a := (le_max_left b c).trans_lt ((le_max_left _ _).trans_lt
        ((le_max_left _ _).trans_lt fa))
      have l := (scaleTail_le b).trans (ba.le.trans ((epsilon_lt_higherOmegaPower ea 0).le.trans base))
      simp only [compoundContextSource,PowerContext.compoundOmegaTop]
      exact (add_le_add_right l _).trans (le_self_add.trans le_self_add)
    have H := higher_omega_band_succ_iff hR 1 extended ea (eq.symm ▸ fa) bp
      zero_le (E a ▸ room) (E a ▸ cap) ra
    simpa only [eq,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.compoundOmegaCarry (hR : presents (·≤1) true R) {b c : O} (bp : 0<b) (cp : 0<c) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max b c) C.floor<a →
        (R 1 a (C.compoundOmegaTop b c a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max b c) C.floor<a →
        (R 1 a (C.compoundOmegaTop b c a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.compoundOmegaTop b c a+a*a) ↔ diagonal f a=a
    have H := (compound_source_chart hR C bp cp).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [compoundContextSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [compoundContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.compoundOmegaTop b c x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max b c) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).compoundOmegaTop b c x=C.compoundOmegaTop b c x := by
        rw [compound_omega_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max b c) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max b c) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max b c) (C.extend v).floor=max (max (max b c) C.floor) v := by
        change max (max b c) (max C.floor v)=_
        simp only [max_assoc]
      have E (x : O) : (C.extend v).compoundOmegaTop b c x=Y v x := compound_omega_extend C b c v x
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
      (floor:=max (max b c) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>by
        have lb : higherOmegaPower x 1≤higherOmegaPower x 1*b := by
          simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower x 1)
        exact (epsilon_lt_higherOmegaPower eb 1).le.trans
          (lb.trans (le_self_add.trans (le_self_add.trans le_self_add))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.compoundOmegaCarry
