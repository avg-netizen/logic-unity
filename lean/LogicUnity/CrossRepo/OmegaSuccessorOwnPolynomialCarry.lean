import LogicUnity.CrossRepo.OmegaSuccessorOwnMultipleTail
import LogicUnity.CrossRepo.OmegaMultipleSuccessorPolynomialCarry

/-! Finite carries still work above a proper coefficient of the
anchor's own preceding omega-power, with arbitrary lower bands. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.ownMultipleSuccessorPolyTop {d D N : ℕ} (C : PowerContext d D) (p : OmegaPolynomial N) (c : O) (k j : ℕ) (a : O) : O :=
  multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a+C.prefix a

private noncomputable def ownMultipleSuccessorPolySource {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N) (c : O) (k j : ℕ) (u a : O) : O :=
  C.ownMultipleSuccessorPolyTop p c k j a+a*u

private theorem own_multiple_successor_poly_extend {d D N : ℕ} (C : PowerContext (d+1) D) (p : OmegaPolynomial N) (c : O) (k j : ℕ) (q a : O) :
    (C.extend q).ownMultipleSuccessorPolyTop p c k j a=C.ownMultipleSuccessorPolyTop p c k j a+nestedPower a d*q := by
  simp only [PowerContext.ownMultipleSuccessorPolyTop,PowerContext.prefix,add_assoc]

private theorem own_multiple_successor_poly_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) {c : O} {k : ℕ} (kp : 2≤k) {j : ℕ} (jp : 0<j) (cp : 0<c) :
    SourceOffsetChart R (max (max p.floor c) C.floor) (ownMultipleSuccessorPolySource C p c k j) (ownMultipleSuccessorPolySource C p c k j) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u ea _ _
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u _ _ _
    simp only [ownMultipleSuccessorPolySource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have extended := p.protect hR trace
    have E (a : O) : ownMultipleTailTop k j c
          (fun z=>p.eval z+(C.prefix z+z*u)) a =
        ownMultipleSuccessorPolySource C p c k j u a := by
      simp only [ownMultipleTailTop,ownMultipleSuccessorPolySource,PowerContext.ownMultipleSuccessorPolyTop,add_assoc]
    have H := own_multiple_tail_succ_iff hR kp jp extended ea
      (by simpa only [max_assoc,max_left_comm,max_comm] using fa) cp ra
    simpa only [max_assoc,max_left_comm,max_comm,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.ownMultipleSuccessorPolyCarry (hR : presents (·≤1) true R)
    {N : ℕ} (p : OmegaPolynomial N) {c : O} {k : ℕ} (kp : 2≤k) {j : ℕ} (jp : 0<j) (cp : 0<c) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max p.floor c) C.floor<a →
        (R 1 a (C.ownMultipleSuccessorPolyTop p c k j a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max p.floor c) C.floor<a →
        (R 1 a (C.ownMultipleSuccessorPolyTop p c k j a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.ownMultipleSuccessorPolyTop p c k j a+a*a) ↔ diagonal f a=a
    have H := (own_multiple_successor_poly_source_chart hR C p kp jp cp).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [ownMultipleSuccessorPolySource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [ownMultipleSuccessorPolySource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.ownMultipleSuccessorPolyTop p c k j x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max p.floor c) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).ownMultipleSuccessorPolyTop p c k j x=C.ownMultipleSuccessorPolyTop p c k j x := by
        rw [own_multiple_successor_poly_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max p.floor c) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max p.floor c) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max p.floor c) (C.extend v).floor=max (max (max p.floor c) C.floor) v := by
        change max (max p.floor c) (max C.floor v)=_
        simp only [max_assoc]
      have E (x : O) : (C.extend v).ownMultipleSuccessorPolyTop p c k j x=Y v x := own_multiple_successor_poly_extend C p c k j v x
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
      (floor:=max (max p.floor c) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>
        (epsilon_lt_multipleSuccessorPower eb (by omega : 0<k) j).le.trans
          (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.ownMultipleSuccessorPolyCarry
