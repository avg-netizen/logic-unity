import LogicUnity.CrossRepo.JointPinsWellorderExtensionCone

/-!
# The same membership formula in two stages
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {I K : Type}
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

/-- Two readings of the same membership formula. -/
def Shared (P : (I → M) → Prop) (Q : (I → N) → Prop) :=
  ∃ φ : membership.Formula I, (∀ x, φ.Realize x ↔ P x) ∧ (∀ x, φ.Realize x ↔ Q x)

def Mem (x y : M) : Prop := (FullForm.memAtom (0 : Fin 2) 1).Realize ![x,y]

theorem tupleTwo {S : Type*} (x : I → S) (i k : I) :
    x ∘ ![i,k] = ![x i,x k] := by
  funext n
  fin_cases n <;> rfl

theorem tupleThree {S : Type*} (x : I → S) (i k l : I) :
    x ∘ ![i,k,l] = ![x i,x k,x l] := by
  funext n
  fin_cases n <;> rfl

namespace Shared
variable {P P' : (I → M) → Prop} {Q Q' : (I → N) → Prop}

theorem transfer (h : Shared P Q) (e : M ↪ₑ[membership] N) (x : I → M) :
    P x ↔ Q (e ∘ x) := by
  obtain ⟨φ,u,v⟩ := h
  rw [← u,← v]
  exact (e.map_formula φ x).symm

theorem read (φ : membership.Formula K) (r : K → I) :
    Shared (M:=M) (N:=N) (fun x => φ.Realize (x ∘ r)) (fun x => φ.Realize (x ∘ r)) :=
  ⟨φ.relabel r,fun _ => Formula.realize_relabel ..,fun _ => Formula.realize_relabel ..⟩

theorem member (i k : I) :
    Shared (M:=M) (N:=N) (fun x => Mem (x i) (x k)) (fun x => Mem (x i) (x k)) := by
  have t := read (M:=M) (N:=N) (FullForm.memAtom (0 : Fin 2) 1) ![i,k]
  simp only [tupleTwo] at t
  exact t

theorem eq (i k : I) : Shared (M:=M) (N:=N) (fun x => x i = x k) (fun x => x i = x k) :=
  ⟨(Term.var i).equal (.var k),fun _ => Formula.realize_equal,fun _ => Formula.realize_equal⟩

theorem conj (h : Shared P Q) (t : Shared P' Q') :
    Shared (fun x => P x ∧ P' x) (fun x => Q x ∧ Q' x) := by
  obtain ⟨φ,a,b⟩ := h
  obtain ⟨ψ,c,d⟩ := t
  exact ⟨φ ⊓ ψ,fun x => Formula.realize_inf.trans (and_congr (a x) (c x)),
    fun x => Formula.realize_inf.trans (and_congr (b x) (d x))⟩

theorem imp (h : Shared P Q) (t : Shared P' Q') :
    Shared (fun x => P x → P' x) (fun x => Q x → Q' x) := by
  obtain ⟨φ,a,b⟩ := h
  obtain ⟨ψ,c,d⟩ := t
  exact ⟨φ.imp ψ,fun x => Formula.realize_imp.trans (imp_congr (a x) (c x)),
    fun x => Formula.realize_imp.trans (imp_congr (b x) (d x))⟩

theorem neg (h : Shared P Q) : Shared (fun x => ¬P x) (fun x => ¬Q x) := by
  obtain ⟨φ,a,b⟩ := h
  exact ⟨φ.not,fun x => Formula.realize_not.trans (not_congr (a x)),
    fun x => Formula.realize_not.trans (not_congr (b x))⟩

theorem all {P : (I → M) → M → Prop} {Q : (I → N) → N → Prop}
    (h : Shared (I:=I ⊕ Unit) (fun x => P (x ∘ .inl) (x (.inr ())))
      (fun x => Q (x ∘ .inl) (x (.inr ())))) :
    Shared (fun x => ∀ y, P x y) (fun x => ∀ y, Q x y) := by
  obtain ⟨φ,a,b⟩ := h
  refine ⟨φ.iAlls Unit,fun x => ?_,fun x => ?_⟩
  · rw [Formula.realize_iAlls]
    exact ⟨fun t y => (a (Sum.elim x (fun _ => y))).mp (t _),fun t u => (a _).mpr (t (u ()))⟩
  rw [Formula.realize_iAlls]
  exact ⟨fun t y => (b (Sum.elim x (fun _ => y))).mp (t _),fun t u => (b _).mpr (t (u ()))⟩

theorem ex {P : (I → M) → M → Prop} {Q : (I → N) → N → Prop}
    (h : Shared (I:=I ⊕ Unit) (fun x => P (x ∘ .inl) (x (.inr ())))
      (fun x => Q (x ∘ .inl) (x (.inr ())))) :
    Shared (fun x => ∃ y, P x y) (fun x => ∃ y, Q x y) := by
  have k := (all (P:=fun x y => ¬ P x y) (Q:=fun x y => ¬ Q x y) h.neg).neg
  simpa only [not_forall,not_not] using k

end Shared

theorem map_mem (e : M ↪ₑ[membership] N) (x y : M) : Mem x y ↔ Mem (e x) (e y) :=
  (Shared.member (0 : Fin 2) 1).transfer e ![x,y]

#print axioms Shared.transfer
#print axioms Shared.read
#print axioms Shared.all
#print axioms Shared.ex
#print axioms map_mem

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
