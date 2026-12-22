import LogicUnity.CrossRepo.JointPinsWellorderIterateGraph

/-!
# A pure membership interpretation of a graph edge in any transitive set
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

/-- A transitive set with its actual membership relation. -/
structure World where
  carrier : ZFSet.{u}
  transitive : carrier.IsTransitive

namespace World
structure Elem (B : World) where
  val : ZFSet
  prop : val ∈ B.carrier

variable {B : World.{u}}

theorem Elem.ext {x y : B.Elem} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  cases e
  rfl

instance structureWorld (B : World) : membership.Structure B.Elem where
  funMap f _ := Empty.elim f
  RelMap s x := match s with
    | .member => (x 0).val ∈ (x 1).val

theorem mem (a b : B.Elem) : Mem a b ↔ a.val ∈ b.val := Iff.rfl

theorem wf (B : World) : WellFounded (@Mem B.Elem _) :=
  (InvImage.wf (fun x : B.Elem => x.val.rank) Ordinal.lt_wf).mono
    (fun _ _ e => rank_lt_of_mem e)

end World

namespace Shared
variable {P P' : (I → M) → Prop} {Q Q' : (I → N) → Prop}

theorem iff (h : Shared P Q) (t : Shared P' Q') :
    Shared (fun x => P x ↔ P' x) (fun x => Q x ↔ Q' x) := by
  obtain ⟨φ,a,b⟩ := h
  obtain ⟨ψ,c,d⟩ := t
  exact ⟨φ.iff ψ,fun x => Formula.realize_iff.trans (iff_congr (a x) (c x)),
    fun x => Formula.realize_iff.trans (iff_congr (b x) (d x))⟩

theorem disj (h : Shared P Q) (t : Shared P' Q') :
    Shared (fun x => P x ∨ P' x) (fun x => Q x ∨ Q' x) := by
  obtain ⟨φ,a,b⟩ := h
  obtain ⟨ψ,c,d⟩ := t
  exact ⟨φ ⊔ ψ,fun x => Formula.realize_sup.trans (or_congr (a x) (c x)),
    fun x => Formula.realize_sup.trans (or_congr (b x) (d x))⟩

end Shared

def PairSet (s a b : M) := ∀ x, Mem x s ↔ x = a ∨ x = b

def PairCode (p a b : M) :=
  ∃ s t, PairSet s a a ∧ PairSet t a b ∧ PairSet p s t

def Edge (c a b : M) := ∃ p, PairCode p a b ∧ Mem p c

theorem Shared.pairSet (i k l : I) :
    Shared (fun x : I → M => PairSet (x i) (x k) (x l))
      (fun x : I → N => PairSet (x i) (x k) (x l)) := by
  unfold PairSet
  apply Shared.all
  exact Shared.iff (Shared.member _ _) (Shared.disj (Shared.eq _ _) (Shared.eq _ _))

theorem Shared.pairCode (i k l : I) :
    Shared (fun x : I → M => PairCode (x i) (x k) (x l))
      (fun x : I → N => PairCode (x i) (x k) (x l)) := by
  unfold PairCode
  apply Shared.ex
  apply Shared.ex
  exact Shared.conj (Shared.pairSet _ _ _) (Shared.conj (Shared.pairSet _ _ _) (Shared.pairSet _ _ _))

theorem Shared.edge (i k l : I) :
    Shared (fun x : I → M => Edge (x i) (x k) (x l))
      (fun x : I → N => Edge (x i) (x k) (x l)) := by
  unfold Edge
  apply Shared.ex
  exact Shared.conj (Shared.pairCode _ _ _) (Shared.member _ _)

theorem edge_space {a b c : Space o} : Edge c a b ↔ Eval c a b := by
  unfold Edge PairCode PairSet
  simp only [eval_iff,ordered_iff,two_iff]
  rfl

#print axioms World.wf
#print axioms Shared.pairSet
#print axioms Shared.pairCode
#print axioms Shared.edge
#print axioms edge_space

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
