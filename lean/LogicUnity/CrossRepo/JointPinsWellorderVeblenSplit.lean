import LogicUnity.CrossRepo.JointPinsWellorderPrincipalTerm

/-!
# Veblen comparison at two arbitrary seeds

The three branches of the ordinary Veblen comparison are decided
by two-seed events. A counterexample with minimal left and then
right argument forces a smaller one-seed descending start.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {a b : Args o} {x : Term o}

theorem either_pair {Q T : O → O → Prop} (h : Pair z p q (fun a b => Q a b ∨ T a b)) :
    Pair z p q Q ∨ Pair z p q T := by
  by_cases u : Pair z p q Q
  · exact .inl u
  exact .inr ((pair_and z h (pair_not z u)).mono z (fun _ _ t => t.1.resolve_left t.2))

theorem comparison (h : Lt z a.value b.value) :
    (EqualValue z a.left b.left ∧ Lt z a.right b.right) ∨
      Lt z a.left b.left ∨ Lt z a.value b.right := by
  let Q := fun u v => a.leftArg u = b.leftArg v ∧ a.rightArg u < b.rightArg v
  let T := fun u v => a.leftArg u < b.leftArg v
  let W := fun u v => a.value.val u < b.rightArg v
  have e : Pair z a.point b.point (fun u v => Q u v ∨ T u v ∨ W u v) := by
    refine (h.pair z).mono z ?_
    intro u v t
    rcases veblen_lt_veblen_iff.mp t with r|r|r
    · exact .inl r
    · exact .inr (.inl r.1)
    exact .inr (.inr r.2)
  rcases either_pair z (Q:=Q) (T:=fun u v => T u v ∨ W u v) e with k|k
  · exact .inl ⟨k.mono z (fun _ _ c => c.1),k.mono z (fun _ _ c => c.2)⟩
  exact .inr (either_pair z (Q:=T) (T:=W) k)

def Wrong (a : Args o) :=
  Good z a.left ∧ Good z a.right ∧ Starts z a.value

def FirstLeft (a : Args o) :=
  Wrong z a ∧ ∀ b, Wrong z b → ¬Lt z b.left a.left

def FirstBoth (a : Args o) :=
  FirstLeft z a ∧ ∀ b, FirstLeft z b → ¬Lt z b.right a.right

theorem first_both (h : ∃ a, Wrong z a) : ∃ a, FirstBoth z a := by
  have e : ∃ a, FirstLeft z a := Good.pick z h (f:=Args.left) (fun _ r => r.1)
  exact Good.pick z e (f:=Args.right) (fun _ r => r.1.2.1)

theorem FirstBoth.smaller (h : FirstBoth z a) (m : Starts z b.value)
    (u : Lt z b.value a.value) : Starts z b.right := by
  rcases comparison z u with ⟨e,t⟩|t|t
  · have w : Wrong z b :=
      ⟨h.1.1.1.equal z e,h.1.1.2.1.of_lt z t,m⟩
    exact (h.2 b ⟨w,fun _ s l => h.1.2 _ s (e.after z l)⟩ t).elim
  · exact Classical.byContradiction fun v => h.1.2 b ⟨h.1.1.1.of_lt z t,v,m⟩ t
  exact ((h.1.1.2.1.of_lt z t) m).elim


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.comparison
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.first_both
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.FirstBoth.smaller
