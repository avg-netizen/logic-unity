import LogicUnity.CrossRepo.JointPinsWellorderLocalSample

/-!
# Order comparison of an arrow and its application square

At a point in the range the two values coincide. Else use a bounded
sample which preserves the square equation and pins the least upper
preimage. The sampled input falls strictly below that preimage.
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


theorem square_lt (a : O) (h : a ∉ Set.range (j)) :
    (A).act ((A).app z z) a < (j) a := by
  letI : Nonempty O := ⟨a⟩
  let T : Set O := {x | a ≤ (j) x}
  have d : T.Nonempty := ⟨a,(Horizon.index_strict z.val).le_apply⟩
  let q := wellFounded_lt.min T d
  have v : a < (j) q := lt_of_le_of_ne (wellFounded_lt.min_mem T d) (by
    rintro e
    exact h ⟨q,e.symm⟩)
  let b := (A).act ((A).app z z) a
  let S : Set O := {a,q,(j) q,(j) a,b}
  have sf : S.Finite := by simp [S]
  obtain ⟨t,w,p,r⟩ := exact_bounded z S sf.countable sf.bddAbove
  have aq : t a < q := (w (by simp [S]) (by simp [S]) v).trans_eq (p _ (by simp [S]))
  have ta : (j) (t a) < a := lt_of_not_ge fun u =>
    aq.not_ge (wellFounded_lt.min_le (s := T) (show t a ∈ T from u))
  have e : t b = (j) (t a) := r 0 a (by simp [S])
  have l : t b < t ((j) a) := e.trans_lt (ta.trans_eq (p _ (by simp [S])).symm)
  exact lt_of_not_ge fun u => l.not_ge (w.monotoneOn (by simp [S]) (by simp [S]) u)

theorem square_eq (a : O) : (A).act ((A).app z z) a = (j) a ↔ a ∈ Set.range (j) := by
  refine ⟨fun w => Classical.byContradiction fun h => (square_lt z a h).ne w,?_⟩
  rintro ⟨b,rfl⟩
  exact (A).act_app z z b

theorem square_le (a : O) : (A).act ((A).app z z) a ≤ (j) a := by
  by_cases h : a ∈ Set.range (j)
  · exact ((square_eq z a).mpr h).le
  exact (square_lt z a h).le

theorem next_eq (i : ℕ) (a : O) :
    (U) (i+1) a = (U) i a ↔ a ∈ Set.range ((U) i) := by
  have t := square_eq (D i) a
  rw [Products.Abstract.jj z (le_refl i)] at t
  exact t

theorem decreasing (a : O) : Antitone (fun i => (U) i a) := by
  apply antitone_nat_of_succ_le
  intro i
  have t := square_le (D i) a
  rw [Products.Abstract.jj z (le_refl i)] at t
  exact t

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.square_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.square_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.next_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.decreasing
