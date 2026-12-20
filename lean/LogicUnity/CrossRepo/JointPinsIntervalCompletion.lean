import LogicUnity.CrossRepo.JointPinsIntervalInternal

/-!
# Completion at every choice of two starting pins

Any interval action may serve as the outer map. Any intermediate seed
can supply the second pin. The response preserves all the intermediate
facts for arbitrary finite requests, including the final list.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}
open JointPins ImageMover FactLogic Slots
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {A B : ℕ → X → X}
  {pnt : ℕ → X} {F : Segment → X → X}

open SubtleOmega CompletionLos
local notation "Ft" => SubtleOmega.Fact

def ListAt (j : X → X) (L : List X) (c : X) := L ++ (L.map j ++ [c])

namespace Represents
variable (v : Represents pnt F)
include v

theorem first (x : Segment) : F x (pnt (P x.lo)) = pnt (P x.hi) :=
  v.axis.first x

theorem second (x : Segment) : F x (F x (pnt (P x.lo))) = pnt (P (x.hi+1)) := by
  rw [v.first]
  exact v.axis.late x le_rfl

theorem replies (l : x.lo < i) {c : X} (k : pnt (P (x.hi+1)) ≤ c) {L : List X}
    (h : L.Pairwise (· < ·)) (u : ∀ a ∈ L, a < pnt (P x.hi))
    (a : ∃ K, L = pnt (P x.lo) :: pnt (P i) :: K) :
    Ft (ListAt (F x) L c) L.length ∧ ∀ U, ReqAt (ListAt (F x) L c) L.length U →
      Answer (BelowR Ft c) (ListAt (F x) L c) L.length U (U.map (F x)) ∧
      Ft (fList (ListAt (F x) L c) U (U.map (F x)) L.length) (L.length + U.length) := by
  let y := seg x.lo i l
  have t : F y (pnt (P x.lo)) = pnt (P i) := v.first y
  have nb : ∃ K, L = pnt (P x.lo) :: F y (pnt (P x.lo)) :: K := by rwa [t]
  have hd : L.head? = some (pnt (P x.lo)) := by obtain ⟨K,rfl⟩ := a;rfl
  rw [←v.second x] at k
  rw [←v.first x] at u
  have q : MoverI (F y) (pnt (P x.lo)) := v.images y
  exact ⟨double_complete (v.images x) q (fun L n => ((v.elem x).facts L n).mpr) k L hd h u nb,
    fun _ r => RealizePair.doubleAnswer (v.images x) q (v.elem x) k h u nb r⟩

theorem pair (l : x.lo < i) (r : i < x.hi) :
    let L := [pnt (P x.lo),pnt (P i),pnt (P x.hi),F x (pnt (P i)),pnt (P (x.hi+1))]
    Ft L 2 ∧ ∀ U, ReqAt L 2 U →
      Answer (BelowR Ft (pnt (P (x.hi+1)))) L 2 U (U.map (F x)) ∧
      Ft (fList L U (U.map (F x)) 2) (2 + U.length) := by
  have h := v.replies (x:=x) l le_rfl (L:=[pnt (P x.lo),pnt (P i)])
    (by simp [v.mono (inc l)]) (by simp [v.mono (inc x.lt),v.mono (inc r)]) ⟨[],rfl⟩
  simp only [ListAt,List.map_cons,List.map_nil,v.first] at h
  exact h

end Represents

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.second
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.replies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.pair
