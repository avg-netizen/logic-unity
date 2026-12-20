import LogicUnity.CrossRepo.JointPinsWellorderLimit

/-!
# Shifted actions on the comparison order

In stage F the i-th final action is the (|F|+i)-th initial action.
The coface identities suffice, even before proving well-foundedness.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

namespace ShiftIteration

variable (z)
local notation "P" => Position z X
local notation "vPut" => (Diagram.put (levels z X))
local notation "vSend" => (Diagram.send (levels z X))

noncomputable def faceAt (i : ℕ) (F : Finset X) (n : ℕ) : P :=
  vPut F (step z (F.card+i) n)

theorem face_move (i : ℕ) (p : State X) (x : X) :
    faceAt z i (add z p x).1 (add z p x).2 = faceAt z i p.1 p.2 := by
  rcases p with ⟨F,n⟩
  by_cases h : x ∈ F
  · rw [present _ h]
  rw [fresh _ h]
  dsimp only [faceAt]
  rw [Finset.card_insert_of_notMem h,Nat.add_right_comm F.card 1 i,
    diamond z ((limit_pos F x).trans (Nat.le_add_right _ _))]
  exact jump_put (points z) h _

theorem face_grow (i : ℕ) (p : State X) (G : Finset X) :
    faceAt z i (grow z G p).1 (grow z G p).2 = faceAt z i p.1 p.2 := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert x G _ ih => rw [insert_any,face_move z,ih]

theorem face_leg (i : ℕ) : (levels z X).Unary (faceAt z i) := by
  intro F G h n
  have e := face_grow z i (F,n) G
  rw [carry z h] at e
  exact e

noncomputable def face (i : ℕ) : P ↪o P := by
  refine OrderEmbedding.ofStrictMono (face_leg (X:=X) z i).desc ?_
  intro a b h
  obtain ⟨F,n,m,rfl,rfl⟩ := (levels z X).together (levels z X) a b
  rw [Diagram.Unary.put,Diagram.Unary.put]
  exact level_strict z F (Limit.increasing z (F.card+i) ((level_strict z F).lt_iff_lt.mp h))

theorem face_put (i : ℕ) (F : Finset X) (n : ℕ) :
    face z i (vPut F n) = vPut F (step z (F.card+i) n) := (face_leg z i).put _ _

theorem face_diamond {i j : ℕ} (h : i ≤ j) (a : P) :
    face z (j+1) (face z i a) = face z i (face z j a) := by
  obtain ⟨F,n,rfl⟩ := (levels z X).full a
  rw [face_put,face_put,face_put,face_put,← Nat.add_assoc,
    diamond z (Nat.add_le_add_left h _)]

end ShiftIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.face_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.face_diamond
