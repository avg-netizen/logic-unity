import LogicUnity.CrossRepo.JointPinsWellorderFace

/-!
# At a successor step the underlying order of the shift enters unchanged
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

/-- Names using only coordinates earlier than x. -/
def earlier (x : X) : Set P := {a | ∃ F n, (∀ y ∈ F, y < x) ∧ vPut F n = a}

noncomputable def extend (x : X) (p : State X) : P := vPut (insert x p.1) p.2

theorem extend_change (l : y < x) (p : State X) :
    extend z x (add z p y) = extend z x p := by
  rcases p with ⟨F,n⟩
  by_cases h : y ∈ F
  · rw [present _ h]
  rw [fresh _ h]
  dsimp only [extend]
  rw [Finset.insert_comm,← pos_left (F:=F) l.le]
  exact jump_put (points z) (by simp [l.ne,h] : y ∉ insert x F) _

theorem extend_grow (w : ∀ y ∈ G, y < x) (p : State X) :
    extend z x (grow z G p) = extend z x p := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert y G _ ih =>
    rw [insert_any,extend_change z (w _ (Finset.mem_insert_self ..)),
      ih (fun _ h => w _ (Finset.mem_insert_of_mem h))]

theorem extend_move (w : ∀ y ∈ G, y < x) (u : F ⊆ G) (n : ℕ) :
    vPut (insert x G) (vSend F G n) = vPut (insert x F) n := by
  have t := extend_grow z w (F,n)
  rw [carry z u] at t
  exact t

theorem earlier_unique (x : X) (a : P) :
    ∃ b : P, ∀ F n, (∀ y ∈ F, y < x) → vPut F n = a → vPut (insert x F) n = b := by
  by_cases e : a ∈ earlier z x
  · obtain ⟨F,n,w,rfl⟩ := e
    refine ⟨vPut (insert x F) n,?_⟩
    intro G m v u
    have l : ∀ y ∈ G ∪ F, y < x := by
      intro y h
      exact (Finset.mem_union.mp h).elim (v _) (w _)
    rw [← extend_move z l Finset.subset_union_left,
      ← extend_move z l Finset.subset_union_right,
      ((levels z X).eq_at (levels_cancel z) Finset.subset_union_left Finset.subset_union_right _ _).mp u]
  exact ⟨a,fun F n w v => (e ⟨F,n,w,v⟩).elim⟩

noncomputable def exposeOld (x : X) (a : P) : P := (earlier_unique z x a).choose

theorem old_put (w : ∀ y ∈ F, y < x) (n : ℕ) :
    exposeOld z x (vPut F n) = vPut (insert x F) n :=
  ((earlier_unique z x _).choose_spec _ _ w rfl).symm

theorem old_strict (x : X) : StrictMonoOn (exposeOld z x) (earlier z x) := by
  rintro _ ⟨F,n,w,rfl⟩ _ ⟨G,m,v,rfl⟩ h
  have l : ∀ y ∈ F ∪ G, y < x := by
    intro y t
    exact (Finset.mem_union.mp t).elim (w _) (v _)
  rw [← (levels z X).move (show F ⊆ F ∪ G from Finset.subset_union_left),
    ← (levels z X).move (show G ⊆ F ∪ G from Finset.subset_union_right)] at h ⊢
  rw [old_put z l,old_put z l]
  exact level_strict z _ ((level_strict z _).lt_iff_lt.mp h)

end ShiftIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.extend_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.old_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.old_strict
