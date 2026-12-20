import LogicUnity.CrossRepo.JointPinsWellorderInequality

/-!
# Ranking by the least value over finite enlargements

A comparison at any common support is strict. Once the minimum for
its upper endpoint has been attained, it survives enlarging by the
support of the lower endpoint.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


namespace Iteration
variable (T : Iteration z X f)

noncomputable def value (p : State X) : α := T.read p.1 p.2

theorem add_le (p : State X) (x : X) : T.value (add z p x) ≤ T.value p := by
  obtain ⟨F,n⟩ := p
  by_cases u : x ∈ F
  · rw [present _ u]
  rw [fresh _ u]
  exact T.splice u n

theorem grow_le (p : State X) (G : Finset X) : T.value (grow z G p) ≤ T.value p := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert x G _ ih =>
    rw [insert_any]
    exact (T.add_le _ _).trans ih

theorem common_lt {p q : State X} {G : Finset X} (h : Less z p q)
    (u : p.1 ⊆ G) (v : q.1 ⊆ G) :
    T.value (grow z G p) < T.value (grow z G q) := by
  rw [value,value,support,support,Finset.union_eq_left.mpr u,Finset.union_eq_left.mpr v]
  exact T.increasing G ((Limit.common z u v).mp h)

variable [WellFoundedLT α]

noncomputable def rank (p : State X) :=
  wellFounded_lt.min (Set.range (fun G => T.value (grow z G p))) (Set.range_nonempty _)

theorem rank_lt {p q : State X} (h : Less z p q) : T.rank p < T.rank q := by
  obtain ⟨F,w⟩ : ∃ F, T.value (grow z F q) = T.rank q :=
    wellFounded_lt.min_mem _ (Set.range_nonempty _)
  let G := p.1 ∪ q.1 ∪ F
  have u : p.1 ⊆ G := Finset.subset_union_left.trans Finset.subset_union_left
  have v : q.1 ⊆ G := Finset.subset_union_right.trans Finset.subset_union_left
  have d : T.value (grow z G q) ≤ T.rank q := by
    rw [←w]
    change T.value (grow z (_ ∪ F) q) ≤ _
    rw [Limit.union]
    exact T.grow_le _ _
  have l : T.rank p ≤ T.value (grow z G p) :=
    wellFounded_lt.min_le (s := Set.range (fun K => T.value (grow z K p))) ⟨G,rfl⟩
  exact l.trans_lt ((T.common_lt h u v).trans_le d)

include T in
theorem wellFounded : WellFounded (Less (X := X) z) :=
  Subrelation.wf (fun {_ _} h => T.rank_lt h) (InvImage.wf T.rank wellFounded_lt)

end Iteration

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Iteration.rank_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Iteration.wellFounded
