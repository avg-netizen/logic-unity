import LogicUnity.CrossRepo.JointPinsWellorderBinarySubtree

/-!
# Exact reduction of countable projections to binary colourings

The minimum achievable root value of each coloured tree solves
the original system simultaneously. The diagram need not have
finite branching before it is expanded.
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


namespace Binary

variable {c : Word → Bool} {p : Word → α} {R : Problem} {r : ℕ}
variable [WellFoundedLT α]

noncomputable def rootMin (h : ∀ i, ∃ a, Possible f R i a) (i : ℕ) :=
  wellFounded_lt.min {a | Possible f R i a} (h i)

theorem rootMin_possible (h : ∀ i, ∃ a, Possible f R i a) (i : ℕ) :
    Possible f R i (rootMin h i) := wellFounded_lt.min_mem _ (h i)

theorem rootMin_le (h : ∀ i, ∃ a, Possible f R i a) {a : α} (w : Possible f R r a) :
    rootMin h r ≤ a := wellFounded_lt.min_le (show a ∈ {a | Possible f R r a} from w)

theorem rootMin_solves (h : ∀ i, ∃ a, Possible f R i a) (u : ∀ i, Monotone (f i)) :
    R.Solves f (rootMin h) := by
  constructor
  · intro j i l
    obtain ⟨b,v,t⟩ := (rootMin_possible h i).next u (Nat.pair 0 j)
    rw [(strict_request l).1] at v
    rw [(strict_request l).2,if_pos rfl] at t
    exact (rootMin_le h v).trans_lt t
  intro k i j l
  obtain ⟨b,v,t⟩ := (rootMin_possible h i).next u (Nat.pair (k+1) j)
  rw [(weak_request l).1] at v
  rw [(weak_request l).2,if_neg Bool.false_ne_true,Nat.unpair_pair] at t
  exact (rootMin_le h v).trans t

theorem Test.reflects (h : Test f) (u : ∀ i, StrictMono (f i)) : Reflects f := by
  rintro R r a ⟨x,m,l⟩
  have w (i) := unfold_solution (fun k _ => (u (k+1)).le_apply) m i
  have b (i) : ∃ c, Possible f R i c := by
    obtain ⟨p,t,_⟩ := h _ _ (x i) (w i) (u 0).le_apply
    exact ⟨_,p,t,rfl⟩
  obtain ⟨p,t,s⟩ := h _ _ a (w r) l
  exact ⟨_,rootMin_solves b (fun i => (u i).monotone),(rootMin_le b ⟨p,t,rfl⟩).trans s⟩

theorem iff_solvable (u : ∀ i, StrictMono (f i)) : Test f ↔ Solvable f :=
  ⟨fun h => (h.reflects u).solvable,of_solvable⟩

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.rootMin_solves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.Test.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.iff_solvable
