import LogicUnity.CrossRepo.JointPinsWellorderOnlyCanonical

/-!
# A single ranking attaining the least possible value on every prefix

The bound on one old name at a time is equivalent to existence of a
global ranking whose restrictions minimize every coordinate over all
rankings on that prefix. This applies also to prefixes with no last
element.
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

open ShiftIteration

variable (z)
local notation "Pt" => Position z X
local notation "E" => earlier (X := X) z
local notation "K" => exposeOld (X := X) z
local notation "T" => canonical z X
local notation "place" => Diagram.put (levels z X)


def Coherent (f : ℕ → α → α) (X : Type) [LinearOrder X] :=
  ∃ p, Rates (axes z X) f Set.univ p ∧
    ∀ x : X, ∀ q, Rates (axes z X) f (earlier z x) q → ∀ a ∈ earlier z x, p a ≤ q a

theorem earlier_has_domain {a : Pt} (h : a ∈ E x) :
    ∃ S ∈ domains z X, S ⊆ E x ∧ a ∈ S := by
  rcases ((continuous z X).1 x a).mp h with v|⟨y,l,c,t,rfl⟩
  · exact ⟨base z X,first_domain z,base_sub z x,v⟩
  exact ⟨through z y,last_domain z y,through_sub z l,⟨c,t,rfl⟩⟩

theorem Coherent.diagonal (h : Coherent z f X) : Diagonal z f X := by
  obtain ⟨p,w,b⟩ := h
  intro x q t a l
  refine ⟨p ∘ K x,⟨fun _ i _ m u => w.1 (Set.mem_univ _) (Set.mem_univ _)
    (old_strict z x i m u),?_⟩,?_⟩
  · intro i c v
    have e : axes z X i (K x c) = K x (axes z X (i+1) c) := (T).shift x i v
    exact (congrArg p e.symm).trans_le (w.2 i _ (Set.mem_univ _))
  have e : K x (axes z X 0 a) = a := (T).absorb x l
  exact (congrArg p e).trans_le (b x q t a l)

theorem coherent_iff [WellFoundedLT X] [WellFoundedLT α] (g : ℕ ↪o α)
    (s : ∀ i n, g (step z i n) ≤ f i (g n)) :
    Coherent z f X ↔ Diagonal z f X := by
  refine ⟨Coherent.diagonal z,?_⟩
  intro h
  obtain ⟨p,w,b⟩ := h.global z g s
  refine ⟨p,w,?_⟩
  intro x q t a l
  obtain ⟨S,u,v,k⟩ := earlier_has_domain z l
  exact b S u (Set.subset_univ _) q (t.restrict v) a k

theorem canonical_coherent [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A)
    (L : Leveled) : CanonicalTest B J L ↔
      Coherent (D := initial L) (root L) (actions B J) FirstUncountable := by
  let g := OrderEmbedding.ofStrictMono (gamma B J) (RealizeAbstractTables.strict B J)
  refine (coherent_iff _ g ?_).symm
  intro i n
  change gamma B J (step (D := initial L) (root L) i n) ≤ B.act (uWord B J i) (gamma B J n)
  rw [Full.moves L,read_critical]

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Coherent.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.coherent_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.canonical_coherent
