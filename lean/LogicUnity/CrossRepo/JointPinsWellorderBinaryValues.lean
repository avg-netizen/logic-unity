import LogicUnity.CrossRepo.JointPinsWellorderBinaryExact

/-!
# A single numerical value of a binary colouring

The value is the least attainable root, when the tree has an
assignment. Exact transmission of this one value is equivalent to
solving all countable upper-bound problems.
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

def Value (f : ℕ → α → α) (c : Word → Bool) (b : α) :=
  (∃ p, FitsTree f c p ∧ p [] = b) ∧ ∀ p, FitsTree f c p → b ≤ p []

def Exact (f : ℕ → α → α) :=
  ∀ (c : Word → Bool), (∃ p, FitsTree (tail f) c p) →
    ∃ b, Value f c b ∧ Value (tail f) c (f 0 b)

theorem Exact.test (h : Exact f) (u : StrictMono (f 0)) : Test f := by
  intro c p a m l
  obtain ⟨b,⟨⟨q,t,e⟩,_⟩,w⟩ := h c ⟨p,m⟩
  exact ⟨q,t,e.trans_le (u.le_iff_le.mp ((w.2 p m).trans l))⟩

variable [WellFoundedLT α]

theorem value_exists (m : FitsTree f c p) : ∃ b, Value f c b := by
  let S := {b | ∃ q, FitsTree f c q ∧ q [] = b}
  have u : S.Nonempty := ⟨_,p,m,rfl⟩
  exact ⟨_,wellFounded_lt.min_mem S u,fun q t =>
    wellFounded_lt.min_le (show q [] ∈ S from ⟨q,t,rfl⟩)⟩

variable (B : EmbeddingAlgebra.{v,w} α) (J : B.A)
local notation "U" => actions B J

theorem push_tree (h : FitsTree U c p) : FitsTree (tail U) c (B.act J ∘ p) := by
  refine ⟨fun w => (B.act_strictMono J).monotone (h.1 w),?_⟩
  intro w
  have m := h.2 w
  split at m <;> rename_i e
  · rw [if_pos e]
    exact B.act_strictMono J m
  rw [if_neg e]
  change B.act J _ ≤ B.act (B.app J (uWord B J (label w))) (B.act J _)
  rw [B.act_app]
  exact (B.act_strictMono J).monotone m

theorem exact_of_solvable (h : Solvable U) : Exact U := by
  rintro c ⟨p,t⟩
  obtain ⟨q,m,_⟩ := of_solvable h c p (p []) t (B.act_strictMono J).le_apply
  obtain ⟨b,⟨u,e,r⟩,l⟩ := value_exists m
  refine ⟨b,⟨⟨u,e,r⟩,l⟩,⟨_,push_tree B J e,congrArg (B.act J) r⟩,?_⟩
  intro v w
  by_contra! k
  obtain ⟨s,d,g,j⟩ := projection h w.2 b
  have a (x) : v x ∈ Set.range v ∪ {(U) 0 b} := .inl (Set.mem_range_self x)
  exact (d (a []) (.inr rfl) k).not_ge
    (g.trans (l _ ⟨fun x => d.monotoneOn (a _) (a _) (w.1 x),j⟩))

theorem exact_iff : Exact U ↔ Solvable U :=
  ⟨fun h => (iff_solvable (fun i => B.act_strictMono (uWord B J i))).mp
    (h.test (B.act_strictMono J)),exact_of_solvable B J⟩

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.Exact.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.push_tree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.exact_iff
