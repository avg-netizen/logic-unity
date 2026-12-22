import LogicUnity.CrossRepo.RootTowerReflects
import LogicUnity.CrossRepo.JointPinsFullLimitStageRoots

/-!
# Root families inside the algebra of a limit rank

A `Roots` family over any order containing a copy of the naturals restricts
to a root tower. Inside the algebra of moving elementary maps of a limit rank
this gives a moving elementary map of a smaller limit rank. Hence the algebra
of a least such rank contains no root family, and one such rank exists as
soon as any limit rank has a moving map.
-/

namespace LogicUnity.CrossRepo.RootTower

open LogicUnity.TrackA LogicUnity.CrossRepo.LaverFBridge

section Roots

open ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit (pos)
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy

universe u
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra α}
variable {X : Type} [LinearOrder X]

theorem pos_range (m : ℕ) : pos (Finset.range m) m = m := by
  unfold pos
  rw [Finset.filter_true_of_mem (fun x hx => Finset.mem_range.mp hx),Finset.card_range]

theorem pos_map (e : ℕ ↪o X) (F : Finset ℕ) (a : ℕ) :
    pos (F.map e.toEmbedding) (e a) = pos F a := by
  unfold pos
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp

/-- A root family over any order restricts along a copy of the naturals. -/
theorem roots_map (e : ℕ ↪o X) {r : Finset X → B.A} (R : Roots B r) :
    Roots B (fun F : Finset ℕ => r (F.map e.toEmbedding)) := by
  intro F a ha
  have w := R (F.map e.toEmbedding) (e a) (by simpa using ha)
  rw [pos_map] at w
  simpa [Finset.map_insert] using w

/-- A root family over the naturals is a root tower along initial segments. -/
theorem tower_of_roots {r : Finset ℕ → B.A} (R : Roots B r) :
    Tower B (fun m => r (Finset.range m)) := by
  intro m
  have w := R (Finset.range m) m (by simp)
  rw [pos_range,← Finset.range_add_one] at w
  exact w

variable {o : Ordinal.{u}}

/-- **A root family over an infinite order, inside the algebra of a limit
rank, gives a moving elementary map of a smaller limit rank.** -/
theorem roots_reflect (ho : IsSuccPrelimit o) (e : ℕ ↪o X)
    {r : Finset X → (universeAlgebra ho).A} (R : Roots (universeAlgebra ho) r) :
    ∃ b : Ordinal.{u}, b < o ∧ IsSuccPrelimit b ∧ ∃ f : RankEmbedding b, MovesObject f :=
  (tower_of_roots (roots_map e R)).reflects

/-- At a least limit rank with a moving map its algebra has no root family. -/
theorem no_roots_of_least (ho : IsSuccPrelimit o)
    (least : ∀ b : Ordinal.{u}, b < o → IsSuccPrelimit b → ¬∃ f : RankEmbedding b, MovesObject f)
    (e : ℕ ↪o X) (r : Finset X → (universeAlgebra ho).A) : ¬Roots (universeAlgebra ho) r := by
  intro R
  obtain ⟨b,l,hb,w⟩ := roots_reflect ho e R
  exact least b l hb w

/-- If any limit rank has a moving elementary map, then some limit rank has
one while its algebra contains no root family over any infinite order. -/
theorem exists_rank_without_roots (ho : IsSuccPrelimit o) (f : RankEmbedding o)
    (hf : MovesObject f) :
    ∃ (b : Ordinal.{u}) (hb : IsSuccPrelimit b), b ≤ o ∧ (∃ g : RankEmbedding b, MovesObject g) ∧
      ∀ (Y : Type) [LinearOrder Y] (_ : ℕ ↪o Y) (r : Finset Y → (universeAlgebra hb).A),
        ¬Roots (universeAlgebra hb) r := by
  let S : Set Ordinal.{u} := {b | IsSuccPrelimit b ∧ ∃ g : RankEmbedding b, MovesObject g}
  have ne : S.Nonempty := ⟨o,ho,f,hf⟩
  let b := Ordinal.lt_wf.min S ne
  have mb : b ∈ S := Ordinal.lt_wf.min_mem S ne
  refine ⟨b,mb.1,not_lt.mp (Ordinal.lt_wf.not_lt_min S (show o ∈ S from ⟨ho,f,hf⟩)),mb.2,?_⟩
  intro Y _ e r
  exact no_roots_of_least mb.1
    (fun c l hc w => Ordinal.lt_wf.not_lt_min S (show c ∈ S from ⟨hc,w⟩) l) e r

end Roots

end LogicUnity.CrossRepo.RootTower

#print axioms LogicUnity.CrossRepo.RootTower.roots_map
#print axioms LogicUnity.CrossRepo.RootTower.tower_of_roots
#print axioms LogicUnity.CrossRepo.RootTower.roots_reflect
#print axioms LogicUnity.CrossRepo.RootTower.no_roots_of_least
#print axioms LogicUnity.CrossRepo.RootTower.exists_rank_without_roots
