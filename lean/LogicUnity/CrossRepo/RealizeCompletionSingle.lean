import LogicUnity.CrossRepo.RealizeCompletionConverse

/-!
# One request: a scalar cost and an exact cardinality criterion

Over any admitted input there is a unique smallest reply. An input
survives in the projected front iff its cost beats every strictly
smaller input. The reverse assertion is therefore equivalent to
equality of the two finite front cardinalities.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable (s : Step P k) (single : (ask P k).length = 1) {us vs : List ℕ}

def cost (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  (repair H P k xs).headD 0

theorem one_le {i j : ℕ} : [i] ⊑ [j] ↔ i ≤ j := by
  constructor
  · intro h
    exact (pointwise_iff h.length_eq).mp h 0 (by simp)
  · exact fun h => .cons h .nil

theorem total_singleton (a : us.length = 1) (b : vs.length = 1) :
    us ⊑ vs ∨ vs ⊑ us := by
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp a
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp b
  rw [one_le,one_le]
  exact le_total _ _

include s in
theorem Step.descends_of_card (H : Leveled)
    (h : (front H (target P k)).toFinset.card ≤ (front H P).toFinset.card) :
    Descends H P k := by
  have sur : Set.SurjOn (corrected H P k) (front H P).toFinset
      (front H (target P k)).toFinset := by
    apply Finset.surjOn_of_injOn_of_card_le (corrected H P k) _ _ h
    · intro x m
      exact List.mem_toFinset.mpr (s.repair_spec (List.mem_toFinset.mp m)).1
    · intro x a y b e
      exact s.repair_injective (List.mem_toFinset.mp a) (List.mem_toFinset.mp b) e
  intro ys m
  obtain ⟨xs,x,rfl⟩ := sur (List.mem_toFinset.mpr m)
  have q := List.mem_toFinset.mp x
  rwa [(s.repair_spec q).2.1]

include s single

theorem Step.best_one (H : Leveled) (a : Admitted P xs) :
    repair H P k xs = [cost H P k xs] := by
  have len := (s.repaired H a).1.1.len.trans single
  obtain ⟨i,h⟩ := List.length_eq_one_iff.mp len
  rw [cost,h]
  rfl

theorem Step.cost_ok (H : Leveled) (a : Admitted P xs) :
    s.Feasible H xs [cost H P k xs] := by
  rw [←s.best_one single H a]
  exact (s.repaired H a).1.1

theorem Step.cheapest (a : Admitted P xs) (f : s.Feasible H xs us) :
    [cost H P k xs] ⊑ us := by
  rw [←s.best_one single H a]
  have h := (s.repaired H a).1
  rcases total_singleton (h.1.len.trans single) (f.len.trans single) with l|l
  · exact l
  · rw [h.2 _ f l]
    exact reflexive _

theorem Step.preserves_one (m : xs ∈ front H P) :
    forward H P k xs ∈ front H (target P k) ↔
      chosen H P k xs = [cost H P k xs] := by
  have a := ((exact_front H).mp m).1
  rw [s.preservation_iff m,←s.best_one single H a]
  obtain ⟨h,le⟩ := s.repaired H a
  constructor
  · intro t
    exact (t _ h.1 le).symm
  · intro e
    rw [e]
    exact h.2

theorem Step.seen_one (H : Leveled) :
    Seen H P k xs ↔ Admitted P xs ∧
      ∀ ys, Admitted P ys → ys ⊑ xs → ys ≠ xs → cost H P k xs < cost H P k ys := by
  rw [s.seen_iff H]
  refine and_congr_right fun a => ?_
  constructor
  · rintro ⟨us,f⟩ ys b le ne
    by_contra! d
    exact f.2 ys b le ne _ (s.cost_ok single H b)
      (transitive (one_le.mpr d) (s.cheapest single a f.1))
  · intro h
    refine ⟨_,s.cost_ok single H a,?_⟩
    intro ys b le ne vs f l
    exact (h ys b le ne).not_ge (one_le.mp (transitive (s.cheapest single b f) l))

theorem Step.record (m : ys ∈ front H (target P k)) :
    replies P k ys = [cost H P k (project P k ys)] := by
  have a := (exact_front H).mp m
  have h := s.necessary H a
  have b := s.projected H a.1
  exact (h.2 _ (s.cost_ok single H b) (s.cheapest single b h.1)).symm

theorem Step.projection_injective (H : Leveled) :
    Set.InjOn (project P k) {ys | ys ∈ front H (target P k)} := by
  intro ys a zs b e
  refine s.unique ((exact_front H).mp a).1.length ((exact_front H).mp b).1.length e ?_
  rw [s.record single a,s.record single b,e]

theorem Step.descends_single_iff (H : Leveled) :
    Descends H P k ↔ (front H P).toFinset.card = (front H (target P k)).toFinset.card := by
  refine ⟨fun d => le_antisymm (s.front_card H) ?_,fun h => s.descends_of_card H h.ge⟩
  apply Finset.card_le_card_of_injOn (project P k)
  · intro y m
    exact List.mem_toFinset.mpr (d _ (List.mem_toFinset.mp m))
  · intro y m z n e
    exact s.projection_injective single H (List.mem_toFinset.mp m) (List.mem_toFinset.mp n) e

theorem Step.dominance_one (H : Leveled) :
    Descends H P k ↔ ∀ xs, Admitted P xs →
      ∃ ys ∈ front H P, ys ⊑ xs ∧ cost H P k ys ≤ cost H P k xs := by
  rw [s.descends_iff H]
  constructor
  · intro h xs a
    obtain ⟨ys,m,l,vs,f,d⟩ := h _ a _ (s.cost_ok single H a)
    exact ⟨ys,m,l,one_le.mp (transitive (s.cheapest single ((exact_front H).mp m).1 f) d)⟩
  · intro h xs a us f
    obtain ⟨ys,m,l,d⟩ := h _ a
    exact ⟨ys,m,l,_,s.cost_ok single H ((exact_front H).mp m).1,
      transitive (one_le.mpr d) (s.cheapest single a f)⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.preserves_one
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.seen_one
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.descends_single_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.dominance_one
