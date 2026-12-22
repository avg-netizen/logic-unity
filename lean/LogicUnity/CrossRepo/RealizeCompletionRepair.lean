import LogicUnity.CrossRepo.RealizeCompletionTest

/-!
# Repair without increasing any reply

Choose a reverse-lexicographic minimum only among reply vectors
below the supplied one. This makes the adjustment the identity
exactly when the given reply is already minimal.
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

variable (s : Step P k) {us vs : List ℕ}

def lower (L : List (List ℕ)) (us : List ℕ) :=
  L.filter fun vs => decide (RoadmapFront.below vs us)

def shrink (L : List (List ℕ)) (us : List ℕ) :=
  if h : lower L us ≠ [] then (lower L us).minOn List.reverse h else us

theorem below_iff (l : vs.length = us.length) :
    RoadmapFront.below vs us ↔ vs ⊑ us := by
  simp only [RoadmapFront.below,List.mem_range,pointwise_iff l]

theorem shrink_spec {L : List (List ℕ)} (m : us ∈ L)
    (l : ∀ vs ∈ L, vs.length = us.length) :
    shrink L us ∈ L ∧ shrink L us ⊑ us ∧
      ∀ vs ∈ L, vs ⊑ shrink L us → vs = shrink L us := by
  have h : us ∈ lower L us :=
    List.mem_filter.mpr ⟨m,decide_eq_true ((below_iff rfl).mpr (reflexive _))⟩
  have n := List.ne_nil_of_mem h
  have inf : shrink L us ∈ lower L us := by
    rw [shrink,dif_pos n]
    exact List.minOn_mem
  obtain ⟨e,b⟩ := List.mem_filter.mp inf
  have le := (below_iff (l _ e)).mp (of_decide_eq_true b)
  refine ⟨e,le,?_⟩
  intro vs v d
  have t : vs ∈ lower L us := List.mem_filter.mpr
    ⟨v,decide_eq_true ((below_iff (l _ v)).mpr (transitive d le))⟩
  apply List.reverse_injective
  apply le_antisymm (pointwise_lex (List.forall₂_reverse_iff.mpr d))
  rw [shrink,dif_pos n]
  exact List.apply_minOn_le_of_mem (f:=List.reverse) t

def improve (P : Pat) (k : ℕ) (xs us : List ℕ) := shrink (options P k xs) us

theorem Step.improved (a : Admitted P xs) (f : s.Feasible H xs us) :
    s.MinReply H xs (improve P k xs us) ∧ improve P k xs us ⊑ us := by
  have h := shrink_spec ((s.option_iff H a).mpr f) (fun _ h =>
    ((s.option_iff H a).mp h).len.trans f.len.symm)
  exact ⟨⟨(s.option_iff H a).mp h.1,fun vs g => h.2.2 vs ((s.option_iff H a).mpr g)⟩,h.2.1⟩

def repair (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  improve P k xs (chosen H P k xs)

def corrected (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  splice P k xs (repair H P k xs)

theorem Step.repaired (H : Leveled) (a : Admitted P xs) :
    s.MinReply H xs (repair H P k xs) ∧ repair H P k xs ⊑ chosen H P k xs :=
  s.improved a (s.chosen_ok H a)

include s

theorem Step.repair_spec (m : xs ∈ front H P) :
    corrected H P k xs ∈ front H (target P k) ∧
      project P k (corrected H P k xs) = xs ∧
      corrected H P k xs ⊑ forward H P k xs ∧
      (corrected H P k xs = forward H P k xs ↔
        forward H P k xs ∈ front H (target P k)) := by
  have x := (exact_front H).mp m
  obtain ⟨h,le⟩ := s.repaired H x.1
  have b : corrected H P k xs ∈ front H (target P k) :=
    (s.front_fiber m h.1.len).mpr h
  have d : corrected H P k xs ⊑ forward H P k xs := by
    rw [corrected,s.forward_eq H x.1,s.splice_compare x.1.length x.1.length h.1.len len_chosen]
    exact ⟨reflexive _,le⟩
  refine ⟨b,s.project_splice x.1.length _,d,fun e => e ▸ b,fun a => ?_⟩
  exact ((exact_front H).mp a).2 _ ((exact_front H).mp b).1 d

theorem Step.front_onto (m : xs ∈ front H P) :
    ∃ ys ∈ front H (target P k), project P k ys = xs :=
  ⟨_,(s.repair_spec m).1,(s.repair_spec m).2.1⟩

theorem Step.repair_injective :
    Set.InjOn (corrected H P k) {xs | xs ∈ front H P} := by
  intro xs a ys b e
  exact (s.repair_spec a).2.1.symm.trans
    ((congrArg (project P k) e).trans (s.repair_spec b).2.1)

theorem Step.front_card (H : Leveled) :
    (front H P).toFinset.card ≤ (front H (target P k)).toFinset.card := by
  apply Finset.card_le_card_of_injOn (corrected H P k)
  · intro x m
    exact List.mem_toFinset.mpr (s.repair_spec (List.mem_toFinset.mp m)).1
  · intro x a y b e
    exact s.repair_injective (List.mem_toFinset.mp a) (List.mem_toFinset.mp b) e

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.improved
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.repair_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_onto
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_card
