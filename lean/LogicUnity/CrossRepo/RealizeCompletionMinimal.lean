import LogicUnity.CrossRepo.RealizeCompletionLoaded
import LogicUnity.CrossRepo.RealizeTapeFront

/-!
# Pointwise minimality of an actual completion

Over a minimal input the old coordinates are forced. The test that
remains is minimality among the replies of single old-row witnesses.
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

theorem reflexive (xs : List ℕ) : xs ⊑ xs :=
  (pointwise_iff rfl).mpr fun _ _ => le_rfl

theorem transitive (a : xs ⊑ ys) (b : ys ⊑ zs) : xs ⊑ zs := by
  have l := a.length_eq
  have m := b.length_eq
  exact (pointwise_iff (l.trans m)).mpr fun i hi =>
    ((pointwise_iff l).mp a _ hi).trans ((pointwise_iff m).mp b _ (hi.trans_eq l))

def Step.MinReply (H : Leveled) (xs us : List ℕ) :=
  s.Feasible H xs us ∧ ∀ vs, s.Feasible H xs vs → vs ⊑ us → vs = us

include s in
theorem Step.frozen (H : Leveled) (a : Admitted (target P k) ys)
    (b : Admitted (target P k) zs) (m : MinimalChart P (project P k ys))
    (le : zs ⊑ ys) : project P k zs = project P k ys :=
  m.2 _ (s.projected H b) ((s.compare b.length a.length).mp le).1

theorem Step.necessary (H : Leveled) (m : MinimalChart (target P k) ys) :
    s.MinReply H (project P k ys) (replies P k ys) := by
  have a := s.projected H m.1
  refine ⟨s.observed H m.1,?_⟩
  intro vs f le
  have b := s.lift a f
  have d : splice P k (project P k ys) vs ⊑ ys := by
    rw [s.compare b.length m.1.length,s.project_splice a.length,s.replies_splice _ f.len]
    exact ⟨reflexive _,le⟩
  have e := m.2 _ b d
  exact (s.replies_splice _ f.len).symm.trans (congrArg (replies P k) e)

theorem Step.sufficient (m : MinimalChart P xs) (v : s.MinReply H xs us) :
    MinimalChart (target P k) (splice P k xs us) := by
  have a := s.lift m.1 v.1
  refine ⟨a,?_⟩
  intro zs b le
  obtain ⟨h,g⟩ := (s.compare b.length a.length).mp le
  rw [s.project_splice m.1.length] at h
  rw [s.replies_splice _ v.1.len] at g
  have e := m.2 _ (s.projected H b) h
  have f := s.observed H b
  rw [e] at f
  have u := v.2 _ f g
  rw [←e,←u]
  exact (s.splice_split b.length).symm

theorem Step.front_fiber (m : xs ∈ front H P) (l : us.length = (ask P k).length) :
    splice P k xs us ∈ front H (target P k) ↔ s.MinReply H xs us := by
  have x := (exact_front H).mp m
  rw [exact_front]
  refine ⟨fun a => ?_,s.sufficient x⟩
  have b := s.necessary H a
  rwa [s.project_splice x.1.length,s.replies_splice _ l] at b

theorem Step.preservation_iff (m : xs ∈ front H P) :
    forward H P k xs ∈ front H (target P k) ↔
      ∀ us, s.Feasible H xs us → us ⊑ chosen H P k xs → us = chosen H P k xs := by
  have a := ((exact_front H).mp m).1
  rw [s.forward_eq H a,s.front_fiber m len_chosen,Step.MinReply]
  exact and_iff_right (s.chosen_ok H a)

theorem Step.competitor_iff (m : xs ∈ front H P) :
    forward H P k xs ∉ front H (target P k) ↔
      ∃ us, s.Feasible H xs us ∧ us ⊑ chosen H P k xs ∧ us ≠ chosen H P k xs := by
  rw [s.preservation_iff m]
  push Not
  rfl

include s in
theorem Step.competitor (m : xs ∈ front H P) (a : Admitted (target P k) ys)
    (le : ys ⊑ forward H P k xs) :
    project P k ys = xs ∧ replies P k ys ⊑ chosen H P k xs ∧
      (ys = forward H P k xs ↔ replies P k ys = chosen H P k xs) := by
  have x := (exact_front H).mp m
  have b := s.forward_ok H x.1
  obtain ⟨d,g⟩ := (s.compare a.length b.length).mp le
  rw [s.old H x.1] at d
  rw [s.new H x.1] at g
  have e := x.2 _ (s.projected H a) d
  refine ⟨e,g,?_,?_⟩
  · rintro rfl
    exact s.new H x.1
  · intro u
    exact s.unique a.length b.length (e.trans (s.old H x.1).symm) (u.trans (s.new H x.1).symm)

theorem colex_front (H : Leveled) (v : Valid P) :
    minimum H P v ∈ front H P := by
  rw [exact_front,minimum]
  exact ⟨(selected _).1,fun _ b h => pointwise_minimal _ b h⟩

theorem Step.one (m : xs ∈ front H P) {j : ℕ} (d : chosen H P k xs = [j]) :
    forward H P k xs ∈ front H (target P k) ↔
      ∀ i < j, ¬ s.Feasible H xs [i] := by
  rw [s.preservation_iff m,d]
  have l := len_chosen (H:=H) (P:=P) (k:=k) (xs:=xs)
  rw [d] at l
  constructor
  · intro h i lt a
    have e := h [i] a (.cons lt.le .nil)
    exact lt.ne (List.cons.inj e).1
  · intro h us a le
    have sz : us.length = 1 := a.len.trans l.symm
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp sz
    have v : i ≤ j := ((pointwise_iff le.length_eq).mp le 0 (by simp))
    rcases v.eq_or_lt with rfl|t
    · rfl
    · exact (h i t a).elim

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.frozen
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_fiber
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.preservation_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.one
