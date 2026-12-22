import LogicUnity.CrossRepo.RealizeCompletionCharacterization

/-!
# Transport of minimal endpoints across complete schedules

Even when the projected input is nonminimal, all complete histories
from the same tape have the same minimal endpoints up to transport
along their input words. Projection recovers the same old chart.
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


open JointPinsRoom.Full.Critical (load)
variable {D F : Deck} {i : ℕ} {ks : List ℕ}
variable {js : List ℕ}

theorem Tracks.run (t : Tracks H P D xs) (l : allowed P ks) :
    Tracks H (endTape P ks) (RealizeQiTrace.finish ks P D) (result H P D ks) ∧
      projectAll P ks (result H P D ks) = xs := by
  induction ks generalizing P D xs with
  | nil =>
    have d : result H P D [] = xs := t.readback
    rw [d]
    exact ⟨t,rfl⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,l⟩ := l
    change Tracks H (endTape (target P k) ks)
        (RealizeQiTrace.finish ks (target P k) (RealizeQiTrace.complete P D k))
        (result H (target P k) (RealizeQiTrace.complete P D k) ks) ∧
      projectAll P (k::ks) (result H (target P k) (RealizeQiTrace.complete P D k) ks) = xs
    rw [projectAll]
    by_cases e : requests P k = []
    · obtain ⟨a,d⟩ := empty_step b e
      simp only [if_pos e,a,d]
      rw [a] at l
      exact ih t l
    · have s := Step.mk t.chart.valid b q e
      have h := ih (t.step s) l
      simp only [if_neg e]
      exact ⟨h.1,(congrArg (project P k) h.2).trans (s.project_splice t.chart.length _)⟩

theorem present (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) :
    ∃ D, Tracks H P D (projectAll P ks ys) ∧ result H P D ks = ys := by
  refine ⟨load (projectAll P ks ys) (sourceWords P ks ys),
    ⟨project_admitted H v l a,(preselect_spec (H:=H) v l a (ops H) (root H)).1,
      load_values _ _ _⟩,?_⟩
  rw [result,terminal H v l a,extend_sample a]

theorem Tracks.transport (t : Tracks H P D xs)
    (l : allowed P ks) (c : Settled (endTape P ks))
    (q : allowed P js) (d : Settled (endTape P js))
    (m : result H P D ks ∈ front H (endTape P ks)) :
    result H P D js ∈ front H (endTape P js) := by
  rw [exact_front]
  refine ⟨(t.run q).1.chart,?_⟩
  intro ys a le
  obtain ⟨F,u,rfl⟩ := present H t.chart.valid q a
  have g := of_complete u t q d le
  have e := ((exact_front H).mp m).2 _ (u.run l).1.chart (g.run l)
  have h := of_complete t u l c (by rw [e]; exact reflexive _)
  exact antisymm le (h.run q)

theorem extend_front (m : xs ∈ front H P) (l : allowed P ks) :
    ∃ ys ∈ front H (endTape P ks), projectAll P ks ys = xs := by
  have a := ((exact_front H).mp m).1
  have t : Tracks H P (load xs (boundedList P xs)) xs :=
    ⟨a,(bounded_spec m).1,load_values _ _ _⟩
  exact ⟨_,(bounded_spec m).2 ks l,(t.run l).2⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Tracks.run
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Tracks.transport
#print axioms LogicUnity.CrossRepo.RealizeCompletion.extend_front
