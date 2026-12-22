import LogicUnity.CrossRepo.RealizeCompletionHistory

/-!
# Identifying the unmodified deterministic history from its endpoint

An admitted endpoint comes from running the original solver deck
exactly when the retained terminal terms coincide with the original
solver terms on its projection.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

open JointPinsRoom.Full.Critical (load)

theorem Step.keep_output (s : Step P k) (H : Leveled) (a : Admitted P xs) :
    keepWords P k (output (target P k) (forward H P k xs)) .gen = output P xs := by
  refine List.ext_getElem (by rw [keep_length];simp [output]) ?_
  intro i b d
  rw [keep_length] at b
  simp only [keepWords,List.getElem_map,List.getElem_range]
  have e := s.reloaded H a b
  rw [choice,choice,List.getD_eq_getElem _ _ d] at e
  exact e

theorem forward_empty (H : Leveled) (a : Admitted P xs) (b : k < P.length)
    (e : requests P k = []) : forward H P k xs = xs := by
  obtain ⟨t,d⟩ := empty_step b e
  rw [forward,t,d,(start H a).sample_eq]

theorem reload_data (H : Leveled) (a : Admitted P xs) (l : allowed P ks) :
    projectAll P ks (reload H P xs ks) = xs ∧
      sourceWords P ks (reload H P xs ks) = output P xs := by
  unfold sourceWords
  induction ks generalizing P xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    have f := ((start H a).next b q).admitted
    obtain ⟨u,d⟩ := ih f t
    have en : endTape P (k::ks) = endTape (target P k) ks := rfl
    rw [reload,projectAll,preselect,en,u,d]
    by_cases e : requests P k = []
    · simp [e,forward_empty H a b e,(empty_step b e).1]
    · have s := Step.mk a.valid b q e
      simp only [if_neg e]
      exact ⟨s.old H a,s.keep_output H a⟩

theorem deterministic_iff (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) :
    ys = reload H P (projectAll P ks ys) ks ↔
      sourceWords P ks ys = output P (projectAll P ks ys) := by
  have b := project_admitted H v l a
  constructor
  · intro e
    exact (congrArg (sourceWords P ks) e).trans (reload_data H b l).2
  · intro d
    have h := terminal H v l a
    rw [d] at h
    have f := ((start H b).finish l).sample_eq
    rw [deck,h,extend_sample a] at f
    exact f

theorem reload_append (H : Leveled) (P : Pat) (xs as bs : List ℕ) :
    reload H P xs (as++bs) = reload H (endTape P as) (reload H P xs as) bs := by
  induction as generalizing P xs with
  | nil => rfl
  | cons k as ih =>
    rw [List.cons_append,reload,reload,ih]
    rfl

theorem project_compare (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (endTape P ks) ys) (b : Admitted (endTape P ks) zs) (h : ys ⊑ zs) :
    projectAll P ks ys ⊑ projectAll P ks zs := by
  induction ks generalizing P with
  | nil => exact h
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨d,q⟩,t⟩ := l
    have w := (fullcomp_post v d q).1
    have e := ih (P:=target P k) w t a b
    rw [projectAll,projectAll]
    by_cases f : requests P k = []
    · simpa only [if_pos f] using e
    · simp only [if_neg f]
      exact (((Step.mk v d q f).compare (project_admitted H w t a).length
        (project_admitted H w t b).length).mp e).1

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.reload_data
#print axioms LogicUnity.CrossRepo.RealizeCompletion.deterministic_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.project_compare
