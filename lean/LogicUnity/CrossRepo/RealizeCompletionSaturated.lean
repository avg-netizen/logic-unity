import LogicUnity.CrossRepo.RealizeCompletionComparison

/-!
# A complete sweep detects comparison on every legal history

On a settled tape there are no nonempty row requests. Pulling back
a pointwise comparison from such an endpoint recovers both the input
comparison and the comparisons of all initially active replies.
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

def Settled (P : Pat) := ∀ i, ¬ Step P i

theorem schedule_settled (v : Valid P) : Settled (endTape P (schedule P)) := by
  have r : RawCompletionNormal.ReadyTail (endTape P (schedule P)) 0 :=
    RawStableSweep.sweep_ready P P.length (P:=P) v le_rfl rfl
      (fun _ l h => (Nat.not_lt.mpr l h).elim)
  intro i s
  have q : suitable ((endTape P (schedule P)).getD i ([],0)).1 = true := by
    rw [List.getD_eq_getElem _ _ s.fit]
    exact s.suit
  exact s.active (r i (Nat.zero_le _) s.fit q)

theorem Step.remaining (s : Step P k) (p : Step P i) (n : i ≠ k) :
    Step (target P k) (carry P k i) := by
  have t := s.carry_lt p.fit
  have eq := Option.some.inj ((List.getElem?_eq_getElem t).symm.trans (s.other_row p.fit n))
  refine ⟨(fullcomp_post s.valid s.fit s.suit).1,t,?_,?_⟩
  · rw [eq]
    simpa only [laterRow,suitable,List.length_map] using p.suit
  · rw [s.carry_requests p.fit p.suit n]
    simp [p.active]

theorem of_complete (a : Tracks H P D xs) (b : Tracks H P F ys)
    (l : allowed P ks) (c : Settled (endTape P ks))
    (le : result H P D ks ⊑ result H P F ks) : Compared H P D F xs ys := by
  induction ks generalizing P D F xs ys with
  | nil =>
    change sample (P.length+2) (numbers H D) ⊑ sample (P.length+2) (numbers H F) at le
    rw [a.readback,b.readback] at le
    exact ⟨a,b,le,fun i s => (c i s).elim⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨h,t⟩,l⟩ := l
    change Settled (endTape (target P k) ks) at c
    change result H (target P k) (RealizeQiTrace.complete P D k) ks ⊑
      result H (target P k) (RealizeQiTrace.complete P F k) ks at le
    by_cases u : requests P k = []
    · obtain ⟨d,e⟩ := empty_step h u
      rw [d] at l c
      rw [d,e,e] at le
      exact ih a b l c le
    have s := Step.mk a.chart.valid h t u
    have v := ih (a.step s) (b.step s) l c le
    obtain ⟨old,reply⟩ :=
      (s.splice_compare a.chart.length b.chart.length (a.reply s).len (b.reply s).len).mp v.le
    refine ⟨a,b,old,?_⟩
    intro i p
    by_cases n : i = k
    · subst i
      exact reply
    have q := s.remaining p n
    have d := v.answers _ q
    rw [s.keep_response p q n (s.project_splice a.chart.length _) (s.fit.trans_eq a.real.length.symm),
      s.keep_response p q n (s.project_splice b.chart.length _) (s.fit.trans_eq b.real.length.symm)] at d
    exact d

theorem complete_comparison (a : Tracks H P D xs) (b : Tracks H P F ys)
    (l : allowed P ks) (c : Settled (endTape P ks)) :
    result H P D ks ⊑ result H P F ks ↔
      ∀ js, allowed P js → result H P D js ⊑ result H P F js :=
  ⟨fun d _ t => (of_complete a b l c d).run t,fun h => h ks l⟩

theorem complete_iff (m : xs ∈ front H P) (l : allowed P ks) (c : Settled (endTape P ks)) :
    result H P (deck P xs) ks ∈ front H (endTape P ks) ↔ universalCheck P xs = true := by
  rw [universalCheck_iff m]
  refine ⟨fun h => ?_,fun h => h ks l⟩
  have a := ((exact_front H).mp m).1
  have o : Tracks H P (deck P xs) xs := ⟨a,loaded _ _ a,(start H a).values⟩
  have r : Tracks H P (load xs (boundedList P xs)) xs := ⟨a,(bounded_spec m).1,load_values _ _ _⟩
  have e := ((improved_everywhere m l).2.2.mpr h).symm
  have v := of_complete o r l c (by rw [e]; exact reflexive _)
  intro js d
  have z := improved_everywhere m d
  exact z.2.2.mp (antisymm z.2.1 (v.run d))

theorem sweep_iff (m : xs ∈ front H P) :
    result H P (deck P xs) (schedule P) ∈ front H (endTape P (schedule P)) ↔
      universalCheck P xs = true :=
  complete_iff m (schedule_allowed ((exact_front H).mp m).1.valid)
    (schedule_settled ((exact_front H).mp m).1.valid)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.complete_comparison
#print axioms LogicUnity.CrossRepo.RealizeCompletion.sweep_iff
