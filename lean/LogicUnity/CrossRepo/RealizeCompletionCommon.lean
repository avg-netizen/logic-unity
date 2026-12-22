import LogicUnity.CrossRepo.RealizeCompletionDescent

/-!
# A common smaller chart, simultaneously for all initially active rows

The condition on the input tape requires the same minimal chart for all
the replies. Choosing a different minimal input for each row would
only give separate tests for individual steps.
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

def Common (H : Leveled) (P : Pat) :=
  ∀ xs, Admitted P xs → ∀ f, Fits H P xs f →
    ∃ ys ∈ front H P, ys ⊑ xs ∧ ∃ g, Fits H P ys g ∧ ∀ i, Step P i → g i ⊑ f i

theorem common_iff (H : Leveled) (v : Valid P) : Common H P ↔ sweepReverse H P = true := by
  have l := schedule_allowed v
  have c := schedule_settled v
  constructor
  · intro h
    simp only [sweepReverse,List.all_eq_true,decide_eq_true_eq]
    intro zs m
    obtain ⟨D,t,e⟩ := present H v l ((exact_front H).mp m).1
    let f := fun i => response H P i D (projectAll P (schedule P) zs)
    obtain ⟨ys,b,u,g,a,w⟩ := h _ t.chart f (fun _ s => t.reply s)
    obtain ⟨ws,_,r,d⟩ := (simultaneous ((exact_front H).mp b).1).mp a
    have j : Compared H P (load ys ws) D ys (projectAll P (schedule P) zs) := by
      refine ⟨r,t,u,?_⟩
      intro i s
      rw [d i s]
      exact w i s
    have le := j.run l
    rw [e] at le
    have eq := ((exact_front H).mp m).2 _ (r.run l).1.chart le
    have old := (r.run l).2
    rw [eq] at old
    rwa [old]
  · intro h xs a f p
    obtain ⟨ws,_,t,d⟩ := (simultaneous a).mp p
    obtain ⟨zs,m,u⟩ := front_below H (t.run l).1.chart
    obtain ⟨F,r,e⟩ := present H v l ((exact_front H).mp m).1
    rw [←e] at u
    have b := of_complete r t l c u
    refine ⟨_,(sweepReverse_iff H v).mp h _ l _ m,b.le,
      fun i => response H P i F (projectAll P (schedule P) zs),fun _ s => r.reply s,?_⟩
    intro i s
    rw [←d i s]
    exact b.answers i s

theorem descent_global (H : Leveled) :
    (∀ P k, Step P k → Descends H P k) ↔ ∀ P, Valid P → Common H P := by
  constructor
  · intro h P v
    rw [common_iff H v,sweepReverse_iff H v]
    intro js
    induction js generalizing P with
    | nil => exact fun _ _ m => m
    | cons k js ih =>
      intro l ys m
      rw [allowed] at l
      obtain ⟨⟨b,q⟩,l⟩ := l
      have w := ih (P:=target P k) (fullcomp_post v b q).1 l ys m
      rw [projectAll]
      by_cases e : requests P k = []
      · simp only [if_pos e]
        have d := (empty_step b e).1
        rw [d] at w ⊢
        exact w
      · simp only [if_neg e]
        exact h _ _ (Step.mk v b q e) _ w
  · intro h P k s
    exact sweepReverse_step s ((common_iff H s.valid).mp (h _ s.valid))

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.common_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.descent_global
