import LogicUnity.CrossRepo.RealizeCompletionFinite

/-!
# Pointwise comparison along arbitrary completion schedules

It suffices to compare the input charts and the answers of
their labels at the initially active rows. This only uses the
fact that distinct rows keep their request vectors.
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

structure Tracks (H : Leveled) (P : Pat) (D : Deck) (xs : List ℕ) : Prop where
  chart : Admitted P xs
  real : Realized (ops H) (root H) P D
  names : numbers H D = extend xs

structure Compared (H : Leveled) (P : Pat) (D F : Deck) (xs ys : List ℕ) : Prop where
  left : Tracks H P D xs
  right : Tracks H P F ys
  le : xs ⊑ ys
  answers : ∀ i, Step P i → response H P i D xs ⊑ response H P i F ys

def result (H : Leveled) (P : Pat) (D : Deck) (ks : List ℕ) :=
  sample ((endTape P ks).length+2) (numbers H (RealizeQiTrace.finish ks P D))

theorem Tracks.readback (h : Tracks H P D xs) :
    sample (P.length+2) (numbers H D) = xs := by
  rw [h.names,extend_sample h.chart]

theorem Tracks.reply (h : Tracks H P D xs) (s : Step P k) :
    s.Feasible H xs (response H P k D xs) := by
  have a := acts_get h.real (List.getElem?_eq_getElem s.fit)
  rw [attained,h.names,(s.adjust (θ:=extend xs) (ψ:=read xs)
    (fun _ b => extend_at h.chart.length b)).1] at a
  exact ⟨_,a,rfl⟩

theorem Tracks.step (h : Tracks H P D xs) (s : Step P k) :
    Tracks H (target P k) (RealizeQiTrace.complete P D k)
      (splice P k xs (response H P k D xs)) :=
  ⟨s.lift h.chart (h.reply s),(h.real.complete s.fit s.suit).1,
    (s.real_values h.chart h.real h.names).trans (s.ext_splice h.chart (h.reply s)).symm⟩

theorem Compared.step (h : Compared H P D F xs ys) (s : Step P k) :
    Compared H (target P k) (RealizeQiTrace.complete P D k) (RealizeQiTrace.complete P F k)
      (splice P k xs (response H P k D xs)) (splice P k ys (response H P k F ys)) := by
  have a := h.left.chart
  have b := h.right.chart
  refine ⟨h.left.step s,h.right.step s,
    (s.splice_compare a.length b.length (h.left.reply s).len (h.right.reply s).len).mpr
      ⟨h.le,h.answers k s⟩,?_⟩
  intro j q
  obtain ⟨i,p,n,rfl⟩ := s.prior q
  rw [s.keep_response p q n (s.project_splice a.length _) (s.fit.trans_eq h.left.real.length.symm),
    s.keep_response p q n (s.project_splice b.length _) (s.fit.trans_eq h.right.real.length.symm)]
  exact h.answers i p

theorem Compared.run (h : Compared H P D F xs ys) (l : allowed P ks) :
    result H P D ks ⊑ result H P F ks := by
  induction ks generalizing P D F xs ys with
  | nil =>
    change sample (P.length+2) (numbers H D) ⊑ sample (P.length+2) (numbers H F)
    rw [h.left.readback,h.right.readback]
    exact h.le
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    by_cases e : requests P k = []
    · obtain ⟨a,d⟩ := empty_step b e
      change result H (target P k) (RealizeQiTrace.complete P D k) ks ⊑
        result H (target P k) (RealizeQiTrace.complete P F k) ks
      rw [a,d,d]
      rw [a] at t
      exact ih h t
    · exact ih (h.step (Step.mk h.left.chart.valid b q e)) t

theorem comparison_iff (a : Tracks H P D xs) (b : Tracks H P F ys) :
    Compared H P D F xs ys ↔ ∀ ks, allowed P ks → result H P D ks ⊑ result H P F ks := by
  refine ⟨fun h _ l => h.run l,fun t => ?_⟩
  have r := t [] trivial
  change sample (P.length+2) (numbers H D) ⊑ sample (P.length+2) (numbers H F) at r
  rw [a.readback,b.readback] at r
  refine ⟨a,b,r,?_⟩
  intro i s
  have g := t [i] ⟨⟨s.fit,s.suit⟩,trivial⟩
  change sample ((target P i).length+2) (numbers H (RealizeQiTrace.complete P D i)) ⊑
    sample ((target P i).length+2) (numbers H (RealizeQiTrace.complete P F i)) at g
  rw [(a.step s).readback,(b.step s).readback] at g
  exact ((s.splice_compare a.chart.length b.chart.length (a.reply s).len (b.reply s).len).mp g).2

theorem improved_everywhere (m : xs ∈ front H P) (l : allowed P ks) :
    let z := result H P (load xs (boundedList P xs)) ks
    z ∈ front H (endTape P ks) ∧ z ⊑ result H P (deck P xs) ks ∧
      (z = result H P (deck P xs) ks ↔ result H P (deck P xs) ks ∈ front H (endTape P ks)) := by
  have a := ((exact_front H).mp m).1
  have h := prepared m
  have b : Compared H P (readyDeck H P xs) (deck P xs) xs xs := by
    refine ⟨⟨a,h.real,h.names⟩,⟨a,loaded _ _ a,(start H a).values⟩,reflexive _,?_⟩
    intro i s
    rw [s.ready_response m,s.original_response]
    exact (s.repaired H a).2
  have f := (bounded_spec m).2 ks l
  have d : result H P (load xs (boundedList P xs)) ks ⊑ result H P (deck P xs) ks := by
    rw [bounded_eq H a]
    exact b.run l
  exact ⟨f,d,fun e => e ▸ f,fun v => ((exact_front H).mp v).2 _ ((exact_front H).mp f).1 d⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.comparison_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.improved_everywhere
