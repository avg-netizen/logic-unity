import LogicUnity.CrossRepo.RealizeCompletionIndependence

/-!
# One invariant for every possible next completion

Choose a word with minimal replies independently at each active
row. This local condition persists after any full completion.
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

variable {D F : Deck} {i : ℕ} {ks : List ℕ} {us : List ℕ}

noncomputable def response (H : Leveled) (P : Pat) (k : ℕ) (D : Deck) (xs : List ℕ) :=
  ((ask P k).map (read xs)).map ((initial H).act (build H (D.2.getD k .gen)))

structure Prepared (H : Leveled) (P : Pat) (D : Deck) (xs : List ℕ) : Prop where
  chart : MinimalChart P xs
  real : Realized (ops H) (root H) P D
  names : numbers H D = extend xs
  optimal : ∀ i (s : Step P i), s.MinReply H xs (response H P i D xs)

variable (s : Step P k)

include s in
theorem Step.ext_splice (a : Admitted P xs) (f : s.Feasible H xs us) :
    extend (splice P k xs us) =
      compPts (extend xs) (k+1) (ask P k).length us := by
  let y := splice P k xs us
  have b := s.lift a f
  have old := s.extend_project b
  rw [s.project_splice a.length] at old
  have new : answers (k+1) (ask P k).length (extend y) = us := by
    refine Eq.trans ?_ (s.replies_splice xs f.len)
    unfold replies answers
    apply List.map_congr_left
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    rw [one_mul]
    exact extend_at b.length (Nat.le_of_lt_succ (s.slot_lt hj))
  rw [old]
  exact ((congrArg (compPts (extend y ∘ shift P k) (k+1) (ask P k).length) new.symm).trans
    (split_function (extend y) (k+1) (ask P k).length)).symm

include s in
theorem Step.keep_response (p : Step P i) (q : Step (target P k) (carry P k i))
    (n : i ≠ k) (e : project P k ys = xs) (d : k < D.2.length) :
    response H (target P k) (carry P k i) (RealizeQiTrace.complete P D k) ys =
      response H P i D xs := by
  subst xs
  rw [response,response,(s.reindex p q n ys).2.2,List.getD_eq_getElem?_getD,
    s.code_carry d,List.getD_eq_getElem?_getD]

include s in
theorem Step.real_values (a : Admitted P xs) (r : Realized (ops H) (root H) P D)
    (d : numbers H D = extend xs) :
    numbers H (RealizeQiTrace.complete P D k) =
      compPts (extend xs) (k+1) (ask P k).length (response H P k D xs) := by
  have e := (s.adjust (θ:=extend xs) (ψ:=read xs) (fun _ h => extend_at a.length h)).2
  rw [←attained,s.evaluate r,attained,d,e]
  rfl

include s in
theorem Step.prepared (h : Prepared H P D xs) :
    Prepared H (target P k) (RealizeQiTrace.complete P D k)
      (splice P k xs (response H P k D xs)) := by
  have r := h.optimal k s
  have y := s.sufficient h.chart r
  have e := s.project_splice h.chart.1.length (response H P k D xs)
  refine ⟨y,(h.real.complete s.fit s.suit).1,?_,?_⟩
  · rw [s.real_values h.chart.1 h.real h.names,s.ext_splice h.chart.1 r.1]
  · intro j q
    obtain ⟨i,p,n,rfl⟩ := s.prior q
    rw [s.keep_response p q n e (s.fit.trans_eq h.real.length.symm),s.same_min p q n e]
    exact h.optimal _ p

theorem Prepared.next (h : Prepared H P D xs) (b : k < P.length) (q : suitable P[k].1 = true) :
    ∃ ys, Prepared H (target P k) (RealizeQiTrace.complete P D k) ys := by
  by_cases u : requests P k = []
  · obtain ⟨e,d⟩ := empty_step b u
    rw [e,d]
    exact ⟨xs,h⟩
  · exact ⟨_,(Step.mk h.chart.1.valid b q u).prepared h⟩

theorem Prepared.finish (h : Prepared H P D xs) (l : allowed P ks) :
    ∃ ys, Prepared H (endTape P ks) (RealizeQiTrace.finish ks P D) ys := by
  induction ks generalizing P D xs with
  | nil => exact ⟨_,h⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    obtain ⟨y,a⟩ := h.next b q
    exact ih a t

theorem Prepared.all (h : Prepared H P D xs) (l : allowed P ks) :
    sample ((endTape P ks).length+2) (numbers H (RealizeQiTrace.finish ks P D)) ∈
      front H (endTape P ks) := by
  obtain ⟨ys,d⟩ := h.finish l
  rw [d.names,extend_sample d.chart.1,exact_front]
  exact d.chart

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.prepared
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Prepared.all
