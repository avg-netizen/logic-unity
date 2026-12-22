import LogicUnity.CrossRepo.RealizeCompletionSuitable

/-!
# Reloading after one completion

The invariant tracks every critical name, including the unused
consecutive tail, and every code at a row eligible for completion.
It is sufficient for arbitrary further suitable completions.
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

variable (s : Step P k) {j : ℕ} {D : Deck}

structure Aligned (H : Leveled) (P : Pat) (D : Deck) (xs : List ℕ) : Prop where
  admitted : Admitted P xs
  values : numbers H D = extend xs
  codes : ∀ j, ∀ t : j < P.length, suitable P[j].1 = true → D.2[j]? = (deck P xs).2[j]?

theorem start (H : Leveled) (a : Admitted P xs) : Aligned H P (deck P xs) xs :=
  ⟨a,(attained H _).symm.trans (names H P xs),fun _ _ _ => rfl⟩

theorem extend_sample (a : Admitted P xs) :
    sample (P.length+2) (extend xs) = xs := by
  refine ext_read (by simp [sample,a.length]) ?_
  intro i hi
  simp only [sample,List.length_map,List.length_range] at hi
  rw [read_sample hi,extend_at a.length (by omega)]

theorem Aligned.sample_eq (h : Aligned H P D xs) :
    sample (P.length+2) (numbers H D) = xs := by
  rw [h.values,extend_sample h.admitted]

theorem Aligned.term_at (h : Aligned H P D xs) (b : k < P.length)
    (q : suitable P[k].1 = true) : D.2[k]? =
      some (RealizeQiComparison.pure (choice P k xs)) := by
  have u : k < (output P xs).length := by simpa [output] using b
  rw [h.codes k b q,deck,JointPinsRoom.Full.Critical.load,choice,List.getElem?_map,
    List.getD_eq_getElem _ _ u,List.getElem?_eq_getElem u]
  rfl

include s in
theorem Step.profile (h : Aligned H P D xs) :
    numbers H (RealizeQiTrace.complete P D k) =
      compPts (extend xs) (k+1) (ask P k).length (chosen H P k xs) := by
  have hit : (RealizeQiTrace.interpret (ops H) (root H) D).2[k]? =
      some (build H (RealizeQiComparison.pure (choice P k xs))) := by
    simp only [RealizeQiTrace.interpret,List.getElem?_map,h.term_at s.fit s.suit,
      Option.map_some,build]
  have e := (s.adjust (θ:=extend xs) (ψ:=read xs)
    (fun _ b => extend_at h.admitted.length b)).2
  rw [←attained,RealizeQiTrace.complete,fill_eq,attained,h.values,s.data hit,e]
  rw [show (initial H).act (build H (RealizeQiComparison.pure (choice P k xs))) =
    image H (RealizeQiComparison.pure (choice P k xs)) from funext (image_eq _ _)]
  rfl

include s in
theorem Step.full_values (H : Leveled) (a : Admitted P xs) :
    extend (forward H P k xs) =
      compPts (extend xs) (k+1) (ask P k).length (chosen H P k xs) := by
  let ψ := compPts (extend xs) (k+1) (ask P k).length (chosen H P k xs)
  let y := forward H P k xs
  have f : y = sample ((target P k).length+2) ψ := by
    rw [show y = forward H P k xs from rfl,s.forward_eq H a,←s.sample_splice a.length len_chosen]
  have l : y.length = (target P k).length+2 := (s.forward_ok H a).length
  have m := s.size
  have n := a.length
  have t := s.fit
  change extend y = ψ
  funext i
  by_cases b : i < y.length
  · rw [JointPinsRoom.Full.Critical.extend,if_pos b,f,read_sample (b.trans_eq l)]
  · have top : read y (y.length-1) = read xs (xs.length-1) := by
      have e : read y (y.length-1) = ψ (y.length-1) := by
        have d := read_sample (θ:=ψ) (by omega : y.length-1 < (target P k).length+2)
        rwa [←f] at d
      rw [e]
      unfold ψ
      rw [compPts_high (by omega),show y.length-1-(ask P k).length=xs.length-1 by omega,
        JointPinsRoom.Full.Critical.extend,if_pos (by omega)]
    rw [JointPinsRoom.Full.Critical.extend,if_neg b,top]
    unfold ψ
    rw [compPts_high (by omega),JointPinsRoom.Full.Critical.extend,if_neg (by omega)]
    omega

include s in
theorem Step.restart (h : Aligned H P D xs) :
    Aligned H (target P k) (RealizeQiTrace.complete P D k) (forward H P k xs) := by
  refine ⟨s.forward_ok H h.admitted,(s.profile h).trans (s.full_values H h.admitted).symm,?_⟩
  intro j b q
  obtain ⟨i,t,d,rfl⟩ := s.from_suitable b q
  have lt := (List.getElem?_eq_some_iff.mp (h.term_at s.fit s.suit)).choose
  rw [s.code_carry lt,h.codes i t d,s.code_preserved H h.admitted t]

theorem Aligned.next (h : Aligned H P D xs) (b : k < P.length)
    (q : suitable P[k].1 = true) :
    Aligned H (target P k) (RealizeQiTrace.complete P D k) (forward H P k xs) := by
  by_cases nonempty : requests P k ≠ []
  · exact (Step.mk h.admitted.valid b q nonempty).restart h
  · have empty := not_ne_iff.mp nonempty
    have t : target P k = P := by
      have eq : target P k = Raw.comp P (k+1) (requests P k) := by
        rw [target,fullcomp,requests,List.getD_eq_getElem _ _ b,Nat.add_sub_cancel,
          List.getElem?_eq_getElem b]
        rfl
      rw [eq,empty]
      rfl
    have c (E : Deck) : RealizeQiTrace.complete P E k = E := by
      rw [RealizeQiTrace.complete,empty]
      rfl
    rw [forward,t,c,c,(start H h.admitted).sample_eq]
    exact h

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.full_values
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.restart
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Aligned.next
