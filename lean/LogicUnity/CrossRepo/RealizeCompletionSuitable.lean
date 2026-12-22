import LogicUnity.CrossRepo.RealizeCompletionRetention

/-!
# No new suitable rows arise

The temporary rows are even. Every suitable row after completion is
carried from an old suitable row, with its exact code retained.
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

include s

theorem Step.temporary (b : k ≤ j) (d : j < k+(ask P k).length)
    (q : j < (target P k).length) : suitable (target P k)[j].1 = false := by
  let U := ask P k
  let n := j-k
  have t := s.fit
  have e : j = k+n := by unfold n;omega
  have l : n < U.length := by unfold n U;omega
  have len : (P.take k).length = k := List.length_take_of_le t.le
  let r := P[k]
  let V := U.take (n+1)
  let a := (completedCore r V ++ List.range' (k+2) (n+1),r.2+n+1)
  have get : (target P k)[j]? = some a := by
    rw [s.shape,List.getElem?_append_left (by rw [List.length_append,len,comp_block_length];omega),
      List.getElem?_append_right (by omega),len,compBlock,
      List.getElem?_append_left (by rw [List.length_map,List.length_range];omega),
      List.getElem?_map,List.getElem?_eq_getElem (by simp;omega),List.getElem_range]
    rfl
  have c : (completedCore r V).length = 2*r.2+V.length :=
    (core_order (s.valid.rows k t) s.suit
      (show Increasing V from s.gap.1.take)
      (fun x hx => s.gap.2 x (List.mem_of_mem_take hx))).2.2
  have eq := Option.some.inj ((List.getElem?_eq_getElem q).symm.trans get)
  have v : V.length = n+1 := List.length_take_of_le l
  rw [eq]
  simp only [a,suitable,List.length_append,List.length_range',c,v]
  have p : (2*r.2+(n+1)+(n+1)) % 2 ≠ 1 := by omega
  simp [p]

theorem Step.from_suitable (q : j < (target P k).length)
    (h : suitable (target P k)[j].1 = true) :
    ∃ i, ∃ b : i < P.length, suitable P[i].1 = true ∧ carry P k i = j := by
  have t := s.fit
  rcases lt_or_ge j k with l|l
  · have g := l.trans t
    have eq := s.before l
    rw [carry,if_pos l,List.getElem?_eq_getElem q,List.getElem?_eq_getElem g] at eq
    rw [Option.some.inj eq] at h
    exact ⟨j,g,h,if_pos l⟩
  have high : k+(ask P k).length ≤ j := le_of_not_gt fun d => by
    rw [s.temporary l d q] at h
    contradiction
  rcases high.eq_or_lt with e|u
  · exact ⟨k,t,s.suit,by rw [carry,if_neg (lt_irrefl _)];exact e⟩
  · let i := j-(ask P k).length
    have b : i < P.length := by
      have m := q
      rw [s.size] at m
      unfold i
      omega
    have pre : k < i := by unfold i;omega
    have f : carry P k i = j := by rw [carry,if_neg (by omega)];unfold i;omega
    have eq := s.after pre
    rw [f,List.getElem?_eq_getElem q,List.getElem?_eq_getElem b,Option.map_some] at eq
    have w := Option.some.inj eq
    refine ⟨i,b,?_,f⟩
    rw [w] at h
    simpa only [laterRow,suitable,List.length_map] using h

theorem Step.code_carry (d : k < D.2.length) (j : ℕ) :
    (RealizeQiTrace.complete P D k).2[carry P k j]? = D.2[j]? := by
  have nz := s.nz
  unfold ask at nz
  have l := List.length_take_of_le d.le
  simp only [RealizeQiTrace.complete,fill,compData,if_neg nz,Nat.add_sub_cancel,
    List.getElem?_eq_getElem d]
  rcases lt_trichotomy j k with a|rfl|a
  · rw [carry,if_pos a,List.getElem?_append_left (by rw [List.length_append,l];omega),
      List.getElem?_append_left (by omega),List.getElem?_take_of_lt a]
  · rw [carry,if_neg (lt_irrefl _),List.getElem?_append_left
      (by rw [List.length_append,l,List.length_replicate];unfold ask;omega),
      List.getElem?_append_right (by rw [l];omega),l,Nat.add_sub_cancel_left,
      List.getElem?_replicate,List.getElem?_eq_getElem d]
    exact if_pos (Nat.lt_succ_self _)
  · rw [carry,if_neg (by omega),List.getElem?_append_right
      (by rw [List.length_append,l,List.length_replicate];unfold ask;omega),
      List.getElem?_drop,List.length_append,l,List.length_replicate]
    congr 1
    unfold ask
    omega

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.temporary
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.from_suitable
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.code_carry
