import LogicUnity.CrossRepo.RealizeCompletionLabels

/-!
# Reloading preserves every inherited solver word

An old row j survives at j before k, and at j+u from k onward.
The u extra temporary labels are deliberately outside this statement.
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

variable (s : Step P k) {j : ℕ} {r : Row × ℕ}

def carry (P : Pat) (k j : ℕ) := if j < k then j else j+(ask P k).length

theorem choice_get (h : P[j]? = some r) (xs : List ℕ) :
    choice P j xs = (test xs r).getD .gen := by
  rw [choice,List.getD_eq_getElem?_getD,output,List.getElem?_map,h]
  rfl

include s

theorem Step.before (h : j < k) :
    (target P k)[carry P k j]? = P[j]? := by
  have t := s.fit
  have l : (P.take k).length = k := List.length_take_of_le t.le
  rw [carry,if_pos h,s.shape,List.getElem?_append_left (by rw [List.length_append,l];omega),
    List.getElem?_append_left (by omega),List.getElem?_take_of_lt h]

theorem Step.after (h : k < j) :
    (target P k)[carry P k j]? = P[j]?.map (laterRow (k+1) (ask P k).length) := by
  have t := s.fit
  have l : (P.take k).length = k := List.length_take_of_le t.le
  rw [carry,if_neg (by omega),s.shape,List.getElem?_append_right
    (by rw [List.length_append,l,comp_block_length];omega),
    List.length_append,l,comp_block_length,List.getElem?_map,List.getElem?_drop]
  rw [show k+1+(j+(ask P k).length-(k+((ask P k).length+1))) = j by omega]

theorem Step.retained (hj : j < P.length) (n : j ≠ k) (ys : List ℕ) :
    choice (target P k) (carry P k j) ys = choice P j (project P k ys) := by
  have h := List.getElem?_eq_getElem hj
  rw [choice_get h]
  have d : P[j].1.map (read (project P k ys)) = P[j].1.map (read ys ∘ shift P k) := by
    apply List.map_congr_left
    intro i hi
    exact read_project (Nat.lt_succ_of_le (valid_bounded s.valid _ (List.getElem_mem hj) _ hi))
  rcases Nat.lt_or_gt_of_ne n with l|l
  · rw [choice_get ((s.before l).trans h)]
    have m : P[j].1.map (read ys ∘ shift P k) = P[j].1.map (read ys) := by
      apply List.map_congr_left
      intro i hi
      have b : i ≤ k+1 := ((s.valid.rows j hj).entry_le hi).trans (by omega)
      simp only [Function.comp_apply,shift,bump,if_neg (not_lt.mpr b)]
    rw [test,test,d,m]
  · have e := s.after l
    rw [h,Option.map_some] at e
    rw [choice_get e]
    simp only [test,laterRow,List.map_map,d,shift]

theorem Step.final_choice (ys : List ℕ) :
    choice (target P k) (carry P k k) ys = (test ys (lastRow P k)).getD .gen := by
  rw [carry,if_neg (lt_irrefl _),choice_get s.final_get]

theorem Step.reloaded (H : Leveled) (a : Admitted P xs) (hj : j < P.length) :
    choice (target P k) (carry P k j) (forward H P k xs) = choice P j xs := by
  by_cases n : j = k
  · subst j
    rw [s.final_choice,s.selected_final H a]
    rfl
  · rw [s.retained hj n,s.old H a]

theorem Step.recognize (H : Leveled) (a : Admitted (target P k) ys)
    (e : project P k ys = xs) :
    ys = forward H P k xs ↔
      ∀ j < P.length, choice (target P k) (carry P k j) ys = choice P j xs := by
  have b := s.projected H a
  rw [e] at b
  constructor
  · intro d j h
    rw [d,s.reloaded H b h]
  · intro q
    have h := q k s.fit
    rw [s.final_choice] at h
    obtain ⟨v,d,_,_⟩ := s.replay H a
    rw [d,Option.getD_some] at h
    exact (s.label_iff H a e).mp (d.trans (congrArg some h))

theorem Step.code_preserved (H : Leveled) (a : Admitted P xs) (hj : j < P.length) :
    (deck (target P k) (forward H P k xs)).2[carry P k j]? = (deck P xs).2[j]? := by
  have b : carry P k j < (target P k).length := by
    rw [s.size,carry]
    split <;> omega
  have c := s.reloaded H a hj
  rw [choice,choice,List.getD_eq_getElem _ _ (by simpa [output] using b),
    List.getD_eq_getElem _ _ (by simpa [output] using hj)] at c
  simp only [deck,JointPinsRoom.Full.Critical.load,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa [output] using b),
    List.getElem?_eq_getElem (by simpa [output] using hj),c]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.retained
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.reloaded
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.recognize
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.code_preserved
