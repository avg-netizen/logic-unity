import LogicUnity.CrossRepo.RealizeCompletionSelection

/-!
# The selected word is recovered verbatim at the final odd row

The fresh finite solver returns the very same pure term. Conversely,
that one term identifies the original forward chart in its fiber.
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

variable (s : Step P k) {w : LTerm}

theorem choice_at (a : Admitted P xs) (b : k < P.length) :
    test xs P[k] = some (choice P k xs) := by
  rw [choice,List.getD_eq_getElem _ _ (by simpa [output] using b)]
  simp only [output,List.getElem_map]
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (a.rows P[k] (List.getElem_mem b))
  rw [h]
  rfl

theorem unchanged_choice (b : k < P.length) :
    changeWord P k xs (choice P k xs) = deck P xs := by
  have d : k < (output P xs).length := by simpa [output] using b
  rw [changeWord,choice,List.getD_eq_getElem _ _ d,List.set_getElem_self]
  rfl

theorem at_row {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {θ : ℕ → α} {ws : List E.A} {r : Row × ℕ} {x : E.A}
    (a : Rows E θ P ws) (h : P[k]? = some r) (e : ws[k]? = some x) :
    RowActs E x (r.1.map θ) r.2 := by
  obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨j,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact a.get i j

include s

theorem Step.final_get :
    (target P k)[k+(ask P k).length]? = some (lastRow P k) := by
  have t := s.fit
  have l : (P.take k).length = k := List.length_take_of_le t.le
  rw [s.shape,List.getElem?_append_left (by rw [List.length_append,l,comp_block_length];omega),
    List.getElem?_append_right (by rw [l];omega),l,Nat.add_sub_cancel_left,
    compBlock,List.getElem?_append_right (by simp)]
  simp only [List.length_map,List.length_range,Nat.sub_self,List.getElem?_cons_zero,
    lastRow,List.getD_eq_getElem _ _ s.fit,finalRow]

theorem Step.word_get {α : Type*} {ws : List α} {act : α → ℕ → ℕ} {θ : ℕ → ℕ}
    {x : α} (h : ws[k]? = some x) :
    (compData act θ ws (k+1) (requests P k)).2[k+(ask P k).length]? = some x := by
  have nz := s.nz
  unfold ask at nz
  have t := (List.getElem?_eq_some_iff.mp h).choose
  have l : (ws.take k).length = k := List.length_take_of_le t.le
  simp only [compData,if_neg nz,Nat.add_sub_cancel,h]
  rw [List.getElem?_append_left (by rw [List.length_append,l,List.length_replicate]; unfold ask;omega),
    List.getElem?_append_right (by rw [l];omega),l,Nat.add_sub_cancel_left,
    List.getElem?_replicate]
  exact if_pos (Nat.lt_succ_self _)

theorem Step.final_acts (H : Leveled) (a : Admitted P xs) :
    RowActs (initial H) (term (initial H) (root H) (choice P k xs))
      ((lastRow P k).1.map (read (forward H P k xs))) (lastRow P k).2 := by
  let D := RealizeQiTrace.complete P (deck P xs) k
  have z : Realized (ops H) (root H) (target P k) D :=
    ((loaded (ops H) (root H) a).complete s.fit s.suit).1
  have e : (RealizeQiTrace.interpret (ops H) (root H) D).2[k+(ask P k).length]? =
      some (term (initial H) (root H) (choice P k xs)) := by
    rw [show D = fill (deck P xs) (k+1) (requests P k) from rfl,fill_eq]
    have q := s.hit H xs
    rw [build,eval_pure] at q
    exact s.word_get q
  refine at_row (z.rows.agree (valid_bounded z.valid) ?_) s.final_get e
  intro i hi
  rw [attained]
  exact read_sample (Nat.lt_succ_of_le hi)

theorem Step.selected_final (H : Leveled) (a : Admitted P xs) :
    test (forward H P k xs) (lastRow P k) = some (choice P k xs) :=
  s.first_unchanged H a (s.forward_ok H a) (s.old H a) (choice_at a s.fit) (s.final_acts H a)

theorem Step.label_iff (H : Leveled) (b : Admitted (target P k) ys)
    (e : project P k ys = xs) :
    test ys (lastRow P k) = some (choice P k xs) ↔ ys = forward H P k xs := by
  constructor
  · intro t
    obtain ⟨v,d,_,f⟩ := s.replay H b
    have g := Option.some.inj (d.symm.trans t)
    rw [g,e,runWith,unchanged_choice s.fit] at f
    exact f.symm
  · intro t
    have a := s.projected H b
    rw [e] at a
    rw [t]
    exact s.selected_final H a

theorem Step.replacement_iff (m : xs ∈ front H P) :
    replacement H P k xs = some (choice P k xs) ↔
      forward H P k xs ∈ front H (target P k) := by
  obtain ⟨b,d,_,h⟩ := s.repair_spec m
  exact (s.label_iff H ((exact_front H).mp b).1 d).trans h

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.selected_final
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.label_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.replacement_iff
