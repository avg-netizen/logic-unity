import LogicUnity.CrossRepo.RealizeCompletionReword

/-!
# The final solver uses exactly the original search interval

For any row at i the table cut is one above its value at i+1.
The final odd row ends at the shifted old roof. Hence restricting
the same search to a prescribed reply retains its first successful
term exactly when that term supplies the prescribed reply.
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

variable (s : Step P k) {i : ℕ} {r : Row × ℕ} {us : List ℕ} {w : LTerm}

def tests (xs : List ℕ) (r : Row × ℕ) : List RealizeRowSolver.Test :=
  [⟨r.1.map (read xs),r.2,true⟩]

theorem test_at (H : Leveled) :
    RealizeRowSolver.passes (tests xs r) w = true ↔
      RowActs (initial H) (term (initial H) (root H) w) (r.1.map (read xs)) r.2 := by
  rw [RealizeRowSolver.passes_iff (initial H) (root H)
    (RealizeFiniteObservers.atom _ _ _ _)]
  have g : gamma (initial H) (root H) = id := funext (initial_gamma H)
  simp only [tests,RealizeRowSolver.Satisfies,List.mem_singleton,forall_eq,g,List.map_id,iff_true]

theorem max_le {xs : List ℕ} {n : ℕ} (a : ∀ x ∈ xs, x ≤ n) : xs.foldr max 0 ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le_iff.mpr ⟨a _ (by simp),ih (fun _ h => a _ (by simp [h]))⟩

theorem cut_eq (a : Admitted P xs) (row : RowAt i r) (b : i ≤ P.length) :
    RealizeRowSolver.cut (tests xs r) = read xs (i+1)+1 := by
  have len := a.length
  have m : i+1 ∈ r.1 := by
    rw [row_split_last row]
    simp
  simp only [tests,RealizeRowSolver.cut,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  congr 1
  apply le_antisymm
  · apply max_le
    intro y h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rcases (row.entry_le hj).eq_or_lt with e|lt
    · exact le_of_eq (congrArg (read xs) e)
    · exact (RealizeTapePointwise.read_lt a.sorted lt (by omega)).le
  · exact RealizeRowSolver.mem_max (List.mem_map_of_mem m)

theorem find_refine {α : Type*} {L : List α} {a : α} {p q : α → Bool}
    (h : L.find? p = some a) (keep : q a = true) (sub : ∀ x, q x = true → p x = true) :
    L.find? q = some a := by
  obtain ⟨_,as,bs,e,d⟩ := List.find?_eq_some_iff_append.mp h
  refine List.find?_eq_some_iff_append.mpr ⟨keep,as,bs,e,?_⟩
  intro x hx
  specialize d x hx
  cases t : q x with
  | false => rfl
  | true => rw [sub _ t] at d; contradiction

include s in
theorem Step.final_at : RowAt (k+(ask P k).length+1) (lastRow P k) := by
  have e := comp_block_at (s.valid.rows k s.fit) s.suit s.gap.1 s.gap.2 (ask P k).length
    (by rw [comp_block_length];omega)
  rw [show k+1+(ask P k).length = k+(ask P k).length+1 by omega] at e
  have q : (compBlock (P[k]'s.fit) (k+1) (ask P k))[(ask P k).length]'(by
      rw [comp_block_length];omega) = lastRow P k := by
    simp only [compBlock]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map,List.length_range,Nat.sub_self,List.getElem_cons_zero,
      lastRow,List.getD_eq_getElem _ _ s.fit,finalRow]
  rwa [q] at e

include s in
theorem Step.same_cut (a : Admitted P xs) (b : Admitted (target P k) ys)
    (e : project P k ys = xs) :
    RealizeRowSolver.cut (tests ys (lastRow P k)) =
      RealizeRowSolver.cut (tests xs (P[k]'s.fit)) := by
  have t := s.fit
  rw [cut_eq b s.final_at (by rw [s.size];omega),cut_eq a (s.valid.rows k t) (by omega)]
  have h := read_project (P:=P) (k:=k) (ys:=ys) (by omega : k+2 < P.length+2)
  rw [e,shift,bump,if_pos (by omega)] at h
  rw [h,show k+(ask P k).length+1+1=k+2+(ask P k).length by omega]

theorem Step.first_unchanged (H : Leveled) (a : Admitted P xs)
    (b : Admitted (target P k) ys) (e : project P k ys = xs)
    (old : test xs (P[k]'s.fit) = some w)
    (acts : RowActs (initial H) (term (initial H) (root H) w)
      ((lastRow P k).1.map (read ys)) (lastRow P k).2) :
    test ys (lastRow P k) = some w := by
  change (RealizeRowSolver.choices (RealizeRowSolver.cut (tests xs (P[k]'s.fit)))).find?
    (RealizeRowSolver.passes (tests xs (P[k]'s.fit))) = some w at old
  change (RealizeRowSolver.choices (RealizeRowSolver.cut (tests ys (lastRow P k)))).find?
    (RealizeRowSolver.passes (tests ys (lastRow P k))) = some w
  rw [s.same_cut a b e]
  apply find_refine old ((test_at H).mpr acts)
  intro v hv
  have hc := (test_at H).mp hv
  have d : splice P k xs (replies P k ys) = ys := by
    rw [←e,s.splice_split b.length]
  rw [←d] at hc
  exact (test_at H).mpr (s.final_witness a.length len_replies hc).1

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.cut_eq
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.same_cut
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.first_unchanged
