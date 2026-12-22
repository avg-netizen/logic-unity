import LogicUnity.CrossRepo.RealizeCompletionUniversal
import LogicUnity.CrossRepo.RealizeQiDecision

/-!
# A bounded word selector and a single decision for all schedules

Neither algorithm takes a Leveled proof, a schedule or a search
for a minimum input. Their correctness uses Leveled and assumes
the given input is pointwise minimal.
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
open AppFiniteCriticalAction (actN)

def boundedReply (P : Pat) (k : ℕ) (xs : List ℕ) :=
  ((ask P k).map (read xs)).map (actN (read xs (k+2)+1) (choice P k xs))

def boundedWord (P : Pat) (xs : List ℕ) (k : ℕ) :=
  if suitable (P.getD k ([],0)).1 = true ∧ requests P k ≠ [] then
    (tryReply P k xs (improve P k xs (boundedReply P k xs))).getD .gen
  else choice P k xs

def boundedList (P : Pat) (xs : List ℕ) := (List.range P.length).map (boundedWord P xs)

def universalCheck (P : Pat) (xs : List ℕ) :=
  decide (boundedList P xs = output P xs)

theorem Step.bounded (s : Step P k) (H : Leveled) (a : Admitted P xs) :
    boundedReply P k xs = chosen H P k xs := by
  let w := choice P k xs
  let v := RealizeQiComparison.pure w
  let N := read xs (k+2)+1
  rw [boundedReply,chosen]
  apply List.map_congr_left
  intro i hi
  have m : image H v i ∈ chosen H P k xs := List.mem_map_of_mem hi
  have b := (in_gap.mp ((s.interval a (s.chosen_ok H a)).subset m)).2
  have d : image H v i = (initial H).act (term (initial H) (root H) w) i := by
    rw [←image_eq]
    unfold v build
    rw [eval_pure]
  rw [d] at b
  have p : i ≤ N := by
    have l : i ≤ (initial H).act (term (initial H) (root H) w) i :=
      ((initial H).act_strictMono _).le_apply
    unfold N
    omega
  have e := (RealizeFiniteObservers.atom (initial H) (root H) N w).image i p
  have upper : (initial H).act (term (initial H) (root H) w) i ≤ N :=
    b.le.trans (Nat.le_succ _)
  simp only [initial_gamma,min_eq_left upper] at e
  exact e.symm.trans d.symm

theorem bounded_eq (H : Leveled) (a : Admitted P xs) :
    boundedList P xs = prepare H P xs := by
  apply List.map_congr_left
  intro k hk
  have t := List.mem_range.mp hk
  rw [boundedWord,prepareWord,List.getD_eq_getElem _ _ t]
  split
  · rename_i h
    have s := Step.mk a.valid t h.1 h.2
    rw [s.bounded H a]
    rfl
  · rfl

theorem bounded_spec (m : xs ∈ front H P) :
    let D := load xs (boundedList P xs)
    Realized (ops H) (root H) P D ∧
      ∀ ks, allowed P ks →
        sample ((endTape P ks).length+2)
          (numbers H (RealizeQiTrace.finish ks P D)) ∈ front H (endTape P ks) := by
  rw [bounded_eq H ((exact_front H).mp m).1]
  exact ⟨ready_real m,fun _ l => (prepared m).all l⟩

theorem get_prepared (H : Leveled) (xs : List ℕ) (t : k < P.length) :
    (prepare H P xs).getD k .gen = prepareWord H P xs k := by
  have h := t.trans_eq (prepare_length H P xs).symm
  rw [List.getD_eq_getElem _ _ h]
  simp only [prepare,List.getElem_map,List.getElem_range]

theorem Step.word_iff (s : Step P k) (m : xs ∈ front H P) :
    prepareWord H P xs k = choice P k xs ↔ forward H P k xs ∈ front H (target P k) := by
  rw [←s.replacement_iff m,show replacement H P k xs = some (prepareWord H P xs k)
    from s.prepares m]
  simp

theorem unchanged_iff (m : xs ∈ front H P) :
    prepare H P xs = output P xs ↔
      ∀ k, Step P k → forward H P k xs ∈ front H (target P k) := by
  constructor
  · intro e k s
    apply (s.word_iff m).mp
    rw [←get_prepared H xs s.fit,e]
    rfl
  · intro h
    refine List.ext_getElem (by simp [prepare_length,output]) ?_
    intro k b c
    have t := b.trans_eq (prepare_length _ _ _)
    rw [←List.getD_eq_getElem _ .gen b,←List.getD_eq_getElem _ .gen c,get_prepared H xs t]
    change prepareWord H P xs k = choice P k xs
    by_cases g : suitable P[k].1 = true ∧ requests P k ≠ []
    · have s := Step.mk ((exact_front H).mp m).1.valid t g.1 g.2
      exact (s.word_iff m).mpr (h k s)
    · rw [prepareWord,List.getD_eq_getElem _ _ t,if_neg g]

theorem universalCheck_iff (m : xs ∈ front H P) :
    universalCheck P xs = true ↔ ∀ ks, allowed P ks →
      sample ((endTape P ks).length+2)
        (numbers H (RealizeQiTrace.finish ks P (deck P xs))) ∈ front H (endTape P ks) := by
  have a := ((exact_front H).mp m).1
  rw [universalCheck,decide_eq_true_eq,bounded_eq H a,unchanged_iff m,←all_iff_one m]
  exact forall_congr' fun ks => forall_congr' fun b => by
    rw [((start H a).finish b).sample_eq]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.bounded
#print axioms LogicUnity.CrossRepo.RealizeCompletion.bounded_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.universalCheck_iff
