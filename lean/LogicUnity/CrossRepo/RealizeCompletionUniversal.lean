import LogicUnity.CrossRepo.RealizeCompletionPrepared

/-!
# Schedule-independent selection on a minimal input

The word list depends only on the input. For each row that has a
nonempty completion, take the minimal reply repair of that row.
These choices work simultaneously for all legal schedules.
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
variable {D : Deck} {i : ℕ} {ks : List ℕ}

def prepareWord (H : Leveled) (P : Pat) (xs : List ℕ) (k : ℕ) :=
  if suitable (P.getD k ([],0)).1 = true ∧ requests P k ≠ [] then
    (replacement H P k xs).getD .gen
  else choice P k xs

def prepare (H : Leveled) (P : Pat) (xs : List ℕ) :=
  (List.range P.length).map (prepareWord H P xs)

def readyDeck (H : Leveled) (P : Pat) (xs : List ℕ) :=
  load xs (prepare H P xs)

theorem prepare_length (H : Leveled) (P : Pat) (xs : List ℕ) :
    (prepare H P xs).length = P.length := by simp [prepare]

theorem Step.prepares (s : Step P k) (m : xs ∈ front H P) :
    tryReply P k xs (repair H P k xs) = some (prepareWord H P xs k) := by
  obtain ⟨w,h,_⟩ := s.replacement_spec m
  rw [prepareWord,List.getD_eq_getElem _ _ s.fit,if_pos ⟨s.suit,s.active⟩,h]
  exact h

theorem Step.prepare_acts (s : Step P k) (m : xs ∈ front H P) :
    let w := term (initial H) (root H) (prepareWord H P xs k)
    RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
      ((ask P k).map (read xs)).map ((initial H).act w) = repair H P k xs := by
  have a := ((exact_front H).mp m).1
  exact s.final_witness a.length (s.repaired H a).1.1.len (tested_word H (s.prepares m))

theorem ready_word (m : xs ∈ front H P) (t : k < P.length) :
    RowActs (initial H) (term (initial H) (root H) (prepareWord H P xs k))
      (P[k].1.map (read xs)) P[k].2 := by
  have a := ((exact_front H).mp m).1
  by_cases h : suitable P[k].1 = true ∧ requests P k ≠ []
  · exact ((Step.mk a.valid t h.1 h.2).prepare_acts m).1
  rw [prepareWord,List.getD_eq_getElem _ _ t,if_neg h]
  exact tested_word H (choice_at a t)

theorem ready_real (m : xs ∈ front H P) :
    Realized (ops H) (root H) P (readyDeck H P xs) := by
  have a := ((exact_front H).mp m).1
  refine ⟨a.valid,?_,?_⟩
  · rw [attained,readyDeck,load_values]
    exact extend_strict a
  · have r : Rows (initial H) (read xs) P
        ((prepare H P xs).map (term (initial H) (root H))) := by
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [prepare],?_⟩
      intro k t d
      change RowActs (initial H) ((prepare H P xs).map (term (initial H) (root H)))[k]
        (P[k].1.map (read xs)) P[k].2
      simp only [prepare,List.getElem_map,List.getElem_range]
      exact ready_word m t
    rw [attained,readyDeck,load_values,read_load]
    exact r.agree (valid_bounded a.valid) (fun _ b => extend_at a.length b)

theorem Step.ready_response (s : Step P k) (m : xs ∈ front H P) :
    response H P k (readyDeck H P xs) xs = repair H P k xs := by
  have h : (readyDeck H P xs).2.getD k .gen =
      RealizeQiComparison.pure (prepareWord H P xs k) := by
    have b : k < (readyDeck H P xs).2.length := s.fit.trans_eq (ready_real m).length.symm
    rw [List.getD_eq_getElem _ _ b]
    simp only [readyDeck,load,prepare,List.getElem_map,List.getElem_range]
  rw [response,h,build,eval_pure]
  exact (s.prepare_acts m).2

theorem prepared (m : xs ∈ front H P) : Prepared H P (readyDeck H P xs) xs := by
  have a := (exact_front H).mp m
  refine ⟨a,ready_real m,load_values _ _ _,?_⟩
  intro i s
  rw [s.ready_response m]
  exact (s.repaired H a.1).1

theorem universal (m : xs ∈ front H P) :
    ∃ ws : List LTerm, ws.length = P.length ∧ Realized (ops H) (root H) P (load xs ws) ∧
      ∀ ks, allowed P ks →
        sample ((endTape P ks).length+2)
          (numbers H (RealizeQiTrace.finish ks P (load xs ws))) ∈ front H (endTape P ks) :=
  ⟨prepare H P xs,prepare_length _ _ _,ready_real m,fun _ l => (prepared m).all l⟩

theorem Step.original_response (s : Step P k) (H : Leveled) (xs : List ℕ) :
    response H P k (deck P xs) xs = chosen H P k xs := by
  have b : k < (output P xs).length := by simpa [output] using s.fit
  have h : (deck P xs).2.getD k .gen = RealizeQiComparison.pure (choice P k xs) := by
    simp only [deck,load,choice,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem b,Option.map_some,Option.getD_some]
  rw [response,h,chosen]
  exact List.map_congr_left fun _ _ => image_eq H _ _

theorem all_iff_one (m : xs ∈ front H P) :
    (∀ ks, allowed P ks → reload H P xs ks ∈ front H (endTape P ks)) ↔
      ∀ k, Step P k → forward H P k xs ∈ front H (target P k) := by
  have a := (exact_front H).mp m
  constructor
  · intro f k s
    exact f [k] ⟨⟨s.fit,s.suit⟩,trivial⟩
  · intro f ks l
    have h : Prepared H P (deck P xs) xs := by
      refine ⟨a,loaded _ _ a.1,(start H a.1).values,?_⟩
      intro k s
      rw [s.original_response]
      exact ⟨s.chosen_ok H a.1,(s.preservation_iff m).mp (f _ s)⟩
    have e := h.all l
    rwa [((start H a.1).finish l).sample_eq] at e

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.prepared
#print axioms LogicUnity.CrossRepo.RealizeCompletion.universal
#print axioms LogicUnity.CrossRepo.RealizeCompletion.all_iff_one
