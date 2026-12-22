import LogicUnity.CrossRepo.RealizeCompletionRepair

/-!
# Realizing the correction by changing just the selected pure word

The replacement word is returned by the existing row solver on
the final odd row. All other input labels and names stay fixed.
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
variable (s : Step P k) {us : List ℕ} {w : LTerm}

def changeWord (P : Pat) (k : ℕ) (xs : List ℕ) (w : LTerm) :=
  load xs ((output P xs).set k w)

theorem unchanged (P : Pat) (k : ℕ) (xs : List ℕ) (w : LTerm) :
    (changeWord P k xs w).1 = (deck P xs).1 ∧
    ∀ j, k ≠ j → (changeWord P k xs w).2[j]? = (deck P xs).2[j]? := by
  refine ⟨rfl,?_⟩
  intro j h
  simp only [changeWord,load,deck,List.getElem?_map,List.getElem?_set_ne h]

theorem tested_word (H : Leveled) {r : Row × ℕ} (e : test xs r = some w) :
    RowActs (initial H) (term (initial H) (root H) w) (r.1.map (read xs)) r.2 := by
  have u := RealizeRowSolver.result (initial H) (root H)
    (T:=[⟨r.1.map (read xs),r.2,true⟩]) (w:=w) e
  have g : gamma (initial H) (root H) = id := funext (initial_gamma H)
  simpa only [RealizeRowSolver.Satisfies,List.mem_singleton,forall_eq,g,List.map_id,iff_true] using u

def runWith (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) (w : LTerm) :=
  sample ((target P k).length+2)
    (numbers H (RealizeQiTrace.complete P (changeWord P k xs w) k))

include s

theorem Step.reword (H : Leveled) (a : Admitted P xs) (l : us.length = (ask P k).length)
    (e : tryReply P k xs us = some w) :
    Realized (ops H) (root H) P (changeWord P k xs w) ∧
      runWith H P k xs w = splice P k xs us := by
  have r := loaded_rows H a
  obtain ⟨act,im⟩ := s.final_witness a.length l (tested_word H e)
  obtain ⟨d,c⟩ := s.adjust (θ:=extend xs) (ψ:=read xs) (fun _ h => extend_at a.length h)
  rw [←d] at act
  rw [←c] at im
  have q : RealizeQiTrace.interpret (ops H) (root H) (changeWord P k xs w) =
      (extend xs,(wordsAt H P xs).set k (term (initial H) (root H) w)) := by
    rw [changeWord,read_load,List.map_set,wordsAt,deck,read_load]
    exact Prod.ext (funext fun _ => initial_gamma H _) rfl
  constructor
  · refine ⟨s.valid,?_,?_⟩
    · rw [q]
      exact extend_strict a
    · rw [q]
      exact replace_one r s.fit act
  · have hit : ((wordsAt H P xs).set k (term (initial H) (root H) w))[k]? =
        some (term (initial H) (root H) w) :=
      List.getElem?_set_self (s.fit.trans_eq r.length_eq)
    rw [runWith,←attained,RealizeQiTrace.complete,fill_eq,q]
    dsimp only
    rw [s.data hit,im,s.sample_splice a.length l]

def replacement (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  tryReply P k xs (repair H P k xs)

theorem Step.replacement_spec (m : xs ∈ front H P) :
    ∃ w, replacement H P k xs = some w ∧
      Realized (ops H) (root H) P (changeWord P k xs w) ∧
      runWith H P k xs w = corrected H P k xs ∧
      runWith H P k xs w ∈ front H (target P k) ∧
      runWith H P k xs w ⊑ forward H P k xs := by
  have a := ((exact_front H).mp m).1
  have f := (s.repaired H a).1.1
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp ((s.try_iff H a f.len).mpr f)
  obtain ⟨h,g⟩ := s.reword H a f.len e
  have b := s.repair_spec m
  refine ⟨w,e,h,g,?_,?_⟩
  · rw [g]
    exact b.1
  · rw [g]
    exact b.2.2.1

theorem Step.replay (H : Leveled) (b : Admitted (target P k) ys) :
    ∃ w, test ys (lastRow P k) = some w ∧
      Realized (ops H) (root H) P (changeWord P k (project P k ys) w) ∧
      runWith H P k (project P k ys) w = ys := by
  have a := s.projected H b
  have f := s.observed H b
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp ((s.try_iff H a f.len).mpr f)
  obtain ⟨h,g⟩ := s.reword H a f.len e
  rw [tryReply,s.splice_split b.length] at e
  exact ⟨w,e,h,g.trans (s.splice_split b.length)⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.unchanged
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.reword
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.replacement_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.replay
