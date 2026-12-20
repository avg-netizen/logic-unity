import LogicUnity.CrossRepo.JointPinsFullCriticalRead
import LogicUnity.CrossRepo.RealizeTapeMinimum

/-!
# Using a finite solver result without changing the names or the words

The consecutive tail supplies unused names above the last active name.
Nothing at or below the top index changes.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}
open SubtleReflection (Refl)
local notation "Ft" => SubtleOmega.Fact
local notation "Form" => ReflectionCompletion.ShapedFacts.Shape
variable {xs ys : List ℕ} {c : X} {l : ℕ}
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder ReflectionCompletion
open RealizeQiTrace AppSemanticCompletion
open RealizeQiProcess (rowCode)
open RealizePair (Answered)
variable {P Q : Pat} {T : Deck} {C : ComposeLaws B}
open RealizeTapeRecognition (Admitted output)
open RealizeQiComparison (numeral)
open RealizeQiUniversality (eval_pure)
open AppMixedSuffix (valid_bounded)
local notation "read₀" => RealizeTapeRecognition.read
variable {z}

def extend (xs : List ℕ) (i : ℕ) :=
  if i < xs.length then read₀ xs i else read₀ xs (xs.length-1) + (i+1-xs.length)

def load (xs : List ℕ) (ws : List LTerm) : Deck :=
  (numeral ∘ extend xs, ws.map RealizeQiComparison.pure)

def deck (P : Pat) (xs : List ℕ) := load xs (output P xs)

theorem extend_strict (a : Admitted P xs) : StrictMono (extend xs) := by
  have len := a.length
  have t (i j) (u : i < j) (v : j < xs.length) : read₀ xs i < read₀ xs j := by
    simp only [RealizeTapeRecognition.read,List.getD_eq_getElem _ _ (u.trans v),
      List.getD_eq_getElem _ _ v]
    exact List.pairwise_iff_getElem.mp a.sorted i j _ _ u
  intro i j l
  unfold extend
  split_ifs with e h h
  · exact t _ _ l h
  · have k : read₀ xs i ≤ read₀ xs (xs.length-1) := by
      rcases (show i ≤ xs.length - 1 by omega).eq_or_lt with rfl|d
      · exact le_rfl
      · exact (t _ _ d (by omega)).le
    omega
  · omega
  · omega

theorem read_load (C : ComposeLaws B) (z : B.A) (xs : List ℕ) (ws : List LTerm) :
    RealizeQiTrace.interpret C z (load xs ws) =
      (gamma B z ∘ extend xs,ws.map (term B z)) := by
  apply Prod.ext
  · funext i
    change B.crit (eval C z (numeral _)) = _
    rw [numeral,eval_pure]
    rfl
  · simp only [RealizeQiTrace.interpret,load,List.map_map,Function.comp_def,eval_pure]

theorem at_name (C : ComposeLaws B) (z : B.A) (a : Admitted P xs) (i : ℕ)
    (l : i ≤ P.length+1) :
    (RealizeQiTrace.interpret C z (deck P xs)).1 i = gamma B z (read₀ xs i) := by
  rw [deck,read_load]
  simp only [Function.comp_apply,extend,if_pos (by have := a.length;omega : i < xs.length)]

theorem loaded (C : ComposeLaws B) (z : B.A) (a : Admitted P xs) :
    Realized C z P (deck P xs) := by
  refine ⟨a.valid,?_,?_⟩
  · rw [deck,read_load]
    exact (strict B z).comp (extend_strict a)
  · have e := (RealizeTapeRecognition.sound B z a).agree (valid_bounded a.valid) (at_name C z a)
    rw [deck,read_load] at e ⊢
    exact e

theorem solved (L : Leveled) (C : ComposeLaws B) (z : B.A) {ws : List LTerm}
    (t : RealizeTapeMinimum.solve L P = some (xs,ws)) : Realized C z P (load xs ws) := by
  obtain ⟨a,rfl,_⟩ := RealizeTapeMinimum.specification L t
  exact loaded C z a


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.extend_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.read_load
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.at_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.loaded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.solved
