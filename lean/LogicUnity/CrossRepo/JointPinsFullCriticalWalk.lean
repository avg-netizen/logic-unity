import LogicUnity.CrossRepo.JointPinsFullCriticalAnswers

/-!
# Two certificates and all inherited answers along every finite raw walk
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
variable {xs ys : List X} {c : X} {l : ℕ}
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder ReflectionCompletion
open RealizeQiTrace AppSemanticCompletion
open RealizeQiProcess (rowCode)
open RealizePair (Answered)
variable {P Q : Pat} {T : Deck} {C : ComposeLaws B}

variable {z}

def Checked (C : ComposeLaws B) (z : B.A) (P : Pat) (T : Deck) :=
  let θ := (RealizeQiTrace.interpret C z T).1
  Realized C z P T ∧
  ReflectionCertificates.CleanRows.Cert (JointPins.system X) P θ ∧
  ReflectionCertificates.Cert (imageSystem X).toSys P θ ∧
  ∀ (n : ℕ) (i : n < P.length), suitable P[n].1 = true →
    ∀ us, ReqAt (P[n].1.map θ) P[n].2 us →
      Answered (B.act (eval C z (rowCode T n))) (θ (n+2)) (P[n].1.map θ) P[n].2 us

variable (L : Leveled) (u : Joint (B:=B) z) (J : Laver B C)
    (e : ∀ w, Elementary (B.act (eval C z w)))
include L u J e

theorem validates (h : Realized C z P T) : Checked C z P T := by
  have d : Logical (B:=B) z := by
    intro i j _
    have t := e (RealizeQiComparison.pure (shiftWord (2^j-2^i-1)))
    rw [RealizeQiUniversality.eval_pure] at t
    exact t
  have v := both L d u J h
  exact ⟨h,v.1,v.2,fun _ i s _ r => respond d L J h i s (e _) r⟩

theorem every_walk (v : Valid P) {ms : List ℕ} (run : walk rawStep P ms = some Q) :
    Checked C z Q (trace P (source P) ms) :=
  validates L u J e (walk_all C z v run)

theorem bounded_walk (v : Valid P) {ms : List ℕ} (run : walk rawStep P ms = some Q)
    (b : ℕ) (small : ∀ m ∈ ms, m ≤ b) :
    Checked C z Q (trace P (line P b) ms) ∧
      top C z Q (trace P (line P b) ms) ≤ top C z P (line P b) := by
  obtain ⟨h,l⟩ := walk_bounded C z v run b small
  exact ⟨validates L u J e h,l⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.validates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.every_walk
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.bounded_walk
