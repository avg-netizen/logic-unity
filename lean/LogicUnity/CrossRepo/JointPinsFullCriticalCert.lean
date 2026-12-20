import LogicUnity.CrossRepo.JointPinsFullCriticalClique
import LogicUnity.CrossRepo.RealizeAllWalks

/-!
# Both Qi certificates on any increasing subchart

The image-system proof uses only elementarity of the jump words
and Leveled. There is no measure in these statements.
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

variable {z} (L : Leveled)
include L

theorem image_cert (d : Logical (B:=B) z) (v : Valid P)
    (m : StrictMono x) (u : ∀ i, x i ∈ Set.range g) :
    ReflectionCertificates.Cert (imageSystem X).toSys P x := by
  refine ⟨fun _ _ a _ => m a,?_⟩
  intro r hr
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hr
  have w := v.rows i h
  have b : Marked (B:=B) z (P[i].1.map x) := by
    intro y e
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
    exact u k
  exact (fact_iff d L b _).mpr ⟨List.pairwise_map.mpr (w.increasing.imp fun a => m a),
    w.step_pos,by rw [List.length_map]; have := w.step_fits;omega⟩

theorem pins_cert (d : Joint (B:=B) z) (v : Valid P)
    (m : StrictMono x) (u : ∀ i, x i ∈ Set.range g) :
    ReflectionCertificates.CleanRows.Cert (JointPins.system X) P x := by
  choose f e using u
  have t : StrictMono f := fun i j a => (strict B z).lt_iff_lt.mp (by rw [e,e];exact m a)
  apply cert_of_rows _ v
  refine ⟨m,fun n I K a b c => ?_⟩
  exact ((chart d L).2 n (f ∘ I) (f ∘ K) (fun i j h k => t (a _ _ h k))
    (fun i j h k => t (b _ _ h k)) (fun i h => t.monotone (c i h))).congr
      (fun _ _ => e _) (fun _ _ => e _)

theorem rank (d : Logical (B:=B) z) (v : Valid P) : RawMacroLeaves.Ranked P :=
  ranked_of_imageCert (imageSystem X) v
    (image_cert L d v (strict B z) (fun i => ⟨i,rfl⟩))

theorem named (J : Laver B C) (T : Deck) (i : ℕ) :
    (RealizeQiTrace.interpret C z T).1 i ∈ Set.range g :=
  ⟨_,(RealizeQiUniversality.critical L z J (T.1 i)).symm⟩

theorem both (d : Logical (B:=B) z) (u : Joint (B:=B) z) (J : Laver B C)
    (h : Realized C z P T) :
    let a := (RealizeQiTrace.interpret C z T).1
    ReflectionCertificates.CleanRows.Cert (JointPins.system X) P a ∧
      ReflectionCertificates.Cert (imageSystem X).toSys P a :=
  ⟨pins_cert L u h.valid h.mono (named L J T),image_cert L d h.valid h.mono (named L J T)⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.image_cert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.pins_cert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.rank
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.named
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.both
