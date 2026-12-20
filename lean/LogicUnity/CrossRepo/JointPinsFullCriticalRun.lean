import LogicUnity.CrossRepo.JointPinsFullCriticalOutside

/-!
# Every walk, in the given model and the ambient iterate

The external response formula applies to each request made up of
members of the model. Extensions of the word past that domain are
immaterial.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s₀" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)

open RealizeRestriction (TotalMap peel eventual_id skip Record rename)
variable {B : EmbeddingAlgebra.{u,w} A} {C : ComposeLaws B} {z : B.A}
variable {x y : A} {b c : B.A} {F : Finset ℕ} {σ : ℕ → ℕ}
variable (v : Pattern H A B z)
local notation "orb" => kappa B z
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder ReflectionCompletion
open RealizePair (Answered)
open RealizeQiTrace (Deck Realized trace source line)
open RealizeQiProcess (rowCode)
open Critical (Checked)
variable {P Q : Pat} {T : RealizeQiTrace.Deck}
namespace Pattern
include v

variable (J : Laver B C)
include J

theorem checked (h : Realized C z P T) : Checked C z P T :=
  Critical.validates (leveled_of_F v.forces) v.joint J (fun _ => v.elem _) h

theorem ambient_reply (h : Realized C z P T) (i : n < P.length) (s : suitable P[n].1 = true)
    {R : IterUlt M → IterUlt M}
    (acts : ∀ x : A, R x.val = (B.act (eval C z (rowCode T n)) x).val)
    {us : List (IterUlt M)} (sub : ∀ x ∈ us, x ∈ A)
    (req : ReqAt (P[n].1.map (Subtype.val ∘ (RealizeQiTrace.interpret C z T).1)) P[n].2 us) :
    Answered R ((RealizeQiTrace.interpret C z T).1 (n+2)).val
      (P[n].1.map (Subtype.val ∘ (RealizeQiTrace.interpret C z T).1)) P[n].2 us := by
  rw [←List.map_map] at req ⊢
  exact v.ambient_answer acts sub req ((v.checked J h).2.2.2 n i s)

theorem run (a : Valid P) {ms : List ℕ} (r : walk rawStep P ms = some Q) :
    let T := trace P (source P) ms
    let θ := Subtype.val ∘ (RealizeQiTrace.interpret C z T).1
    Checked C z Q T ∧
    ReflectionCertificates.CleanRows.Cert (JointPins.system I) Q θ ∧
    ReflectionCertificates.Cert (imageSystem I).toSys Q θ ∧
    ∀ (n : ℕ) (i : n < Q.length), suitable Q[n].1 = true →
      ∀ (R : IterUlt M → IterUlt M), (∀ x : A, R x.val = (B.act (eval C z (rowCode T n)) x).val) →
        ∀ us, (∀ y ∈ us, y ∈ A) → ReqAt (Q[n].1.map θ) Q[n].2 us →
        Answered R (θ (n+2)) (Q[n].1.map θ) Q[n].2 us := by
  have h := RealizeQiTrace.walk_all C z a r
  obtain ⟨f,g⟩ := v.ambient_cert J h
  exact ⟨v.checked J h,f,g,fun _ i t _ u _ b q => v.ambient_reply J h i t u b q⟩


end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.checked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.ambient_reply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.run
