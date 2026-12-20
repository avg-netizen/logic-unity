import LogicUnity.CrossRepo.JointPinsFullCriticalWalk
import LogicUnity.CrossRepo.JointPinsFullInclusion
import LogicUnity.CrossRepo.JointPinsApplicationAnswers

/-!
# The actual certificates also hold in the original iterate

On the prescribed domain every answer is the restriction of any
total extension of the same acted word. No assertion about the
extension away from the domain is required.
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

theorem joint : Critical.Joint (B:=B) z := by
  intro i j l
  rw [←Critical.cut z l]
  exact v.pins _

theorem logical : Critical.Logical (B:=B) z := fun _ _ _ => v.elem _
theorem signed_words : Critical.Signed (B:=B) z := fun _ _ _ => v.signed _

theorem outside :
    JointPins.Full (Subtype.val ∘ gamma B z) := by
  have t := Critical.chart v.joint (leveled_of_F v.forces)
  exact ⟨v.carrier.incl.mono.comp t.1,fun n I₀ K a b e =>
    (v.carrier.pins _ _ _).mp (t.2 _ I₀ K a b e)⟩

omit v in
theorem subchart {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {r s : ℕ → α} (f : JointPins.Full s) (a : StrictMono r)
    (u : ∀ i, r i ∈ Set.range s) : JointPins.Full r := by
  choose k e using u
  have t : StrictMono k := fun i j b => f.1.lt_iff_lt.mp (by rw [e,e];exact a b)
  refine ⟨a,fun n I₀ K b c l => ?_⟩
  exact (f.2 n (k ∘ I₀) (k ∘ K) (fun i j h p => t (b _ _ h p))
    (fun i j h p => t (c _ _ h p)) (fun i h => t.monotone (l i h))).congr
      (fun _ _ => e _) (fun _ _ => e _)

theorem ambient_cert (J : Laver B C) (h : Realized C z P T) :
    let θ := Subtype.val ∘ (RealizeQiTrace.interpret C z T).1
    ReflectionCertificates.CleanRows.Cert (JointPins.system I) P θ ∧
    ReflectionCertificates.Cert (imageSystem I).toSys P θ := by
  have L := leveled_of_F v.forces
  have t := v.carrier.incl.mono.comp h.mono
  refine ⟨JointPins.cert_of_rows (subchart v.outside t ?_) h.valid,fun _ _ l _ => t l,?_⟩
  · intro i
    obtain ⟨k,e⟩ := Critical.named L J T i
    exact ⟨k,congrArg Subtype.val e⟩
  intro a b
  have f := (Critical.both L v.logical v.joint J h).2.rows a b
  rw [←List.map_map]
  exact (v.carrier.incl.facts _ _).mpr f

theorem ambient_answer {d : B.A} {R : IterUlt M → IterUlt M} {xs : List A}
    {us : List (IterUlt M)} {l : ℕ}
    (acts : ∀ x : A, R x.val = (B.act d x).val)
    (sub : ∀ x ∈ us, x ∈ A) (req : ReqAt (xs.map Subtype.val) l us)
    (answer : ∀ vs, ReqAt xs l vs → Answered (B.act d) x xs l vs) :
    Answered R x.val (xs.map Subtype.val) l us := by
  let vs := us.attach.map (fun a => (⟨a.val,sub _ a.prop⟩ : A))
  have low : vs.map Subtype.val = us := by simp [vs,Function.comp_def]
  have r : ReqAt xs l vs := (req_map v.carrier.incl.mono xs vs l).mp (by rwa [low])
  have h := (v.carrier.incl.complete x xs vs (vs.map (B.act d)) l).mpr (answer _ r)
  have e : (vs.map (B.act d)).map Subtype.val = us.map R := by
    rw [←low,List.map_map,List.map_map (l:=vs) (f:=Subtype.val) (g:=R)]
    exact List.map_congr_left fun y _ => (acts y).symm
  have len : vs.length = us.length := by rw [←List.length_map (f:=Subtype.val),low]
  rw [e,low,len] at h
  exact h


end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.logical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.signed_words
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.outside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.subchart
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.ambient_cert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.ambient_answer
