import LogicUnity.CrossRepo.ImageCoreCrossingSignedBounds

/-!
# Point images and the left adjoint to the inverse boundary map
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open Filter
variable {U V : Ultrafilter (Ω → Ω)}

/-- Least strict bound on the images of x, clipped at the stage. -/
noncomputable def imageRoof (U : Ultrafilter (Ω → Ω)) (x : Ω) :=
  wellFounded_lt.min {q : Ω | S ≤ q ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, f x < q} ⟨S,Or.inl le_rfl⟩

theorem imageRoof_le (U : Ultrafilter (Ω → Ω)) (x : Ω) : imageRoof reg U x ≤ S :=
  wellFounded_lt.min_le (s:={q : Ω | S ≤ q ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, f x < q}) (Or.inl le_rfl)

theorem SignedLimit.roof_low (v : SignedLimit a S U) (x : Ω) :
    ∀ᶠ f in U.toFilter, f x < imageRoof reg U x := by
  have e : S ≤ imageRoof reg U x ∨ ∀ᶠ f in U.toFilter, f x < imageRoof reg U x :=
    wellFounded_lt.min_mem {q : Ω | S ≤ q ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, f x < q} ⟨S,Or.inl le_rfl⟩
  exact e.elim (fun l => (v {x}).mono (fun _ k => (k.2 _ (Finset.mem_singleton_self _)).trans_le l)) id

theorem imageRoof_high (k : t < imageRoof reg U x) : ∀ᶠ f in U.toFilter, t ≤ f x := by
  rcases U.em (fun f => f x < t) with h|h
  · exact (k.not_ge (wellFounded_lt.min_le (s:={q : Ω | S ≤ q ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, f x < q})
      (Or.inr h))).elim
  exact h.mono fun _ n => le_of_not_gt n

theorem SignedLimit.roof_iff (v : SignedLimit a S U) :
    imageRoof reg U x ≤ q ↔ ∀ᶠ f in U.toFilter, f x < q := by
  refine ⟨fun k => (v.roof_low reg x).mono fun _ l => l.trans_le k,?_⟩
  intro e
  exact wellFounded_lt.min_le (s:={q : Ω | S ≤ q ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, f x < q}) (Or.inr e)

theorem SignedLimit.adjoint (v : SignedLimit a S U) (xs : x < S) :
    imageRoof reg U x ≤ q ↔ x < pullBound reg U q :=
  (v.roof_iff reg).trans (v.pull_test reg xs).symm

theorem SignedLimit.roof_mono (v : SignedLimit a S U) : Monotone (imageRoof reg U) := by
  intro x y t
  rcases t.eq_or_lt with rfl|l
  · exact le_rfl
  exact (v.roof_iff reg).mpr (((v {x,y}).and (v.roof_low reg y)).mono fun _ k =>
    (k.1.1.1 _ (by simp) _ (by simp) l).trans k.2)

theorem SignedLimit.roof_rigid (v : SignedLimit a S U) (r : RigidOver a x) :
    imageRoof reg U x = stepUp reg x := by
  obtain ⟨_,e,k⟩ := (Eventually.and (v.rigid r) (v.roof_low reg x)).exists
  have l := e.symm.trans_lt k
  exact ((v.roof_iff reg).mpr ((v.rigid r).mono fun _ t => t.trans_lt (cov_step reg x).1)).antisymm
    (le_of_not_gt fun h => (cov_step reg x).2 l h)

theorem FreeSignedLimit.roof_limit (v : FreeSignedLimit a S U) (r : ¬RigidOver a x)
    (y : Ω) : ¬ y ⋖ imageRoof reg U x := by
  intro z
  obtain ⟨f,h,m,l⟩ := ((imageRoof_high reg z.1).and ((v.1.roof_low reg x).and (v.2 x r y))).exists
  exact z.2 (h.lt_of_ne (Ne.symm l)) m

theorem FreeSignedLimit.roof_tail (v : FreeSignedLimit a S U) (r : ¬RigidOver a x)
    (k : t < imageRoof reg U x) : ∀ᶠ f in U.toFilter, t < f x :=
  ((imageRoof_high reg k).and (v.2 x r t)).mono fun _ j => j.1.lt_of_ne (Ne.symm j.2)

#print axioms imageRoof_le
#print axioms SignedLimit.roof_low
#print axioms imageRoof_high
#print axioms SignedLimit.roof_iff
#print axioms SignedLimit.adjoint
#print axioms SignedLimit.roof_mono
#print axioms SignedLimit.roof_rigid
#print axioms FreeSignedLimit.roof_limit
#print axioms FreeSignedLimit.roof_tail

end LogicUnity.CrossRepo.ImageCoreCofinalLift
