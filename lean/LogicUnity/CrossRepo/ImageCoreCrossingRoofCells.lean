import LogicUnity.CrossRepo.ImageCoreCrossingImageRoof

/-!
# Exact rigidity, adjacent inverse boundaries and common roofs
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

theorem SignedLimit.fix_before (v : SignedLimit a S U) (k : x < a) : SendsTo U x x :=
  (v {x}).mono fun _ h => h.1.2.1 _ (Finset.mem_singleton_self _) k

theorem SignedLimit.pull_rigid (v : SignedLimit a S U) (h : RigidOver a x) :
    pullBound reg U x = x ∧ pullBound reg U (stepUp reg x) = stepUp reg x := by
  obtain ⟨_,e,_,l⟩ := (Eventually.and (v.rigid h) (v {x})).exists
  have xs := e.symm.trans_lt (l x (Finset.mem_singleton_self _))
  have u : pullBound reg U x ≤ x := le_of_not_gt fun k =>
    let ⟨_,j,m⟩ := (Eventually.and (v.rigid h) (pullBound_low reg k)).exists
    m.ne j
  have p : x < pullBound reg U (stepUp reg x) :=
    (v.adjoint reg xs).mp (v.roof_rigid reg h).le
  constructor
  · apply u.eq_of_not_lt
    intro k
    obtain ⟨f,g,i,m,_⟩ := ((v.pull_high reg (k.trans xs) le_rfl).and
      (Eventually.and (v.rigid h) (v {x,pullBound reg U x}))).exists
    exact g.not_gt ((m.1 _ (by simp) _ (by simp) k).trans_eq i)
  apply le_antisymm _ (le_of_not_gt ((cov_step reg _).2 p))
  by_contra! k
  obtain ⟨f,t,i,m,_⟩ := ((pullBound_low reg k).and
    (Eventually.and (v.rigid h) (v {x,stepUp reg x}))).exists
  exact (cov_step reg x).2 (i.symm.trans_lt (m.1 _ (by simp) _ (by simp) (cov_step reg _).1)) t

/-- For free signed witnesses, the jumps across individual points
are exactly the rigid coordinates. Each jump is the identity there. -/
theorem FreeSignedLimit.jump_iff (v : FreeSignedLimit a S U) :
    pullBound reg U x < pullBound reg U (stepUp reg x) ↔ RigidOver a x := by
  refine ⟨fun k => ?_,fun r => by
    rw [(v.1.pull_rigid reg r).1,(v.1.pull_rigid reg r).2]
    exact (cov_step reg _).1⟩
  let y := pullBound reg U x
  have e : SendsTo U y x :=
    ((v.1.pull_high reg (k.trans_le (pullBound_le reg _ _)) le_rfl).and
      (pullBound_low reg k)).mono fun _ l =>
        (le_of_not_gt (fun m => (cov_step reg x).2 m l.2)).antisymm l.1
  have h : RigidOver a y := by
    by_contra! t
    obtain ⟨_,j,i⟩ := (Eventually.and e (v.2 _ t x)).exists
    exact i j
  obtain ⟨_,j,i⟩ := (Eventually.and e (v.1.rigid h)).exists
  exact (i.symm.trans j) ▸ h

theorem FreeSignedLimit.flat_iff (v : FreeSignedLimit a S U) :
    pullBound reg U x = pullBound reg U (stepUp reg x) ↔ ¬RigidOver a x := by
  rw [← v.jump_iff reg]
  exact ⟨fun e => e.not_lt,(pullBound_monotone reg U (cov_step reg x).1.le).eq_of_not_lt⟩

theorem MinimalSigned.next_fixed (v : MinimalSigned a S U) (xs : x < S) :
    x < pullBound reg U (imageRoof reg U x) ∧
      imageRoof reg U x ≤ pullBound reg U (imageRoof reg U x) ∧
      ∀ y, x < y → pullBound reg U y = y → pullBound reg U (imageRoof reg U x) ≤ y := by
  have k := (v.free.1.adjoint reg xs).mp (le_refl (imageRoof reg U x))
  refine ⟨k,(v.free.1.adjoint reg xs).mpr (k.trans_eq (v.proj reg _).symm),fun y l j => ?_⟩
  exact (pullBound_monotone reg U ((v.free.1.adjoint reg xs).mpr (l.trans_eq j.symm))).trans_eq j

theorem SignedLimit.same_roof (v : SignedLimit a S U) (k : x ≤ y)
    (l : y < pullBound reg U (imageRoof reg U x)) : imageRoof reg U y = imageRoof reg U x :=
  ((v.adjoint reg (l.trans_le (pullBound_le reg _ _))).mpr l).antisymm (v.roof_mono reg k)

#print axioms SignedLimit.fix_before
#print axioms SignedLimit.pull_rigid
#print axioms FreeSignedLimit.jump_iff
#print axioms FreeSignedLimit.flat_iff
#print axioms MinimalSigned.next_fixed
#print axioms SignedLimit.same_roof

end LogicUnity.CrossRepo.ImageCoreCofinalLift
