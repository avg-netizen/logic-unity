import LogicUnity.CrossRepo.ImageCoreCrossingPullBound

/-!
# The minimal inverse image map retracts the action of every signed limit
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

variable {U V : Ultrafilter (Ω → Ω)}

theorem MinimalSigned.proj (v : MinimalSigned a S U) (x : Ω) :
    pullBound reg U (pullBound reg U x) = pullBound reg U x := by
  have k := congrFun (v.free.1.pull_comp reg v.free.1) x
  rwa [v.idem,Function.comp_apply,eq_comm] at k

theorem MinimalSigned.back_bound (v : MinimalSigned a S U) (w : SignedLimit a S V) :
    ∃ W, SignedLimit a S W ∧
      ∀ x, pullBound reg W (pullBound reg U (pullBound reg V (pullBound reg U x))) =
        pullBound reg U x := by
  obtain ⟨W,t,r⟩ := v.back _ (v.free.1.comp w)
  refine ⟨_,t,fun x => ?_⟩
  have k := congrArg (fun X => pullBound reg X x) r
  simp only [t.pull_comp reg ((v.free.1.comp w).comp v.free.1),
    (v.free.1.comp w).pull_comp reg v.free.1,v.free.1.pull_comp reg w,Function.comp_apply] at k
  exact k

/-- A self-map of the retract with a left inverse is increasing.
The well order then forces it to be at least the identity. -/
theorem MinimalSigned.push (v : MinimalSigned a S U) (w : SignedLimit a S V)
    (q : pullBound reg U x = x) : x ≤ pullBound reg U (pullBound reg V x) := by
  obtain ⟨W,_,t⟩ := v.back_bound reg w
  let m := pullBound reg U ∘ pullBound reg V
  have k : Monotone m := (pullBound_monotone reg U).comp (pullBound_monotone reg V)
  have h (y) (j : pullBound reg U y = y) : pullBound reg W (m y) = y := by
    have a := t y
    rwa [j] at a
  change x ≤ m x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! l
    have r : pullBound reg U (m x) = m x := v.proj reg _
    have e := (ih _ l r).antisymm (k l.le)
    exact l.ne ((h _ r).symm.trans ((congrArg (pullBound reg W) e.symm).trans (h _ q)))

/-- A signed limit, inserted between two applications of the
minimal idempotent, changes no inverse boundary. -/
theorem MinimalSigned.sandwich (v : MinimalSigned a S U) (w : SignedLimit a S V) (x : Ω) :
    pullBound reg U (pullBound reg V (pullBound reg U x)) = pullBound reg U x := by
  obtain ⟨W,k,j⟩ := v.back_bound reg w
  have e := v.push reg k (v.proj reg (pullBound reg V (pullBound reg U x)))
  rw [j,v.proj] at e
  exact e.antisymm (v.push reg w (v.proj reg x))

theorem MinimalSigned.on_range (v : MinimalSigned a S U) (w : SignedLimit a S V)
    (q : pullBound reg U x = x) : pullBound reg U (pullBound reg V x) = x := by
  have h := v.sandwich reg w x
  rwa [q] at h

#print axioms MinimalSigned.proj
#print axioms MinimalSigned.back_bound
#print axioms MinimalSigned.push
#print axioms MinimalSigned.sandwich
#print axioms MinimalSigned.on_range

end LogicUnity.CrossRepo.ImageCoreCofinalLift
