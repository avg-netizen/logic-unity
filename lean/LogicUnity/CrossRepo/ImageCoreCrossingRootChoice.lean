import LogicUnity.CrossRepo.ImageCoreCrossingRoofCells
import LogicUnity.CrossRepo.ImageCoreCrossingPoint

/-!
# Exact parameter extension and the alternatives at its first failure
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

theorem signed_step_iff_limit :
    Covers (stepUp reg a) S ↔ ∃ U, SignedLimit a S U ∧ SendsTo U a a := by
  constructor
  · intro s
    obtain ⟨U,v⟩ := signedLimit_iff.mp s
    exact ⟨_,fun F => (v F).mono fun _ k => ⟨copy_lower_parameter k.1
      (cov_step reg a).1.le,k.2⟩,v.fix_before reg (cov_step reg a).1⟩
  rintro ⟨U,v,t⟩ F
  obtain ⟨f,⟨j,k⟩,e⟩ := ((v F).and t).exists
  refine ⟨f,⟨j.1,?_,j.2.2⟩,k⟩
  intro x i p
  rcases lt_trichotomy x a with h|rfl|h
  · exact j.2.1 _ i h
  · exact e
  exact ((cov_step reg _).2 h p).elim

theorem signed_step_iff_gap :
    Covers (stepUp reg a) S ↔
      ∃ U, SignedLimit a S U ∧ pullBound reg U a = a ∧ a < pullBound reg U (stepUp reg a) := by
  rw [signed_step_iff_limit reg]
  constructor
  · rintro ⟨U,v,e⟩
    obtain ⟨_,j,_,l⟩ := (Eventually.and e (v {a})).exists
    have k := j.symm.trans_lt (l a (Finset.mem_singleton_self _))
    refine ⟨_,v,le_antisymm ?_ ?_,(v.pull_test reg k).mpr
      (e.mono fun _ t => t.trans_lt (cov_step reg _).1)⟩
    · by_contra! p
      obtain ⟨_,h,n⟩ := (Eventually.and e (pullBound_low reg p)).exists
      exact n.ne h
    by_contra! p
    obtain ⟨_,h,n⟩ := (Eventually.and (v.fix_before reg p)
      (v.pull_high reg (p.trans k) le_rfl)).exists
    exact p.not_ge (n.trans_eq h)
  rintro ⟨U,v,j,h⟩
  refine ⟨_,v,?_⟩
  have k := h.trans_le (pullBound_le reg _ _)
  exact ((v.pull_high reg (j.trans_lt k) j.le).and (pullBound_low reg h)).mono
    fun _ t => (le_of_not_gt fun m => (cov_step reg _).2 m t.2).antisymm t.1

theorem SignedLimit.root_le (v : SignedLimit a S U) :
    a ≤ pullBound reg U a := by
  by_contra! l
  obtain ⟨_,e,_,k⟩ := (Eventually.and (v.fix_before reg l) (v {pullBound reg U a})).exists
  have low := e.symm.trans_lt (k _ (Finset.mem_singleton_self _))
  obtain ⟨_,h,n⟩ := (Eventually.and (v.fix_before reg l) (v.pull_high reg low le_rfl)).exists
  exact l.not_ge (n.trans_eq h)

theorem SignedLimit.root_floor (v : SignedLimit a S U) :
    a ≤ imageRoof reg U a := by
  by_contra! t
  let y := imageRoof reg U a
  obtain ⟨_,m,l,k,_⟩ := ((v.roof_low reg a).and
    (Eventually.and (v.fix_before reg t) (v {a,y}))).exists
  exact m.not_ge (l.symm.le.trans (k.1 _ (by simp [y]) _ (by simp) t).le)

theorem SignedLimit.root_cases (v : SignedLimit a S U) (k : a < S) :
    (imageRoof reg U a = a ∧ a < pullBound reg U a) ∨
    (a < imageRoof reg U a ∧ pullBound reg U a = a) := by
  rcases (v.root_floor reg).eq_or_lt with e|e
  · exact Or.inl ⟨e.symm,(v.adjoint reg k).mp e.ge⟩
  exact Or.inr ⟨e,((v.root_le reg).eq_of_not_lt fun t =>
    e.not_ge ((v.adjoint reg k).mpr t)).symm⟩

theorem SignedLimit.cut_up (v : SignedLimit a S U) (k : a < S) (c : Cut a) :
    a < imageRoof reg U a ∧ pullBound reg U a = a := by
  refine (v.root_cases reg k).resolve_left fun h => ?_
  have j : CoreI a := by
    apply (c.signed_iff reg).mpr
    intro F
    obtain ⟨_,⟨m,_⟩,t⟩ := ((v F).and (pullBound_low reg h.2)).exists
    exact ⟨_,m,t⟩
  exact k.not_ge ((stageOneI_le_leastCoreI reg).trans
    ((leastCoreI_spec reg).2.2.2.2 _ j))

theorem SignedLimit.root_gap (v : SignedLimit a S U)
    (n : ¬Covers (stepUp reg a) S) (k : a < S) (h : a < imageRoof reg U a) :
    stepUp reg a < imageRoof reg U a := by
  have u := ((v.root_cases reg k).resolve_left (fun e => h.ne' e.1)).2
  exact lt_of_not_ge fun t =>
    n ((signed_step_iff_gap reg).mpr ⟨_,v,u,(v.adjoint reg k).mp t⟩)

#print axioms signed_step_iff_limit
#print axioms signed_step_iff_gap
#print axioms SignedLimit.root_le
#print axioms SignedLimit.root_floor
#print axioms SignedLimit.root_cases
#print axioms SignedLimit.cut_up
#print axioms SignedLimit.root_gap

end LogicUnity.CrossRepo.ImageCoreCofinalLift
