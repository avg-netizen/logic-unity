import LogicUnity.CrossRepo.DotIClosurePositiveRepairClassIIIUnbounded
import LogicUnity.CrossRepo.CodexSignedILastPrefixWidth

namespace LogicUnity.CrossRepo.CodexIClosureFailure

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open ImageCoreStoppedComponentsAndJumpRoot
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreJumpLowCutAndStoppedRoom
open CodexSignedILastRank Ordinal ImageCoreOrdinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω) {a b d p : Ω}
local notation "S" => stageOneI reg

/-- The target y may change with the width. No single all-width
edge is needed, even for the count of actual pin ancestors. -/
theorem cost (pc : PosCoreI p) (many : ∀ n, ∃ y, Width reg (n+1) p y) :
    (∀ d, d < p → ∀ c : PosCoreI d, index d c + zetaZero.{u} ≤ index p pc) ∧
    zetaZero.{u} ≤ depth p := by
  have bound (i : ℕ) :
      epsEnum^[i] (1 : Ordinal.{u}) ≤ ω ^ (epsEnum^[i] (1 : Ordinal.{u})) :=
    (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).strictMono.id_le _
  constructor
  · intro d dp c
    by_contra! small
    obtain ⟨β,l,t⟩ := (Ordinal.isNormal_add_right (index d c)).lt_iff_exists_lt
      isSuccLimit_zetaZero |>.mp small
    obtain ⟨i,j⟩ := lt_zetaZero_iff.mp l
    obtain ⟨y,w⟩ := many i
    have h := CodexSignedILastCount.positive reg c pc dp
      (ImageCoreOrdinal.Width.depth_iter_eps reg w)
    exact t.not_ge (((Ordinal.isNormal_add_right _).monotone (j.le.trans (bound i))).trans h)
  by_contra! small
  obtain ⟨i,j⟩ := lt_zetaZero_iff.mp small
  obtain ⟨y,w⟩ := many i
  obtain ⟨_,v⟩ := many 0
  obtain ⟨r,_,_,e⟩ := v.incoming ∅ (by simp)
  exact j.not_ge ((bound i).trans (CodexSignedILastCount.ancestors reg
    (ImageCoreOrdinal.Width.depth_iter_eps reg w) e.pin))

/-- In class III, either the failed positive successor starts at a
positive point, or the intervening head has at least ζ₀ actual pin
ancestors and at least ζ₀ positive predecessors above any earlier core. -/
theorem classIII (bad : ¬PosCoreI S) :
    ∃ a b, LastCut a S ∧ a ≤ b ∧ b < S ∧ PosCovers b S ∧ ¬PosCovers (stepUp reg b) S ∧
      (PosCoreI b ∨ ∃ p, a < p ∧ p < b ∧ ∃ pc : PosCoreI p,
        (∀ n, ∃ y, Width reg (n+1) p y) ∧
        (∀ d, d < p → ∀ c : PosCoreI d, index d c + zetaZero.{u} ≤ index p pc) ∧
        zetaZero.{u} ≤ depth p) := by
  obtain ⟨a,b,s,ab,bs,t,n,h⟩ :=
    DotIClosurePositiveRepair.classIII_core_failure_or_unbounded_between reg bad
  refine ⟨a,b,s,ab,bs,t,n,h.imp_right ?_⟩
  rintro ⟨p,ap,pb,pc,m⟩
  exact ⟨p,ap,pb,pc,m,cost reg pc m⟩

#print axioms cost
#print axioms classIII
end LogicUnity.CrossRepo.CodexIClosureFailure
