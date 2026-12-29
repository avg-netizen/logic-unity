import LogicUnity.CrossRepo.CodexIClosureResult
import LogicUnity.CrossRepo.CodexSignedILastActive
import LogicUnity.CrossRepo.ImageCorePosCollapse

/-! # The first limit above the last cut
The initial point and its iterated positive successors are determined
without reference to the signed copies or the jump. -/
namespace LogicUnity.CrossRepo.CodexIClosureIteration

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreJumpLowCutAndStoppedRoom ImageCoreSignedRestart
open GeminiClosureIPosCoreLastCut CodexSignedILastLate
open CodexSignedILastQuiet CodexSignedILastChamber CodexSignedILastRooted
open CodexSignedILastBuild CodexSignedILastRegion CodexSignedILastGate
open CodexSignedILastMarked CodexSignedILastCompact
open RoadClosureIHead CodexSignedILastStep CodexSignedILastSparse
open CodexSignedILastReflect CodexSignedILastRoot CodexSignedILastBound
open Filter

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω) {a b d e p q r x y z : Ω} {U : Ultrafilter (Ω → Ω)}
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg


open CodexIClosureSparse

noncomputable def point (a : Ω) (n : ℕ) :=
  (fun x => posNext (stepUp reg x))^[n] a

theorem step (a : Ω) (n : ℕ) :
    point reg a (n+1) = posNext (stepUp reg (point reg a n)) :=
  Function.iterate_succ_apply' _ _ _

/-- When the jump is not immediate, failure requires a specific
square at the supremum of the first ω positive successor stages.
All these stages, including the supremum, precede the jump. -/
theorem firstLimit (s : LastCut a S) (no : ¬Contact a) (bad : S < K)
    (later : posNext (stepUp reg a) < S) :
    ∃ p, a < p ∧ p < stageJump reg ∧ PosCoreI p ∧ Pin a p ∧
      StrictMono (point reg a) ∧
      (∀ n, PosCoreI (point reg a n) ∧ point reg a n < p) ∧
      (∀ x < p, ∃ n, x < point reg a n) ∧
      Fact [p,run reg p 1,run reg p 2,run reg p 3,run reg p 4] 2 := by
  obtain ⟨p,ap,ps,pc,pin,iso,cof,sq⟩ := (obstruction reg s no bad).resolve_left (by
    rintro ⟨j,_,_⟩
    exact later.not_ge (j ▸ stageOneI_le_posNext_stageJump reg))
  have each (n) : a ≤ point reg a n ∧ PosCoreI (point reg a n) ∧ point reg a n < p := by
    induction n with
    | zero => exact ⟨le_rfl,s.positive reg,ap⟩
    | succ n ih =>
      obtain ⟨av,c,vp⟩ := ih
      have ct := countable_below reg (vp.trans ps)
      have spec := posNext_spec reg (CodexSignedILastSuccStage.counted reg ct)
      obtain ⟨r,l,rp,rc⟩ := cof _ vp
      rw [step]
      refine ⟨av.trans ((cov_step reg _).1.le.trans spec.1),
        CodexSignedILastSuccStage.afterIsolated reg s.cut ct av c
          (fun _ j h => iso _ j (h.trans_lt vp)),?_⟩
      exact (spec.2.2.1 r (posCovers_mono_left
        (le_of_not_gt ((cov_step reg _).2 l)) rc)).trans_lt rp
  have inc (n) : point reg a n < point reg a (n+1) := by
    rw [step]
    exact (cov_step reg _).1.trans_le (posNext_spec reg
      (CodexSignedILastSuccStage.counted reg (countable_below reg
        ((each n).2.2.trans ps)))).1
  refine ⟨p,ap,posCoreI_lt_stageJump reg ps pc,pc,pin,strictMono_nat_of_lt_succ inc,
    fun n => (each n).2,?_,sq⟩
  intro x xp
  by_contra! small
  let A := {y | ∀ n, point reg a n ≤ y}
  have ne : A.Nonempty := ⟨x,small⟩
  let y := wellFounded_lt.min A ne
  have upper : ∀ n, point reg a n ≤ y := wellFounded_lt.min_mem A ne
  have yp : y < p := (wellFounded_lt.min_le (show x ∈ A from small)).trans_lt xp
  have ay : a < y := (inc 0).trans_le (upper 1)
  have many (z) (zy : z < y) : ∃ r, z < r ∧ r < y ∧ PosCoreI r := by
    have m : ¬∀ n, point reg a n ≤ z := fun h => wellFounded_lt.not_lt_min A
      (show z ∈ A from h) zy
    push Not at m
    obtain ⟨n,k⟩ := m
    exact ⟨_,k,(inc n).trans_le (upper _),(each n).2.1⟩
  have yc : PosCoreI y := by
    apply ImageCorePosCollapse.posCore_of_cofinal ⟨a,s.positive reg,ay.le⟩
    intro z zy
    obtain ⟨r,l,m,c⟩ := many z zy
    exact ⟨r,c,l,m.le⟩
  have ys := yp.trans ps
  have mark := markedBelow reg s (fun _ i j => iso _ i (j.trans yp))
    ay ys.le yc (fun k => ay.not_ge (s.greatest _ k ys))
  exact ((CodexSignedILastBases.active_iff reg s no mark yc).mpr many) (iso _ ay.le yp yc)

/-- A finite number of positive successor stages suffices, with no
hypotheses on the positive cores, on gates or on S itself. -/
theorem finite (s : LastCut a S) (no : ¬Contact a)
    (later : posNext (stepUp reg a) < S)
    (hit : ∃ n, stageJump reg ≤ point reg a n) : S = K := by
  by_contra h
  obtain ⟨_,_,l,_,_,_,each,_⟩ := firstLimit reg s no
    ((stageOneI_le_leastCoreI reg).lt_of_ne h) later
  obtain ⟨n,j⟩ := hit
  exact l.not_ge (j.trans (each n).2.le)

#print axioms firstLimit
#print axioms finite
end LogicUnity.CrossRepo.CodexIClosureIteration

