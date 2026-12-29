import LogicUnity.CrossRepo.CodexIClosureIteration
import LogicUnity.CrossRepo.CodexIClosureWide
import LogicUnity.CrossRepo.CodexIClosureFailure
import LogicUnity.CrossRepo.CodexIClosureGate
import LogicUnity.CrossRepo.ImageCoreCofinalLiftNoContactSupply

/-! # Signed I closure, necessary conditions for failure

The cases below are necessary alternatives. None asserts the existence
of a model of failure. The imports include the independent gate transfer
and class III bound for downstream use. -/
namespace LogicUnity.CrossRepo.CodexIClosure


open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

open ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
open GeminiClosureIPosCoreLastCut
open CodexSignedILastRank
open Ordinal ImageCoreOrdinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω}
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => stageJump reg

open CodexIClosureIteration
open CodexIClosureMatrix (spanType)

def Early : Prop :=
  ∃ q, q < J ∧ ∃ pc : PosCoreI q, (∃ y, Wide reg q y) ∧ zetaZero.{u} ≤ depth q ∧
    ∀ d, d < q → ∀ dc : PosCoreI d, index d dc + zetaZero.{u} ≤ index q pc

def Late : Prop :=
  ∃ p, J < p ∧ p < S ∧
    (∀ d < p, ω ^ (zetaZero.{u} + spanType reg d p S) ≤ depth p) ∧
    ∀ x < p, ∀ q < S, ∃ r t, x < r ∧ J < r ∧ r < p ∧ q < t ∧ t < S ∧
      Cut t ∧ UnitLoss reg J t ∧ Fact [r,p,t] 1 ∧ Wide reg r p

def ContactBelow (a : Ω) : Prop :=
  Contact a ∧ ∀ t < a, ∃ x y, t < x ∧ x < a ∧ Fact [x,y,a] 1 ∧
    Wide reg x y ∧ zetaZero.{u} ≤ depth x

def Immediate (a : Ω) : Prop :=
  J = stepUp reg a ∧ ¬Covers (stepUp reg a) S ∧
    (PosCoreI S → Pin a S ∧ S = posNext (stepUp reg a))

def LimitSquare (a : Ω) : Prop :=
  ∃ p, a < p ∧ p < J ∧ PosCoreI p ∧ Pin a p ∧
    StrictMono (point reg a) ∧
    (∀ n, PosCoreI (point reg a n) ∧ point reg a n < p) ∧
    (∀ x < p, ∃ n, x < point reg a n) ∧
    Fact [p,run reg p 1,run reg p 2,run reg p 3,run reg p 4] 2

theorem obstructions (bad : S < K) :
    (CutLimit S ∧ (Early reg ∨ Late reg)) ∨
    ∃ a, LastCut a S ∧ (ContactBelow reg a ∨ Immediate reg a ∨ LimitSquare reg a) := by
  rcases cut_limit_or_last reg S (botI_lt_stageOneI reg) with c|⟨a,s⟩
  · have h := mt (c.signed_stage reg).mpr bad.ne
    push Not at h
    obtain ⟨p,ps,esc⟩ := h
    refine .inl ⟨c,?_⟩
    rcases le_or_gt p J with jp|jp
    · obtain ⟨q,_,qp,pc,t⟩ := CodexIClosureWide.cost reg c ps esc jp
        (cut_of_stopped (stopped_botI reg)) (botI_le reg _)
      exact .inl ⟨q,posCoreI_lt_stageJump reg (qp.trans_lt ps) pc,pc,t⟩
    exact .inr ⟨p,jp,ps,(CodexIClosureMatrix.late reg esc).2,
      fun _ xp _ qs => CodexIClosureMatrix.reflects reg c esc jp xp qs⟩
  refine .inr ⟨a,s,?_⟩
  by_cases con : Contact a
  · refine .inl ⟨con,?_⟩
    intro t ta
    obtain ⟨x,y,h,w,l,_⟩ := con.wide reg (F:={t}) (by simpa using ta)
    obtain ⟨_,_,_,e⟩ := (w 1).incoming ∅ (by simp)
    refine ⟨x,y,l _ (Finset.mem_singleton_self _),
      (triple_shape h).1.trans (triple_shape h).2,h,w,?_⟩
    have k := CodexSignedILastCount.ancestors reg (Wide.depth_zetaZero reg w) e.pin
    rwa [opow_zetaZero] at k
  by_cases later : posNext (stepUp reg a) < S
  · exact .inr (.inr (firstLimit reg s con bad later))
  refine .inr (.inl (CodexIClosureSparse.firstJump reg s con ?_ bad))
  intro p ap ps pc
  rcases ap.eq_or_lt with e|e
  · exact e ▸ (Cut.first s.cut).sparse
  have ct := CodexSignedILastSuccStage.counted reg (GeminiClosureIPosStages.Iio_countable_of_le_stageOneI reg s.lt.le)
  exact (later (((posNext_spec reg ct).2.2.1 p
    (posCovers_mono_left (le_of_not_gt ((cov_step reg a).2 e)) pc)).trans_lt ps)).elim

/-- A single statement with no hypothesis selecting a jump class
or deciding whether there is a last cut. -/
theorem closed (limit : CutLimit S → ¬Early reg ∧ ¬Late reg)
    (last : ∀ a, LastCut a S → ¬ContactBelow reg a ∧ ¬Immediate reg a ∧ ¬LimitSquare reg a) :
    S = K := by
  by_contra h
  rcases obstructions reg ((stageOneI_le_leastCoreI reg).lt_of_ne h) with ⟨c,m⟩|⟨a,s,m⟩
  · exact m.elim (limit c).1 (limit c).2
  exact m.elim (last a s).1 (fun e => e.elim (last a s).2.1 (last a s).2.2)

#print axioms obstructions
#print axioms closed
end LogicUnity.CrossRepo.CodexIClosure

