import LogicUnity.CrossRepo.CodexIClosureMatrix
import LogicUnity.CrossRepo.CodexSignedILastPadPositive
import LogicUnity.CrossRepo.CodexSignedILastRooted
import LogicUnity.CrossRepo.CodexSignedILastFarCore

namespace LogicUnity.CrossRepo.CodexIClosureWide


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


open CodexIClosureMatrix

/-- At the first limit above a positive core the only possible
incoming heads are at or below that core. This permits finite
crossing lengths of any size. -/
theorem afterOmega (ca : Cut a) (ad : a ≤ d) (dc : PosCoreI d)
    (ct : (Set.Iio (crest reg d)).Countable)
    (thin : ∀ q, a < q → q ≤ d → PosCoreI q → ∀ y, ¬Wide reg q y) :
    PosCoreI (posNext (crest reg d)) := by
  have lt := lt_crest reg d
  have limit (q) (qd : d < q) (l : q < crest reg d) : ∃ t, t ⋖ q := by
    obtain ⟨n,h⟩ := before_crest l
    exact run_limit reg qd h
  have sp : Sparse (crest reg d) := by
    refine ⟨{d},by simpa using lt,?_⟩
    intro q l k z tr
    obtain ⟨t,u⟩ := limit q (k _ (Finset.mem_singleton_self _)) l
    exact no_triple_succ u _ _ tr
  refine CodexSignedILastPadPositive.positive reg ct
    ⟨ca,sp,ad.trans_lt lt,crest_limit reg d,?_⟩
  intro q aq l r y z _ tr
  have qd : q ≤ d := by
    by_contra! k
    obtain ⟨t,u⟩ := limit q k l
    exact no_triple_succ u _ _ tr
  by_contra! high
  have w := Wide.some reg tr high
  rcases aq.eq_or_lt with e|e
  · exact w.not_sparse (e ▸ (Cut.first ca).sparse)
  exact thin _ e qd (core_of_reach (r.trim qd lt.le) dc) y w

/-- A single all-width edge, even when the escaping head is a noncore.
The cut a can be chosen arbitrarily below the escaping head. -/
theorem earlyWide (c : CutLimit S) (ps : p < S) (esc : EscapeAt S p) (pj : p ≤ J)
    (ca : Cut a) (ap : a ≤ p) :
    ∃ q, a < q ∧ q ≤ p ∧ PosCoreI q ∧ ∃ y, Wide reg q y := by
  obtain ⟨b,ab,bp,bc,_⟩ := early reg c ps esc pj ca ap
  obtain ⟨v,_,w⟩ := extracted reg esc
  by_cases hp : PosCoreI p
  · exact ⟨p,ab.trans_le bp,le_rfl,hp,v,w⟩
  obtain ⟨d,bd,dp,dc,last⟩ := CodexSignedILastRooted.previous bc bp hp
  have cp := GeminiClosureIPosStages.Iio_countable_of_le_stageOneI reg ps.le
  obtain ⟨_,_,_,all,_⟩ :=
    (escapeAt_head_dichotomy reg c ps esc).resolve_left (fun k => hp k.1)
  have m : ∀ t, t < S → PosCoreI t → t < p := by
    intro t ts pc
    by_contra! u
    exact (all t ts pc).not_ge (GeminiClosureIPosStages.posNext_le_of_posCoreI reg pc cp u)
  obtain ⟨r,rp,dr,u⟩ := (w 1).incoming {d} (by simpa using dp)
  have dr' := dr _ (Finset.mem_singleton_self _)
  have gap := (crest_le (run_below reg dr' u.pin.no_prev)).trans_lt rp
  have ci := GeminiClosureIPosStages.Iio_countable_of_le_stageOneI reg (gap.trans ps).le
  have ns := posNext_lt_of_lt_stageJump reg (gap.trans_le pj)
  by_contra! no
  have h := afterOmega reg ca (ab.le.trans bd) dc ci
    (fun _ l k => no _ l (k.trans dp.le))
  exact ((lt_crest reg d).trans_le (posNext_spec reg ci).1).not_ge
    (last _ (m _ ns h).le h)

/-- The early head costs ζ₀ at a single positive point, in both
positive predecessors after a and actual pin ancestors. -/
theorem cost (c : CutLimit S) (ps : p < S) (esc : EscapeAt S p) (pj : p ≤ J)
    (ca : Cut a) (ap : a ≤ p) :
    ∃ q, a < q ∧ q ≤ p ∧ ∃ pc : PosCoreI q,
      (∃ y, Wide reg q y) ∧ zetaZero.{u} ≤ depth q ∧
      ∀ d, d < q → ∀ dc : PosCoreI d, index d dc + zetaZero.{u} ≤ index q pc := by
  obtain ⟨q,aq,qp,pc,y,w⟩ := earlyWide reg c ps esc pj ca ap
  obtain ⟨r,_,_,e⟩ := (w 1).incoming ∅ (by simp)
  refine ⟨q,aq,qp,pc,⟨y,w⟩,?_,fun d l dc =>
    (CodexSignedILastCount.wide reg dc pc l w).1⟩
  have k := CodexSignedILastCount.ancestors reg (Wide.depth_zetaZero reg w) e.pin
  rwa [opow_zetaZero] at k

theorem closed (c : CutLimit S)
    (thin : ∀ p < J, PosCoreI p → ∀ y, ¬Wide reg p y)
    (small : ∀ p < S, J < p → (∀ x < p, ∃ r, x < r ∧ J < r ∧ Wide reg r p) →
      ∃ d < p, depth p < ω ^ (zetaZero.{u} + spanType reg d p S)) :
    S = K := by
  apply (c.signed_stage reg).mpr
  intro p ps esc
  rcases le_or_gt p J with pj|jp
  · obtain ⟨q,_,qp,pc,y,w⟩ := earlyWide reg c ps esc pj
      (cut_of_stopped (stopped_botI reg)) (botI_le reg _)
    exact thin q (posCoreI_lt_stageJump reg (qp.trans_lt ps) pc) pc y w
  obtain ⟨_,h⟩ := late reg esc
  obtain ⟨d,dp,l⟩ := small p ps jp (by
    intro x xp
    obtain ⟨r,_,xr,jr,_,_,_,_,_,_,w⟩ := reflects reg c esc jp xp ps
    exact ⟨r,xr,jr,w⟩)
  exact l.not_ge (h _ dp)

#print axioms afterOmega
#print axioms earlyWide
#print axioms cost
#print axioms closed
end LogicUnity.CrossRepo.CodexIClosureWide

