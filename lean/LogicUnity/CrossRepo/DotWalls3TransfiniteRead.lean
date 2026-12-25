import LogicUnity.CrossRepo.DotWalls3TransfiniteMarks

/-! A finite arithmetic reduction trace for a strict pair. Only the
base comparison at or below T remains a row predicate. All steps
above T are hard-wall cuts or translations, or least-source cuts
or translations. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

inductive RowAnswer where
  | none
  | one
  | base (x y:O)

def RowAnswer.holds (R:Rows) (k:ℕ):RowAnswer→Prop
  | .none=>False
  | .one=>k=1
  | .base x y=>R k x y

/-- Only ordinal inequalities and the explicit stage/cut marks are
used in these rules. In particular, no row predicates above T appear. -/
inductive TowerRead (T:O):O→O→RowAnswer→Prop where
  | base {x y:O} : x < y→y≤T→TowerRead T x y (.base x y)
  | hardCut {b x y:O}:TowerHardMark T b→x≤b→b < y→TowerRead T x y .none
  | hardShift {b x y:O} {v:RowAnswer}:TowerHardMark T b→0 < x→x < y→
      TowerRead T x y v→TowerRead T (b+x) (b+y) v
  | minCut {a x y:O}:0 < a→a≤canonicalAnswer 2→x < towerM T a→towerM T a≤y→TowerRead T x y .none
  | minRoot {a y:O}:0 < a→a≤canonicalAnswer 2→towerM T a < y→y≤towerWall T a→
      TowerRead T (towerM T a) y .one
  | minShift {a x y:O} {v:RowAnswer}:0 < a→a≤canonicalAnswer 2→0 < x→x < y→
      TowerRead T x y v→TowerRead T (towerM T a+x) (towerM T a+y) v

theorem TowerRead.sound {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {k:ℕ} (hk1:1≤k) (hk3:k≤3) {v:RowAnswer} (tr:TowerRead T x y v):
    R k x y ↔ v.holds R k := by
  have d (u w:O) (e:R k u w):R 1 u w:=presented_row_down hR (by decide) hk3 hk1 e
  induction tr with
  | base onlyxy onlyyt=>rfl
  | hardCut hw xb by'=>
    exact iff_false_intro fun e=>hw.hard hR first zt edge _ xb _ by' (d _ _ e)
  | hardShift hw xp xy _ ih=>
    exact (shift_iff_N hR (by decide) (hw.hard hR first zt edge) _ _ xy.le k hk1 hk3).trans ih
  | minCut ap ac xm my=>
    have S:=towerWallStage hR first zt edge ap ac
    exact iff_false_intro fun e=>S.min1 _ xm (rowOne_between hR (by decide) xm.le my (d _ _ e))
  | minRoot ap ac my yw=>
    have S:=towerWallStage hR first zt edge ap ac
    have rw':R 1 (towerM T _) _:=rowOne_between hR (by decide) my.le
      (towerWall_eq ap ▸ yw) S.reach
    change R k _ _ ↔ k=1
    constructor
    · intro e
      by_contra ne
      have h2:2≤k:=by omega
      exact Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) my
        (presented_row_down hR (by decide) hk3 h2 e) S.min1
    · rintro rfl;exact rw'
  | minShift ap ac xp xy _ ih=>
    exact (min1_shift_iff_N_all hR (by decide) (towerWallStage hR first zt edge ap ac).min1
      hk1 hk3 xp (xp.trans xy)).trans ih

theorem TowerRead.output_bounded {T x y:O} {v:RowAnswer} (tr:TowerRead T x y v):
    ∀ a b,v=.base a b→a < b∧b≤T := by
  induction tr <;> intro a b eq <;> simp_all

#print axioms TowerRead.sound
#print axioms TowerRead.output_bounded
end LogicUnity.CrossRepo.DotWalls3Transfinite
