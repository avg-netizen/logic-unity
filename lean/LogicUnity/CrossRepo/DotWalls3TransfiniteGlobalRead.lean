import LogicUnity.CrossRepo.DotWalls3TransfiniteWallEval

/-! The comparison trace below T·E uses only evaluated arithmetic
wall marks, not unknown R3 values. E is boostLimit, the first
epsilon strictly above the calibrated order-two answer. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

open RnCarlsonPart2SecondRecurrence (epsilon_mul_lt)

theorem boost_index_in_limit {i:O} (ie:i < boostLimit):
    towerM (canonicalAnswer 2) i < boostLimit := by
  unfold towerM
  exact epsilon_mul_lt boostLimit_epsilon boostLimit_gt_C
    (boostLimit_epsilon ▸ (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ie)

def EvalHardMark (T b:O):Prop:=∃ i < boostLimit,∃ W,WallEval T i W∧∃ k:ℕ,b=W*(k:O)

theorem EvalHardMark.hard {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z b:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (mark:EvalHardMark T b):HardWall R b := by
  obtain ⟨i,ie,W,ev,k,rfl⟩:=mark
  have eq:=ev.sound hR first zt edge ie
  rw [←eq]
  exact hardWall_mul_nat hR (by decide) (lhB_wall (boost_input_positive hR first zt edge ie).1) k

theorem eval_indexedWall {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z a:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ae:a < boostLimit):
    WallEval T (towerM (canonicalAnswer 2) a) (indexedWall R (coreBoundN 3) T a) := by
  obtain ⟨v,ev⟩:=WallEval.total T _ (boost_index_in_limit ae)
  have sound:=ev.sound hR first zt edge (boost_index_in_limit ae)
  rw [(boost_wall_actual_index hR first zt edge ae).2] at sound
  exact sound.symm ▸ ev

inductive GlobalRead (T:O):O→O→RowAnswer→Prop where
  | base {x y:O}:x < y→y≤T→GlobalRead T x y (.base x y)
  | hardCut {b x y:O}:EvalHardMark T b→x≤b→b < y→GlobalRead T x y .none
  | hardShift {b x y:O} {v:RowAnswer}:EvalHardMark T b→0 < x→x < y→
      GlobalRead T x y v→GlobalRead T (b+x) (b+y) v
  | minCut {a x y:O}:0 < a→a < boostLimit→x < towerM T a→towerM T a≤y→GlobalRead T x y .none
  | minRoot {a y W:O}:0 < a→a < boostLimit→WallEval T (towerM (canonicalAnswer 2) a) W→
      towerM T a < y→y≤W→GlobalRead T (towerM T a) y .one
  | minShift {a x y:O} {v:RowAnswer}:0 < a→a < boostLimit→0 < x→x < y→
      GlobalRead T x y v→GlobalRead T (towerM T a+x) (towerM T a+y) v

theorem GlobalRead.sound {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z x y:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    {k:ℕ} (hk1:1≤k) (hk3:k≤3) {v:RowAnswer} (tr:GlobalRead T x y v):
    R k x y ↔ v.holds R k := by
  have d (u w:O) (e:R k u w):R 1 u w:=presented_row_down hR (by decide) hk3 hk1 e
  induction tr with
  | base onlyxy onlyyt=>rfl
  | hardCut hw xb by'=>
    exact iff_false_intro fun e=>hw.hard hR first zt edge _ xb _ by' (d _ _ e)
  | hardShift hw xp xy _ ih=>
    exact (shift_iff_N hR (by decide) (hw.hard hR first zt edge) _ _ xy.le k hk1 hk3).trans ih
  | minCut ap ae xm my=>
    have S:=boost_stage hR first zt edge ap ae
    exact iff_false_intro fun e=>S.min1 _ xm (rowOne_between hR (by decide) xm.le my (d _ _ e))
  | minRoot ap ae eval my yw=>
    have S:=boost_stage hR first zt edge ap ae
    have eq:=eval.sound hR first zt edge (boost_index_in_limit ae)
    rw [(boost_wall_actual_index hR first zt edge ae).2,indexedWall_eq ap] at eq
    have rw':R 1 (towerM T _) _:=rowOne_between hR (by decide) my.le (eq.symm ▸ yw) S.reach
    change R k _ _ ↔ k=1
    constructor
    · intro e
      by_contra ne
      have h2:2≤k:=by omega
      exact Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) my
        (presented_row_down hR (by decide) hk3 h2 e) S.min1
    · rintro rfl;exact rw'
  | minShift ap ae xp xy _ ih=>
    exact (min1_shift_iff_N_all hR (by decide) (boost_stage hR first zt edge ap ae).min1
      hk1 hk3 xp (xp.trans xy)).trans ih

theorem GlobalRead.output_bounded {T x y:O} {v:RowAnswer} (tr:GlobalRead T x y v):
    ∀ a b,v=.base a b→a < b∧b≤T := by
  induction tr <;> intro a b eq <;> simp_all

#print axioms GlobalRead.sound
#print axioms GlobalRead.output_bounded
end LogicUnity.CrossRepo.DotWalls3Transfinite
