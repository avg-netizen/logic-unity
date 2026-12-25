import LogicUnity.CrossRepo.DotWalls3TransfiniteInitialValues

/-! Arithmetic evaluation of *all* actual R3 hard-wall indices
below the next-epsilon bootstrap limit. The only value table
used is the already-known order-two enumeration, plus one
first proper third-row target. Recursion on an index terminates
because a tower exponent is strictly below its index. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open RnCarlsonRecurrence (exists_add_opow_last canonicalAnswer_two_epsilon)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

inductive WallEval (T:O):O→O→Prop where
  | low {i:O}:i < canonicalAnswer 2→WallEval T i (lhValN 2 i)
  | first:WallEval T (canonicalAnswer 2) T
  | tower {a r:O}:0 < a→a < boostLimit→WallEval T a r→
      WallEval T (towerM (canonicalAnswer 2) a) (towerM T a+(T+r))
  | add {i j p q:O}:WallEval T i p→WallEval T j q→WallEval T (i+j) (p+q)

theorem WallEval.sound {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i v:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (eval:WallEval T i v) (ie:i < boostLimit):
    lhB R (coreBoundN 3) i=v := by
  have tb:T < coreBoundN 3:=by
    simpa [indexedWall] using boost_wall_lt_core hR first zt edge
      (i:=0) ((zero_lt_canonicalAnswerN (by decide:1≤2)).trans boostLimit_gt_C)
  induction eval with
  | low il=>exact lhB_eq_lhValN_two_below_first hR first zt edge tb _ il
  | first=>exact (first_target_index hR first zt edge tb).2
  | tower ap ae _ ih=>
    rw [(boost_wall_actual_index hR first zt edge ae).2,indexedWall_eq ap,indexedR,ih ae]
  | add _ _ ip jq=>
    have iE:=le_self_add.trans_lt ie
    have jE:=le_add_self.trans_lt ie
    rw [lhB_add hR (by decide) (coreBoundN_add_indecomp (by decide:1≤3))
      (boost_input_positive hR first zt edge iE).1 (boost_input_positive hR first zt edge jE).1,
      ip iE,jq jE]

theorem WallEval.total (T:O):∀ i < boostLimit,∃ v,WallEval T i v := by
  let C:=canonicalAnswer 2
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro ie
    rcases lt_trichotomy i C with low|equal|high
    · exact ⟨_,.low low⟩
    · subst i;exact ⟨_,.first⟩
    · have ip:0 < i:=(zero_lt_canonicalAnswerN (by decide)).trans high
      obtain ⟨γ,β,decomp,lowPow⟩:=exists_add_opow_last i ip
      by_cases principal:i=ω^β
      · have Cβ:C<β:=by
          change canonicalAnswer 2 < i at high
          rw [←canonicalAnswer_two_epsilon,principal] at high
          exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 high
        let a:=β-C
        have ba:C+a=β:=Ordinal.add_sub_cancel_of_le Cβ.le
        have ap:0 < a:=by
          apply pos_iff_ne_zero.2
          intro eq
          rw [eq,add_zero] at ba
          exact Cβ.ne ba
        have split:i=towerM C a:=by
          unfold towerM
          have Ceps:ω^C=C:=canonicalAnswer_two_epsilon
          rw [←Ceps,←Ordinal.opow_add,ba,←principal]
        have ae:a < boostLimit:=
          (Ordinal.sub_le_self β C).trans_lt ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans_lt (principal ▸ ie))
        have ai:a < i:=by rw [split];exact exponent_lt_boost_index ae
        obtain ⟨v,ev⟩:=ih a ai ae
        rw [split]
        exact ⟨_,.tower ap ae ev⟩
      · have gl:γ < i:=by rw [decomp];simpa using (add_lt_add_iff_left γ).2 (Ordinal.opow_pos β Ordinal.omega0_pos)
        have pl:ω^β < i:=lt_of_le_of_ne lowPow (Ne.symm principal)
        obtain ⟨p,ep⟩:=ih γ gl (gl.trans ie)
        obtain ⟨q,eq⟩:=ih (ω^β) pl (pl.trans ie)
        rw [decomp]
        exact ⟨_,.add ep eq⟩

#print axioms WallEval.sound
#print axioms WallEval.total
end LogicUnity.CrossRepo.DotWalls3Transfinite
