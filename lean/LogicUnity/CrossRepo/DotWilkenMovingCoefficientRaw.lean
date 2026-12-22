import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientRaw
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
def movingExp (a c : O) : O := a*(ω+c)

def movingGrid (a c : O) : O := a*movingExp a c

theorem moving_exp_form (a c : O) : movingExp a c=a*ω+a*c := mul_add _ _ _

theorem moving_grid_form (a c : O) : movingGrid a c=a*(a*ω)+a*(a*c) := by
  rw [movingGrid,moving_exp_form,mul_add]

theorem moving_threshold {a : O} (E : IsEps a) (c : O) :
    (ω:O)^movingExp a c=a^(ω+c) := by
  rw [movingExp,opow_mul,show (ω:O)^a=a from E]

theorem below_next_large_grid {a c : O} (E : IsEps a) (C : c<a) :
    movingGrid a c<nextEps a := by
  have N := nextEps_isEps a
  have A := lt_nextEps a
  have W := (omega0_le_of_opow_self E).trans_lt A
  exact (epsMult₁₉ N).1 A ((epsMult₁₉ N).1 A ((principal_of_eps N) W (C.trans A)))

theorem wall_index_base {a : O} (E : IsEps a) : relativeWallIndex a a=a := by
  obtain ⟨a1,_⟩ := admissible_epsilon E
  simpa only [relativeWall_lt_base E a1.pos,zero_add] using
    relativeWall_add_base (x:=0) E (a1.pos.trans (lt_nextEps a))

theorem wall_index_base_tail {a η : O} (E : IsEps a) (B : η<a) :
    relativeWallIndex a (a+η)=a+η := by
  rw [relativeWall_add_subbase E (lt_nextEps a) B,wall_index_base E]

theorem raw_length_append {a p β : O} (E : IsEps a) (P : 0<β)
    (A0 : a*p<nextEps a) (D0 : a*(ω:O)^β<nextEps a) :
    relativeWallIndex a (a*(p+(ω:O)^β))-relKappa a (a*(p+(ω:O)^β))=relativeWallIndex a β := by
  let A := addIndec_of_eps E
  obtain ⟨HP,BP⟩ := has_below_nextEps A (nextEps_spec a) A0
  obtain ⟨HD,BD⟩ := has_below_nextEps A (nextEps_spec a) D0
  have L := (relLh_mul_add_opow_shift A P HP BP HD BD).2
  change relativeWallIndex a _-relKappa a _=relativeWallIndex a _-relKappa a _ at L
  have DK := relKappa_mul_opow_eq A β (belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) D0)
  rw [relativeWall_principal_grid E D0,DK,Ordinal.add_sub_cancel] at L
  exact L

theorem raw_root_with_length {a j r : O} (E : IsEps a)
    (X : a*j<nextEps a) (B : r<a)
    (W : relativeWallIndex a (a*j)=a*j+a+r)
    (L : relativeWallIndex a (a*j)-relKappa a (a*j)=a+r) :
    relKappa a (a*j)=a*j ∧ ReachWall (rel1 a) (a*j) (a*j+a+r) := by
  let A := addIndec_of_eps E
  obtain ⟨H,Bound⟩ := has_below_nextEps A (nextEps_spec a) X
  have K := le_relKappa H
  have R := relKappa_le_relLh A.pos Bound
  have Z := Ordinal.add_sub_cancel_of_le R
  change relKappa a (a*j)+(relativeWallIndex a (a*j)-relKappa a (a*j))=
    relativeWallIndex a (a*j) at Z
  rw [L,W,←add_assoc] at Z
  obtain ⟨l,KL⟩ := (relKappa_dvd_iff A (a*j) H).2 (dvd_mul_right _ _)
  have U : l=j := by
    have JL : j≤l := (isNormal_mul_right A.pos).strictMono.le_iff_le.1 (K.trans_eq KL)
    apply le_antisymm _ JL
    apply le_of_not_gt
    intro J
    have C : a*j+a≤a*l := (mul_add_one _ _).symm.trans_le
      (mul_le_mul_right (add_one_le_of_lt J) a)
    have F : a*j+a+r<a*l+a+r :=
      (((add_lt_add_iff_left _).2 B).trans_le ((add_le_add_left C a).trans le_self_add))
    rw [KL] at Z
    exact F.ne Z.symm
  have Eq := KL.trans (congrArg (a*·) U)
  have Reach := relLh_spec A.pos Bound
  change ReachWall (rel1 a) (relKappa a (a*j)) (relativeWallIndex a (a*j)) at Reach
  rw [Eq,W] at Reach
  exact ⟨Eq,Reach⟩

/-- The moving-coefficient grid sees only the last exponent of the
coefficient. The reach is exactly one whole a-cell plus that exponent. -/
theorem raw_moving_grid {a c : O} (E : IsEps a) (P : 0<c) (B : c<a) :
    let g := movingGrid a c
    relKappa a g=g ∧ relativeWallIndex a g=g+a+logend c ∧
      ReachWall (rel1 a) g (g+a+logend c) := by
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    dsimp only
    have ap := (one_lt_of_eps E).pos
    obtain ⟨u,η,C,_⟩ := RnCarlsonRecurrence.exists_add_opow_last c P
    have ep := opow_pos η omega0_pos
    have U : u<c := (lt_add_of_pos_right _ ep).trans_eq C.symm
    have ηa : η<a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (le_add_self.trans_eq C.symm)).trans_lt B
    let d := a*(ω:O)^(a+η)
    have DG : d=a*(a*(ω:O)^η) := by
      change a*(ω:O)^(a+η)=_
      rw [opow_add,show (ω:O)^a=a from E]
    have X : movingGrid a c=movingGrid a u+d := by
      rw [C,moving_grid_form,moving_grid_form,DG,mul_add a u,mul_add a (a*u),add_assoc]
    have XW := below_next_large_grid E B
    have GW := le_self_add.trans_lt (X.symm.trans_lt XW)
    have DW := le_add_self.trans_lt (X.symm.trans_lt XW)
    have LD : relativeWallIndex a d=d+(a+η) := by
      change relativeWallIndex a (a*(ω:O)^(a+η))=_
      rw [relativeWall_principal_grid E DW,wall_index_base_tail E ηa]
    have DPr : IsPrincipal (·+·) d := by
      change IsPrincipal (·+·) (a*(ω:O)^(a+η))
      rw [←show (ω:O)^a=a from E,←opow_add]
      exact isPrincipal_add_omega0_opow _
    have dge : a*a≤d := DG.symm ▸ mul_le_mul_right
      (mul_le_mul_right (one_le_iff_pos.2 ep) a |>.trans_eq' (mul_one a)) a
    have Small (x : O) (X : x<a) : a+x<d := by
      have H : a+a≤a*a := (Ordinal.mul_two a).symm.trans_le
        (mul_le_mul_right ((show (2:O)<ω by exact_mod_cast natCast_lt_omega0 2).le.trans
          (omega0_le_of_opow_self E)) _)
      exact ((add_lt_add_iff_left _).2 X).trans_le (H.trans dge)
    have Abs : relativeWallIndex a (movingGrid a u)+d=movingGrid a u+d := by
      rcases eq_zero_or_pos u with rfl|UP
      · have Z : movingGrid a 0=cutGrid a 0 := by simp [movingGrid,movingExp,cutGrid,cutExp]
        rw [Z,zero_cut_wall E]
        calc
          _ = cutGrid a 0+((a+1)+d) := by simp only [add_assoc]
          _ = _ := by rw [DPr.add_eq_right (Small 1 (one_lt_of_eps E))]
      · obtain ⟨_,W,_⟩ := IH u U UP (U.trans B)
        rw [W]
        calc
          _ = movingGrid a u+((a+logend u)+d) := by simp only [add_assoc]
          _ = _ := by rw [DPr.add_eq_right (Small _ ((Wilken2021.logend_le_self u).trans_lt (U.trans B)))]
    have W : relativeWallIndex a (movingGrid a c)=movingGrid a c+a+η := by
      rw [X,relativeWall_add E (X.symm.trans_lt XW),LD,←add_assoc,Abs,←add_assoc]
    have Log : logend c=η := by
      rw [C,logend_add_tail ep,mu_log_pow]
    have F := raw_length_append E (ap.trans_le le_self_add) GW DW
    have Xe : a*(movingExp a u+(ω:O)^(a+η))=movingGrid a c := by
      rw [mul_add,←show movingGrid a u=a*movingExp a u from rfl,←show d=a*(ω:O)^(a+η) from rfl,←X]
    rw [Xe,wall_index_base_tail E ηa] at F
    obtain ⟨K,J⟩ := raw_root_with_length E XW ηa W F
    rw [Log]
    exact ⟨K,W,J⟩

#print axioms raw_length_append
#print axioms raw_root_with_length
#print axioms raw_moving_grid
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientRaw
