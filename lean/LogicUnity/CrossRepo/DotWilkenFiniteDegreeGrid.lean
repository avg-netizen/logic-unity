import LogicUnity.CrossRepo.DotWilkenCubeOuterLeadingCut

/-! Uniform finite-degree chart geometry, before any arithmetic location argument. -/
namespace LogicUnity.CrossRepo.DotWilkenFiniteDegreeGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O rel1)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenMovingCoefficientRaw (raw_length_append)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RnCarlson2016Part1Sec2 RnCarlsonRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 5000000

theorem small_mul_nat_tail {a η : O} (E : IsEps a) (B : η<a) (n : ℕ) :
    a*n+η<a*a := by
  have S : (↑(n+1):O)<a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E)
  calc
    _ < a*n+a := (add_lt_add_iff_left _).2 B
    _ = a*(↑(n+1):O) := by rw [Nat.cast_add,Nat.cast_one,mul_add_one]
    _ < _ := (isNormal_mul_right (one_lt_of_eps E).pos).strictMono S

theorem mul_nat_tail_wall {a η : O} (E : IsEps a) (B : η<a) (n : ℕ) :
    relativeWallIndex a (a*n+η)=a*n+η := by
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero,zero_add] using relativeWall_lt_base E B
  | succ n IH =>
    rw [Nat.cast_succ,mul_add_one,add_assoc]
    have X : a+η<nextEps a :=
      (principal_of_eps (nextEps_isEps a)) (lt_nextEps a) (B.trans (lt_nextEps a))
    have Y : a*n<nextEps a :=
      (le_self_add : a*n≤a*n+η).trans_lt
        ((small_mul_nat_tail E B n).trans ((epsMult₁₉ (nextEps_isEps a)).1
          (lt_nextEps a) (lt_nextEps a)))
    have XY : a*n+(a+η)<nextEps a := (principal_of_eps (nextEps_isEps a)) Y X
    have Xn : relativeWallIndex a (a*n)=a*n := by
      clear IH XY Y X B η
      induction n with
      | zero => simpa only [Nat.cast_zero,mul_zero] using relativeWall_lt_base E (one_lt_of_eps E).pos
      | succ n IH =>
        have N : a*n<nextEps a :=
          (by simpa using small_mul_nat_tail E (one_lt_of_eps E).pos n : a*n<a*a).trans
            ((epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (lt_nextEps a))
        rw [Nat.cast_succ,mul_add_one,relativeWall_add_base E N,IH]
    rw [relativeWall_add E XY, Xn,DotWilkenMovingCoefficientRaw.wall_index_base_tail E B]

theorem finite_root_with_length {a j r : O} (E : IsEps a) (n : ℕ)
    (X : a*j<nextEps a) (B : r<a) (W : relativeWallIndex a (a*j)=a*j+(a*n+r))
    (L : relativeWallIndex a (a*j)-relKappa a (a*j)=a*n+r) :
    relKappa a (a*j)=a*j ∧ ReachWall (rel1 a) (a*j) (a*j+(a*n+r)) := by
  let A := addIndec_of_eps E
  obtain ⟨H,Bound⟩ := has_below_nextEps A (nextEps_spec a) X
  have K := le_relKappa H
  have R := relKappa_le_relLh A.pos Bound
  have Z := Ordinal.add_sub_cancel_of_le R
  change relKappa a (a*j)+(relativeWallIndex a (a*j)-relKappa a (a*j))=
    relativeWallIndex a (a*j) at Z
  rw [L,W] at Z
  obtain ⟨l,KL⟩ := (relKappa_dvd_iff A (a*j) H).2 (dvd_mul_right _ _)
  have U : l=j := by
    have JL : j≤l := (isNormal_mul_right A.pos).strictMono.le_iff_le.1 (K.trans_eq KL)
    refine le_antisymm (le_of_not_gt fun J=>?_) JL
    have T : j+(n:O)<l+(n:O) := by
      clear Z W L
      induction n with
      | zero => simpa only [Nat.cast_zero,add_zero] using J
      | succ n IH =>
        rw [Nat.cast_succ,←add_assoc,←add_assoc]
        exact Order.succ_lt_succ_iff.2 IH
    have F : a*j+(a*n+r)<a*l+(a*n+r) := by
      simp only [←add_assoc,←mul_add]
      calc
        _ < a*(j+(n:O))+a := (add_lt_add_iff_left _).2 B
        _ ≤ a*(l+(n:O)) := (mul_add_one _ _).symm.trans_le
          (mul_le_mul_right (add_one_le_of_lt T) a)
        _ ≤ _ := le_self_add
    rw [KL] at Z
    exact F.ne Z.symm
  have Eq := KL.trans (congrArg (a*·) U)
  have Reach := relLh_spec A.pos Bound
  change ReachWall (rel1 a) (relKappa a (a*j)) (relativeWallIndex a (a*j)) at Reach
  rw [Eq,W] at Reach
  exact ⟨Eq,Reach⟩

def degreeFactor (a : O) (n : ℕ) : O := (ω:O)^(a*n)
def degreeGrid (a : O) (n : ℕ) (c : O) : O := a*(degreeFactor a n*c)

theorem degree_grid_below {a c : O} (E : IsEps a) (n : ℕ) (C : c<a) :
    degreeGrid a n c<nextEps a := by
  have L := lt_nextEps a
  have N := nextEps_isEps a
  have P : a*n<nextEps a :=
    (by simpa using small_mul_nat_tail E (one_lt_of_eps E).pos n : a*n<a*a).trans
      ((epsMult₁₉ N).1 L L)
  have Q : degreeFactor a n<nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono P).trans_eq N
  exact (epsMult₁₉ N).1 L ((epsMult₁₉ N).1 Q (C.trans L))

theorem degree_factor_above {a : O} (E : IsEps a) {n : ℕ} (P : 0<n) :
    a≤degreeFactor a n := by
  unfold degreeFactor
  calc
    a = (ω:O)^a := E.symm
    _ ≤ _ := (isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (by exact_mod_cast P : (1:O)≤↑n) a |>.trans_eq' (mul_one a))

theorem degree_grid_exact {a c : O} (E : IsEps a) {n : ℕ} (Np : 0<n)
    (P : 0<c) (B : c<a) :
    let g := degreeGrid a n c
    relKappa a g=g ∧ relativeWallIndex a g=g+(a*n+logend c) ∧
      ReachWall (rel1 a) g (g+(a*n+logend c)) := by
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    dsimp only
    obtain ⟨u,η,C,_⟩ := RnCarlsonRecurrence.exists_add_opow_last c P
    have ep := opow_pos η omega0_pos
    have U : u<c := (lt_add_of_pos_right _ ep).trans_eq C.symm
    have ηa : η<a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (le_add_self.trans_eq C.symm)).trans_lt B
    let d := a*(ω:O)^(a*n+η)
    have DG : d=a*(degreeFactor a n*(ω:O)^η) := by
      change a*(ω:O)^(a*n+η)=_
      rw [opow_add,degreeFactor]
    have X : degreeGrid a n c=degreeGrid a n u+d := by
      rw [C,degreeGrid,degreeGrid,DG,mul_add,mul_add]
    have XW := degree_grid_below E n B
    have GW := le_self_add.trans_lt (X.symm.trans_lt XW)
    have DW := le_add_self.trans_lt (X.symm.trans_lt XW)
    have LD : relativeWallIndex a d=d+(a*n+η) := by
      change relativeWallIndex a (a*(ω:O)^(a*n+η))=_
      rw [relativeWall_principal_grid E DW,mul_nat_tail_wall E ηa n]
    have DPr : IsPrincipal (·+·) d := by
      change IsPrincipal (·+·) (a*(ω:O)^(a*n+η))
      rw [←show (ω:O)^a=a from E,←opow_add]
      exact isPrincipal_add_omega0_opow _
    have dge : a*a≤d := DG.symm ▸ mul_le_mul_right
      ((degree_factor_above E Np).trans
        ((mul_le_mul_right (one_le_iff_pos.2 ep) _).trans_eq' (mul_one _))) a
    have Abs : relativeWallIndex a (degreeGrid a n u)+d=degreeGrid a n u+d := by
      rcases eq_zero_or_pos u with rfl|UP
      · simp [degreeGrid,relativeWall_lt_base E (one_lt_of_eps E).pos]
      · obtain ⟨_,W,_⟩ := IH u U UP (U.trans B)
        rw [W,add_assoc,DPr.add_eq_right
          ((small_mul_nat_tail E ((Wilken2021.logend_le_self u).trans_lt (U.trans B)) n).trans_le dge)]
    have W : relativeWallIndex a (degreeGrid a n c)=degreeGrid a n c+(a*n+η) := by
      rw [X,relativeWall_add E (X.symm.trans_lt XW),LD,←add_assoc,Abs]
    have Log : logend c=η := by rw [C,logend_add_tail ep,mu_log_pow]
    have F := raw_length_append E
      ((mul_pos (one_lt_of_eps E).pos (by exact_mod_cast Np : (0:O)<↑n)).trans_le le_self_add) GW DW
    have Xe : a*(degreeFactor a n*u+(ω:O)^(a*n+η))=degreeGrid a n c := by
      rw [mul_add,←show degreeGrid a n u=a*(degreeFactor a n*u) from rfl,
        ←show d=a*(ω:O)^(a*n+η) from rfl,←X]
    rw [Xe,mul_nat_tail_wall E ηa n] at F
    obtain ⟨K,J⟩ := finite_root_with_length E n XW ηa W F
    rw [Log]
    exact ⟨K,W,J⟩

#print axioms mul_nat_tail_wall
#print axioms degree_grid_exact
end
end LogicUnity.CrossRepo.DotWilkenFiniteDegreeGrid
