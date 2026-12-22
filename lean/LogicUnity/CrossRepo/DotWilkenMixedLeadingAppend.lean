import LogicUnity.CrossRepo.DotWilkenLeadVertexAgreement

/-! The finite-degree wall law is stable under appending after any fixed
aligned prefix whose wall excess is smaller than the new unit. -/
namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingAppend
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O rel1)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenFiniteDegreeGrid
open DotWilkenMovingCoefficientRaw (raw_length_append)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeRankedCapRaw (ReachWall)
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RnCarlson2016Part1Sec2 RnCarlsonRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 7500000

def shiftedGrid (a p : O) (n : ℕ) (c : O) : O := a*(p+degreeFactor a n*c)

theorem shifted_grid_lt {a p c : O} (n : ℕ) (C : c < a) (P : p < nextEps a) :
    shiftedGrid a p n c < nextEps a := by
  have L := lt_nextEps a
  have N := nextEps_isEps a
  have W : a*(n:O) < nextEps a := (epsMult₁₉ N).1 L
    ((natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self N)) 
  have F : degreeFactor a n < nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono W).trans_eq N
  exact (epsMult₁₉ N).1 L ((principal_of_eps N) P ((epsMult₁₉ N).1 F (C.trans L)))

theorem raw_shifted_grid {a p c h : O} (E : IsEps a) {n : ℕ} (Np : 0 < n)
    (CP : 0 < c) (B : c < a) (PN : p < nextEps a)
    (W0 : relativeWallIndex a (a*p) ≤ a*p+h) (H : h < a*degreeFactor a n) :
    let g := shiftedGrid a p n c
    relKappa a g=g ∧ relativeWallIndex a g=g+(a*n+logend c) ∧
      ReachWall (rel1 a) g (g+(a*n+logend c)) := by
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    dsimp only
    have ap := (one_lt_of_eps E).pos
    obtain ⟨u,η,C,_⟩ := RnCarlsonRecurrence.exists_add_opow_last c CP
    have ep := opow_pos η omega0_pos
    have U : u < c := (lt_add_of_pos_right _ ep).trans_eq C.symm
    have ηa : η < a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (le_add_self.trans_eq C.symm)).trans_lt B
    let d := a*(ω:O)^(a*n+η)
    have DG : d=a*(degreeFactor a n*(ω:O)^η) := by
      change a*(ω:O)^(a*n+η)=_
      rw [opow_add,degreeFactor]
    have X : shiftedGrid a p n c=shiftedGrid a p n u+d := by
      rw [C,shiftedGrid,shiftedGrid,DG,mul_add (degreeFactor a n),←add_assoc,mul_add]
    have XW := shifted_grid_lt n B PN
    have GW := le_self_add.trans_lt (X.symm.trans_lt XW)
    have DW := le_add_self.trans_lt (X.symm.trans_lt XW)
    have LD : relativeWallIndex a d=d+(a*n+η) := by
      change relativeWallIndex a (a*(ω:O)^(a*n+η))=_
      rw [relativeWall_principal_grid E DW,mul_nat_tail_wall E ηa n]
    have DPr : IsPrincipal (·+·) d := by
      change IsPrincipal (·+·) (a*(ω:O)^(a*n+η))
      rw [←show (ω:O)^a=a from E,←opow_add]
      exact isPrincipal_add_omega0_opow _
    have d1 : a*degreeFactor a n ≤ d := DG.symm ▸
      mul_le_mul_right ((mul_le_mul_right (one_le_iff_pos.2 ep) _).trans_eq' (mul_one _)) a
    have dge := (mul_le_mul_right (degree_factor_above E Np) a).trans d1
    have Abs : relativeWallIndex a (shiftedGrid a p n u)+d=shiftedGrid a p n u+d := by
      rcases eq_zero_or_pos u with rfl|UP
      · have V0 : shiftedGrid a p n 0=a*p := by rw [shiftedGrid,mul_zero,add_zero]
        rw [V0]
        refine le_antisymm ?_ (add_le_add_left ?_ d)
        · calc
            _ ≤ a*p+h+d := add_le_add_left W0 d
            _ = _ := by rw [add_assoc,DPr.add_eq_right (H.trans_le d1)]
        · have NP := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) PN
          let A := addIndec_of_eps E
          obtain ⟨X,B⟩ := has_below_nextEps A (nextEps_spec a) NP
          exact (le_relKappa X).trans (relKappa_le_relLh A.pos B)
      · obtain ⟨_,W,_⟩ := IH u U UP (U.trans B)
        rw [W,add_assoc,DPr.add_eq_right
          ((small_mul_nat_tail E ((Wilken2021.logend_le_self u).trans_lt (U.trans B)) n).trans_le dge)]
    have W : relativeWallIndex a (shiftedGrid a p n c)=shiftedGrid a p n c+(a*n+η) := by
      rw [X,relativeWall_add E (X.symm.trans_lt XW),LD,←add_assoc,Abs]
    have Log : logend c=η := by rw [C,logend_add_tail ep,mu_log_pow]
    have F := raw_length_append E
      ((mul_pos ap (by exact_mod_cast Np : (0:O)<↑n)).trans_le le_self_add) GW DW
    have Xe : a*(p+degreeFactor a n*u+(ω:O)^(a*n+η))=shiftedGrid a p n c := by
      rw [mul_add,←show shiftedGrid a p n u=a*(p+degreeFactor a n*u) from rfl,
        ←show d=a*(ω:O)^(a*n+η) from rfl,←X]
    rw [Xe,mul_nat_tail_wall E ηa n] at F
    obtain ⟨K,J⟩ := finite_root_with_length E n XW ηa W F
    rw [Log]
    exact ⟨K,W,J⟩

#print axioms raw_shifted_grid
end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingAppend
