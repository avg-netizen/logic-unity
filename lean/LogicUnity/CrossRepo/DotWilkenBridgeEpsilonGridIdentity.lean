import LogicUnity.CrossRepo.DotWilkenBridgeNuRayReduction

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonGridIdentity
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation Wilken2021W54TrackingEvaluation
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
open DotWilkenBridgePrincipalGridBound DotWilkenBridgePaperEnumeration
noncomputable section

theorem eps_first_sector_bho_inf {a : O} (B : a ≤ DotWilkenHeight.towerID 1) :
    a < infOp 1 := by
  rw [infOp_one]
  exact B.trans_lt (DotWilkenHeight.towerID_lt_W 1)

theorem first_sector_epsilon_own_index {a : O} (e : IsEps a)
    (B : a ≤ DotWilkenHeight.towerID 1) : tsExt a=[a] := by
  have ai := eps_first_sector_bho_inf B
  have seg := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
  have mult : IsMultPrincipal a := by
    have H := isPrincipal_mul_omega0_opow_opow a
    unfold IsEps at e
    rw [e,e] at H
    exact ⟨H,one_lt_of_eps e⟩
  have M := lemma_3_21_mult (.inl rfl : IsE1 (1:O)) (epsP₁₉ e) mult (one_lt_of_eps e) ai
  have result : ∀ (s : List O) (x : O), MultPath 1 s x → x=a → s=[a] := by
    intro s x H
    cases H with
    | first _ _ _ => rintro rfl; rfl
    | step prev ep lt cover _ _ =>
      rintro rfl
      exact ((all_earlier_arith_caps_lt_epsilon_below_BHO ep e lt B).1.not_ge cover).elim
  have E := result _ _ M rfl
  simpa [tsExt,seg,upsilon_zero,tsBase] using E

theorem first_sector_epsilon_grid_identity {a : O} (e : IsEps a)
    (B : a ≤ DotWilkenHeight.towerID 1) : fixedOps.kappa [] a=a := by
  rw [first_sector_fixed_kappa_eval (epsP₁₉ e) (eps_first_sector_bho_inf B)]
  change eval [a]=a
  rw [←first_sector_epsilon_own_index e B]
  exact repaired_thm336.2.2.1 a (epsP₁₉ e)

theorem evaluation_below_epsilon_grid_iff {a : O} (e : IsEps a)
    (B : a ≤ DotWilkenHeight.towerID 1) {s : List O} (S : IsExtTS s)
    (nonempty : s≠[]) :
    eval s < a ↔ s.headD a < a := by
  have A : IsExtTS [a] := first_sector_epsilon_own_index e B ▸ tsExt_mem_ExtTS (epsP₁₉ e)
  have K : eval [a]=a := (first_sector_fixed_kappa_eval (epsP₁₉ e)
    (eps_first_sector_bho_inf B)).symm.trans (first_sector_epsilon_grid_identity e B)
  rw [←K]
  have E := (repaired_thm336.2.2.2.1 _ _ S A).symm
  have Ea : eval [a]=a := K
  rw [E]
  cases s with
  | nil => exact (nonempty rfl).elim
  | cons b r =>
    change SeqLexLT (b::r) [a] ↔ b < eval [a]
    rw [Ea]
    constructor
    · intro H
      cases H with
      | cons impossible => cases impossible
      | rel L => exact L
    · intro H
      exact SeqLexLT.mid [] H r []

#print axioms first_sector_epsilon_own_index
#print axioms first_sector_epsilon_grid_identity
#print axioms evaluation_below_epsilon_grid_iff
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonGridIdentity
