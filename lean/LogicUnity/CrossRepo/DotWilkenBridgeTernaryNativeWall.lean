import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitPrincipal

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeLeastPureTail
open DotWilkenBridgeTernaryLimit (ternary_limit_wilken_mu)
open DotWilkenBridgeTernaryLimitPrincipal (ternary_limit_lambda_exact)
open DotWilkenBridgeFullCommonNu
open Wilken2021W98RecursiveEmptyScopeKappa
open RnTernaryVeblen
noncomputable section
set_option maxHeartbeats 1450000

abbrev τ : O := phiOmega00

def top : O := τ^ω+τ*(τ*ω+1)+1

theorem ternary_kappa_fixed {R : Rows} (hR : presents (·≤2) false R) :
    kappaVal R τ=τ :=
  HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    phiOmega00_le_valueIndex_chain2 omega0_opow_phiOmega00

theorem ternary_left_absorb : τ*τ^ω=τ^ω := by
  rw [←show τ^((1:O)+ω)=τ*τ^ω by rw [opow_add,opow_one],one_add_omega0]

theorem ternary_terminal_native_nu {R : Rows} (hR : presents (·≤2) false R) :
    nuVal R τ (τ^ω)=τ^ω := by
  have E := omega0_opow_phiOmega00
  have Lt : 0<τ*ω := mul_pos (admissible_epsilon E).1.pos omega0_pos
  have M := (native_mu_matches_ternary_limit hR).trans ternary_limit_wilken_mu
  have Q : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,E]
  have V := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR
    phiOmega00_lt_canonicalAnswer E le_rfl Lt (Q.trans_le M.ge)
  rwa [Q,ternary_kappa_fixed hR,ternary_left_absorb] at V

theorem exact_native_ternary_wall {R : Rows} (hR : presents (·≤2) false R) :
    lhVal τ=top := by
  have E := omega0_opow_phiOmega00
  have τA := phiOmega00_lt_canonicalAnswer
  have M := (native_mu_matches_ternary_limit hR).trans ternary_limit_wilken_mu
  have Q : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,E]
  have T := Q.trans M.symm
  have V := ternary_terminal_native_nu hR
  have K := ternary_kappa_fixed hR
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have H := (terminalCap_cycle_limit_exact_bounds hR τA E T).1
  have L := ((chart_adjunction hR τA E (nuVal_mem_nuSet hR a1 τA ai T.le).1.2).2
    H)
  change liftChart R τ (nuVal R τ ((ω:O)^(τ*ω))) (τ*(τ*ω+1)+1)≤lhVal τ at L
  rw [Q,V,lift_mul_add a1,kappaVal_one hR,K] at L
  have lower : top≤lhVal τ := L
  refine lower.antisymm' ?_
  by_contra! W
  obtain ⟨a,S,_,_,U⟩ := least_tail_absolute_value_at_first_host hR
  have J := ternary_is_least_native_tail hR
  have eq : a=τ := (S.2 J.1).antisymm (J.2 S.1)
  rw [eq,ternary_left_absorb] at U
  change IsLeast {u | TailEnd R u} top at U
  obtain ⟨x,y,z,xy,yz,zu,rx,ry,rz⟩ := U.1
  let F : Finset O := {x,y,z,top}
  have xF : x∈F := by simp [F]
  have yF : y∈F := by simp [F]
  have zF : z∈F := by simp [F]
  have tF : top∈F := by simp [F]
  have P : ∀ p∈F,p<lhVal τ := by
    intro p hp
    rcases (by simpa [F] using hp : p=x ∨ p=y ∨ p=z ∨ p=top) with rfl|rfl|rfl|rfl
    · exact xy.trans (yz.trans (zu.trans W))
    · exact yz.trans (zu.trans W)
    · exact zu.trans W
    · exact W
  have Rw : R 1 τ (lhVal τ) := by
    have T' : R 1 (kappaVal R τ) (lhVal τ) := (kappaVal_spec hR τA).2.1.1
    rwa [K] at T'
  obtain ⟨f,Fv,Fb,_⟩ := covering_lt_of_rowOne hR Rw P
  have Min := U.2 ⟨f x,f y,f z,Fv.1 _ xF _ yF xy,Fv.1 _ yF _ zF yz,Fv.1 _ zF _ tF zu,
    Fv.2.2 _ xF _ yF rx,Fv.2.2 _ xF _ zF ry,Fv.2.1 _ yF _ tF rz⟩
  have T0 : τ≤τ^ω := (Ordinal.le_mul_left τ (opow_pos ω a1.pos)).trans_eq ternary_left_absorb
  exact (Fb _ tF).not_ge ((T0.trans (le_self_add.trans le_self_add : τ^ω≤top)).trans Min)

theorem full_native_repaired_nu_ternary_limit {R : Rows}
    (hR : presents (·≤2) false R) {b : O} (B : b≤τ^ω) :
    nuVal R τ b=fixedOps.nu [τ] b := by
  have M := native_mu_matches_ternary_limit hR
  have A := ternary_limit_wilken_mu
  exact native_repaired_nu_entire_common_domain hR phiOmega00_lt_canonicalAnswer omega0_opow_phiOmega00
    DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le (ternary_kappa_fixed hR) b
    (B.trans_eq (M.trans A).symm) (B.trans_eq A.symm)

#print axioms exact_native_ternary_wall
#print axioms full_native_repaired_nu_ternary_limit
end
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall
