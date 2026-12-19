import LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
import LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeFirstNu
import LogicUnity.CrossRepo.DotWilkenBridgeArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeSuccessorEpsNu
open Ordinal Order OriginalProblems.Patterns
open Wilken2021 hiding evalO
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W99UniformFiniteKappaTail (scope_nat)
open DotWilkenBridgeLowKappaLinear DotWilkenBridgeRepairedLowRho
open DotWilkenBridgePrincipalGridBound
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeArithmetic DotWilkenBridgeNativeMu DotWilkenBridgeFirstNu
open HeightStopsTerminalCaps (nextEps nextEps_isEps)
open DotWilkenHeight (nativeChainIndex)
open Wilken2021W25Evaluator (repaired_core stepOK_of_core repaired_thm336 evalO)
noncomputable section

private theorem paired_omega_ts {a : O} (E : IsEps a) (I : a < infOp 1)
    (M : (ω:O)≤muBase 1 a) : IsExtTS [a,ω] := by
  have R : IsLamRS 0 [a] := by
    refine ⟨.inl rfl,0,[a],rfl,.inr ⟨a,?_⟩⟩
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps E) E I)
  have C : (ω:O)≤segmentMu a := (segmentMu_one_of (one_lt_of_eps E) I).symm ▸ M
  exact ⟨0,.inl rfl,ω,⟨isPrincipal_add_omega0,omega0_ne_zero⟩,
          .inr ⟨[],a,rfl,R,one_lt_omega0,C⟩⟩

private theorem eval_pair_at_omega {a : O} (E : IsEps a) (I : a < infOp 1)
    (M : (ω:O)≤muBase 1 a) : eval [a,ω]=eval [a]*ω := by
  obtain ⟨l,S⟩ := paired_omega_ts E I M
  have H := stepOK_of_core S (repaired_core _ _ S)
  have C2 : EvalC2 [a] ω := by
    refine ⟨by simp,?_⟩
    have P : IsAddPrincipal (ω:O) := ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
    have J : InMNF ([ω] : List O) := by simp [InMNF,multPrincipal_edges.2,P]
    have F : mnfFactors (ω:O)=[ω] := mnf_unique (mnf_normal ω) J (by simpa using mnf_prod P)
    simpa [evalPrev,mnfHead,F] using omega0_le_of_opow_self E
  have B : Wilken2021W25Evaluator.evalStep [a,ω]=(some [a],ω) := by
    change Wilken2021W25Evaluator.evalPlan [a] ω=_
    simp only [Wilken2021W25Evaluator.evalPlan,if_pos C2]
  obtain ⟨Sa,_,P,L⟩ := H.2 [a] ω B
  have U := repaired_thm336.2.1 [a] ⟨l,Sa⟩
  have V := L _ (Wilken2021W25Evaluator.evalO_isAddPrincipal [a]) U
  change evalO [a,ω]=evalO [a]*ω
  rw [←V]
  exact repaired_thm336.2.2.1 _ (eval_mul_principal (Wilken2021W25Evaluator.evalO_isAddPrincipal [a]) P)

theorem repaired_nu_full_at_mu_omega {a b : O} (E : IsEps a) (I : a < infOp 1)
    (M : muBase 1 a=ω) (B : b≤ω) :
    fixedOps.nu [a] b=fixedOps.kappa [] a*(1+b) := by
  have W := omega0_le_of_opow_self E
  have K := first_sector_fixed_kappa_eval (epsP₁₉ E) I
  rw [K]
  rcases B.eq_or_lt with rfl|lo
  · rw [one_add_omega0,fixed_singleton_fullNu E I M.ge,
      fullNu_principal _ _ _ _ ⟨isPrincipal_add_omega0,omega0_ne_zero⟩ one_lt_omega0]
    exact eval_pair_at_omega E I M.ge
  obtain ⟨n,rfl⟩ := lt_omega0.1 lo
  have nd (k : ℕ) : (k:O) ≤ muBase 1 a := M.symm ▸ (natCast_lt_omega0 k).le
  have Z : trackingPair [a] 0=(0,0) := by
    let S := singletonScope a E I
    let N : Nonempty (Scope [a]) := ⟨S⟩
    have ne : ([a] : List O)≠[] := by simp
    rw [trackingPair,if_neg ne,dif_pos N,Wilken2021W86CanonicalTrackingOperators.scope_unique ne
      (Classical.choice N) S]
    simpa using scope_nat S 0
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero,mul_one]
    rw [fixed_singleton_fullNu E I (by simpa using nd 0),fullNu_zero]
  | succ n ih =>
    have L : logend (n:O)=0 := by
      cases n with
      | zero => simp [logend]
      | succ k => rw [Nat.cast_succ,logend_add_one]
    have na := (natCast_lt_omega0 n).trans_le W
    have ni : (n:O)<oneInf (baseΩ a) := na.trans (lt_infOp (.inr E))
    have Q : queried a (n:O)=0 := by
      rw [queried,rhoExt_of_ne ni.ne,rhoOp_of_logend_eq_zero L]
    have D : dualAt a (n:O)=1 := by
      rw [dualAt,chiExt_of_ne ni.ne,chi_of_lt (by simpa [baseΩ_zero] using na)]
    rw [Nat.cast_succ,fixed_singleton_fullNu E I (by simpa using nd (n+1)),
      fullNu_successor,←fixed_singleton_fullNu E I (nd n),ih (natCast_lt_omega0 n).le (natCast_lt_omega0 n)]
    simp only [depthOffset,Q,Z,Prod.fst,Prod.snd,add_zero,D,Nat.cast_one,one_mul,←add_assoc,
      mul_add_one]

theorem successor_epsilon_nu_eq_iff_kappa_eq {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (aW : a < infOp 1) :
    let c := nextEps a
    (∀ b≤ω, nuVal R c b=fixedOps.nu [c] b) ↔ kappaVal R c=fixedOps.kappa [] c := by
  let c := nextEps a
  have cA : c<A := HeightStopsExactKappaAlpha1Plus.nextEps_lt_A hR aA
  have C : IsEps c := nextEps_isEps a
  have m := muBase_one_nextEps aW
  have cW : c < infOp 1 := by
    have F := DotWilkenBridgeArithmetic.successorEps_band_arg (by simpa [infOp_one] using aW)
    obtain ⟨_,_,_,_,U⟩ := F
    simpa [infOp_one] using U
  change (∀ b≤ω, nuVal R c b=fixedOps.nu [c] b) ↔ kappaVal R c=fixedOps.kappa [] c
  constructor
  · intro N
    have D := N 0 zero_le
    rw [native_nu_full_at_mu_omega hR cA C (pureMu_eq_omega_at_nextEps hR aA)
      (zero_le : 0≤(ω:O)),repaired_nu_full_at_mu_omega C cW m (zero_le : 0≤(ω:O)),
      add_zero,mul_one,mul_one] at D
    exact D
  · intro K b B
    rw [native_nu_full_at_mu_omega hR cA C (pureMu_eq_omega_at_nextEps hR aA) B,
      repaired_nu_full_at_mu_omega C cW m B,K]

/-- At the next epsilon above BHO, agreement of μ alone cannot
settle even the first nonzero ν value. The entire ν comparison
detects exactly whether the first native host is BHO, provided the
native host has not already appeared earlier. -/
theorem BHO_successor_nu_agreement_iff_host {R : Rows}
    (hR : presents (·≤2) false R) (H : DotWilkenBridgeBHOKappaJump.a ≤ nativeChainIndex 1) :
    let a := DotWilkenBridgeBHOKappaJump.a
    let c := nextEps a
    (muVal R c=muBase 1 c) ∧
      ((∀ b≤ω, nuVal R c b=fixedOps.nu [c] b) ↔ nativeChainIndex 1=a) := by
  have aA := H.trans_lt (DotWilkenHeight.nativeChainIndex_lt_A 1)
  have aW := DotWilkenBridgeEpsilonGridIdentity.eps_first_sector_bho_inf
    (a:=DotWilkenBridgeBHOKappaJump.a) le_rfl
  exact ⟨pureMuBridge_nextEps hR aA aW,
    (successor_epsilon_nu_eq_iff_kappa_eq hR aA aW).trans
      (DotWilkenBridgeBHOKappaJump.BHO_nextEps_kappa_agreement_iff_host hR H)⟩

#print axioms BHO_successor_nu_agreement_iff_host
#print axioms repaired_nu_full_at_mu_omega
#print axioms successor_epsilon_nu_eq_iff_kappa_eq
end
end LogicUnity.CrossRepo.DotWilkenBridgeSuccessorEpsNu
