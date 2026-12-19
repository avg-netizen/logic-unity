import LogicUnity.CrossRepo.DotWilkenBridgeMinimalNativeGridFan
import LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation
import LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticUpper
import LogicUnity.CrossRepo.DotWilkenBridgeBHOFirstHostDiagnostic

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstUnboundedTower
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A)
open RnKappaRecursion RnCarlsonRow2Recurrence
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
open DotWilkenBridgeEpsilonTowerEnvelope
open DotWilkenBridgeNativeTowerSaturation DotWilkenBridgeMinimalNativeGridFan
open DotWilkenBridgeBHOArithmeticUpper DotWilkenBridgeBHOArithmeticDonors
open DotWilkenBridgeBHOFirstHostDiagnostic (BH)
open HeightStopsTernaryVeblen (muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one
  kappa_fixed_of_eps_le_nativeChainIndex_one)
noncomputable section
set_option maxHeartbeats 1500000

theorem tower_sup_next_epsilon {a : O} (E : (ω:O)^a=a) :
    (⨆ n : Nat,tower a n)=nextEps a := by
  let c : O := ⨆ n : Nat,tower a n
  have ac : a<c := (lt_add_one a).trans_le (Ordinal.le_iSup (tower a) 0)
  have cE : (ω:O)^c=c := by
    have V : (ω:O)^c=(⨆ n : Nat,tower a (n+1)) := by
      unfold c
      rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
      rfl
    refine V.trans (le_antisymm (Ordinal.iSup_le fun i=>Ordinal.le_iSup (tower a) (i+1)) ?_)
    apply Ordinal.iSup_le
    intro i
    exact ((tower_strict E) (Nat.lt_succ_self i)).le.trans
      (Ordinal.le_iSup (fun n : Nat=>tower a (n+1)) i)
  exact (Ordinal.iSup_le (fun n=>(tower_below_next n).le)).antisymm (nextEps_le_of_lt_eps ac cE)

def UniformBelow (F : O→O) (z : O) : Prop :=
  ∃ n : Nat, ∀ b≤z, (ω:O)^b=b → F b≤tower b n

theorem native_uniform_below_first_host {R : Rows} (hR : presents (·≤2) false R)
    {z : O} (Z : z<nativeChainIndex 1) : UniformBelow (muVal R) z := by
  by_contra N
  let a : O := sInf {a : O | ¬UniformBelow (muVal R) a}
  have L : IsLeast {a : O | ¬UniformBelow (muVal R) a} a := isLeast_csInf ⟨z,N⟩
  have ah : a<nativeChainIndex 1 := (L.2 N).trans_lt Z
  have Bad : ∀ n : Nat, ∃ b≤a, (ω:O)^b=b ∧ tower b n<muVal R b := by
    have Q := L.1
    change ¬UniformBelow (muVal R) a at Q
    unfold UniformBelow at Q
    push Not at Q
    exact Q
  have Above (t : O) (T : t<a) : UniformBelow (muVal R) t :=
    not_not.1 fun F=>T.not_ge (L.2 F)
  have ExcludesA : ∃ n : Nat, (ω:O)^a=a → muVal R a≤tower a n := by
    by_cases E : (ω:O)^a=a
    · have H := muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR ah E
      rw [←tower_sup_next_epsilon E] at H
      obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 H
      exact ⟨n,fun _=>N.le⟩
    · exact ⟨0,fun F=>False.elim (E F)⟩
  obtain ⟨m,M⟩ := ExcludesA
  have supply (n : Nat) (t : O) (T : t<a) :
      ∃ b, t<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧ tower b n<muVal R b := by
    obtain ⟨k,K⟩ := Above t T
    obtain ⟨b,B,E,S⟩ := Bad (max n (max m k))
    have nb : tower b n<muVal R b :=
      ((tower_strict E).monotone (le_max_left _ _)).trans_lt S
    have b0 : t<b := by
      by_contra! U
      have Kb := K b U E
      exact S.not_ge (Kb.trans ((tower_strict E).monotone ((le_max_right m k).trans (le_max_right n _))))
    have b1 : b<a := by
      refine B.lt_of_ne ?_
      intro Eq
      subst b
      exact S.not_ge ((M E).trans ((tower_strict E).monotone ((le_max_left m k).trans (le_max_right n _))))
    exact ⟨b,b0,b1,E,kappa_fixed_of_eps_le_nativeChainIndex_one hR (b1.trans ah).le E,nb⟩
  have a0 : 0<a := by
    by_contra! H
    obtain ⟨b,B,E,_⟩ := Bad 0
    exact (admissible_epsilon E).1.pos.not_ge (B.trans H)
  have lim : IsSuccLimit a := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with O|⟨p,P⟩|M
    · exact False.elim (a0.ne' O)
    · obtain ⟨b,B,Q,_,_,_⟩ := supply 0 p ((lt_add_one p).trans_eq (by simpa only [Order.succ_eq_add_one] using P))
      exact False.elim ((add_one_le_of_lt B).not_gt (by simpa only [←P,Order.succ_eq_add_one] using Q))
    · exact M
  have E : (ω:O)^a=a := by
    apply le_antisymm _ (Ordinal.right_le_opow a one_lt_omega0)
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit lim]
    refine Ordinal.iSup_le fun u=>?_
    obtain ⟨b,ub,ba,B,_,_⟩ := supply 0 u.1 u.2
    exact (((isNormal_opow one_lt_omega0).strictMono ub).trans_eq B).le.trans ba.le
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah.le E
  have H := tower_supply_forces_next_epsilon hR (ah.trans (nativeChainIndex_lt_A 1)) E K supply
  exact (muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR ah E).not_ge H

theorem native_cofinal_tower_supply_at_first_host {R : Rows} (hR : presents (·≤2) false R) :
    TowerSupply R (nativeChainIndex 1) := by
  intro n z Z
  obtain ⟨m,M⟩ := native_uniform_below_first_host hR Z
  obtain ⟨b,B,E,U⟩ := arbitrary_native_tower_surpluses_below_first_host hR (max m n)
  have Z' : z<b := by
    by_contra! V
    exact U.not_ge ((M b V E).trans ((tower_strict E).monotone (le_max_left _ _)))
  exact ⟨b,Z',B,E,kappa_fixed_of_eps_le_nativeChainIndex_one hR B.le E,
    ((tower_strict E).monotone (le_max_right _ _)).trans_lt U⟩

theorem native_first_unbounded_tower {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {z | ¬UniformBelow (muVal R) z} (nativeChainIndex 1) := by
  constructor
  · intro H
    obtain ⟨n,N⟩ := H
    obtain ⟨a,ah,E,T⟩ := arbitrary_native_tower_surpluses_below_first_host hR n
    exact T.not_ge (N a ah.le E)
  · intro z H
    by_contra! K
    exact H (native_uniform_below_first_host hR K)

theorem wilken_first_unbounded_tower :
    IsLeast {z | ¬UniformBelow (muBase 1) z} BH := by
  constructor
  · intro H
    obtain ⟨n,N⟩ := H
    obtain ⟨j,_,_,J,E,T⟩ := arithmetic_cofinal_tower_donors n (show (0:O)<BH from
      (admissible_epsilon DotWilkenBridgeBHOFirstHostDiagnostic.BHO_eps).1.pos)
    exact T.not_ge (N (donor j) J.le E)
  · intro z H
    by_contra! K
    obtain ⟨n,N⟩ := arithmetic_uniform_tower_below_BHO K
    exact H ⟨n,fun b B E=>(N b B E).le⟩

theorem early_host_forces_cofinal_native_excess {R : Rows} (hR : presents (·≤2) false R)
    (H : nativeChainIndex 1<BH) :
    ∀ z<nativeChainIndex 1, ∃ b, z<b ∧ b<nativeChainIndex 1 ∧
      (ω:O)^b=b ∧ muBase 1 b<muVal R b := by
  obtain ⟨n,N⟩ := arithmetic_uniform_tower_below_BHO H
  intro z Z
  obtain ⟨b,tb,bh,E,_,T⟩ := native_cofinal_tower_supply_at_first_host hR n z Z
  exact ⟨b,tb,bh,E,(N b bh.le E).trans T⟩

#print axioms native_uniform_below_first_host
#print axioms native_cofinal_tower_supply_at_first_host
#print axioms native_first_unbounded_tower
#print axioms wilken_first_unbounded_tower
#print axioms early_host_forces_cofinal_native_excess
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstUnboundedTower
