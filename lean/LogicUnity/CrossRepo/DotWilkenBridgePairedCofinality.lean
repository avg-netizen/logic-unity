import LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull

namespace LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstHostFanSupremum DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgeExactRelativeGridFan DotWilkenBridgePairedFanLandmarks
open DotWilkenBridgeWilkenExactFanLandmarks DotWilkenBridgeBHOArithmeticDonors
open DotWilkenBridgeFirstUnboundedTower
noncomputable section
set_option maxHeartbeats 1250000

def nBase (R : Rows) (n : Nat) : O := fanIndex R (n+1)
def wBase (n : Nat) : O := donor (n+2)

theorem nBase_lt_host {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    nBase R n<nativeChainIndex 1 := (minimum_fan_host hR (n+1)).2

theorem wBase_lt_host (n : Nat) : wBase n<towerID 1 := donor_lt_BHO _

theorem nBase_sup {R : Rows} (hR : presents (·≤2) false R) :
    (⨆ n : Nat,nBase R n)=nativeChainIndex 1 := by
  refine (Ordinal.iSup_le (fun n=>(nBase_lt_host hR n).le)).antisymm ?_
  by_contra! H
  obtain ⟨n,N⟩ := native_uniform_below_first_host hR H
  let a := nBase R (n+2)
  have P := minimum_fan_host hR (n+3)
  have U := fan_host_beats_tower hR P.2.le P.1.1
  exact U.not_ge (N a (Ordinal.le_iSup (nBase R) (n+2)) P.1.1.2.1)

theorem wBase_sup : (⨆ n : Nat,wBase n)=towerID 1 := by
  refine (Ordinal.iSup_le fun n=>(wBase_lt_host n).le).antisymm ?_
  by_contra! H
  obtain ⟨k,K,L,_,_,_⟩ := arithmetic_cofinal_tower_donors 0 H
  have E : k-2+2=k := by omega
  exact L.not_ge (by
    have D := Ordinal.le_iSup wBase (k-2)
    rwa [wBase,E] at D)

private theorem host_of_grid {R : Rows} {a : O} {n : Nat} (aA : a<A) (E : IsEps a)
    (F : GridFanHere R a n) : FanHost R (n+1) a := by
  obtain ⟨i,I,l,len,C,L⟩ := F
  exact ⟨aA,E,i,I,l,len,C,fun x hx=>⟨_,L x hx,(Ordinal.add_sub_cancel _ _).symm⟩⟩

private theorem grid_of_host {R : Rows} {a : O} {n : Nat} (F : FanHost R (n+1) a) :
    GridFanHere R a n := by
  obtain ⟨_,_,ξ,X,l,Len,G,W⟩ := F
  exact ⟨ξ,X,l,Len,G,fun z hz=>by
    obtain ⟨y,hy,rfl⟩ := W z hz
    rw [Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower hy)]
    exact hy⟩

private theorem root_strict_succ {a : O} (E : IsEps a) (n : Nat) :
    rootPower a n<rootPower a (n+1) := by
  induction n with
  | zero =>
    change a<a*(ω:O)^a
    rw [show (ω:O)^a=a from E]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (one_lt_of_eps E) (one_lt_of_eps E).pos)
  | succ n IH =>
    exact mul_lt_mul_of_pos_left ((isNormal_opow one_lt_omega0).strictMono IH) (one_lt_of_eps E).pos

private theorem cut_strict_succ {a : O} (E : IsEps a) (n : Nat) : fanCut a n<fanCut a (n+1) := by
  unfold fanCut
  apply (isNormal_opow one_lt_omega0).strictMono
  exact (Order.add_one_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (root_strict_succ E n))).trans_lt (lt_add_one _)

theorem nBase_strict {R : Rows} (hR : presents (·≤2) false R) : StrictMono (nBase R) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let a := nBase R n
  let b := nBase R (n+1)
  obtain ⟨M,aH⟩ := minimum_fan_host hR (n+1)
  obtain ⟨N,bH⟩ := minimum_fan_host hR (n+1+1)
  have Ea : IsEps a := M.1.2.1
  have Eb : IsEps b := N.1.2.1
  have bA : b<A := N.1.1
  have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le Eb
  have Qb : muVal R b=fanCut b (n+1) := (native_fan_minimum_cut_and_wall hR (n+1)).1
  have Qa : muVal R a=fanCut a n := (native_fan_minimum_cut_and_wall hR n).1
  have L : a≤b := M.2 (host_of_grid bA Eb
    ((native_grid_fan_exact_cut hR bA Eb Kb n).2 ((cut_strict_succ Eb n).le.trans_eq Qb.symm)))
  refine L.lt_of_ne ?_
  intro J
  have D := Qa.symm.trans ((congrArg (muVal R) J).trans (Qb.trans (congrArg (fun x=>fanCut x (n+1)) J.symm)))
  exact (cut_strict_succ Ea n).ne D

theorem wBase_strict : StrictMono wBase := fun _ _ L=>donorStrict (by omega)

theorem early_all_late_native_minima_surplus {R : Rows} (hR : presents (·≤2) false R)
    (L : nativeChainIndex 1<towerID 1) :
    ∃ k,∀ n≥k,muBase 1 (nBase R n)<muVal R (nBase R n) := by
  rw [←wBase_sup] at L
  obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.1 L
  exact ⟨k,fun n N=>(paired_fan_landmarks hR n).2.1 ((nBase_lt_host hR n).trans
    (K.trans_le (wBase_strict.monotone N)))⟩

theorem late_all_late_wilken_minima_deficit {R : Rows} (hR : presents (·≤2) false R)
    (L : towerID 1<nativeChainIndex 1) :
    ∃ k,∀ n≥k,muVal R (wBase n)<muBase 1 (wBase n) := by
  rw [←nBase_sup hR] at L
  obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.1 L
  exact ⟨k,fun n N=>(paired_fan_landmarks hR n).2.2 ((wBase_lt_host n).trans
    (K.trans_le ((nBase_strict hR).monotone N)))⟩

theorem same_hosts_iff_cut_interleaving {R : Rows} (hR : presents (·≤2) false R) :
    nativeChainIndex 1=towerID 1 ↔
    (∀ n,∃ m,nBase R n<wBase m) ∧ (∀ n,∃ m,wBase n<nBase R m) := by
  constructor
  · intro L
    exact ⟨fun n=>Ordinal.lt_iSup_iff.1 ((nBase_lt_host hR n).trans_eq (L.trans wBase_sup.symm)),
      fun n=>Ordinal.lt_iSup_iff.1 ((wBase_lt_host n).trans_eq (L.symm.trans (nBase_sup hR).symm))⟩
  · rintro ⟨F,G⟩
    rw [←nBase_sup hR,←wBase_sup]
    exact le_antisymm (Ordinal.iSup_le fun n=>by
      obtain ⟨m,M⟩ := F n
      exact M.le.trans (Ordinal.le_iSup wBase m)) (Ordinal.iSup_le fun n=>by
      obtain ⟨m,M⟩ := G n
      exact M.le.trans (Ordinal.le_iSup (nBase R) m))

theorem same_hosts_of_unbounded_matching_landmarks {R : Rows} (hR : presents (·≤2) false R)
    (J : ∀ n,∃ m≥n,nBase R m=wBase m) :
    nativeChainIndex 1=towerID 1 := by
  apply (same_hosts_iff_cut_interleaving hR).2
  constructor
  · intro n
    obtain ⟨m,M,E⟩ := J (n+1)
    exact ⟨m,((nBase_strict hR) (show n<m by omega)).trans_eq E⟩
  · intro n
    obtain ⟨m,M,E⟩ := J (n+1)
    exact ⟨m,(wBase_strict (show n<m by omega)).trans_eq E.symm⟩

#print axioms nBase_strict
#print axioms nBase_sup
#print axioms wBase_sup
#print axioms early_all_late_native_minima_surplus
#print axioms late_all_late_wilken_minima_deficit
#print axioms same_hosts_iff_cut_interleaving
#print axioms same_hosts_of_unbounded_matching_landmarks
end
end LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality

