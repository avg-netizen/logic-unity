import LogicUnity.CrossRepo.DotWilkenBridgeFirstUnboundedTower

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstHostFanSupremum
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstUnboundedTower DotWilkenBridgeMinimalNativeGridFan
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeNativeBarTowerBounds
open DotWilkenBridgeEpsilonTowerEnvelope
open DotWilkenBridgeNativeTowerSaturation
open DotWilkenBridgeBHOFirstHostDiagnostic (BH)
noncomputable section
set_option maxHeartbeats 1450000

def FanHost (R : Rows) (n : Nat) (a : O) : Prop :=
  a<A ∧ (ω:O)^a=a ∧ ∃ ξ≤muVal R a, ∃ l : List O, l.length=n+1 ∧ GridChain a l ∧
    ∀ x∈l, ∃ y∈blockJBar R a ξ,x=y-nuVal R a ξ

def fanIndex (R : Rows) (n : Nat) : O := sInf {a | FanHost R n a}

theorem minimum_fan_host {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    IsLeast {a | FanHost R n a} (fanIndex R n) ∧ fanIndex R n<nativeChainIndex 1 := by
  obtain ⟨a,H,E,T⟩ := least_pure_fan_yields_relative_grid_chain hR (Nat.succ_pos n)
  have M : FanHost R n a := ⟨H.trans (nativeChainIndex_lt_A 1),E,T⟩
  have P : IsLeast {a | FanHost R n a} (fanIndex R n) := isLeast_csInf ⟨a,M⟩
  exact ⟨P,(P.2 M).trans_lt H⟩

theorem fan_host_beats_tower {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : Nat} (A' : a≤nativeChainIndex 1) (H : FanHost R (n+3) a) :
    tower a n<muVal R a := by
  obtain ⟨aA,E,i,I,l,len,L,F⟩ := H
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR A' E
  by_contra! W
  have P (x) (hx : x∈l) : x<tower a (n+2) := by
    obtain ⟨y,hy,rfl⟩ := F x hx
    exact bounded_mu_bounds_raw_native_bar hR aA E K n W I hy
  have J := grid_chain_length_lt_tower E (n+2) l L P
  rw [len] at J
  omega

/-- A single family of finite signed resemblance demands exhausts the
native height of the first proper three-chain host. It is not a
calculation of the individual least fan heights. -/
theorem first_native_host_sup_finite_fans {R : Rows} (hR : presents (·≤2) false R) :
    (⨆ n : Nat,fanIndex R n)=nativeChainIndex 1 := by
  have le : (⨆ n : Nat,fanIndex R n)≤nativeChainIndex 1 :=
    Ordinal.iSup_le (fun n=>(minimum_fan_host hR n).2.le)
  refine le.antisymm ?_
  by_contra! H
  obtain ⟨n,N⟩ := native_uniform_below_first_host hR H
  let a := fanIndex R (n+3)
  have P := minimum_fan_host hR (n+3)
  have U := fan_host_beats_tower hR P.2.le P.1.1
  exact U.not_ge (N a (Ordinal.le_iSup (fanIndex R) (n+3)) P.1.1.2.1)

def firstTower (F : O→O) (n : Nat) : O :=
  sInf {b | (ω:O)^b=b ∧ tower b n<F b}

theorem firstTower_sup_of_first_failure {F : O→O} {h : O}
    (U : ∀ z<h,UniformBelow F z)
    (P : ∀ n : Nat,∃ b<h, (ω:O)^b=b ∧ tower b n<F b) :
    (⨆ n : Nat,firstTower F n)=h := by
  have least (n : Nat) : IsLeast {b | (ω:O)^b=b ∧ tower b n<F b} (firstTower F n) := by
    obtain ⟨b,B,E,T⟩ := P n
    exact isLeast_csInf ⟨b,E,T⟩
  have le : (⨆ n : Nat,firstTower F n)≤h := Ordinal.iSup_le fun n=>by
    obtain ⟨b,B,E,T⟩ := P n
    exact ((least n).2 ⟨E,T⟩).trans B.le
  refine le.antisymm ?_
  by_contra! H
  obtain ⟨m,M⟩ := U _ H
  exact (least m).1.2.not_ge (M _ (Ordinal.le_iSup (firstTower F) m) (least m).1.1)

theorem first_native_host_sup_tower_hits {R : Rows} (hR : presents (·≤2) false R) :
    (⨆ n : Nat,firstTower (muVal R) n)=nativeChainIndex 1 :=
  firstTower_sup_of_first_failure (fun _ H=>native_uniform_below_first_host hR H)
    (arbitrary_native_tower_surpluses_below_first_host hR)

theorem BHO_sup_wilken_tower_hits :
    (⨆ n : Nat,firstTower (muBase 1) n)=BH := by
  apply firstTower_sup_of_first_failure
  · intro z Z
    obtain ⟨n,N⟩ := DotWilkenBridgeBHOArithmeticUpper.arithmetic_uniform_tower_below_BHO Z
    exact ⟨n,fun b B E=>(N b B E).le⟩
  · intro n
    have b0 := (DotAnswerCoreWall.admissible_epsilon DotWilkenBridgeBHOFirstHostDiagnostic.BHO_eps).1.pos
    obtain ⟨k,_,_,B,E,T⟩ := DotWilkenBridgeBHOArithmeticDonors.arithmetic_cofinal_tower_donors n b0
    exact ⟨_,B,E,T⟩

#print axioms first_native_host_sup_finite_fans
#print axioms first_native_host_sup_tower_hits
#print axioms BHO_sup_wilken_tower_hits
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstHostFanSupremum
