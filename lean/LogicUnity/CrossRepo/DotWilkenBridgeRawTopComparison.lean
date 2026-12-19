import LogicUnity.CrossRepo.DotWilkenBridgeCarlsonPureFan
import LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeRawTopComparison
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgePairedCofinality DotWilkenBridgeFirstHostFanSupremum
open DotWilkenBridgePairedWall DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeWilkenExactFanLandmarks DotWilkenBridgeFirstArithmeticWall
open Wilken2021W98RecursiveEmptyScopeKappa
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1450000

def carlsonTop (R : Rows) (n : Nat) : O := lhVal (nBase R n)
def wilkenTop (n : Nat) : O := (trackingPair [] (wBase n)).total

theorem native_top_bounds {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    nBase R n≤carlsonTop R n ∧ carlsonTop R n<nativeChainIndex 1 := by
  let a := nBase R n
  obtain ⟨M,H⟩ := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.2.1
  have aA : a<A := M.1.1
  have K : kappaVal R a=a := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.le E
  have J := (laws hR).le (kappaVal_spec hR aA).2.1.1
  have U := lhVal_lt_kappaVal_of_lt hR H (nativeChainIndex_lt_A 1)
  rw [(NativeMuFirstLevel.nativeChainIndex_one_data hR).1] at U
  change a≤lhVal a ∧ lhVal a<nativeChainIndex 1
  rw [K] at J
  exact ⟨J,U⟩

theorem wilken_top_bounds (n : Nat) :
    wBase n≤wilkenTop n ∧ wilkenTop n<nextEps (wBase n) ∧ wilkenTop n<towerID 1 := by
  let b := wBase n
  have E : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have K := first_sector_epsilon_grid_identity E (wBase_lt_host n).le
  have L : wilkenTop n<nextEps b := global_wilken_wall_below_nextEps_of_before_BHO E (wBase_lt_host n)
  have K' : (trackingPair [] b).1=b := K
  have B : b≤wilkenTop n := by
    change b≤(trackingPair [] b).1+(trackingPair [] b).2
    rw [K']
    exact le_self_add
  have e' : IsEps (wBase (n+1)) := (wilken_first_exact_grid_fan_cut (n+1)).1.2.1
  exact ⟨B,L,(L.trans_le (nextEps_le_of_lt_eps (wBase_strict (Nat.lt_succ_self n)) e')).trans
    (wBase_lt_host (n+1))⟩

theorem full_tops_compare_like_landmarks {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    (carlsonTop R n<wilkenTop n ↔ nBase R n<wBase n) ∧
    (carlsonTop R n=wilkenTop n ↔ nBase R n=wBase n) ∧
    (wilkenTop n<carlsonTop R n ↔ wBase n<nBase R n) := by
  let a := nBase R n
  let b := wBase n
  have NA := native_top_bounds hR n
  have WA := wilken_top_bounds n
  have B : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have E : IsEps a := (minimum_fan_host hR (n+1)).1.1.2.1
  have LT : a<b → carlsonTop R n<wilkenTop n := by
    intro J
    apply lt_of_lt_of_le _ WA.1
    by_cases S : nativeChainIndex 1≤b
    · exact NA.2.trans_le S
    · have T := lt_of_not_ge S
      have bA := T.trans (nativeChainIndex_lt_A 1)
      have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR T.le B
      exact (lhVal_lt_kappaVal_of_lt hR J bA).trans_eq K
  have EQ : a=b → carlsonTop R n=wilkenTop n := fun J=>by
    have F := matched_landmark_full_wall hR n J
    change lhVal a=(trackingPair [] b).total
    rw [J]
    exact F
  have GT : b<a → wilkenTop n<carlsonTop R n := fun J=>
    (WA.2.1.trans_le (nextEps_le_of_lt_eps J E)).trans_le NA.1
  refine ⟨⟨?_,LT⟩,⟨?_,EQ⟩,⟨?_,GT⟩⟩
  · intro L
    rcases lt_trichotomy a b with J|J|J
    · exact J
    · exact (L.ne (EQ J)).elim
    · exact (L.not_gt (GT J)).elim
  · intro L
    rcases lt_trichotomy a b with J|J|J
    · exact ((LT J).ne L).elim
    · exact J
    · exact ((GT J).ne L.symm).elim
  · intro L
    rcases lt_trichotomy a b with J|J|J
    · exact (L.not_gt (LT J)).elim
    · exact (L.ne (EQ J).symm).elim
    · exact J

theorem native_host_is_sup_Carlson_tops {R : Rows} (hR : presents (·≤2) false R) :
    (⨆ n : Nat,carlsonTop R n)=nativeChainIndex 1 := by
  refine le_antisymm (Ordinal.iSup_le fun n=>(native_top_bounds hR n).2.le) ?_
  rw [←nBase_sup hR]
  exact Ordinal.iSup_le fun n=>(native_top_bounds hR n).1.trans (Ordinal.le_iSup (carlsonTop R) n)

theorem BHO_is_sup_Wilken_tops : (⨆ n : Nat,wilkenTop n)=towerID 1 := by
  refine le_antisymm (Ordinal.iSup_le fun n=>(wilken_top_bounds n).2.2.le) ?_
  rw [←wBase_sup]
  exact Ordinal.iSup_le fun n=>(wilken_top_bounds n).1.trans (Ordinal.le_iSup wilkenTop n)

#print axioms native_top_bounds
#print axioms wilken_top_bounds
#print axioms full_tops_compare_like_landmarks
#print axioms native_host_is_sup_Carlson_tops
#print axioms BHO_is_sup_Wilken_tops
end
end LogicUnity.CrossRepo.DotWilkenBridgeRawTopComparison

