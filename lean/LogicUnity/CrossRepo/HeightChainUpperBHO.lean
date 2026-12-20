import LogicUnity.CrossRepo.HeightWilkenPatternLower
import LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO
import LogicUnity.CrossRepo.ConeWilkenUpperExact

/-!
# First host equality and the closed lower half of HEIGHT

Combine the pure pattern obstruction on every tower with the full
epsilon computation below Bachmann–Howard. Both inequalities are
unconditional. The comparison is made at the native index, which
also identifies the first restart and wall.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup)
open RnChainVeblenCube (chainValue)
open HeightWilkenPattern
private abbrev O := Ordinal.{0}
variable {R : Rows} {a b x y : O} {n m k : ℕ}

open HeightStopsTerminalCaps (nextEps TerminalCapClosed)
open DotAnswerCoreWall (A)
open RnCarlsonRow2Recurrence (muVal nuVal)
open RnKappaRecursion (kappaVal lhVal)
open RoadmapHeight (Stops Rich)
open NativeMuFirstLevel
open WilkenBridgeFullBelowBHO

theorem host : nativeChainIndex 1 = towerID 1 :=
  le_antisymm (nativeChainIndex_one_le_BHO RnWilken313.presents_rows)
    (towerID_le_nativeChainIndex 1)

theorem chain : chainValue 3 = nextEps (towerID 1) * (ω + 1) := by
  rw [chainValue_three RnWilken313.presents_rows,host]

theorem interval : towerID 1 < chainValue 3 ∧ chainValue 3 < towerID 2 := by
  refine ⟨towerID_lt_chainValue 1,?_⟩
  rw [towerID_eq_thetaSup]
  exact (chainValue_three_lt_thetaSup_three RnWilken313.presents_rows).2

theorem test (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O)^α = α ∧ nextEps α ≤ muVal R α} (towerID 1) :=
  host ▸ nativeChainIndex_one_isLeast_mu hR

theorem data (hR : presents (· ≤ 2) false R) :
    let t := towerID 1
    let L := nextEps t
    kappaVal R t = t ∧ muVal R t = L ∧ muVal R t = muBase 1 t ∧
      nuVal R t (muVal R t) = L ∧ lhVal t = chainValue 3 := by
  have d := nativeChainIndex_one_data hR
  rw [host] at d
  refine ⟨d.1,d.2.1,d.2.1.trans HeightRichWilkenMuTowerExact.muBase_one_towerID_one.symm,
    d.2.2.2.1,?_⟩
  rw [d.2.2.2.2,chain]
  have h : (1:O) + (ω + 1) = ω + 1 := by rw [←add_assoc,one_add_omega0]
  exact (show nextEps (towerID 1) + nextEps (towerID 1) * (ω+1) = _ by
    simpa only [mul_add,mul_one] using congrArg (fun x => nextEps (towerID 1) * x) h)

theorem intrinsic (hR : presents (· ≤ 2) false R) :
    let t := towerID 1
    Stops R t ∧ TerminalCapClosed R t ∧ t < coreBound ∧ ¬ Stops R (nextEps t) ∧
      kappaVal R (nextEps t) = nextEps t * nextEps t ∧ Stops R (nextEps t * nextEps t) := by
  rcases BHO_dichotomy hR with ⟨_,u,_,c,v,_,w,z,_,s⟩ | ⟨l,_⟩
  · exact ⟨u,c,v,w,z,s⟩
  · exact (l.ne host).elim

theorem pointed_lower : DotBuchholzReference.O ≤ coreBound :=
  ConeWilkenUpper.W_eq_O ▸ W_le_C

theorem pointed_iff (hR : presents (· ≤ 2) false R) :
    coreBound = DotBuchholzReference.O ↔ Rich R (oneInf stdΩ) := by
  rw [←ConeWilkenUpper.W_eq_O,RoadmapHeight.rich_iff hR]
  exact ⟨Eq.le, fun u => le_antisymm u W_le_C⟩


end LogicUnity.CrossRepo.HeightChainUpper

#print axioms LogicUnity.CrossRepo.HeightChainUpper.host
#print axioms LogicUnity.CrossRepo.HeightChainUpper.chain
#print axioms LogicUnity.CrossRepo.HeightChainUpper.interval
#print axioms LogicUnity.CrossRepo.HeightChainUpper.test
#print axioms LogicUnity.CrossRepo.HeightChainUpper.data
#print axioms LogicUnity.CrossRepo.HeightChainUpper.intrinsic
#print axioms LogicUnity.CrossRepo.HeightChainUpper.pointed_lower
#print axioms LogicUnity.CrossRepo.HeightChainUpper.pointed_iff

