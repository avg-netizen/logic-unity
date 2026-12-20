import LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
import LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartRoomOrbit
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeRestartResidualSeed DotWilkenBridgeRestartAccumulation
open DotWilkenBridgeLeastNativeRoomWall
open AnswerCoreFirstChainThreshold
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
noncomputable section
set_option maxHeartbeats 1800000

def raiseRoomRank (R : Rows) (m : O) : O := lhVal (leastRoomHost R m)

def roomOrbit (R : Rows) (m : O) : ℕ → O
  | 0 => m
  | n+1 => raiseRoomRank R (roomOrbit R m n)

theorem room_rank_raise_bounds {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) :
    m<leastRoomHost R m ∧ leastRoomHost R m≤raiseRoomRank R m ∧
      raiseRoomRank R m<FirstChartBeyondCycle R ∧ raiseRoomRank R m∈canonicalRange 2 := by
  let b := leastRoomHost R m
  have H : ExactCycleRoom R m b := (least_room_host hR M).1
  have βA := (firstChartBeyondCycle_spec hR).1.1
  have bA := H.1.trans βA
  have K := (firstChartBeyondCycle_is_native_wall hR).1
  exact ⟨H.2.2.2.1,(le_kappaVal hR bA).trans (kappaVal_le_lhVal hR bA),
    (lhVal_lt_kappaVal_of_lt hR H.1 βA).trans_eq K,lhVal_mem bA⟩

theorem room_orbit_invariants {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) (W : (ω:O)≤m) (C : m∈canonicalRange 2) :
    ∀ n, (ω:O)≤roomOrbit R m n ∧ roomOrbit R m n<FirstChartBeyondCycle R ∧
      roomOrbit R m n∈canonicalRange 2 := by
  intro n
  induction n with
  | zero => exact ⟨W,M,C⟩
  | succ n J =>
    obtain ⟨P,Q,S,T⟩ := room_rank_raise_bounds hR J.2.1
    exact ⟨J.1.trans (P.le.trans Q),S,T⟩

theorem first_restart_is_sup_least_room_wall_orbit {R : Rows}
    (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) (W : (ω:O)≤m) (C : m∈canonicalRange 2) :
    FirstChartBeyondCycle R=⨆ n : ℕ,roomOrbit R m n := by
  let x := roomOrbit R m
  let y := fun n => leastRoomHost R (x n)
  let a := ⨆ n,x n
  have V := room_orbit_invariants hR M W C
  have I (n : Nat) : x n<y n ∧ y n≤x (n+1) := by
    have U := room_rank_raise_bounds hR (V n).2.1
    exact ⟨U.1,U.2.1⟩
  have xy : a=⨆ n,y n := by
    refine le_antisymm (Ordinal.iSup_le fun n=>(I n).1.le.trans (Ordinal.le_iSup y n))
      (Ordinal.iSup_le fun n=>(I n).2.trans (Ordinal.le_iSup x (n+1)))
  have yE (n : Nat) : IsEps (y n) := ((least_room_host hR (V n).2.1).1 :
    ExactCycleRoom R (x n) (y n)).2.1
  have E : IsEps a := by
    change (ω:O)^a=a
    rw [xy,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    exact congrArg (fun f : Nat → O=>⨆ n,f n) (funext yE)
  have Ab : a≤FirstChartBeyondCycle R := Ordinal.iSup_le fun n=>(V n).2.1.le
  have H : RestartAccum R a := by
    refine ⟨Ab.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR).le,E,?_⟩
    intro z r Z Q
    obtain ⟨n, J⟩ := Ordinal.lt_iSup_iff.1 (show max z r<a from max_lt Z Q)
    have jz := (le_max_left z r).trans_lt J
    have jr := (le_max_right z r).trans_lt J
    have S : ExactCycleRoom R (x n) (y n) := (least_room_host hR (V n).2.1).1
    have ya : y n<a := ((I n).2.trans_lt (I (n+1)).1).trans_le
      ((I (n+1)).2.trans (Ordinal.le_iSup x (n+1+1)))
    have room : Room R (y n) r := ⟨jr.trans (I n).1,
      (add_le_add_right (add_le_add_right jr.le _) _).trans S.2.2.2.2⟩
    exact ⟨y n,jz.trans (I n).1,ya,S.2.1,S.2.2.1,room⟩
  exact ((first_native_restart_is_first_room_accumulation hR).2 H).antisymm Ab

theorem room_orbit_step_exact {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) (W : (ω:O)≤m) (C : m∈canonicalRange 2)
    (n : Nat) :
    let b := leastRoomHost R (roomOrbit R m n)
    roomOrbit R m (n+1)=b^ω+b*(b*ω+1)+roomOrbit R m n := by
  obtain ⟨W',M',C'⟩ := room_orbit_invariants hR M W C n
  exact least_room_host_exact_wall hR M' W' C'

#print axioms first_restart_is_sup_least_room_wall_orbit
#print axioms room_orbit_step_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartRoomOrbit
