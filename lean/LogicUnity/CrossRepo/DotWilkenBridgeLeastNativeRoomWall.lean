import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
import LogicUnity.CrossRepo.DotWilkenBridgeBoundedRoomReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeBoundedRoomReflection
open AnswerCoreFirstChainThreshold
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
noncomputable section
set_option maxHeartbeats 1600000

def ExactCycleRoom (R : Rows) (m b : O) : Prop :=
  b<FirstChartBeyondCycle R ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b m

def leastRoomHost (R : Rows) (m : O) : O := sInf {b | ExactCycleRoom R m b}

theorem least_room_host {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) :
    IsLeast {b | ExactCycleRoom R m b} (leastRoomHost R m) := by
  obtain ⟨b,_,B,E,M',T⟩ := first_restart_has_cofinal_earlier_rooms hR m m M M
  exact isLeast_csInf ⟨b,B,E,M',T⟩

private theorem one_add_absorbed {m : O} (I : (ω:O)≤m) : 1+m=m := by
  have H := Ordinal.add_sub_cancel_of_le I
  calc
    1+m=1+(ω+(m-ω)) := congrArg (fun x : O=>1+x) H.symm
    _=m := by rw [←add_assoc,one_add_omega0,H]

theorem least_room_host_exact_wall {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (M : m<FirstChartBeyondCycle R) (Nat : (ω:O)≤m) (Cm : m∈canonicalRange 2) :
    let b := leastRoomHost R m
    lhVal b=b^ω+b*(b*ω+1)+m := by
  let b := leastRoomHost R m
  obtain ⟨⟨B,E,T,S⟩,L⟩ := least_room_host hR M
  change b<FirstChartBeyondCycle R at B
  change IsEps b at E
  have bH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have bA := bH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le E
  have Q : idx b≤muVal R b := (idx_power E).trans_le T.ge
  have N := nu_limit_power hR bA E K Q
  have V := S.2
  rw [N,offset,←add_assoc] at V
  refine V.antisymm' (le_of_not_gt fun G=>?_)
  have Lim : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps E).pos
  have S' : Room R b (m+1) := by
    refine ⟨Lim.add_one_lt S.1,?_⟩
    rw [N,offset,←add_assoc,←add_assoc]
    exact Order.add_one_le_of_lt G
  have m1 : 1+m<m+1 := (one_add_absorbed Nat).trans_lt (lt_add_one m)
  obtain ⟨a,ab,Ea,Ta,Sa⟩ := canonical_rank_strictly_inside_room_occurs_earlier
    hR B.le E T S' Cm (omega0_pos.trans_le Nat) m1
  exact ab.not_ge (L ⟨ab.trans B,Ea,Ta,Sa⟩)

theorem least_room_hosts_strict {R : Rows} (hR : presents (·≤2) false R)
    {m n : O} (Mn : m<n) (N : n<FirstChartBeyondCycle R)
    (Nat : (ω:O)≤m) (Cm : m∈canonicalRange 2) :
    leastRoomHost R m<leastRoomHost R n := by
  have M := Mn.trans N
  let b := leastRoomHost R m
  let c := leastRoomHost R n
  obtain ⟨B,L⟩ := least_room_host hR M
  obtain ⟨C,_⟩ := least_room_host hR N
  change ExactCycleRoom R m b at B
  change ExactCycleRoom R n c at C
  have S : Room R c m := ⟨Mn.trans C.2.2.2.1,
    (add_le_add_right (add_le_add_right Mn.le _) _).trans C.2.2.2.2⟩
  have kl : b≤c := L ⟨C.1,C.2.1,C.2.2.1,S⟩
  refine kl.lt_of_ne ?_
  intro eq
  have RN : Room R b n := eq.symm ▸ C.2.2.2
  have h := B.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have k := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR h.le B.2.1
  have V := nu_limit_power hR (h.trans (nativeChainIndex_lt_A 1)) B.2.1 k
    ((idx_power B.2.1).trans_le B.2.2.1.ge)
  have W := RN.2
  rw [V,offset,←add_assoc,least_room_host_exact_wall hR M Nat Cm] at W
  exact Mn.not_ge ((add_le_add_iff_left _).1 W)

#print axioms least_room_host_exact_wall
#print axioms least_room_hosts_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
