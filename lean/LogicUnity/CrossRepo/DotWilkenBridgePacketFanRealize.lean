import LogicUnity.CrossRepo.DotWilkenBridgePacketFanDecode
import LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
import LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketFanRealize
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgePairedFanLandmarks (fanCut)
open DotWilkenBridgeExactRelativeGridFan
open Wilken2021 (logend opow_logend tEnd_le)
open HeightStopsTerminalCaps (nextEps)
open DotWilkenBridgeNoAlignedTerminalLimit DotWilkenBridgeAllNonterminalWidths
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanDecode
open DotWilkenBridgePacketCalibration
open Wilken2021 (IsEps)
open private no_grid_between_consecutive translate_grid_cell_local_iso from
  LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
noncomputable section
set_option maxHeartbeats 2200000

/-- The least relative linked target chain fits at the sharp cutoff index.
Above that cutoff in μ, its exact roof is strictly inside the native wall. -/
theorem sharp_fan_at_cut {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a) (n : Nat)
    (H : fanCut a n≤muVal R a) :
    let v := nuVal R a (fanCut a n)
    let d := v+leastRack a (n+1)
    d∈blockJBar R a (fanCut a n) ∧ (fanCut a n<muVal R a → d<lhVal a) ∧
    LinkedTargets R v d (n+2) := by
  let η : O := (ω:O)^rootPower a n
  let q := fanCut a n
  let m := leastRack a (n+1)
  let v := nuVal R a q
  let d := v+m
  change d∈blockJBar R a q ∧ (q<muVal R a→d<lhVal a) ∧ LinkedTargets R v d (n+2)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have nt : (ω:O)^η<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le H
  have lim : IsSuccLimit η := isSuccLimit_omega0_opow (rootPower_pos E n)
  have S : ∃ j, relativeWallIndex a (a*η)=a*(j+1) := leastRack_successor_grid E (n+1)
  have P : powerCap R a η=m := (nonterminal_limit_cap_exact hR aA E lim nt).1 S
  have W : nuWidth R a ((ω:O)^η)=m := by
    rw [←powerWidthIdx_mul hR aA E nt,K,←powerCap,P]
  have below (J : q<muVal R a) : d<nuVal R a (q+1) := by
    have C := successor_power_exact_width_nonterminal hR aA E J
    rw [W,K] at C
    change nuWidth R a q=m+a at C
    rw [←nuWidth_endpoint hR aA E J,C,←add_assoc]
    exact lt_add_of_pos_right _ a1.pos
  have B : d∈blockJBar R a q := by
    by_cases J : q<muVal R a
    · rw [blockJBar,if_pos J]
      exact ⟨le_self_add,below J⟩
    · rw [blockJBar,if_neg J]
      have Eq := H.antisymm (le_of_not_gt J)
      obtain ⟨r,_,T⟩ := successor_power_terminal_residue hR aA E Eq
      change lhVal a=v+nuWidth R a ((ω:O)^η)+r at T
      rw [W] at T
      exact ⟨le_self_add,le_self_add.trans_eq T.symm⟩
  have BM (p : O) (P : p≤m) : v+p∈blockJBar R a q :=
    bar_bounds B le_self_add ((add_le_add_iff_left _).2 P)
  obtain ⟨l,len,G,Gm⟩ := grid_chain_minimum_attained E (n+1)
  have V := nuVal_mem_nuSet hR a1 aA ai H
  refine ⟨B,fun J=>(below J).trans_le
    (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt J)).1.2,
    l.map (v+·),by simpa [Nat.add_assoc] using len,?_,?_⟩
  · apply List.pairwise_map.2
    apply G.1.imp_of_mem
    intro p s hp hs Z
    obtain ⟨i,I⟩ := (G.2 p hp).2
    obtain ⟨j,J⟩ := (G.2 s hs).2
    have ip : 0 < i := pos_iff_ne_zero.2 (fun X=>(G.2 p hp).1.ne' (by rw [I,X,mul_zero]))
    have C : v+kappaVal R a*j+0∈blockJBar R a q := by rw [K,add_zero,←J]; exact BM s (Gm s hs)
    have T := (native_grid_to_residual hR aA E H (i:=i) (j:=j) (s:=0) ip
      (native_kappa_gt_one hR aA E).pos C).1.2
    have z0 : kIndex (0:O)=0 := by simpa using kIndex_nat 0
    simp only [z0,add_zero,K] at T
    change (DotAnswerCoreWall.rel1 a (a*i) (a*j)→R 1 (v+a*i) (v+a*j)) at T
    rw [←I,←J] at T
    exact ⟨(add_lt_add_iff_left _).2 Z.1,T Z.2⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hy
    have nd : kappaVal R a∣p := by rw [K]; exact (G.2 p hp).2
    exact ⟨lt_add_of_pos_right _ (G.2 p hp).1,(add_le_add_iff_left _).2 (Gm p hp),
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H).2 ⟨BM p (Gm p hp),dvd_add V.2.1 nd⟩⟩

/-- Fit an arbitrary bounded signed row-one payload in the first
positive cell of the same ν root as the sharp fan. -/
theorem sharp_fan_carries_signed_payload {R : Rows} (hR : presents (·≤2) false R)
    {a x t : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a) (n : Nat)
    (H : fanCut a n≤muVal R a)
    (X : 0<x) (XT : x≤t) (T : t<a) (XR : R 1 x t) :
    let v := nuVal R a (fanCut a n)
    let d := v+leastRack a (n+1)
    Packet R v (v+x) (v+t) d ∧ LocalIso R x t (v+·) ∧
      LinkedTargets R v d (n+2) ∧ (fanCut a n<muVal R a→d<lhVal a) := by
  let v := nuVal R a (fanCut a n)
  let m := leastRack a (n+1)
  let d := v+m
  obtain ⟨B,Room,F⟩ := sharp_fan_at_cut hR aA E K n H
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 aA ai H
  obtain ⟨j,J⟩ := V.2.1
  obtain ⟨k,KM⟩ := leastRack_successor_grid E (n+1)
  have aM : a≤m := (mul_one a).symm.trans_le
    ((mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one k))) a).trans_eq KM.symm)
  have d2 : R 2 v d := by
    have D : kappaVal R a∣m := by
      change kappaVal R a ∣ leastRack a (n+1)
      rw [K,KM]; exact dvd_mul_right _ _
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H).2 ⟨B,dvd_add V.2.1 D⟩
  have L : LocalIso R x t (v+·) := by
    simpa only [←J] using translate_grid_cell_local_iso (j:=j) hR aA E X (T.trans_eq K.symm)
  have N : ¬R 2 v (v+x) := by
    intro RX
    have D := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H).1 RX).2
    have C1 : kappaVal R a*j<v+x := J.symm.trans_lt (lt_add_of_pos_right v X)
    have C2 : v+x<kappaVal R a*(j+1) := by
      rw [mul_add_one,←J,K]
      exact (add_lt_add_iff_left _).2 (XT.trans_lt T)
    exact no_grid_between_consecutive (native_kappa_gt_one hR aA E).pos C1 C2 D
  exact ⟨⟨lt_add_of_pos_right _ X,(add_le_add_iff_left _).2 XT,
    (add_le_add_iff_left _).2 (T.le.trans aM),d2,(L x t le_rfl XT XT le_rfl).2.1.2 XR,N⟩,
    L,F,Room⟩

/-- The cutoff is not just an admissibility threshold: no strictly
earlier ν block can carry the linked grid chain of the same length. -/
theorem linked_fan_cannot_begin_before_sharp_cut {R : Rows}
    (hR : presents (·≤2) false R) {a i : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) (n : Nat) (H : fanCut a n≤muVal R a)
    (J : i<fanCut a n) (l : List O) (N : l.length=n+2) (G : GridChain a l)
    (L : ∀ x∈l, nuVal R a i+x∈blockJBar R a i) : False := by
  let η : O := (ω:O)^rootPower a n
  let p := rootPower a (n+1)
  let m := leastRack a (n+1)
  let j := logend i
  have ap := (admissible_epsilon E).1.pos
  have ηp : 0<η := opow_pos _ omega0_pos
  have nt : (ω:O)^η<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le H
  have lim : IsSuccLimit η := isSuccLimit_omega0_opow (rootPower_pos E n)
  have S : ∃ j, relativeWallIndex a (a*η)=a*(j+1) := leastRack_successor_grid E (n+1)
  have PC : powerCap R a η=m := (nonterminal_limit_cap_exact hR aA E lim nt).1 S
  have lt : i<muVal R a := J.trans_le H
  have Y : (ω:O)^j<fanCut a n := by
    rcases eq_zero_or_pos i with I|I
    · dsimp only [j]; rw [I,show logend (0:O)=0 by simp [logend],opow_zero]
      change (1:O)<ω^(η+1)
      exact (opow_zero (ω:O)).symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (zero_le.trans_lt (lt_add_one η)))
    · exact ((opow_logend I.ne').trans_le (tEnd_le I.ne')).trans_lt J
  have jη : j≤η := Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 Y)
  have w : nuWidth R a i≤m := by
    refine (normalized_native_width hR aA E K lt).trans_le ?_
    rcases jη.lt_or_eq with jj|eq
    · let d := a+rootPower a n
      have PE : (ω:O)^d=p := by rw [opow_add,E]; rfl
      have C : a<p := by
        change a<a*η
        have W := (isNormal_opow one_lt_omega0).strictMono (rootPower_pos E n)
        rw [opow_zero] at W
        simpa only [mul_one] using mul_lt_mul_of_pos_left W ap
      have lt' : a*j<(ω:O)^d := (mul_lt_mul_of_pos_left jj ap).trans_eq PE.symm
      exact ((native_cap_below_principal hR aA E (C.trans_eq PE.symm)
        (PE.trans_le (rootPower_below E (n+1)).le) lt' (Y.trans_le H)).trans_eq PE).le.trans
        (leastRack_root_le E (n+1))
    · change powerCap R a j≤m
      rw [eq,PC]
  have X (x : O) (xL : x∈l) : x<m := by
    have C := L x xL
    rw [blockJBar,if_pos lt,←nuWidth_endpoint hR aA E lt] at C
    exact ((add_lt_add_iff_left _).1 C.2).trans_le w
  let b := l.toFinset.sup id
  have mp : 0<m := (rootPower_pos E (n+1)).trans_le (leastRack_root_le E (n+1))
  have BD : b<m := (Finset.sup_lt_iff mp).2 fun x hx=>X x (List.mem_toFinset.1 hx)
  have C := grid_chain_minimum_top E (n+1) l b N G
    (fun x hx=>Finset.le_sup (f:=id) (List.mem_toFinset.2 hx))
  exact BD.not_ge C

#print axioms sharp_fan_at_cut
#print axioms sharp_fan_carries_signed_payload
#print axioms linked_fan_cannot_begin_before_sharp_cut
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketFanRealize
