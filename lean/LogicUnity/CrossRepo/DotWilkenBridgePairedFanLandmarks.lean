import LogicUnity.CrossRepo.DotWilkenBridgePureFanRelocation
import LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection
import LogicUnity.CrossRepo.DotWilkenBridgeFirstHostFanSupremum
import LogicUnity.CrossRepo.DotWilkenBridgeExactFanCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeWilkenExactFanLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstHostFanSupremum DotWilkenBridgePureFanRelocation DotWilkenBridgePureFanReflection
open DotWilkenBridgeExactRelativeGridFan DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeWilkenExactFanLandmarks DotWilkenBridgeBHOArithmeticDonors
noncomputable section
set_option maxHeartbeats 1700000

def fanCut (a : O) (n : Nat) : O := (ω:O)^((ω:O)^rootPower a n+1)

theorem native_fan_minimum_cut_and_wall {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    let a := fanIndex R (n+1)
    muVal R a=fanCut a n ∧ lhVal a=nuVal R a (fanCut a n)+leastRack a (n+1) := by
  let a := fanIndex R (n+1)
  let η : O := (ω:O)^rootPower a n
  let q := fanCut a n
  let v := nuVal R a q
  let m := leastRack a (n+1)
  change muVal R a=q ∧ lhVal a=v+m
  obtain ⟨M,ah⟩ := minimum_fan_host hR (n+1)
  obtain ⟨aA,E,ξ,X,l,Len,G,W⟩ := M.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah.le E
  have H : q≤muVal R a := (native_grid_fan_exact_cut hR aA E K n).1
    ⟨ξ,X,l,Len,G,fun z hz=>by
      obtain ⟨y,hy,rfl⟩ := W z hz
      rw [Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower hy)]
      exact hy⟩
  have nt : (ω:O)^η<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le H
  have lim : IsSuccLimit η := isSuccLimit_omega0_opow (rootPower_pos E n)
  have S : ∃ j,relativeWallIndex a (a*η)=a*(j+1) := leastRack_successor_grid E (n+1)
  have P : powerCap R a η=m := (nonterminal_limit_cap_exact hR aA E lim nt).1 S
  have Width : nuWidth R a ((ω:O)^η)=m := by
    rw [←powerWidthIdx_mul hR aA E nt,K,←powerCap,P]
  obtain ⟨list,len,Chain,Bound⟩ := grid_chain_minimum_attained E (n+1)
  have no (V : v<lhVal a) (I : ∀ x∈list,v+x∈blockJBar R a q)
      (L : ∀ x∈list,v+x<lhVal a) : False := by
    obtain ⟨u,ua,F⟩ := reflected_grid_fan_before_base hR aA E K H V list Chain I L
    have uh := ua.trans ah
    have N : 0<list.length := by rw [len]; omega
    obtain ⟨b,bu,Be,G⟩ := pure_fan_yields_smaller_relative_host hR N uh F
    rw [len] at G
    have T : FanHost R (n+1) b := ⟨bu.trans (ua.trans aA),Be,G⟩
    exact (bu.trans ua).not_ge (M.2 T)
  have eq : muVal R a=q := by
    refine H.antisymm' ?_
    by_contra! J
    have S : nuWidth R a q=m+a := by
      change nuWidth R a ((ω:O)^(η+1))=m+a
      rw [successor_power_exact_width_nonterminal hR aA E J,Width,K]
    have edge := nuWidth_endpoint hR aA E J
    rw [S] at edge
    have G : nuVal R a (q+1)≤lhVal a :=
      (nuVal_mem_nuSet hR (admissible_epsilon E).1 aA (admissible_epsilon E).2
        (Order.add_one_le_of_lt J)).1.2
    have r (x) (hx : x∈list) : v+x<nuVal R a (q+1) := by
      rw [←edge]
      exact (add_lt_add_iff_left _).2 ((Bound x hx).trans_lt
        (lt_add_of_pos_right m (admissible_epsilon E).1.pos))
    have V : v<lhVal a := by
      apply lt_of_lt_of_le _ G
      rw [←edge]
      exact lt_add_of_pos_right _ ((lt_add_of_pos_right m (admissible_epsilon E).1.pos).pos)
    refine no V ?_ (fun x hx=>(r x hx).trans_le G)
    intro x hx
    unfold blockJBar
    rw [if_pos J]
    exact ⟨le_self_add,r x hx⟩
  refine ⟨eq,?_⟩
  obtain ⟨r,_,End⟩ := successor_power_terminal_residue hR aA E eq.symm
  rw [Width] at End
  have base : v+m≤lhVal a := le_self_add.trans_eq End.symm
  refine base.antisymm' ?_
  by_contra! F
  have vl : v<lhVal a := le_self_add.trans_lt F
  refine no vl ?_ (fun x hx=>((add_le_add_iff_left _).2 (Bound x hx)).trans_lt F)
  intro x hx
  unfold blockJBar
  rw [if_neg eq.symm.not_lt]
  exact ⟨le_self_add,((add_le_add_iff_left _).2 (Bound x hx)).trans base⟩

/-- A pointwise diagnostic for every finite fan length, including its
exact native cutoff at the least host and its exact arithmetic least
host. Equal indices give equal μ there. Distinct indices identify the
sign and a specific epsilon index of the disagreement. -/
theorem paired_fan_landmarks {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    let a := fanIndex R (n+1)
    let b := donor (n+2)
    (a=b → muVal R a=muBase 1 a) ∧
    (a<b → muBase 1 a<muVal R a) ∧
    (b<a → muVal R b<muBase 1 b) := by
  let a := fanIndex R (n+1)
  let b := donor (n+2)
  obtain ⟨M,ah⟩ := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.2.1
  have Be : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have C : muBase 1 b=fanCut b n := wilken_fan_threshold_at_donor n
  have N : muVal R a=fanCut a n := (native_fan_minimum_cut_and_wall hR n).1
  change (a=b → _) ∧ (a<b → _) ∧ (b<a → _)
  refine ⟨?_,?_,?_⟩
  · intro J
    change muVal R a=muBase 1 a
    exact N.trans ((congrArg (fun x=>fanCut x n) J).trans
      (C.symm.trans (congrArg (muBase 1) J.symm)))
  · intro J
    rw [N]
    exact wilken_fan_threshold_first E n J
  · intro J
    have bh := J.trans ah
    have bA := bh.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh.le Be
    rw [C]
    apply lt_of_not_ge
    intro D
    obtain ⟨i,H,l,L,G,Y⟩ := (native_grid_fan_exact_cut hR bA Be K n).2 D
    have F : FanHost R (n+1) b := ⟨bA,Be,i,H,l,L,G,fun x hx=>
      ⟨nuVal R b i+x,Y x hx,(Ordinal.add_sub_cancel _ _).symm⟩⟩
    exact J.not_ge (M.2 F)

#print axioms native_fan_minimum_cut_and_wall
#print axioms paired_fan_landmarks
end
end LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks
