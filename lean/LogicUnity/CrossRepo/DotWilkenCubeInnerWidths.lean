import LogicUnity.CrossRepo.DotWilkenCubeInnerRaw
import LogicUnity.CrossRepo.DotWilkenHeightLimitCalibration

/-! Exact nonterminal widths at arbitrary inner exponents after the cube. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerWidths
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RelativeKappaWallRecurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps DotWilkenBridgeRelativeWallAdd
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenQuaternaryCubeGeometry DotWilkenCubeInnerRaw
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open DotWilkenBridgePowerCapBaseChange (limit_cut_is_indexed_relative_root nonterminal_limit_cap_exact)
open DotWilkenArbitraryBandCaps (logend_pos_of_limit)
noncomputable section
set_option maxHeartbeats 5600000

def widthOff (d : O) : O := if d<ω then d+2 else d+1

theorem widthOff_bounds (d : O) : d≤widthOff d ∧ widthOff d≤d+2 := by
  unfold widthOff
  split
  · exact ⟨le_self_add,le_rfl⟩
  · exact ⟨le_self_add,add_le_add le_rfl (by norm_num : (1:O)≤2)⟩

theorem widthOff_next (d : O) : widthOff (d+1)=widthOff d+1 := by
  have X : d+1<ω↔d<ω := ⟨(lt_add_one d).trans,fun H=>isSuccLimit_omega0.add_one_lt H⟩
  by_cases H : d<ω
  · rw [widthOff,widthOff,if_pos (X.2 H),if_pos H,add_assoc,add_assoc,show (1:O)+2=2+1 by norm_num]
  · rw [widthOff,widthOff,if_neg (fun J=>H (X.1 J)),if_neg H]

theorem cube_width_cut_from_earlier {R : Rows} (hR : presents (·≤2) false R)
    {a d : O} (AA : a<A) (E : IsEps a) (L : IsSuccLimit d)
    (H : (ω:O)^(ackExp a+d)≤muVal R a)
    (Earlier : ∀ c<d,(ω:O)^(ackExp a+c)<muVal R a→
      powerCap R a (ackExp a+c)=a*(ackExp a+widthOff c)) :
    (⨆ u : Set.Iio (ackExp a+d),powerWidthIdx R a u.1)=ackExp a+d := by
  let g := ackExp a
  let N := (isNormal_opow one_lt_omega0).strictMono
  let e := g+d
  have Two : (2:O)<d := (natCast_lt_omega0 2).trans_le (omega0_le_of_isSuccLimit L)
  have glt : g < e := lt_add_of_pos_right _ L.pos
  have G1 : ackQ a≤muVal R a :=
    (N.monotone ((add_le_add_iff_left g).2 ((by norm_num : (1:O)≤2).trans Two.le))).trans H
  have Cg : powerCap R a g=a*(g+2) := ack_cap_previous hR AA E G1
  have aP := (one_lt_of_eps E).pos
  have WidthEq (u v : O) (Eq : powerCap R a u=a*v) : powerWidthIdx R a u=v :=
    mul_left_cancel₀ aP.ne' Eq
  have High (u : O) (U : u<e) (P : g≤u) :
      u≤powerWidthIdx R a u ∧ powerWidthIdx R a u≤e := by
    obtain ⟨c,J⟩ := exists_add_of_le P
    have C : c<d := (add_lt_add_iff_left _).1 (J.symm.trans_lt U)
    have Z := Earlier c C ((N (J.symm.trans_lt U)).trans_le H)
    have S := WidthEq _ _ Z
    rw [J,S]
    have Wd := (widthOff_bounds c).2.trans_lt (by
      rw [←show (1:O)+1=2 by norm_num,←add_assoc]
      exact L.add_one_lt (L.add_one_lt C))
    exact ⟨(add_le_add_iff_left _).2 (widthOff_bounds c).1,
      (add_le_add_iff_left _).2 Wd.le⟩
  apply le_antisymm ?_ ?_
  · apply Ordinal.iSup_le
    intro u
    rcases lt_or_ge u.1 g with P|P
    · have Z : powerCap R a u.1<powerCap R a g :=
        powerCap_strict hR AA E P ((N glt).trans_le H)
      have K : powerWidthIdx R a u.1<g+2 :=
        (mul_lt_mul_iff_right₀ aP).1 (Z.trans_eq Cg)
      exact K.le.trans ((add_le_add_iff_left g).2 Two.le)
    · exact (High u.1 u.2 P).2
  · apply le_of_forall_lt
    intro x X
    let y := max (x+1) g
    have EL := isSuccLimit_add g L
    have P : y<e := max_lt (EL.add_one_lt X) glt
    exact ((lt_add_one x).trans_le ((le_max_left _ _).trans
      (High y P (le_max_right _ _)).1)).trans_le
      (Ordinal.le_iSup (fun u : Set.Iio e=>powerWidthIdx R a u.1) ⟨y,P⟩)

theorem cube_power_width {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) :
    ∀ d<a,(ω:O)^(ackExp a+d)<muVal R a→
      powerCap R a (ackExp a+d)=a*(ackExp a+widthOff d) := by
  intro d
  induction d using Ordinal.lt_wf.induction with
  | h d IH =>
    intro D H
    let g := ackExp a
    let N := (isNormal_opow one_lt_omega0).strictMono
    rcases Ordinal.zero_or_succ_or_isSuccLimit d with rfl|⟨c,rfl⟩|L
    · rw [add_zero,widthOff,if_pos omega0_pos,zero_add]
      apply ack_cap_previous hR AA E
      obtain ⟨t,_,M⟩ := muVal_exists_opow hR AA E
      have J : g<t := N.lt_iff_lt.1 (by simpa only [g,add_zero,←M] using H)
      exact (N.monotone (add_one_le_of_lt J)).trans_eq M.symm
    · have C := Order.lt_succ c
      rw [Order.succ_eq_add_one,←add_assoc] at H
      have Q := (N (lt_add_one (g+c))).trans H
      have I := IH c C (C.trans D) Q
      rw [Order.succ_eq_add_one,widthOff_next,←add_assoc,←add_assoc,powerCap_succ hR AA E H,I,mul_add_one]
    · have EL := isSuccLimit_add g L
      have Csup := cube_width_cut_from_earlier hR AA E L H.le
        (fun c C=>IH c C (C.trans D))
      have Cut := limit_cut_is_indexed_relative_root hR AA E EL H.le
      change a*(⨆ u : Set.Iio (g+d),powerWidthIdx R a u.1)=_ at Cut
      rw [Csup] at Cut
      have Two : (2:O)<d := (natCast_lt_omega0 2).trans_le (omega0_le_of_isSuccLimit L)
      have W : relativeWallIndex a (a*(g+d))=a*(g+d)+logend d := by
        have X := cube_raw_tail E Two.le D
        have Y : RnKappaIndex.IsLh (DotAnswerCoreWall.rel1 a) (relKappa a (a*(g+d))) (a*(g+d)+logend d) :=
          ⟨Cut ▸ X.1,fun z Z=>X.2 (Cut.symm ▸ Z)⟩
        exact relLh_eq_of_isLh Y
      have aP := (one_lt_of_eps E).pos
      have Log := (Wilken2021.logend_le_self d).trans_lt D
      have No : ¬∃ j,relativeWallIndex a (a*(g+d))=a*(j+1) := by
        rintro ⟨j,J⟩
        rw [W] at J
        have U := (div_rem_unique Log (rfl : a*(g+d)+logend d=a*(g+d)+logend d)).2
        have V := (div_rem_unique aP (show a*(g+d)+logend d=a*(j+1)+0 by rw [add_zero,←J])).2
        exact (logend_pos_of_limit L).ne' (U.trans V.symm)
      rw [widthOff,if_neg (omega0_le_of_isSuccLimit L).not_gt,←add_assoc,mul_add_one,
        (nonterminal_limit_cap_exact hR AA E EL H).2 No,W,add_assoc,(principal_of_eps E).add_eq_right Log]

#print axioms cube_width_cut_from_earlier
#print axioms cube_power_width
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerWidths

