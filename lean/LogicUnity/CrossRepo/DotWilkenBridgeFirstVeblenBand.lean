import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
import LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
import LogicUnity.CrossRepo.RnQ2DirectUpper
import LogicUnity.CrossRepo.HeightThetaGammaZero

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstVeblenBand
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open RnQ2DirectUpper (unit src unit_exponential_fixed subsrc_proper_target_unique)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)
open NativeMuFirstLevel (eps_principal)

theorem two_proper_targets_of_mu_ge_omega_sq {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (ge : (ω:O)^(2:O)≤muVal R α) :
    let c := nuVal R α ((ω:O)^(2:O))
    c < c+kappaVal R α ∧ c+kappaVal R α<c+kappaVal R α*2 ∧
      R 2 c (c+kappaVal R α) ∧ R 2 c (c+kappaVal R α*2) := by
  intro c
  let k := kappaVal R α
  let ξ : O := ω^(2:O)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have H := nuVal_mem_nuSet hR a1 aA ai ge
  have l : c<c+k := lt_add_of_pos_right _ kp
  have m : c+k<c+k*2 := (add_lt_add_iff_left _).2 (by rw [Ordinal.mul_two]; exact lt_add_of_pos_right _ kp)
  have d1 : k∣c+k := dvd_add H.2.1 (dvd_refl _)
  have d2 : k∣c+k*2 := dvd_add H.2.1 (dvd_mul_right _ _)
  have M₂ : c+k*2∈blockJBar R α ξ := by
    rcases ge.lt_or_eq with nt|e
    · have wα : (ω:O)≤α := (opow_one (ω:O)).symm.le.trans
        ((opow_le_opow_right omega0_pos a1.le).trans_eq ep)
      have ta : (2:O)<α := (Ordinal.natCast_lt_omega0 2).trans_le wα
      have W := powerCap_below_base hR aA ep ta nt
      have I : powerWidthIdx R α 2=2+1 := mul_left_cancel₀ ap.ne' W
      have E := nuWidth_endpoint hR aA ep nt
      rw [←powerWidthIdx_mul hR aA ep nt,I] at E
      unfold blockJBar
      rw [if_pos nt,←E]
      exact ⟨le_self_add,(add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))⟩
    · have oneμ : (ω:O)^(1:O)<muVal R α := ((opow_lt_opow_iff_right one_lt_omega0).2 (show (1:O)<2 by norm_num)).trans_eq e
      have W := powerCap_below_base hR aA ep a1 oneμ
      obtain ⟨d,_,C⟩ := terminal_succ_cap hR aA ep
        (show (ω:O)^(1+1)=muVal R α by rw [show (1:O)+1=2 by norm_num]; exact e)
      rw [W,show (1:O)+1=2 by norm_num] at C
      have le : α*(2:O)≤terminalCap R α 2 := C.symm ▸ le_self_add
      have L := (chart_adjunction hR aA ep H.1.2).2 le
      change liftChart R α c (α*2) ≤ lhVal α at L
      rw [←add_zero (α*2),lift_mul_add ap,kappaVal_zero hR,add_zero] at L
      unfold blockJBar
      rw [if_neg (not_lt_of_ge e.ge)]
      exact ⟨le_self_add,L⟩
  have M₁ := DotWilkenBridgeNativeCellFold.bar_bounds M₂ le_self_add m.le
  exact ⟨l,m,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ge).2 ⟨M₁,d1⟩,
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ge).2 ⟨M₂,d2⟩⟩

theorem native_mu_eq_omega_below_phi_two {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (a : α<unit) (ep : (ω:O)^α=α) : muVal R α=ω := by
  have uΓ : unit < Γ₀ :=
    veblen_lt_gamma0_of_lt ((Ordinal.natCast_lt_omega0 2 : (2:O)<ω).trans omega0_lt_gamma0_local)
      (zero_le.trans_lt omega0_lt_gamma0_local)
  have ag := a.trans uΓ
  have aA := ag.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have kap := (native_epsilon_fixed_through_gamma0 hR ag.le ep).1
  have small := no_self_exceeding_below_gamma0 hR α ag ep
  have wall := DotWilkenBridgeSquareThreshold.lhVal_lt_kappa_mul_base_of_mu_le hR aA ep small
  rw [kap] at wall
  have mulInd : IsPrincipal (·*·) unit :=
    ((congrArg (fun x : O => ω^x) unit_exponential_fixed).trans unit_exponential_fixed) ▸
      isPrincipal_mul_omega0_opow_opow unit
  have low := omega0_le_muVal hR aA ep
  have hi : muVal R α < (ω:O)^(2:O) := by
    by_contra! big
    obtain ⟨l,m,R1,R2⟩ := two_proper_targets_of_mu_ge_omega_sq hR aA ep big
    have V := (nuVal_mem_nuSet hR (admissible_epsilon ep).1 aA (admissible_epsilon ep).2 big).1.2
    have cs : nuVal R α ((ω:O)^(2:O))<src := V.trans_lt (wall.trans
      ((mulInd a a).trans_le (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))))
    exact m.ne (subsrc_proper_target_unique hR cs l (l.trans m) R1 R2)
  obtain ⟨j,jp,E⟩ := muVal_exists_opow hR aA ep
  have j1 := Order.one_le_iff_pos.2 jp
  have j2 : j<(1:O)+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
    rw [← (show (2:O)=1+1 by norm_num)]
    exact E ▸ hi)
  rw [E,(Order.lt_add_one_iff.1 j2).antisymm j1,opow_one]

#print axioms two_proper_targets_of_mu_ge_omega_sq
#print axioms native_mu_eq_omega_below_phi_two
end LogicUnity.CrossRepo.DotWilkenBridgeFirstVeblenBand
