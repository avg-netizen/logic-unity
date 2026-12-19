import LogicUnity.CrossRepo.DotWilkenBridgeLimitVeblenUpper
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenLower
import LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactP3
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight RnCanonicalValueLimit
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)
open RnSigmaRefutation (p3Value p3Value_le RealizesP3 p3Value_eq_dlimValue dlimValue)
open DotWilkenBridgeNativeCellFold DotWilkenBridgeNativePairFold DotWilkenBridgeBlockFold
open DotWilkenBridgePowerStarts DotWilkenBridgePowerTerminal
open DotWilkenBridgeFiniteVeblenUpper DotWilkenBridgeLimitVeblenUpper DotWilkenBridgeVeblenLower
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)

theorem native_mu_at_finite_veblen {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    muVal R (forkBase n)=(ω:O)^((n+1:ℕ):O) := by
  have d : (((n+1:ℕ):O))<Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have ap : (0:O)<((n+1:ℕ):O) := by exact_mod_cast (Nat.succ_pos n)
  have aA : forkBase n<A :=
    (veblen_lt_gamma0_of_lt d (zero_le.trans_lt omega0_lt_gamma0_local)).trans
      RnGammaZero.gamma0_lt_canonicalAnswer
  exact (native_mu_le_power_at_forkBase hR n).antisymm
    (native_mu_ge_veblen_below_A hR _ ap 0 aA)

theorem native_mu_at_omega_veblen {R : Rows} (hR : presents (·≤2) false R) :
    muVal R limitForkBase=(ω:O)^ω :=
  (native_mu_le_omega_omega_at_limitForkBase hR).antisymm
    (native_mu_ge_veblen_below_A hR _ omega0_pos 0 RnVeblenOmega.veblen_omega_zero_lt_canonicalAnswer)

noncomputable def p3Start : O := limitForkBase*(ω:O)^ω
noncomputable def p3Middle : O := p3Start+limitForkBase*ω
noncomputable def p3Roof : O := p3Middle+1

theorem p3_literal_edges {R : Rows} (hR : presents (·≤2) false R) :
    p3Start<p3Middle ∧ p3Middle<p3Roof ∧ R 2 p3Start p3Middle ∧ R 1 p3Middle p3Roof := by
  let α := limitForkBase
  let k := kappaVal R α
  let m : O := (ω:O)^ω
  let v := nuVal R α m
  let b := v+k*ω
  have aΓ : α<Γ₀ := veblen_lt_gamma0_of_lt omega0_lt_gamma0_local (zero_le.trans_lt omega0_lt_gamma0_local)
  have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have ep : (ω:O)^α=α := (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt omega0_pos (0:O))
  have M : muVal R α=m := native_mu_at_omega_veblen hR
  have small := (no_self_exceeding_below_gamma0 hR α aΓ ep).lt_of_ne
    (epsilon_mu_ne_base hR aA ep)
  have ma : (ω:O)^ω < α := by simpa only [M] using small
  have aw : (ω:O)<α := (right_le_opow ω one_lt_omega0).trans_lt ma
  have kap := (native_epsilon_fixed_through_gamma0 hR aΓ.le ep).1
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have nv := nuVal_power_exact_of_small hR aA ep small omega0_pos M.ge
  have V : v=p3Start := nv.trans (congrArg (·*m) kap)
  have B : b=p3Middle := by
    change v+kappaVal R α*ω = p3Start+limitForkBase*ω
    rw [V,kap]
  have cb : v<b := lt_add_of_pos_right _ (mul_pos kp omega0_pos)
  have W := (terminal_wall_power_bounds hR aA ep omega0_pos M.symm small).1
  have bL : b≤lhVal α := by
    simpa only [powerTail,mul_add,add_zero,←nv] using W
  have inBarB : b∈blockJBar R α m := by
    rw [blockJBar,M,if_neg (lt_irrefl _)]
    exact ⟨cb.le,bL⟩
  have H := nuVal_mem_nuSet hR a1 aA ai M.ge
  have vb : R 2 v b := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2
    ⟨inBarB,dvd_add H.2.1 (dvd_mul_right _ _)⟩
  have U (x : O) (xb : x<b) (r : R 2 x b) : x=v := by
    rcases lt_trichotomy x v with xv|eq|vx
    · exact (H.2.2 x xv
        (R3FirstLaws.rowTwo_preds_related hR (by decide) (by decide) xv.le r vb)).elim
    · exact eq
    · let q := slot v k x
      let s := rem v k x
      have X : address R α m q s=x := slot_split vx.le
      have sk : s<k := rem_lt kp
      have qω : q<ω := by
        have qle : v+k*q≤x := X ▸ le_self_add
        exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1 (qle.trans_lt xb))
      have inner : 0<q ∨ 0<s := by
        by_contra! e
        have eq : address R α m q s=v := by
          rw [nonpos_iff_eq_zero.1 e.1,nonpos_iff_eq_zero.1 e.2]
          simp [address,v]
        exact vx.ne (eq.symm.trans X)
      have aB : address R α m ω 0=b := add_zero _
      have row : R 1 (address R α m q s) (address R α m ω 0) := by
        rw [X,aB]
        exact rows2_rows1 hR r
      have bar : address R α m q s∈blockJBar R α m := X.symm ▸ bar_bounds inBarB vx.le xb.le
      have J := non_initial_row1_same_address_cell hR aA ep M.ge M.ge (qω.trans aw)
        sk kp inner bar (aB.symm ▸ inBarB) row
      exact (qω.ne J.2).elim
  have norm : Order.IsNormal (fun x : O=>v+k*x) :=
    (isNormal_add_right v).comp (Ordinal.isNormal_mul_right kp)
  have limit : Order.IsSuccLimit b := by
    refine Ordinal.isSuccLimit_iff.2 ⟨(zero_le.trans_lt cb).ne',?_⟩
    intro z h
    obtain ⟨q,qω,zq⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).1 h.lt
    exact h.2 zq (norm.strictMono qω)
  have b1 : R 1 b (b+1) := by
    refine (RnCarlsonWilkenTracking.pureR2_rowOne_succ_iff hR b).2 ⟨limit,?_⟩
    intro x xb r z zb
    have xv := U x xb r
    obtain ⟨q,qω,zq⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).1 zb
    have lt : v+k*q<b := norm.strictMono qω
    rw [xv]
    exact ⟨v+k*q,zq,lt,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2
      ⟨bar_bounds inBarB le_self_add lt.le,dvd_add H.2.1 (dvd_mul_right _ _)⟩⟩
  refine ⟨by simpa only [V,B] using cb, lt_add_one _, by simpa only [V,B] using vb,?_⟩
  change R 1 p3Middle (p3Middle+1)
  simpa only [B] using b1

theorem exact_native_p3_value {R : Rows} (hR : presents (·≤2) false R) :
    p3Value=p3Roof := by
  obtain ⟨ab,bc,r2,r1⟩ := p3_literal_edges hR
  let f : Fin 3 → O := ![p3Start,p3Middle,p3Roof]
  have F : RealizesP3 R f := by
    refine ⟨?_,r2,r1⟩
    intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    exacts [ab,ab.trans bc,bc]
  have upper : p3Value≤p3Roof := p3Value_le hR F
  exact upper.antisymm (by
    simpa only [p3Roof,p3Middle,p3Start,limitForkBase,mul_add] using
      RnSharpWilkenLandmarks.p3_sharp_lower_bound)

theorem exact_native_dlim_value {R : Rows} (hR : presents (·≤2) false R) :
    dlimValue=p3Roof :=
  (p3Value_eq_dlimValue hR).symm.trans (exact_native_p3_value hR)

set_option pp.fullNames true in
#print axioms native_mu_at_finite_veblen
set_option pp.fullNames true in
#print axioms native_mu_at_omega_veblen
set_option pp.fullNames true in
#print axioms p3_literal_edges
set_option pp.fullNames true in
#print axioms exact_native_p3_value
set_option pp.fullNames true in
#print axioms exact_native_dlim_value
end LogicUnity.CrossRepo.DotWilkenBridgeExactP3
