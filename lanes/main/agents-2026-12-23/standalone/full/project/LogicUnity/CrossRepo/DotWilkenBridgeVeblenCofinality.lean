-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality; 103 of 129 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
import LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau

/-! # DotWilkenBridgeVeblenCofinality

2 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality:
`cofinal_native_mu_below_gamma0`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A)

open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight

open DotWilkenBridgeCofinalDonors DotWilkenBridgePowerTerminal

open DotWilkenBridgePowerCopy DotWilkenBridgePowerPlateau DotWilkenBridgeFirstBandTails

open NativeMuFirstLevel (eps_limit)

open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

open HeightThetaGammaZero (isSuccLimit_gamma0_local lt_veblen_zero_of_lt_gamma0 veblen_lt_gamma0_of_lt)

/-- All native positive Veblen levels below Γ₀ have at least their
printed Veblen μ lower bound. At successor levels, a hypothetical
small exponent forces a plateau on a cofinal lower Veblen family;
that plateau copies past its own supposed terminal wall. -/
theorem native_mu_ge_veblen_level {R : Rows} (hR : presents (·≤2) false R) :
    ∀ γ : O, 0<γ → ∀ t : O, veblen γ t<Γ₀ →
      (ω:O)^γ≤muVal R (veblen γ t) := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero => intro p; exact (lt_irrefl _ p).elim
  | add_one η ih =>
    intro _ t aΓ
    let α := veblen (η+1) t
    have aA : α<A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have ep : (ω:O)^α=α := (veblen_zero_apply _).symm.trans
      (veblen_veblen_of_lt (zero_le.trans_lt (lt_add_one η)) t)
    rcases eq_zero_or_pos η with rfl|p
    · simpa only [α,zero_add,opow_one] using omega0_le_muVal hR aA ep
    · have small := no_self_exceeding_below_gamma0 hR α aΓ ep
      have kap := (native_epsilon_fixed_through_gamma0 hR aΓ.le ep).1
      have fix : veblen η α=α := veblen_veblen_of_lt (lt_add_one η) t
      have lim := eps_limit ep (zero_lt_one.trans (DotAnswerCoreWall.admissible_epsilon ep).1)
      obtain ⟨l,lα,dom⟩ := small_mu_eventually_bounds_earlier_mu hR aA ep small
      have plt (s : O) (sα : s<α) : veblen η s<α :=
        ((veblen_right_strictMono η) sα).trans_eq fix
      have donor_low (s : O) (ls : l<s) (sα : s<α) :
          (ω:O)^η≤muVal R (veblen η s) ∧ muVal R (veblen η s)≤muVal R α := by
        have V := plt s sα
        have F : (ω:O)^(veblen η s)=veblen η s :=
          (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt p s)
        exact ⟨ih p s (V.trans aΓ),dom _ (ls.trans_le (right_le_veblen _ _)) V F⟩
      have lower := (donor_low (l+1) (lt_add_one l) (lim.add_one_lt lα)).1.trans
        (donor_low (l+1) (lt_add_one l) (lim.add_one_lt lα)).2
      by_contra! upper
      obtain ⟨β,_,B⟩ := muVal_exists_opow hR aA ep
      have bl : η≤β := (opow_le_opow_iff_right one_lt_omega0).1 (B ▸ lower)
      have bu : β<η+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (B ▸ upper)
      have M : muVal R α=(ω:O)^η := by rw [B,(Order.lt_add_one_iff.1 bu).antisymm bl]
      have sa : (ω:O)^η<α := M ▸ small.lt_of_ne (epsilon_mu_ne_base hR aA ep)
      have plateau (s : O) (ls : l<s) (sα : s<α) :
          veblen η s<A ∧ muVal R (veblen η s)=(ω:O)^η ∧ (ω:O)^η<veblen η s := by
        have ⟨L,U⟩ := donor_low s ls sα
        have V := plt s sα
        have va := V.trans aA
        have F : (ω:O)^(veblen η s)=veblen η s :=
          (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt p s)
        have high : (ω:O)^η < veblen η s := L.trans_lt
          ((no_self_exceeding_below_gamma0 hR _ (V.trans aΓ) F).lt_of_ne
            (epsilon_mu_ne_base hR va F))
        exact ⟨va,(U.trans_eq M).antisymm L,high⟩
      have H := terminal_wall_power_bounds hR aA ep p M.symm (M.symm ▸ sa)
      let c := powerTail R α η 0
      let j := lhVal α-c
      have je : c+j=lhVal α := Ordinal.add_sub_cancel_of_le H.1
      have je' : powerTail R α η j=lhVal α := by
        simpa only [c,powerTail,add_zero] using je
      have jk : j<kappaVal R α := by
        have R := H.2
        rw [←je] at R
        exact (add_lt_add_iff_left c).1 (by simpa only [c,powerTail,add_zero] using R)
      have ja := (jk.trans_eq kap)
      have Div : (ω:O)^(j+1)∣α := ep ▸ opow_dvd_opow_of_le (lim.add_one_lt ja).le
      have cof (z : O) (za : z<α) :
          ∃ β, z<β ∧ β<α ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
            powerTail R β η j≤lhVal β := by
        obtain ⟨s,hs,sα,D⟩ := cofinal_opow_dvd lim.bot_lt Div (max z l) (max_lt za lα)
        have ls := (le_max_right _ _).trans_lt hs
        have Z := (le_max_left _ _).trans_lt hs
        exact ⟨veblen η s,Z.trans_le (right_le_veblen η s),plt s sα,
          (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt p s),
          (plateau s ls sα).2.1,power_tail_of_veblen_plateau hR p plateau j s ls sα D⟩
      have bc := je'.symm ▸ coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
      have Row := power_tail_succ_of_cofinal_copy hR aA ep p M sa jk je'.le cof bc
      exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 (je' ▸ Row))
  | limit γ L ih =>
    intro _ t aΓ
    let α := veblen γ t
    have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have ep : (ω:O)^α=α :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt L.bot_lt t)
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit L]
    apply Ordinal.iSup_le
    intro s
    rcases eq_zero_or_pos s.1 with z|p
    · rw [z,opow_zero]
      exact one_lt_omega0.le.trans (omega0_le_muVal hR aA ep)
    · have F : veblen s.1 α=α := veblen_veblen_of_lt s.2 t
      have go := ih s.1 s.2 p α (F.symm ▸ aΓ)
      rwa [F] at go

theorem cofinal_native_mu_below_gamma0 {R : Rows} (hR : presents (·≤2) false R) :
    ∀ z m : O, z<Γ₀ → m<Γ₀ →
      ∃ β, z<β ∧ β<Γ₀ ∧ (ω:O)^β=β ∧ m<muVal R β := by
  intro z m zG mG
  let γ := max z m + 1
  have γG := isSuccLimit_gamma0_local.add_one_lt (max_lt zG mG)
  have γp : 0<γ := zero_le.trans_lt (lt_add_one _)
  let β := veblen γ 0
  have bG : β<Γ₀ := veblen_lt_gamma0_of_lt γG isSuccLimit_gamma0_local.bot_lt
  have gb : γ<β := lt_veblen_zero_of_lt_gamma0 γG
  exact ⟨β,((le_max_left _ _).trans_lt (lt_add_one _)).trans gb,bG,
    (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt γp 0),
    ((le_max_right _ _).trans_lt (lt_add_one _)).trans_le
      ((right_le_opow γ one_lt_omega0).trans (native_mu_ge_veblen_level hR γ γp 0 bG))⟩

end LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
