import LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
import LogicUnity.CrossRepo.DotWilkenBridgeIndexedPlateau

namespace LogicUnity.CrossRepo.DotWilkenBridgeVeblenLower
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeCofinalDonors DotWilkenBridgePowerTerminal
open DotWilkenBridgePowerCopy DotWilkenBridgeIndexedPlateau DotWilkenBridgeFirstBandTails
open NativeMuFirstLevel (eps_limit)
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

/-- Unconditional native Veblen lower bound on the full available
index domain, including above Γ₀ and at non-fixed κ indices. -/
theorem native_mu_ge_veblen_below_A {R : Rows} (hR : presents (·≤2) false R) :
    ∀ γ : O, 0<γ → ∀ t : O, veblen γ t<A →
      (ω:O)^γ≤muVal R (veblen γ t) := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero => intro p; exact (lt_irrefl _ p).elim
  | add_one η ih =>
    intro _ t aA
    let α := veblen (η+1) t
    have ep : (ω:O)^α=α := (veblen_zero_apply _).symm.trans
      (veblen_veblen_of_lt (zero_le.trans_lt (lt_add_one η)) t)
    rcases eq_zero_or_pos η with rfl|p
    · simpa only [α,zero_add,opow_one] using omega0_le_muVal hR aA ep
    · by_contra! upper
      have small : muVal R α≤α := upper.le.trans
        ((opow_le_opow_right omega0_pos (left_le_veblen (η+1) t)).trans_eq ep)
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
        exact ⟨ih p s (V.trans aA),dom _ (ls.trans_le (right_le_veblen _ _)) V F⟩
      have lower := (donor_low (l+1) (lt_add_one l) (lim.add_one_lt lα)).1.trans
        (donor_low (l+1) (lt_add_one l) (lim.add_one_lt lα)).2
      obtain ⟨β,_,B⟩ := muVal_exists_opow hR aA ep
      have bl : η≤β := (opow_le_opow_iff_right one_lt_omega0).1 (B ▸ lower)
      have bu : β<η+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (B ▸ upper)
      have M : muVal R α=(ω:O)^η := by rw [B,(Order.lt_add_one_iff.1 bu).antisymm bl]
      have sa : (ω:O)^η<α := M ▸ small.lt_of_ne (epsilon_mu_ne_base hR aA ep)
      let l' := max l ((ω:O)^η)
      have l'α : l'<α := max_lt lα sa
      have plateau (s : O) (ls : l'<s) (sα : s<α) :
          veblen η s<A ∧ muVal R (veblen η s)=(ω:O)^η ∧ (ω:O)^η<veblen η s := by
        have ⟨L,U⟩ := donor_low s ((le_max_left _ _).trans_lt ls) sα
        exact ⟨(plt s sα).trans aA,(U.trans_eq M).antisymm L,
          ((le_max_right _ _).trans_lt ls).trans_le (right_le_veblen _ _)⟩
      have H := terminal_wall_power_bounds hR aA ep p M.symm (M.symm ▸ sa)
      let c := powerTail R α η 0
      let r := lhVal α-c
      have re : c+r=lhVal α := Ordinal.add_sub_cancel_of_le H.1
      have re' : powerTail R α η r=lhVal α := by
        simpa only [c,powerTail,add_zero] using re
      have rk : r<kappaVal R α := by
        have R := H.2
        rw [←re] at R
        exact (add_lt_add_iff_left c).1 (by simpa only [c,powerTail,add_zero] using R)
      let j := kIndex r
      have ja : j<α := (lt_kappaVal_iff_kIndex_lt hR aA).1 rk
      have rj : r≤lhVal j := (kIndex_spec_of_lt_coreBound
        (rk.trans (kappaVal_lt_coreBound hR aA))).2
      have Div : (ω:O)^(j+1)∣α := ep ▸ opow_dvd_opow_of_le (lim.add_one_lt ja).le
      have cof (z : O) (za : z<α) :
          ∃ β, z<β ∧ β<α ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
            powerTail R β η r≤lhVal β := by
        obtain ⟨s,hs,sα,D⟩ := cofinal_opow_dvd lim.bot_lt Div (max j (max z l')) (max_lt ja (max_lt za l'α))
        have mx := (le_max_right _ _).trans_lt hs
        have ls := (le_max_right _ _).trans_lt mx
        have Z := (le_max_left _ _).trans_lt mx
        have js : j<veblen η s := ((le_max_left _ _).trans_lt hs).trans_le (right_le_veblen _ _)
        have S := indexed_power_tail_of_veblen_plateau hR p plateau j s ls sα js D
        exact ⟨veblen η s,Z.trans_le (right_le_veblen η s),plt s sα,
          (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt p s),
          (plateau s ls sα).2.1,(add_le_add_right rj _).trans S⟩
      have bc := re'.symm ▸ coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
      have Row := power_tail_succ_of_cofinal_copy hR aA ep p M sa rk re'.le cof bc
      exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 (re' ▸ Row))
  | limit γ L ih =>
    intro _ t aA
    let α := veblen γ t
    have ep : (ω:O)^α=α :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt L.bot_lt t)
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit L]
    apply Ordinal.iSup_le
    intro s
    rcases eq_zero_or_pos s.1 with z|p
    · rw [z,opow_zero]
      exact one_lt_omega0.le.trans (omega0_le_muVal hR aA ep)
    · have F : veblen s.1 α=α := veblen_veblen_of_lt s.2 t
      have go := ih s.1 s.2 p α (F.symm ▸ aA)
      rwa [F] at go

theorem self_exceeding_mu_at_every_gamma {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (p : 0<α) (G : veblen α 0=α) :
    α<muVal R α := by
  have E : (ω:O)^α=α :=
    (veblen_zero_apply _).symm.trans (G ▸ veblen_veblen_of_lt p (0:O))
  have L := native_mu_ge_veblen_below_A hR α p 0 (G.symm ▸ aA)
  rw [G,E] at L
  exact L.lt_of_ne (epsilon_mu_ne_base hR aA E).symm

#print axioms native_mu_ge_veblen_below_A
#print axioms self_exceeding_mu_at_every_gamma
end LogicUnity.CrossRepo.DotWilkenBridgeVeblenLower
