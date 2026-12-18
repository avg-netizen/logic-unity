import LogicUnity.CrossRepo.DotWilkenBridgeOmegaCopy
import LogicUnity.CrossRepo.DotWilkenBridgeFirstVeblenBand
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnQ2DirectUpper (unit unit_epsilon_fixed unit_exponential_fixed)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)
open DotWilkenBridgeFirstVeblenBand DotWilkenBridgeOmegaTerminal DotWilkenBridgeOmegaCopy
open RnSigmaExactUnconditional (omega_mul_lim)
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

theorem first_veblen_lt_gamma : unit < Γ₀ :=
    veblen_lt_gamma0_of_lt ((Ordinal.natCast_lt_omega0 2 : (2:O)<ω).trans omega0_lt_gamma0_local)
      (zero_le.trans_lt omega0_lt_gamma0_local)

theorem first_veblen_lt_answer : unit < A :=
  first_veblen_lt_gamma.trans RnGammaZero.gamma0_lt_canonicalAnswer

theorem kappa_fixed_below_first_veblen {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (small : α≤unit) (ep : (ω:O)^α=α) : kappaVal R α=α :=
  (native_epsilon_fixed_through_gamma0 hR (small.trans first_veblen_lt_gamma.le) ep).1

theorem opow_dvd_opow_of_le {i j : O} (le : i≤j) : (ω:O)^i∣(ω:O)^j := by
  refine ⟨ω^(j-i),?_⟩
  rw [←opow_add,Ordinal.add_sub_cancel_of_le le]

/-- Extend the finite exponent divisibility step in RnSigmaExactUnconditional
to every ordinal exponent. -/
theorem cofinal_opow_dvd {η j : O} (p : 0<η) (D : (ω:O)^(j+1)∣η) :
    ∀ δ<η, ∃ γ, δ<γ ∧ γ<η ∧ (ω:O)^j∣γ := by
  obtain ⟨q,Q⟩ := D
  have q0 : 0<q := by
    by_contra! le
    rw [nonpos_iff_eq_zero.1 le,mul_zero] at Q
    exact p.ne' Q
  let w : O := (ω:O)^j
  have wp : 0<w := opow_pos _ omega0_pos
  have Eq : η=w*(ω*q) := by
    rw [Q,opow_add_one,mul_assoc]
  intro δ dη
  have low : δ/w<ω*q := by
    by_contra! hi
    exact dη.not_ge (calc η=w*(ω*q) := Eq
                        _≤w*(δ/w) := mul_le_mul_right hi w
                        _≤δ := Ordinal.mul_div_le δ w)
  refine ⟨w*(δ/w+1),?_,?_,dvd_mul_right _ _⟩
  · rw [mul_add_one]
    conv_lhs => rw [←Ordinal.div_add_mod δ w]
    exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ wp.ne')
  · rw [Eq]
    exact (Ordinal.isNormal_mul_right wp).strictMono (omega_mul_lim q0 _ low)

private theorem dvd_positive_lower {w η : O} (p : 0<η) (D : w∣η) : w≤η := by
  obtain ⟨q,Q⟩ := D
  have q0 : 0<q := by
    by_contra! n
    rw [nonpos_iff_eq_zero.1 n,mul_zero] at Q
    exact p.ne' Q
  exact Q ▸ Ordinal.le_mul_left w q0

/-- Native terminal tails through the entire first Veblen band.
This substantially strengthens the finite-d divisibility witness. -/
theorem omega_tail_of_index_divisibility {R : Rows} (hR : presents (·≤2) false R) :
    ∀ j η : O, 0<η → η<unit → (ω:O)^j∣η →
      omegaTail R (ε_ η) j≤lhVal (ε_ η) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro η p small _
    have ea : (ε_ η : O)<unit := ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed
    have ep : (ω:O)^(ε_ η)=ε_ η := omega0_opow_epsilon _
    have aa := ea.trans first_veblen_lt_answer
    simp only [omegaTail,add_zero]
    exact (terminal_wall_omega_bounds hR aa ep (native_mu_eq_omega_below_phi_two hR ea ep)).1
  | add_one j ih =>
    intro η p small D
    let e : O := ε_ η
    have ea : e<unit := ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed
    have ep : (ω:O)^e=e := omega0_opow_epsilon _
    have aa := ea.trans first_veblen_lt_answer
    have kap := kappa_fixed_below_first_veblen hR ea.le ep
    have μ := native_mu_eq_omega_below_phi_two hR ea ep
    have reach : omegaTail R e j≤lhVal e :=
      ih η p small (dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) D)
    have jk : j<kappaVal R e := by
      rw [kap]
      exact (lt_add_one j).trans_le
        ((right_le_opow (j+1) one_lt_omega0).trans ((dvd_positive_lower p D).trans (right_le_veblen 1 η)))
    have ηL : Order.IsSuccLimit η := by
      refine Ordinal.isSuccLimit_iff.2 ⟨p.ne',?_⟩
      intro x h
      obtain ⟨γ,xγ,γη,_⟩ := cofinal_opow_dvd p D x h.lt
      exact h.2 xγ γη
    have cof (z : O) (ze : z<e) :
        ∃ β, z<β ∧ β<e ∧ (ω:O)^β=β ∧ muVal R β=ω ∧
          omegaTail R β j≤lhVal β := by
      obtain ⟨δ,δη,zd⟩ := ((isNormal_veblen 1).lt_iff_exists_lt ηL).1 ze
      obtain ⟨γ,δγ,γη,G⟩ := cofinal_opow_dvd p D δ δη
      let β : O := ε_ γ
      have be : β<e := (veblen_right_strictMono 1) γη
      have B : (ω:O)^β=β := omega0_opow_epsilon _
      exact ⟨β,zd.trans ((veblen_right_strictMono 1) δγ),be,B,
        native_mu_eq_omega_below_phi_two hR (be.trans ea) B,
        ih γ (zero_le.trans_lt δγ) (γη.trans small) G⟩
    have bc := coreBound_isSuccLimit.add_one_lt (reach.trans_lt (lhVal_lt_coreBound aa))
    have row := omega_tail_succ_of_cofinal_copy hR aa ep μ jk reach cof bc
    have Row : R 1 (kappaVal R e) (omegaTail R e (j+1)) := by
      simpa only [omegaTail,add_assoc] using row
    exact (kappaVal_spec hR aa).2.1.2 Row
  | limit j l ih =>
    intro η p small D
    change kappaVal R (ε_ η)*(ω+1)+j≤lhVal (ε_ η)
    rw [(isNormal_add_right _).apply_of_isSuccLimit l]
    exact Ordinal.iSup_le fun t=>ih t.1 t.2 η p small (dvd_trans (opow_dvd_opow_of_le t.2.le) D)

#print axioms omega_tail_of_index_divisibility
end LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
