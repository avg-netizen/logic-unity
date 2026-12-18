import LogicUnity.CrossRepo.DotAnswerCoreWallFiniteBound
import LogicUnity.CrossRepo.RnAnswerCoreReduction

/-! A bound that also handles a putative first bad κ equal to A: the actual
wall map on the entire initial stretch with small row-two indices has a
uniform, explicit ordinal majorant. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Proofs.N61 (canonicalAnswer)
open Alexander313.Carlson (coreBound)
open RnKappaRecursion
open RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (exists_add_opow_last opow_lt_canonicalAnswer_two nat_lt_canonicalAnswer_two)

noncomputable def tower (a : O) : O := (ω:O)^((ω:O)^a)

theorem tower_mono : Monotone tower :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone.comp
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone

theorem tower_pos (a : O) : 0 < tower a := Ordinal.opow_pos _ Ordinal.omega0_pos

theorem tower_ge_one (a : O) : 1 ≤ tower a := Order.one_le_iff_pos.mpr (tower_pos a)

theorem tower_mul_pow_two_lt {a b : O} (h : b≤a) :
    tower a * (ω:O)^b * 2 < tower (a+1) := by
  unfold tower
  rw [←opow_add]
  apply Ordinal.opow_mul_lt_opow (show (2:O)<ω from by exact_mod_cast Ordinal.natCast_lt_omega0 2)
  set w : O := (ω:O)^a
  have wp : 0<w := Ordinal.opow_pos _ Ordinal.omega0_pos
  have bw : b≤w := h.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  calc w + b ≤ w + w := (add_le_add_iff_left _).mpr bw
    _ = w * 2 := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
    _ < w * ω := (mul_lt_mul_iff_right₀ wp).mpr
      (show (2:O)<ω from by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    _ = (ω:O)^(a+1) := by rw [opow_add_one]

theorem wall_lt_kappa_mul_omegaTower {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α<A) (he : (ω:O)^α=α) (hm : muVal rows α < (ω:O)^ω) :
    lhVal α < kappaVal rows α * (ω:O)^ω := by
  obtain ⟨α1,αi⟩ := admissible_epsilon he
  let κ := kappaVal rows α
  let μ := muVal rows α
  have κp : 0<κ := by
    rw [←kappaVal_zero hR]
    exact kappaVal_strictMono hR (zero_lt_one.trans α1) hα
  have normal := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  obtain ⟨b,bw,mb⟩ := (normal.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hm
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp bw
  have nn : μ < (ω:O)^((n+1:ℕ):O) :=
    mb.trans_le (normal.monotone (by exact_mod_cast Nat.le_succ n))
  have vp := finite_index_position_bound hR hα he n nn μ le_rfl
  have wid := finite_width_bound hR hα he n μ nn le_rfl
  let N : O := ((n+1:ℕ):O)
  have nw : N < ω := Ordinal.natCast_lt_omega0 _
  have nW : N < (ω:O)^ω := nw.trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have oneW : (1:O)<(ω:O)^ω := Ordinal.one_lt_omega0.trans_le
    (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have prM : IsPrincipal (· * ·) ((ω:O)^ω) := by
    simpa only [Ordinal.opow_one] using (Ordinal.isPrincipal_mul_omega0_opow_opow (1:O))
  have prA := Ordinal.isPrincipal_add_omega0_opow ω
  have coef : 1 + N*μ + N < (ω:O)^ω := prA (prA oneW (prM nW hm)) nW
  have step : lhVal α < nuVal rows α μ + κ*N := by
    apply (lhVal_lt_lh2_muVal_add_kappa hR α1 hα αi).trans_le
    calc lh2 rows (nuVal rows α μ)+κ ≤ (nuVal rows α μ+κ*(n:O))+κ := add_le_add_left wid _
      _ = nuVal rows α μ + κ*N := by rw [add_assoc]; simp [N,Nat.cast_succ,mul_add_one]
  calc
    lhVal α < nuVal rows α μ + κ*N := step
    _ ≤ (κ+(κ*N)*μ)+κ*N := add_le_add_left vp _
    _ = κ*(1+N*μ+N) := by simp [mul_add,mul_assoc]
    _ < κ*(ω:O)^ω := (mul_lt_mul_iff_right₀ κp).mpr coef

/-- All initial values on a stretch with small ε-component μ-indices
are bounded by an explicit tower; the start of a limit component need
not be assumed below A. -/
theorem initial_small_mu_envelope {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {s : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → muVal rows α < (ω:O)^ω) :
    ∀ ξ≤s, lhVal ξ < tower (ξ+1) := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro xs
    have xA := xs.trans_lt hs
    have earlier : ∀ β<ξ, lhVal β ≤ tower ξ := by
      intro β h
      exact (ih β h (h.le.trans xs)).le.trans (tower_mono (Order.add_one_le_of_lt h))
    rcases eq_zero_or_pos ξ with rfl|p
    · rw [lhVal_zero]; exact tower_pos _
    by_cases he : (ω:O)^ξ=ξ
    · have one := (admissible_epsilon he).1
      have ow : ω≤ξ := by
        calc ω = (ω:O)^1 := (opow_one _).symm
          _ ≤ (ω:O)^ξ := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone one.le
          _ = ξ := he
      have lim0 := RnCarlsonRecurrence.isSuccLimit_omega0_opow p
      have lim : Order.IsSuccLimit ξ := he ▸ lim0
      have κ : kappaVal rows ξ ≤ tower ξ := by
        rw [←iSup_lhVal_eq_kappaVal_limit hR lim xA]
        exact Ordinal.iSup_le fun i => earlier _ i.2
      calc
        lhVal ξ < kappaVal rows ξ * (ω:O)^ω := wall_lt_kappa_mul_omegaTower hR xA he (small ξ xs he)
        _ ≤ tower ξ * (ω:O)^ω := mul_le_mul_left κ _
        _ ≤ tower ξ * (ω:O)^ω * 2 := by
          conv_lhs => rw [←mul_one (tower ξ*(ω:O)^ω)]
          exact mul_le_mul_right (one_le_two : (1:O)≤2) _
        _ < tower (ξ+1) := tower_mul_pow_two_lt ow
    · obtain ⟨γ,β,shape,powle⟩ := exists_add_opow_last ξ p
      rcases powle.lt_or_eq with pwlt|pw
      · have g : γ < ξ := by rw [shape]; exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
        rw [show lhVal ξ = lhVal γ + lhVal ((ω:O)^β) from by
          conv_lhs => rw [shape]
          exact lhVal_add (g.trans xA) (pwlt.trans xA)]
        calc
          lhVal γ + lhVal ((ω:O)^β) ≤ tower ξ + tower ξ := add_le_add (earlier _ g) (earlier _ pwlt)
          _ = tower ξ * (ω:O)^(0:O) * 2 := by rw [opow_zero,mul_one,←one_add_one_eq_two,mul_add_one,mul_one]
          _ < tower (ξ+1) := tower_mul_pow_two_lt (zero_le (a:=ξ))
      · have βle := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans pw.le
        have βlt : β<ξ := lt_of_le_of_ne βle fun e => he (e ▸ pw)
        have βA := βlt.trans xA
        have e : lhVal ξ ≤ tower ξ * (ω:O)^β * 2 := by
          conv_lhs => rw [←pw]
          exact RnAnswerCoreReduction.lhVal_opow_le (tower_ge_one _) β
            (pw ▸ xA) (earlier _ βlt)
        exact e.trans_lt (tower_mul_pow_two_lt βle)

theorem wall_stays_below_answer_on_small_stretch {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {s : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → muVal rows α < (ω:O)^ω) :
    ∀ ξ≤s, lhVal ξ<A := by
  intro ξ h
  have xa := h.trans_lt hs
  have x1 := answer_add_closed xa (by simpa using nat_lt_canonicalAnswer_two 1)
  exact (initial_small_mu_envelope hR hs small ξ h).trans
    (opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two x1))

theorem first_obstruction_has_high_mu_at_or_below {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {s : O} (hs : s<A) (bad : A≤lhVal s) :
    ∃ α≤s, (ω:O)^α=α ∧ (ω:O)^ω ≤ muVal rows α := by
  by_contra h
  push Not at h
  exact bad.not_gt (wall_stays_below_answer_on_small_stretch hR hs h s le_rfl)

theorem answer_eq_coreBound_of_small_epsilon_mu {rows : Rows}
    (hR : presents (· ≤ 2) false rows)
    (h : ∀ α<A, (ω:O)^α=α → muVal rows α < (ω:O)^ω) : A=coreBound := by
  apply RnAnswerCoreReduction.answer_eq_coreBound_iff_lhVal.mpr
  intro s hs
  exact wall_stays_below_answer_on_small_stretch hR hs
    (fun a as e => h a (as.trans_lt hs) e) s le_rfl

#print axioms wall_lt_kappa_mul_omegaTower
#print axioms initial_small_mu_envelope
#print axioms first_obstruction_has_high_mu_at_or_below
#print axioms answer_eq_coreBound_of_small_epsilon_mu
end LogicUnity.CrossRepo.DotAnswerCoreWall
