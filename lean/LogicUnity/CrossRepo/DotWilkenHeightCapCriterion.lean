import LogicUnity.CrossRepo.DotWilkenHeightCapEnvelope
import LogicUnity.CrossRepo.DotAnswerCoreWallEnvelope

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one tower tower_mono
  tower_pos tower_ge_one tower_mul_pow_two_lt answer_add_closed)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (exists_add_opow_last isSuccLimit_omega0_opow
  opow_lt_canonicalAnswer_two nat_lt_canonicalAnswer_two)
open Alexander313.Carlson (coreBound)

theorem wall_lt_caps_multiplier {rows : Rows} (hR : presents (·≤2) false rows)
    {α η M : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α)
    (bM : terminalCap rows α η<M) : lhVal α<kappaVal rows α*(ω:O)^((ω:O)^(M+1)) := by
  let b := terminalCap rows α η
  let j := (ω:O)^(M+1)
  let T := (ω:O)^j
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let L := lhVal α
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have bj : b+1<j :=
    (Order.add_one_le_of_lt bM).trans_lt
      ((lt_add_one M).trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  have qT : q<T := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
    ((exponent_le_terminalCap_succ hR aa ep h).trans_lt bj)
  have bT := bj.trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have oneT := (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one b))).trans_lt bT
  have vB : v≤k+(k*(b+1))*q := nu_positions_bounded_by_terminal_cap hR aa ep h q h.le
  have vL := (nuVal_mem_nuSet hR a1 aa ai h.le).1.2
  have hi : L<liftChart rows α v (b+1) := by
    by_contra! le
    exact (lt_add_one b).not_ge ((chart_adjunction hR aa ep vL).1 le)
  have modk := (kappaVal_strictMono hR (Ordinal.mod_lt (b+1) a0.ne') aa).le
  have divB : (b+1)/α≤b+1 := by
    calc (b+1)/α=1*((b+1)/α) := (one_mul _).symm
         _≤α*((b+1)/α) := mul_le_mul_left a1.le _
         _≤b+1 := Ordinal.mul_div_le _ _
  have pa := Ordinal.isPrincipal_add_omega0_opow j
  have pm : IsPrincipal (·*·) T := Ordinal.isPrincipal_mul_omega0_opow_opow (M+1)
  calc
    L < liftChart rows α v (b+1) := hi
    _ ≤ k+(k*(b+1))*q+k*(b+1)+k := by
      change (v+k*((b+1)/α))+kappaVal rows ((b+1)%α)≤_
      exact add_le_add (add_le_add vB (mul_le_mul_right divB k)) modk
    _ = k*(1+(b+1)*q+(b+1)+1) := by
      conv_rhs => rw [mul_add,mul_add,mul_add]
      simp only [mul_one,←mul_assoc]
    _ < k*T := (mul_lt_mul_iff_right₀ kp).2 (pa (pa (pa oneT (pm bT qT)) bT) oneT)

theorem initial_terminal_caps_envelope {rows : Rows} (hR : presents (·≤2) false rows)
    {s M : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → ∀ η, (ω:O)^η=muVal rows α → terminalCap rows α η<M) :
    let B := (ω:O)^(M+1)
    ∀ ξ≤s, lhVal ξ<tower (B+ξ+1) := by
  let B := (ω:O)^(M+1)
  change ∀ ξ≤s, lhVal ξ<tower (B+ξ+1)
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro xs
    have xA := xs.trans_lt hs
    have earlier : ∀ β<ξ, lhVal β ≤ tower (B+ξ) := by
      intro β h
      have le := (add_le_add_iff_left B).2 (Order.add_one_le_of_lt h)
      rw [←add_assoc] at le
      exact (ih β h (h.le.trans xs)).le.trans (tower_mono le)
    rcases eq_zero_or_pos ξ with rfl|p
    · rw [lhVal_zero]; exact tower_pos _
    by_cases he : (ω:O)^ξ=ξ
    · have lim : Order.IsSuccLimit ξ := he ▸ isSuccLimit_omega0_opow p
      obtain ⟨η,_,E⟩ := muVal_exists_opow hR xA he
      have κ : kappaVal rows ξ ≤ tower (B+ξ) := by
        rw [←iSup_lhVal_eq_kappaVal_limit hR lim xA]
        exact Ordinal.iSup_le fun i => earlier _ i.2
      have u := wall_lt_caps_multiplier hR xA he E.symm (small ξ xs he η E.symm)
      calc
        lhVal ξ < kappaVal rows ξ * (ω:O)^B := u
        _ ≤ tower (B+ξ) * (ω:O)^B := mul_le_mul_left κ _
        _ ≤ tower (B+ξ) * (ω:O)^B * 2 := by
          conv_lhs => rw [←mul_one (tower (B+ξ)*(ω:O)^B)]
          exact mul_le_mul_right (one_le_two : (1:O)≤2) _
        _ < tower (B+ξ+1) := tower_mul_pow_two_lt le_self_add
    · obtain ⟨γ,β,shape,powle⟩ := exists_add_opow_last ξ p
      rcases powle.lt_or_eq with pwlt|pw
      · have g : γ < ξ := by rw [shape]; exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
        rw [show lhVal ξ = lhVal γ + lhVal ((ω:O)^β) from by
          conv_lhs => rw [shape]
          exact lhVal_add (g.trans xA) (pwlt.trans xA)]
        calc
          lhVal γ + lhVal ((ω:O)^β) ≤ tower (B+ξ)+tower (B+ξ) := add_le_add (earlier _ g) (earlier _ pwlt)
          _ = tower (B+ξ) * (ω:O)^(0:O) * 2 := by rw [opow_zero,mul_one,←one_add_one_eq_two,mul_add_one,mul_one]
          _ < tower (B+ξ+1) := tower_mul_pow_two_lt zero_le
      · have βle := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans pw.le
        have βlt : β<ξ := lt_of_le_of_ne βle fun e => he (e ▸ pw)
        have e : lhVal ξ ≤ tower (B+ξ) * (ω:O)^β * 2 := by
          conv_lhs => rw [←pw]
          exact RnAnswerCoreReduction.lhVal_opow_le (tower_ge_one _) β
            (pw ▸ xA) (earlier _ βlt)
        exact e.trans_lt (tower_mul_pow_two_lt (βle.trans le_add_self))

theorem answer_eq_of_bounded_terminal_caps {rows : Rows} (hR : presents (·≤2) false rows)
    (small : ∀ s<A, ∃ M<A, ∀ α≤s, (ω:O)^α=α → ∀ η,
      (ω:O)^η=muVal rows α → terminalCap rows α η<M) : A=coreBound := by
  apply RnAnswerCoreReduction.answer_eq_coreBound_iff_lhVal.2
  intro s hs
  obtain ⟨M,MA,S⟩ := small s hs
  have oneA : (1:O)<A := by simpa using nat_lt_canonicalAnswer_two 1
  have BA := opow_lt_canonicalAnswer_two (answer_add_closed MA oneA)
  exact (initial_terminal_caps_envelope hR hs S s le_rfl).trans
    (opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two
      (answer_add_closed (answer_add_closed BA hs) oneA)))

theorem terminalCap_le_wall {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) :
    terminalCap rows α η≤lhVal α := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have vL := (nuVal_mem_nuSet hR a1 aa ai h.le).1.2
  exact (chart_strictMono hR aa ep).le_apply.trans ((chart_adjunction hR aa ep vL).2 le_rfl)

/-- Exact geometric interface for A=C: every bounded stretch of
epsilon indices has uniformly bounded terminal chart caps. In particular
the criterion does not assume a priori that any κ-value is below A. -/
theorem answer_eq_iff_bounded_terminal_caps {rows : Rows} (hR : presents (·≤2) false rows) :
    A=coreBound ↔ (∀ s<A, ∃ M<A, ∀ α≤s, (ω:O)^α=α → ∀ η,
      (ω:O)^η=muVal rows α → terminalCap rows α η<M) := by
  refine ⟨?_,answer_eq_of_bounded_terminal_caps hR⟩
  intro E s hs
  have wA := RnAnswerCoreReduction.answer_eq_coreBound_iff_lhVal.1 E s hs
  have oneA : (1:O)<A := by simpa using nat_lt_canonicalAnswer_two 1
  refine ⟨lhVal s+1,answer_add_closed wA oneA,?_⟩
  intro α le ep η h
  have W : lhVal α≤lhVal s := by
    rcases le.lt_or_eq with lt|eq
    · exact (lhVal_strictMono lt hs).le
    · exact eq ▸ le_rfl
  exact ((terminalCap_le_wall hR (le.trans_lt hs) ep h).trans W).trans_lt (lt_add_one _)

#print axioms wall_lt_caps_multiplier
#print axioms initial_terminal_caps_envelope
#print axioms answer_eq_iff_bounded_terminal_caps
end LogicUnity.CrossRepo.DotWilkenHeight
