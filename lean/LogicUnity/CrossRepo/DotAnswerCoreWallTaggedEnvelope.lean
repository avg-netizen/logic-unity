import LogicUnity.CrossRepo.DotAnswerCoreWallTaggedBound

namespace LogicUnity.CrossRepo.DotAnswerCoreWall
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (exists_add_opow_last opow_lt_canonicalAnswer_two nat_lt_canonicalAnswer_two)
open Alexander313.Carlson (coreBound)

theorem position_bound_of_width {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (ha : α<A) (he : (ω:O)^α=α) {B : O}
    (h : ∀ j≤muVal rows α, lh2 rows (nuVal rows α j)≤nuVal rows α j+kappaVal rows α*B) :
    ∀ ξ≤muVal rows α, nuVal rows α ξ≤kappaVal rows α+(kappaVal rows α*(B+1))*ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero => intro _; simp [nuVal_zero hR a1 ha ai]
  | add_one j ih =>
    intro hμ
    have jμ := (lt_add_one j).trans_le hμ
    rw [nuVal_succ_eq_lh2_add_kappa hR a1 ha ai jμ,mul_add_one,←add_assoc]
    have eq := add_le_add_left (h j jμ.le) (kappaVal rows α)
    rw [add_assoc,←mul_add_one] at eq
    exact eq.trans (add_le_add_left (ih jμ.le) _)
  | limit L hL ih =>
    intro hμ
    rw [nuVal_isLimit_eq_iSup hR a1 ha ai hL hμ]
    exact Ordinal.iSup_le fun a => (ih a.1 a.2 (a.2.le.trans hμ)).trans
      ((add_le_add_iff_left _).mpr (mul_le_mul_right a.2.le _))

theorem omega_sum_limit : Order.IsSuccLimit ((ω:O)+ω) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(Ordinal.omega0_pos.trans_le le_self_add).ne',
    Order.isSuccPrelimit_of_succ_lt ?_⟩
  intro x xl
  let f := Ordinal.isNormal_add_right (ω:O)
  obtain ⟨i,iw,xi⟩ := (f.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp xl
  exact (Order.succ_le_of_lt xi).trans_lt (f.strictMono iw)

theorem exists_tag_bound {μ : O} (h : μ < (ω:O)^((ω:O)+ω)) :
    ∃ n : ℕ, μ < (ω:O)^(ω+((n+1:ℕ):O)) := by
  have normal := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  obtain ⟨b,bw,mb⟩ := (normal.lt_iff_exists_lt omega_sum_limit).mp h
  rcases lt_or_ge b ω with l|r
  · use 0
    have e : (ω:O)≤ω+((0+1:ℕ):O) := le_self_add
    exact mb.trans_le (normal.monotone (l.le.trans e))
  · have e : ω + (b-ω)=b := Ordinal.add_sub_cancel_of_le r
    have j : b-ω<ω := (add_lt_add_iff_left _).mp (e.symm ▸ bw)
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp j
    rw [hn] at e
    use n
    apply mb.trans_le (normal.monotone _)
    rw [←e]
    exact (add_le_add_iff_left _).mpr (by exact_mod_cast Nat.le_succ n)

theorem tagged_wall_majorant {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (ha : α<A) (he : (ω:O)^α=α) (hm : muVal rows α < (ω:O)^((ω:O)+ω)) :
    lhVal α < kappaVal rows α * (ω:O)^((ω:O)^(2:O)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let μ := muVal rows α
  let k := kappaVal rows α
  have kp := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  obtain ⟨n,nn⟩ := exists_tag_bound hm
  let B : O := ω+(n:O)
  have width : ∀ j≤μ, lh2 rows (nuVal rows α j) ≤ nuVal rows α j+k*B :=
    fun j hj => tagged_width_bound hR ha he n j (hj.trans_lt nn) hj
  have pos := position_bound_of_width hR ha he width μ le_rfl
  let L : O := (ω:O)^((ω:O)^(2:O))
  have sq : (ω:O)+ω < (ω:O)^(2:O) := by
    calc (ω:O)+ω = ω*2 := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
      _ < ω*ω := (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr
        (by simpa using Ordinal.natCast_lt_omega0 2)
      _ = (ω:O)^(2:O) := by rw [←(one_add_one_eq_two : (1:O)+1=2),opow_add_one,opow_one]
  have μL : μ<L := hm.trans
    ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr sq)
  have BL : B+1<L := by
    have t : B+1 < ω+ω := by rw [add_assoc,←Nat.cast_succ]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
    exact t.trans (sq.trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  have Lp : IsPrincipal (·*·) L := Ordinal.isPrincipal_mul_omega0_opow_opow (2:O)
  have La : IsPrincipal (·+·) L := Ordinal.isPrincipal_add_omega0_opow _
  have one : (1:O)<L := Ordinal.one_lt_omega0.trans_le
    (le_self_add.trans (sq.le.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)))
  have coef : 1+(B+1)*μ+(B+1)<L := La (La one (Lp BL μL)) BL
  have finish : lhVal α < nuVal rows α μ+k*(B+1) := by
    apply (lhVal_lt_lh2_muVal_add_kappa hR a1 ha ai).trans_le
    calc lh2 rows (nuVal rows α μ)+k ≤ (nuVal rows α μ+k*B)+k := add_le_add_left (width _ le_rfl) _
      _ = nuVal rows α μ+k*(B+1) := by rw [mul_add_one,add_assoc]
  calc lhVal α < nuVal rows α μ+k*(B+1) := finish
    _ ≤ (k+(k*(B+1))*μ)+k*(B+1) := add_le_add_left pos _
    _ = k*(1+(B+1)*μ+(B+1)) := by simp only [mul_add,mul_one,←mul_assoc]
    _ < k*L := (mul_lt_mul_iff_right₀ kp).mpr coef

theorem tagged_mu_wall_bound {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (ha : α<A) (he : (ω:O)^α=α) (hk : kappaVal rows α<A)
    (hm : muVal rows α < (ω:O)^((ω:O)+ω)) :
    lhVal α<A := by
  have t : ((ω:O)^(2:O))<A := opow_lt_canonicalAnswer_two (by simpa using nat_lt_canonicalAnswer_two 2)
  exact (tagged_wall_majorant hR ha he hm).trans
    (RnCoreBoundEpsilonClosure.canonicalAnswer_two_mul_lt hk (opow_lt_canonicalAnswer_two t))

theorem initial_tagged_mu_envelope {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {s : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → muVal rows α < (ω:O)^((ω:O)+ω)) :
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
      have ow : (ω:O)^(2:O)≤ξ := by
        have ωξ : ω≤ξ := by
          calc ω = (ω:O)^1 := (opow_one _).symm
            _ ≤ (ω:O)^ξ := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone one.le
            _ = ξ := he
        have two : (2:O)≤ξ := (show (2:O)<ω from by simpa using Ordinal.natCast_lt_omega0 2).le.trans ωξ
        exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone two).trans_eq he
      have lim0 := RnCarlsonRecurrence.isSuccLimit_omega0_opow p
      have lim : Order.IsSuccLimit ξ := he ▸ lim0
      have κ : kappaVal rows ξ ≤ tower ξ := by
        rw [←iSup_lhVal_eq_kappaVal_limit hR lim xA]
        exact Ordinal.iSup_le fun i => earlier _ i.2
      calc
        lhVal ξ < kappaVal rows ξ * (ω:O)^((ω:O)^(2:O)) := tagged_wall_majorant hR xA he (small ξ xs he)
        _ ≤ tower ξ * (ω:O)^((ω:O)^(2:O)) := mul_le_mul_left κ _
        _ ≤ tower ξ * (ω:O)^((ω:O)^(2:O)) * 2 := by
          conv_lhs => rw [←mul_one (tower ξ*(ω:O)^((ω:O)^(2:O)))]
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

theorem wall_stays_below_answer_on_tagged_stretch {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {s : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → muVal rows α < (ω:O)^((ω:O)+ω)) :
    ∀ ξ≤s, lhVal ξ<A := by
  intro ξ h
  have xa := h.trans_lt hs
  have x1 := answer_add_closed xa (by simpa using nat_lt_canonicalAnswer_two 1)
  exact (initial_tagged_mu_envelope hR hs small ξ h).trans
    (opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two x1))

theorem first_obstruction_has_high_tagged_mu_at_or_below {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {s : O} (hs : s<A) (bad : A≤lhVal s) :
    ∃ α≤s, (ω:O)^α=α ∧ (ω:O)^((ω:O)+ω) ≤ muVal rows α := by
  by_contra h
  push Not at h
  exact bad.not_gt (wall_stays_below_answer_on_tagged_stretch hR hs h s le_rfl)

theorem answer_eq_coreBound_of_tagged_epsilon_mu {rows : Rows}
    (hR : presents (· ≤ 2) false rows)
    (h : ∀ α<A, (ω:O)^α=α → muVal rows α < (ω:O)^((ω:O)+ω)) : A=coreBound := by
  apply RnAnswerCoreReduction.answer_eq_coreBound_iff_lhVal.mpr
  intro s hs
  exact wall_stays_below_answer_on_tagged_stretch hR hs
    (fun a as e => h a (as.trans_lt hs) e) s le_rfl

#print axioms first_obstruction_has_high_tagged_mu_at_or_below
#print axioms position_bound_of_width
#print axioms tagged_wall_majorant
#print axioms tagged_mu_wall_bound
end LogicUnity.CrossRepo.DotAnswerCoreWall
