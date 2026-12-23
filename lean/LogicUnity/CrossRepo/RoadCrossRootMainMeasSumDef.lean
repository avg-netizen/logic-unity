import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder

/-!
# Ordinals that are determined by their type

`isolated_lt`: if an ordinal c below θ is the only one of its type in the ordinals below θ with order and
addition, for some number of moves, then c < ω^(ω^ω). So every ordinal below θ with a definition from < and +
without parameters lies below ω^(ω^ω). `isolated_finite`: for each number of moves there are finitely many.

The reason: `shift`: for μ ≥ ω there is μ' < μ such that ω^ω^μ' and ω^ω^μ have the same type. So a part of the
exponent of a term of c can be exchanged.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

theorem pw_pos (γ : Ordinal.{u}) : 0 < (ω : Ordinal.{u}) ^ γ := opow_pos _ omega0_pos

theorem pw_limit {γ : Ordinal.{u}} (h : γ ≠ 0) : Order.IsSuccLimit ((ω : Ordinal.{u}) ^ γ) :=
  isSuccLimit_opow_left isSuccLimit_omega0 h

theorem pw_absorb {γ a b : Ordinal.{u}} (ha : a < ω ^ γ) (hb : ω ^ γ ≤ b) : a + b = b :=
  (isPrincipal_add_omega0_opow γ).add_eq_right_of_le ha hb

/-- At a limit λ the type of ω^ω^λ occurs already below. -/
theorem shift_limit (k : ℕ) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    ∃ l' < l, tp (ω ^ (ω : Ordinal.{u}) ^ l') k (zs 1) = tp (ω ^ (ω : Ordinal.{u}) ^ l) k (zs 1) := by
  have l0 : l ≠ 0 := hl.ne_bot
  obtain ⟨e₀, h1, h2, h3⟩ := small (isPrincipal_add_omega0_opow l) (pw_pos l).ne' (pw_limit l0) k
  have lg : log ω e₀ < l := (lt_opow_iff_log_lt one_lt_omega0 h2.ne').mp h1
  refine ⟨log ω e₀ + 1, by simpa using hl.succ_lt lg, ?_⟩
  refine h3 _ (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt lg)) ?_ _ (fun _ => pw_pos _) ⟨0, rfl⟩
  intro y hy
  obtain ⟨g, hg, ly⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero (pw_limit (by simp))).mp hy
  refine ⟨g, (isPrincipal_add_omega0_opow _ hg ?_).le, ly⟩
  exact lt_opow_succ_log_self one_lt_omega0 e₀

/-- **Shift**: for μ ≥ ω the type of ω^ω^μ occurs already below. -/
theorem shift (k : ℕ) (μ : Ordinal.{u}) : ω ≤ μ →
    ∃ μ' < μ, tp (ω ^ (ω : Ordinal.{u}) ^ μ') k (zs 1) = tp (ω ^ (ω : Ordinal.{u}) ^ μ) k (zs 1) := by
  induction μ using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_le.mpr omega0_pos)
  | add_one μ ih =>
    intro h
    rw [← Order.succ_eq_add_one] at h ⊢
    have h : ω ≤ μ := by
      refine not_lt.mp fun l => absurd h (not_le.mpr ?_)
      exact isSuccLimit_omega0.succ_lt l
    obtain ⟨μ', l, e⟩ := ih h
    refine ⟨Order.succ μ', Order.succ_lt_succ l, ?_⟩
    rw [opow_succ, opow_succ]
    exact omega_pow e
  | limit μ hμ _ => intro _; exact shift_limit k hμ

/-- The smallest exponent of an ordinal. -/
theorem last_exp {g : Ordinal.{u}} (hg : g ≠ 0) : ∃ a h : Ordinal.{u}, g = ω ^ a * h ∧ ¬ ω ∣ h := by
  let S : Set Ordinal.{u} := {a | ¬ ω ^ a ∣ g}
  have ne : S.Nonempty := ⟨g + 1, fun d => by
    have := (right_le_opow (g + 1) one_lt_omega0).trans (Ordinal.le_of_dvd hg d)
    exact absurd this (not_le.mpr (lt_add_of_pos_right _ one_pos))⟩
  have m : ¬ ω ^ sInf S ∣ g := csInf_mem ne
  have below {a : Ordinal.{u}} (l : a < sInf S) : ω ^ a ∣ g := by
    by_contra c; exact absurd (csInf_le' (s := S) c) (not_le.mpr l)
  rcases Ordinal.zero_or_succ_or_isSuccLimit (sInf S) with z | ⟨a, e⟩ | lim
  · rw [z, opow_zero] at m; exact absurd (one_dvd _) m
  · have l : a < sInf S := by rw [← e]; exact Order.lt_succ a
    obtain ⟨h, hh⟩ := below l
    refine ⟨a, h, hh, fun d => m ?_⟩
    rw [← e, opow_succ, hh]
    exact mul_dvd_mul_left _ d
  · refine absurd ?_ m
    by_contra no
    have nz : g % ω ^ sInf S ≠ 0 := fun z => no (dvd_of_mod_eq_zero z)
    obtain ⟨b, hb, lb⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp
      (Ordinal.mod_lt g (pw_pos (sInf S)).ne')
    have d := below hb
    rw [← Ordinal.div_add_mod g (ω ^ sInf S), Ordinal.dvd_add_iff
      ((opow_dvd_opow ω hb.le).mul_right _)] at d
    exact absurd (Ordinal.le_of_dvd nz d) (not_le.mpr lb)

/-- Ordinals with different smallest exponents above a common rest are different. -/
theorem ne_of_exp {E F l h₁ h : Ordinal.{u}} (lt : E < F) (hl : l < ω ^ E) (nd : ¬ ω ∣ h) :
    ω ^ F * h₁ + l ≠ ω ^ E * h + l := by
  intro e
  have pE := pw_pos E
  have pE' := (pw_pos (E+1)).ne'
  have lE : ω ^ E ≤ ω ^ (E+1) := opow_le_opow_right omega0_pos le_self_add
  have d : ω ^ (E+1) ∣ ω ^ F * h₁ := (opow_dvd_opow ω (Order.add_one_le_of_lt lt)).mul_right _
  obtain ⟨d, hd⟩ := d
  have e2 : ω ^ E * h = ω ^ (E+1) * (h / ω) + ω ^ E * (h % ω) := by
    conv_lhs => rw [← Ordinal.div_add_mod h ω, mul_add, ← mul_assoc, ← opow_succ, Order.succ_eq_add_one]
  have small : ω ^ E * (h % ω) + l < ω ^ (E+1) := by
    have := (lex_lt (x := ω ^ E) (q := h % ω) (r := ω) (c := 0) hl pE).mpr
      (.inl (Ordinal.mod_lt _ omega0_ne_zero))
    rwa [add_zero, ← opow_succ, Order.succ_eq_add_one] at this
  rw [hd, e2, add_assoc] at e
  have := ((lex_eq (hl.trans_le lE) small).mp e).2
  have nz : h % ω ≠ 0 := fun z => nd (dvd_of_mod_eq_zero z)
  have : ω ^ E ≤ l := by
    rw [this]
    exact (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr nz)).trans le_self_add
  exact absurd hl (not_lt.mpr this)

/-- Exchange of a part of an exponent e ≥ ω^ω. -/
theorem exchange (k M : ℕ) {e : Ordinal.{u}} (he : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ e) :
    ∃ e' ≤ e, tp (ω ^ e') k (zs 1) = tp (ω ^ e) k (zs 1) ∧ ω ^ (M : Ordinal.{u}) + e' ≠ e := by
  have e0 : e ≠ 0 := ((pw_pos _).trans_le he).ne'
  have hμ : ω ≤ log ω e := (opow_le_iff_le_log one_lt_omega0 e0).mp he
  obtain ⟨μ', lt, ty⟩ := shift k (log ω e) hμ
  have le := opow_log_le_self ω e0
  have dec : ω ^ log ω e + (e - ω ^ log ω e) = e := Ordinal.add_sub_cancel_of_le le
  set μ := log ω e
  set r := e - ω ^ μ
  refine ⟨ω ^ μ' + r, ?_, ?_, fun c => ?_⟩
  · conv_rhs => rw [← dec]
    exact add_le_add_left (opow_le_opow_right omega0_pos lt.le) _
  · have := top (k := k) (δ := r) (δ' := r) (fun _ => pw_pos _) (fun _ => pw_pos _) (0 : Fin 1) ty rfl
    rwa [dec] at this
  · have g : ω ^ (M : Ordinal.{u}) + ω ^ μ' < ω ^ μ :=
      isPrincipal_add_omega0_opow μ ((opow_lt_opow_iff_right one_lt_omega0).mpr ((natCast_lt_omega0 M).trans_le hμ))
        ((opow_lt_opow_iff_right one_lt_omega0).mpr lt)
    rw [← add_assoc] at c
    by_cases hr : r < ω ^ μ
    · exact absurd (c ▸ isPrincipal_add_omega0_opow μ g hr) (not_lt.mpr le)
    · rw [pw_absorb g (not_lt.mp hr)] at c
      have : ω ^ μ + r ≤ r := by rw [dec, c]
      have := add_le_right_iff_mul_omega0_le.mp this
      rw [← opow_succ] at this
      exact absurd (lt_opow_succ_log_self one_lt_omega0 e) (not_lt.mpr (this.trans c.le))

variable {θ : Cardinal.{u}}

/-- **An ordinal that is alone with its type lies below ω^(ω^ω).** -/
theorem isolated_lt (h : ℵ₀ < θ) (k : ℕ) {c : Ordinal.{u}} (hc : c < θ.ord)
    (iso : ∀ c' < θ.ord, tp θ.ord k ![0, 1, c] = tp θ.ord k ![0, 1, c'] → c' = c) :
    c < ω ^ (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  by_contra big
  have big := not_lt.mp big
  set Ω := (ω : Ordinal.{u}) ^ (ω : Ordinal.{u})
  have g0 : c / ω ^ Ω ≠ 0 := by
    intro z
    have := Ordinal.div_add_mod c (ω ^ Ω)
    rw [z, mul_zero, zero_add] at this
    exact absurd (this ▸ Ordinal.mod_lt c (pw_pos Ω).ne') (not_lt.mpr big)
  obtain ⟨a, h₀, hg, nd⟩ := last_exp g0
  have hl := Ordinal.mod_lt c (pw_pos Ω).ne'
  have dc := Ordinal.div_add_mod c (ω ^ Ω)
  rw [hg, ← mul_assoc, ← opow_add] at dc
  set l := c % ω ^ Ω
  set e := Ω + a
  -- a bound for the rest
  obtain ⟨g1, hg1, l1⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero (pw_limit omega0_ne_zero)).mp hl
  obtain ⟨g2, hg2, l2⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp hg1
  obtain ⟨M, rfl⟩ := lt_omega0.mp hg2
  have lM : l < ω ^ (ω : Ordinal.{u}) ^ (M : Ordinal.{u}) := l1.trans_le (opow_le_opow_right omega0_pos l2.le)
  have eΩ : Ω ≤ e := le_self_add
  obtain ⟨e', le, ty, ne⟩ := exchange k M eΩ
  have MΩ : ω ^ (M : Ordinal.{u}) < Ω := (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 M)
  have ab : ω ^ (M : Ordinal.{u}) + e = e := pw_absorb MΩ eΩ
  set E := ω ^ (M : Ordinal.{u}) + e'
  have h0 : h₀ ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
  have ec : e < θ.ord := by
    refine lt_of_le_of_lt ?_ hc
    refine (right_le_opow e one_lt_omega0).trans ?_
    rw [← dc]
    exact (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr h0)).trans le_self_add
  have hh : h₀ < θ.ord := by
    refine lt_of_le_of_lt ?_ hc
    rw [← dc]
    exact (Ordinal.le_mul_right _ (pw_pos e)).trans le_self_add
  have Ec : E < θ.ord := isPrincipal_add_ord h.le ((MΩ.trans_le eΩ).trans ec) (le.trans_lt ec)
  have one : (1 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) ^ (M : Ordinal.{u}) :=
    one_lt_opow.mpr ⟨one_lt_omega0, (pw_pos _).ne'⟩
  have bd : ∀ i, (![0, 1, l] : Fin 3 → Ordinal.{u}) i < ω ^ (ω : Ordinal.{u}) ^ (M : Ordinal.{u}) := by
    intro i; fin_cases i
    exacts [pw_pos _, one, lM]
  -- the type of the rest above and below the exchange
  have t1 := top (k := k) bd bd (0 : Fin 3) rfl ty
  rw [ab] at t1
  have lee : ω ^ (ω : Ordinal.{u}) ^ (M : Ordinal.{u}) ≤ ω ^ e := by
    rw [← ab]; exact opow_le_opow_right omega0_pos le_self_add
  have leE : ω ^ (ω : Ordinal.{u}) ^ (M : Ordinal.{u}) ≤ ω ^ E := opow_le_opow_right omega0_pos le_self_add
  have t2 := prod (κ := θ.ord) (κ' := θ.ord) (q := ![0, 0, h₀]) (q' := ![0, 0, h₀]) k
    (fun i => (bd i).trans_le leE) (fun i => (bd i).trans_le lee) (ord_limit h).bot_lt ⟨0, rfl⟩ t1 rfl
  rw [mul_ord h Ec, mul_ord h ec] at t2
  have f (x : Ordinal.{u}) : (fun i => ω ^ x * (![0, 0, h₀] : Fin 3 → Ordinal.{u}) i + (![0, 1, l] : Fin 3 → Ordinal.{u}) i) =
      ![0, 1, ω ^ x * h₀ + l] := by
    funext i; fin_cases i <;> simp
  rw [f, f, dc] at t2
  have lt : ω ^ E * h₀ + l < θ.ord := by
    have := (lex_lt (x := ω ^ E) (q := h₀) (r := θ.ord) (c := 0) (lM.trans_le leE) (pw_pos E)).mpr (.inl hh)
    rwa [add_zero, mul_ord h Ec] at this
  have eq := iso _ lt t2.symm
  rw [← dc] at eq
  rcases lt_or_gt_of_ne ne with c1 | c1
  · exact ne_of_exp c1 (lM.trans_le leE) nd eq.symm
  · exact ne_of_exp c1 (lM.trans_le lee) nd eq

/-- **For each number of moves finitely many ordinals are alone with their type.** -/
theorem isolated_finite (θ : Cardinal.{u}) (k : ℕ) :
    {c : Ordinal.{u} | c < θ.ord ∧ ∀ c' < θ.ord, tp θ.ord k ![0, 1, c] = tp θ.ord k ![0, 1, c'] → c' = c}.Finite := by
  have := T_finite k 3
  refine Set.Finite.of_finite_image (f := fun c => tp θ.ord k ![0, 1, c]) (Set.toFinite _) ?_
  intro a ha b hb e
  exact (ha.2 b hb.1 e).symm

end LogicUnity.CrossRepo.MainMeasSum
