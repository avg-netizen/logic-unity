import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Closed ordinals are the ordinals ω^(ω^a), and ample ordinals are the epsilon numbers

`pr_lt`: pr respects Gödel's order of pairs. `closed_opow`: d is closed iff d = ω^(ω^a) for some a > 0. `limC_iff`: d is a closed limit of
closed ordinals iff d = ω^(ω^a) for a limit a. `ample_iff`: **an ordinal δ > 0 is ample iff ω^δ = δ.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal

set_option autoImplicit false

universe u

/-! ### The order of the numbers of pairs -/

theorem g_pr (a b : Ordinal.{u}) : g (pr a b) = (a, b) := by
  have e1 := pi1_pr a b
  have e2 := pi2_pr a b
  rw [pi1, if_pos (lim_pr a b)] at e1
  rw [pi2, if_pos (lim_pr a b)] at e2
  exact Prod.ext e1 e2

theorem pr_pi {l : Ordinal.{u}} (h : Lim l) : pr (pi1 l) (pi2 l) = l := (pr_unique h rfl rfl).symm

/-- **pr respects Gödel's order.** -/
theorem pr_lt {a b c d : Ordinal.{u}} : pr a b < pr c d ↔ Ged a b c d := by
  have key {a b c d : Ordinal.{u}} (h : pr a b < pr c d) : key (a, b) < key (c, d) := by
    have := g_mono (lim_pr a b) h
    rwa [g_pr, g_pr] at this
  rw [← key_lt (a, b) (c, d)]
  refine ⟨key, fun h => ?_⟩
  rcases lt_trichotomy (pr a b) (pr c d) with l | l | l
  · exact l
  · obtain ⟨rfl, rfl⟩ := pr_inj l; exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (key l))

theorem pr_lt_max {a b c d : Ordinal.{u}} (h : max a b < max c d) : pr a b < pr c d := pr_lt.mpr (.inl ((ml_iff _ _ _ _).mpr h))

/-- The entries of the numbers below pr 0 (μ + 1) are at most μ. -/
theorem entries_le {l m : Ordinal.{u}} (h : l < pr 0 (m + 1)) : pi1 l ≤ m ∧ pi2 l ≤ m := by
  by_cases hl : Lim l
  · rw [← max_le_iff]
    by_contra c
    have c : m + 1 ≤ max (pi1 l) (pi2 l) := Order.add_one_le_of_lt (not_le.mp c)
    rw [← pr_pi hl, pr_lt, ← key_lt (_, _) (_, _)] at h
    simp only [key, Prod.Lex.toLex_lt_toLex] at h
    rcases h with h | ⟨-, h | ⟨h2, h3⟩⟩
    · rw [max_eq_right (zero_le (a := m+1))] at h; exact absurd h (not_lt.mpr c)
    · exact not_lt_zero h
    · rw [h2, max_eq_right zero_le] at c; exact absurd h3 (not_lt.mpr c)
  · rw [pi1, pi2, if_neg hl, if_neg hl]; exact ⟨zero_le, zero_le⟩

/-! ### Closed ordinals and products -/

theorem Closed.isLimit {d : Ordinal.{u}} (h : Closed d) : Order.IsSuccLimit d := by
  refine ⟨fun m => ?_, isSuccPrelimit_iff_omega0_dvd.mpr ((lim_iff d).mp h.1).2⟩
  exact absurd (m zero_le) (not_le.mpr h.zero)

/-- ω is not closed, since the numbers of pairs are limits. -/
theorem Closed.omega_lt {d : Ordinal.{u}} (h : Closed d) : ω < d := by
  have l := (lim_iff _).mp (lim_pr (0 : Ordinal.{u}) 0)
  exact (le_of_dvd l.1 l.2).trans_lt (h.pr h.zero h.zero)

/-- Moving the first entry up by x moves the number up by x at least. -/
theorem add_le_pr {m : Ordinal.{u}} (x : Ordinal.{u}) (hx : x ≤ m) : pr 0 m + x ≤ pr x m := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_of_forall_lt fun y hy => ?_
    rcases lt_or_ge y (pr 0 m) with l | l
    · refine l.trans_le ?_
      rcases eq_or_ne x 0 with rfl | h0
      · exact le_rfl
      · refine (pr_lt.mpr (.inr ⟨?_, .inl (pos_iff_ne_zero.mpr h0)⟩)).le
        rw [ml_iff, max_eq_right hx, max_eq_right zero_le]; exact lt_irrefl _
    · obtain ⟨z, rfl⟩ := exists_add_of_le l
      have hz : z < x := by simpa using hy
      refine (ih z hz (hz.le.trans hx)).trans_lt (pr_lt.mpr (.inr ⟨?_, .inl hz⟩))
      rw [ml_iff, max_eq_right hx, max_eq_right (hz.le.trans hx)]; exact lt_irrefl _

/-- The numbers grow like products. -/
theorem mul_le_pr (a b : Ordinal.{u}) : a * b ≤ pr 0 (a + b) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases zero_or_succ_or_isSuccLimit b with rfl | ⟨b, rfl⟩ | lim
    · simp
    · have h1 := ih b (Order.lt_succ b)
      calc a * Order.succ b = a * b + a := by rw [Order.succ_eq_add_one, mul_add, mul_one]
        _ ≤ pr 0 (a + b) + a := by gcongr
        _ ≤ pr a (a + b) := add_le_pr a le_self_add
        _ ≤ pr 0 (a + Order.succ b) := (pr_lt_max (by
            rw [max_eq_right le_self_add, max_eq_right zero_le, add_lt_add_iff_left]; exact Order.lt_succ b)).le
    · refine (mul_le_iff_of_isSuccLimit lim).mpr fun c hc => (ih c hc).trans (pr_lt_max ?_).le
      rw [max_eq_right zero_le, max_eq_right zero_le, add_lt_add_iff_left]; exact hc

theorem Closed.add {d : Ordinal.{u}} (h : Closed d) {a b : Ordinal.{u}} (ha : a < d) (hb : b < d) : a + b < d := by
  have hm := max_lt ha hb
  have k : a + b ≤ MainCoitPart.pr 0 (max a b) + max a b := by
    gcongr
    · exact (le_max_left _ _).trans ((pi2_pr 0 (max a b)) ▸ pi2_le (MainCoitPart.pr 0 (max a b)))
    · exact le_max_right _ _
  exact (k.trans (add_le_pr _ le_rfl)).trans_lt (h.pr hm hm)

theorem Closed.mul {d : Ordinal.{u}} (h : Closed d) {a b : Ordinal.{u}} (ha : a < d) (hb : b < d) : a * b < d :=
  (mul_le_pr a b).trans_lt (h.pr h.zero (h.add ha hb))

/-- The number of a pair is at most ω·(ρ + 1), if ρ is strictly increasing in Gödel's order below the pair. -/
theorem pr_le_of {R : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} {M : Ordinal.{u}}
    (hR : ∀ a b c d, max c d ≤ M → Ged a b c d → R a b < R c d) (a b : Ordinal.{u}) (hM : max a b ≤ M) : pr a b ≤ ω * (R a b + 1) := by
  generalize ep : pr a b = p
  induction p using WellFoundedLT.induction generalizing a b with
  | ind p ih =>
    by_contra c
    have c := not_le.mp c
    have hl : Lim (ω * (R a b + 1)) :=
      (lim_iff _).mpr ⟨(mul_pos omega0_pos (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos))).ne', dvd_mul_right _ _⟩
    set l := ω * (R a b + 1) with el
    have k : pr (pi1 l) (pi2 l) < pr a b := by rw [pr_pi hl, ep]; exact c
    have k' := pr_lt.mp k
    have mx : max (pi1 l) (pi2 l) ≤ M := by
      refine le_trans (not_lt.mp fun h => ?_) hM
      exact lt_asymm k (pr_lt_max h)
    have := ih l c _ _ mx (pr_pi hl)
    have r := hR _ _ _ _ hM k'
    have : l < l := by
      calc l ≤ ω * (R (pi1 l) (pi2 l) + 1) := this
        _ ≤ ω * R a b := by gcongr; exact Order.add_one_le_of_lt r
        _ < ω * (R a b + 1) := by rw [mul_add, mul_one]; exact lt_add_of_pos_right _ omega0_pos
        _ = l := el.symm
    exact lt_irrefl _ this

/-- The place of a pair with entries below K in a product. -/
theorem place_mono {K a b c d : Ordinal.{u}} (hc : c < K) (hd : d < K) (h : Ged a b c d) :
    K * (K * max a b + a) + b < K * (K * max c d + c) + d := by
  have lex {x y z w : Ordinal.{u}} (hw : w < K) (h : x < y) : K * x + w < K * y + z := by
    calc K * x + w < K * x + K := by gcongr
      _ = K * (x + 1) := by rw [mul_add, mul_one]
      _ ≤ K * y := by gcongr; exact Order.add_one_le_of_lt h
      _ ≤ _ := le_self_add
  rw [← key_lt (a, b) (c, d)] at h
  simp only [key, Prod.Lex.toLex_lt_toLex] at h
  have mx := max_lt hc hd
  have bd : max a b ≤ max c d := by rcases h with h | ⟨h, -⟩; exacts [h.le, h.le]
  have ha := ((le_max_left _ _).trans bd).trans_lt mx
  have hb := ((le_max_right _ _).trans bd).trans_lt mx
  rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact lex hb (lex ha h)
  · rw [h]; exact lex hb (by gcongr)
  · rw [h, h']; gcongr

/-- **Closed ordinals.** The first one is ω^ω. -/
theorem closed_opow {d : Ordinal.{u}} : Closed d ↔ ∃ a : Ordinal.{u}, 0 < a ∧ d = ω ^ (ω ^ a) := by
  constructor
  · intro h
    rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp (fun a b ha hb => h.mul ha hb : IsPrincipal (· * ·) d) with k | ⟨a, k⟩
    · exact absurd (h.omega_lt.le.trans k) (not_le.mpr (by exact_mod_cast natCast_lt_omega0 2))
    · refine ⟨a, pos_iff_ne_zero.mpr fun e => ?_, k.symm⟩
      have := h.omega_lt
      rw [← k, e] at this
      simp at this
  · rintro ⟨a, a0, rfl⟩
    have mul {x y : Ordinal.{u}} (hx : x < ω ^ (ω ^ a)) (hy : y < ω ^ (ω ^ a)) : x * y < ω ^ (ω ^ a) :=
      isPrincipal_mul_omega0_opow_opow a hx hy
    have add {x y : Ordinal.{u}} (hx : x < ω ^ (ω ^ a)) (hy : y < ω ^ (ω ^ a)) : x + y < ω ^ (ω ^ a) :=
      isPrincipal_add_omega0_opow _ hx hy
    have ex : (1 : Ordinal.{u}) < ω ^ a := one_lt_opow.mpr ⟨one_lt_omega0, a0.ne'⟩
    have w : ω < ω ^ (ω ^ a) := left_lt_opow one_lt_omega0 ex
    have one : (1 : Ordinal.{u}) < ω ^ (ω ^ a) := one_lt_omega0.trans w
    have dv : ω ∣ ω ^ (ω ^ a) := by simpa using opow_dvd_opow ω ex.le
    refine ⟨(lim_iff _).mpr ⟨(omega0_pos.trans w).ne', dv⟩, fun x hx y hy => ⟨pr x y, ?_, lim_pr x y, g_pr x y⟩⟩
    have hK := add (max_lt hx hy) one
    have k := pr_le_of (R := fun a b => (max x y + 1) * ((max x y + 1) * max a b + a) + b) (M := max x y)
      (fun a b c d h g => place_mono (Order.lt_add_one_iff.mpr ((le_max_left _ _).trans h))
        (Order.lt_add_one_iff.mpr ((le_max_right _ _).trans h)) g) x y le_rfl
    exact k.trans_lt (mul w (add (add (mul hK (add (mul hK (max_lt hx hy)) hx)) hy) one))

/-- **Closed limits of closed ordinals.** -/
theorem limC_iff {d : Ordinal.{u}} : LimC d ↔ ∃ a : Ordinal.{u}, Order.IsSuccLimit a ∧ d = ω ^ (ω ^ a) := by
  have lt {a b : Ordinal.{u}} : (ω : Ordinal.{u}) ^ (ω ^ a) < ω ^ (ω ^ b) ↔ a < b := by
    rw [opow_lt_opow_iff_right one_lt_omega0, opow_lt_opow_iff_right one_lt_omega0]
  constructor
  · rintro ⟨hd, h⟩
    obtain ⟨a, a0, rfl⟩ := closed_opow.mp hd
    refine ⟨a, ⟨fun m => a0.ne' (le_antisymm (m zero_le) zero_le), Order.isSuccPrelimit_iff_succ_lt.mpr fun b hb => ?_⟩, rfl⟩
    obtain ⟨c, c1, c2, c3⟩ := h _ (lt.mpr hb)
    obtain ⟨x, -, rfl⟩ := closed_opow.mp c3
    exact (Order.succ_le_of_lt (lt.mp c1)).trans_lt (lt.mp c2)
  · rintro ⟨a, la, rfl⟩
    have a0 : 0 < a := la.bot_lt
    refine ⟨closed_opow.mpr ⟨a, a0, rfl⟩, fun x hx => ?_⟩
    obtain ⟨b, hb, h1⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero (isSuccLimit_opow_left isSuccLimit_omega0 a0.ne')).mp hx
    obtain ⟨c, hc, h2⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero la).mp hb
    refine ⟨ω ^ (ω ^ Order.succ c), ?_, lt.mpr (la.succ_lt hc), closed_opow.mpr ⟨_, Order.bot_lt_succ c, rfl⟩⟩
    refine h1.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (h2.trans ?_))
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ c)

/-! ### Ample ordinals -/

/-- **An ordinal δ > 0 is ample iff ω^δ = δ.** -/
theorem ample_iff {d : Ordinal.{u}} (h0 : 0 < d) : Ample d ↔ ω ^ d = d := by
  have lt {a b : Ordinal.{u}} : (ω : Ordinal.{u}) ^ (ω ^ a) < ω ^ (ω ^ b) ↔ a < b := by
    rw [opow_lt_opow_iff_right one_lt_omega0, opow_lt_opow_iff_right one_lt_omega0]
  constructor
  · intro h
    have hd := h.closed h0
    refine le_antisymm ?_ (right_le_opow d one_lt_omega0)
    refine (opow_le_of_isSuccLimit omega0_ne_zero hd.isLimit).mpr fun b hb => ?_
    have hb1 : max b 1 < d := max_lt hb (one_lt_omega0.trans hd.omega_lt)
    obtain ⟨s, R⟩ := h (max b 1) hb1
    have sq : max b 1 ≤ max b 1 * max b 1 := by
      calc max b 1 = max b 1 * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have low : ∀ x ≤ max b 1 * max b 1, ω ^ (ω ^ x) ≤ s x := by
      intro x
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro hx
        obtain ⟨a, -, ea⟩ := closed_opow.mp (R.lim x hx).1
        rw [ea]
        by_contra c
        have c := lt.mp (not_le.mp c)
        have h1 := ih a c (c.le.trans hx)
        have h2 := R.mono a x c hx
        rw [ea] at h2
        exact absurd h2 (not_lt.mpr h1)
    calc ω ^ b ≤ ω ^ max b 1 := by gcongr; exacts [omega0_pos, le_max_left _ _]
      _ ≤ ω ^ (ω ^ max b 1) := by gcongr; exacts [omega0_pos, right_le_opow _ one_lt_omega0]
      _ ≤ s (max b 1) := low _ sq
      _ ≤ d := (R.hi _ sq).le
  · intro h D hD
    have pw {x : Ordinal.{u}} (hx : x < d) : ω ^ x < d := by
      conv_rhs => rw [← h]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr hx
    have one : (1 : Ordinal.{u}) < d := by
      rw [← h]; exact one_lt_opow.mpr ⟨one_lt_omega0, h0.ne'⟩
    have w : ω < d := by simpa using pw one
    have hd : Closed d := closed_opow.mpr ⟨d, h0, by rw [h, h]⟩
    refine ⟨fun x => ω ^ (ω ^ (D + ω * (x + 1))), fun x _ => ?_, fun x hx => ?_, fun x _ => limC_iff.mpr ⟨_, ?_, rfl⟩, fun x y l _ => ?_⟩
    · have : D < D + ω * (x + 1) := lt_add_of_pos_right _ (mul_pos omega0_pos (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos)))
      exact this.trans_le ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
    · exact pw (pw (hd.add hD (hd.mul w (hd.add (hx.trans_lt (hd.mul hD hD)) one))))
    · refine isSuccLimit_add _ (isSuccLimit_mul_left isSuccLimit_omega0 ?_)
      exact lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos)
    · refine lt.mpr ?_
      have : x + 1 < y + 1 := by simpa using l
      gcongr
      exact omega0_pos

/-- **There are closed limits of closed ordinals that are not ample**: all ω^(ω^(a+ω)). The first one, for a = 0, is the least closed
limit of closed ordinals (`limC_iff`). -/
theorem limC_not_ample (a : Ordinal.{u}) : a < ω ^ (ω ^ (a + ω)) ∧ LimC (ω ^ (ω ^ (a + ω))) ∧ ¬ Ample (ω ^ (ω ^ (a + ω))) := by
  have la : Order.IsSuccLimit (a + ω) := isSuccLimit_add _ isSuccLimit_omega0
  have up {x y : Ordinal.{u}} (h : x < y) : ω ^ x < ω ^ y := (opow_lt_opow_iff_right one_lt_omega0).mpr h
  have aw : a < a + ω := lt_add_of_pos_right _ omega0_pos
  have l : a + ω < ω ^ (a + ω) := by
    refine isPrincipal_add_omega0_opow _ ((right_le_opow a one_lt_omega0).trans_lt (up aw)) ?_
    simpa using up (one_lt_omega0.trans_le (le_add_self : ω ≤ a + ω))
  have l2 := up l
  have l3 := up l2
  refine ⟨aw.trans (l.trans l2), limC_iff.mpr ⟨_, la, rfl⟩, fun h => ?_⟩
  rw [ample_iff (zero_le.trans_lt l2)] at h
  exact absurd h l3.ne'

end LogicUnity.CrossRepo.MainCoitPart
