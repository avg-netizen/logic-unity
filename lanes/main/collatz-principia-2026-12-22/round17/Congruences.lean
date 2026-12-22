import Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Place an odd run followed by an even run in any sufficiently long interval,
with prescribed agreement of low binary and ternary digits. -/
namespace TernaryReturn.Visibility

private theorem odds (r n : ℕ) (h : 2^r ∣ n+1) :
    2^r * (T^[r] n + 1) = 3^r * (n+1) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have even : 2 ∣ n+1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero r)) h
    have one : 2 * (T n + 1) = 3 * (n+1) := by
      unfold T
      split <;> omega
    have h' : 2^r ∣ T n + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [one, ← pow_succ']
      exact dvd_mul_of_dvd_right h _
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = 2 * (2^r * (T^[r] (T n) + 1)) := by ring
      _ = 2 * (3^r * (T n + 1)) := by rw [ih _ h']
      _ = 3^r * (2*(T n+1)) := by ring
      _ = _ := by rw [one]; ring

private theorem evens (t n : ℕ) (h : 2^t ∣ n) : 2^t * T^[t] n = n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have hd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero t)) h
    have one : 2 * T n = n := by unfold T; split <;> omega
    have h' : 2^t ∣ T n := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [one, ← pow_succ']
      exact h
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih _ h', one]

private theorem drop_binary (n r t : ℕ) (hr : r ≤ t)
    (h : 3^r * (n+1) ≡ 2^r [MOD 2^t]) :
    2^r ∣ n+1 ∧ 2^t * T^[t] n + 2^r = 3^r * (n+1) := by
  have h' := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hr) h
  have hd : 2^r ∣ 3^r * (n+1) := Nat.modEq_zero_iff_dvd.mp
    (h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have ha := ((by decide : Nat.Coprime 2 3).pow r r).dvd_of_dvd_mul_left hd
  refine ⟨ha, ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [← odds r n ha, mul_add, mul_one, pow_add] at h
  have hb : 2^l ∣ T^[r] n := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.mul_left_cancel' (c := 2^r) (by positivity)
    apply Nat.ModEq.add_right_cancel' (2^r)
    rw [mul_zero, zero_add]
    exact h
  rw [← odds r n ha, mul_add, mul_one, pow_add, mul_assoc, Nat.add_comm r l,
    Function.iterate_add_apply, evens l _ hb]

private theorem unit_diff (t r b : ℕ) (hr : 0 < r) :
    IsUnit ((2 : ZMod (3^b))^t - 3^r) := by
  have hle : 3^r ≤ 2^t + (3^b)*3^r := by
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_left ..)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hle
  have hna : ¬ 3 ∣ a := by
    intro h
    have hd : 3 ∣ 3^r := dvd_pow_self _ hr.ne'
    have hbad := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd (3^b))).mpr
      (by rw [ha]; exact dvd_add hd h : 3 ∣ 2^t + 3^b * 3^r)
    exact (Nat.prime_three.coprime_iff_not_dvd.mp
      ((by decide : Nat.Coprime 3 2).pow_right t)) hbad
  have hcast : (2 : ZMod (3^b))^t - 3^r = (a : ZMod (3^b)) := by
    have he := congrArg (fun z : ℕ => (z : ZMod (3^b))) ha
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at he
    push_cast at he
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  rw [hcast, ZMod.isUnit_iff_coprime]
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr hna).symm.pow_right _

private theorem place (q p M : ℕ) [NeZero q] [NeZero p] (co : Nat.Coprime q p)
    (x : ZMod q) (y : ZMod p) :
    ∃ n : ℕ, M ≤ n ∧ n < M + q*p ∧ (n : ZMod q) = x ∧ (n : ZMod p) = y := by
  let a := (x-M).val
  let b := (y-M).val
  let k := Nat.chineseRemainder co a b
  have h := Nat.chineseRemainder_lt_mul co a b (NeZero.ne _) (NeZero.ne _)
  refine ⟨M+k.val, Nat.le_add_right .., Nat.add_lt_add_left h _, ?_, ?_⟩
  · have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr k.property.1
    rw [Nat.cast_add, ht, show (a : ZMod q) = x-M from ZMod.natCast_zmod_val _]
    exact add_sub_cancel ..
  · have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr k.property.2
    rw [Nat.cast_add, ht, show (b : ZMod p) = y-M from ZMod.natCast_zmod_val _]
    exact add_sub_cancel ..

theorem congruences (r t c b M : ℕ) (hcr : c < r) (hrt : r ≤ t) :
    ∃ n : ℕ, M ≤ n ∧ n < M + 2^(t+c)*3^b ∧
      2^t * T^[t] n + 2^r = 3^r * (n+1) ∧
      2^c ∣ n+1 ∧ 2^c ∣ T^[t] n+1 ∧ n ≡ T^[t] n [MOD 3^b] := by
  have u : IsUnit ((3 : ZMod (2^(t+c)))^r) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 3 2).pow r (t+c))
  obtain ⟨p,hp⟩ := u.exists_right_inv
  obtain ⟨q,hq⟩ := (unit_diff t r b (by omega)).exists_right_inv
  obtain ⟨n,hn,hn',hx,hy⟩ := place (2^(t+c)) (3^b) M
    ((by decide : Nat.Coprime 2 3).pow _ _) (p*(2^r-2^t)-1) (q*(3^r-2^r))
  have h2 : 3^r*(n+1) + 2^t ≡ 2^r [MOD 2^(t+c)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [hx, sub_add_cancel, ← mul_assoc, hp, one_mul, sub_add_cancel]
  have he : 3^r * (n+1) ≡ 2^r [MOD 2^t] := by
    have hs := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_right t c)) h2
    have hz : 0 ≡ 2^t [MOD 2^t] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
    simpa only [add_zero] using ((Nat.ModEq.refl _).add hz).trans hs
  obtain ⟨hn2,orb⟩ := drop_binary n r t hrt he
  refine ⟨n,hn,hn',orb,dvd_trans (Nat.pow_dvd_pow _ hcr.le) hn2, ?_, ?_⟩
  · rw [← orb, pow_add] at h2
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.mul_left_cancel' (c := 2^t) (by positivity)
    apply Nat.ModEq.add_right_cancel' (2^r)
    rw [mul_zero, zero_add, mul_add, mul_one, add_right_comm]
    exact h2
  · apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow b t)
    apply Nat.ModEq.add_right_cancel' (2^r)
    rw [orb]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have hz : ((2 : ZMod (3^b))^t - 3^r) * n = 3^r-2^r := by
      rw [hy, ← mul_assoc, hq, one_mul]
    rw [sub_mul, sub_eq_sub_iff_add_eq_add] at hz
    rw [mul_add, mul_one, add_comm (3^r * (n : ZMod (3^b))) _]
    exact hz

end TernaryReturn.Visibility
