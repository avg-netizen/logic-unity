import LogicUnity.CrossRepo.RoadCrossRootMainBenchUipDir
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Without the products the partition property fails

`Plain g`: g is an increasing map of W^ω into itself with g 1 = 1 that respects sums. `plain_fails`: there is a colouring of pairs with two colours such that for no `Plain` h all pairs
(h (g ω), h (g ω²)), g `Plain`, have one colour.
-/

namespace LogicUnity.CrossRepo.MainBenchUip
open Ordinal

set_option autoImplicit false

universe u

/-- The maps that respect only order, 1 and sums. -/
structure Plain (g : Ordinal.{u} → Ordinal.{u}) : Prop where
  low : ∀ x < W ^ (ω : Ordinal.{u}), g x < W ^ (ω : Ordinal.{u})
  lt : ∀ x y, x < y → y < W ^ (ω : Ordinal.{u}) → g x < g y
  one : g 1 = 1
  add : ∀ x < W ^ (ω : Ordinal.{u}), ∀ y < W ^ (ω : Ordinal.{u}), g (x + y) = g x + g y

theorem Emb.plain {g : Ordinal.{u} → Ordinal.{u}} (G : Emb g) : Plain g := ⟨G.low, G.lt, G.one, G.add⟩

/-- The change of exponents 0 ↦ 0, 1 ↦ a, 2 + e ↦ b + e. -/
noncomputable def two (a b e : Ordinal.{u}) : Ordinal.{u} := if e = 0 then 0 else if e = 1 then a else b + (e - 2)

theorem two_at (a b e : Ordinal.{u}) : two a b (2 + e) = b + e := by
  have h0 : (2 : Ordinal.{u}) + e ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_self_add : (2 : Ordinal.{u}) ≤ 2 + e)).ne'
  have h1 : (2 : Ordinal.{u}) + e ≠ 1 := (lt_of_lt_of_le (by norm_num) (le_self_add : (2 : Ordinal.{u}) ≤ 2 + e)).ne'
  rw [two, if_neg h0, if_neg h1, Ordinal.add_sub_cancel]

theorem small_cases (e : Ordinal.{u}) : e = 0 ∨ e = 1 ∨ ∃ d, e = 2 + d := by
  rcases lt_or_ge e 2 with h | h
  · have h : e < ((2 : ℕ) : Ordinal.{u}) := by exact_mod_cast h
    obtain ⟨n, rfl⟩ := lt_omega0.mp (h.trans (natCast_lt_omega0 2))
    have := Nat.cast_lt.mp h
    interval_cases n <;> simp
  · exact .inr (.inr ⟨e - 2, (Ordinal.add_sub_cancel_of_le h).symm⟩)

theorem two_inc {β a b : Ordinal.{u}} (ha : 0 < a) (hb : a < b) : Inc β (two a b) := by
  intro x y l _
  have t0 : two a b 0 = 0 := by simp [two]
  have t1 : two a b 1 = a := by simp [two]
  rcases small_cases x with rfl | rfl | ⟨x, rfl⟩ <;> rcases small_cases y with rfl | rfl | ⟨y, rfl⟩
  · exact absurd l (lt_irrefl _)
  · rwa [t0, t1]
  · rw [t0, two_at]; exact (ha.trans hb).trans_le le_self_add
  · exact absurd l (by simp)
  · exact absurd l (lt_irrefl _)
  · rw [t1, two_at]; exact hb.trans_le le_self_add
  · exact absurd l (by simp)
  · exact absurd l (not_lt.mpr ((by norm_num : (1 : Ordinal.{u}) ≤ 2).trans le_self_add))
  · rw [two_at, two_at]; exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)

/-- ω and ω² go to ω^a and ω^b, for all 0 < a < b < K·ω. -/
theorem plain_two {a b : Ordinal.{u}} (ha : 0 < a) (hb : a < b) (h : b < K * ω) : Plain (act (two a b)) ∧ act (two a b) (ω ^ (1 : Ordinal.{u})) = ω ^ a ∧
    act (two a b) (ω ^ (2 : Ordinal.{u})) = ω ^ b := by
  have I : Inc.{u} (K * ω) (two a b) := two_inc ha hb
  have o : (ω : Ordinal.{u}) < K * ω := by
    have : (ω : Ordinal.{u}) ≤ K := (opow_one ω).symm.le.trans <| opow_le_opow_right omega0_pos one_lt_omega0.le
    exact this.trans_lt K_le
  have h2 : (2 : Ordinal.{u}) < K * ω := by have := (natCast_lt_omega0.{u} 2).trans o; exact_mod_cast this
  have h1 : (1 : Ordinal.{u}) < K * ω := one_lt_omega0.trans o
  refine ⟨⟨fun x hx => ?_, fun x y l hy => act_lt I l (W_om ▸ hy), ?_, fun x hx y hy => act_add I (W_om ▸ hx) (W_om ▸ hy)⟩, ?_, ?_⟩
  · rw [W_om] at *
    refine act_small (fun e he => ?_) hx
    rcases small_cases e with rfl | rfl | ⟨d, rfl⟩
    · simpa [two] using zero_lt_one.trans h1
    · simpa [two] using hb.trans h
    · rw [two_at]; exact Kw_add h (lt_of_le_of_lt le_add_self he)
  · have := act_pow I (zero_lt_one.trans h1)
    simpa [two] using this
  · rw [act_pow I h1]; simp [two]
  · have := act_pow I h2
    rw [this, show (2 : Ordinal.{u}) = 2 + 0 from (add_zero _).symm, two_at, add_zero]

/-- The leading exponents of the values at powers of ω increase. -/
theorem plain_log {h : Ordinal.{u} → Ordinal.{u}} (H : Plain h) {a b : Ordinal.{u}} (l : a < b) (hb : b < K * ω) : log ω (h (ω ^ a)) < log ω (h (ω ^ b)) := by
  have pa : ω ^ a < W ^ (ω : Ordinal.{u}) := by rw [W_om]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (l.trans hb)
  have pb : ω ^ b < W ^ (ω : Ordinal.{u}) := by rw [W_om]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr hb
  have ab : (ω : Ordinal.{u}) ^ a < ω ^ b := (opow_lt_opow_iff_right one_lt_omega0).mpr l
  have q : h (ω ^ a) + h (ω ^ b) = h (ω ^ b) := by rw [← H.add _ pa _ pb, Ordinal.add_of_omega0_opow_le ab le_rfl]
  have pos : h (ω ^ a) ≠ 0 := (lt_of_le_of_lt zero_le (H.lt 0 _ (opow_pos _ omega0_pos) pa)).ne'
  have m (n : ℕ) : h (ω ^ a) * n ≤ h (ω ^ b) := by
    have : h (ω ^ a) * n + h (ω ^ b) = h (ω ^ b) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc, q, ih]
    rw [← this]; exact le_self_add
  have : h (ω ^ a) * ω ≤ h (ω ^ b) := (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun c hc => by
    obtain ⟨n, rfl⟩ := lt_omega0.mp hc; exact m n
  have : ω ^ (log ω (h (ω ^ a)) + 1) ≤ h (ω ^ b) := by
    rw [opow_add, opow_one]; exact (mul_le_mul_left (opow_log_le_self _ pos) _).trans this
  exact Order.add_one_le_iff.mp (le_log_of_opow_le one_lt_omega0 this)

theorem count : Countable (Set.Iio (K.{0} * ω)) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  have h1 : (K : Ordinal.{0}).card ≤ Cardinal.aleph0 := (card_opow_le_of_omega0_le_left le_rfl _).trans (by simp)
  rw [card_mul, card_omega0]
  exact (mul_le_mul' h1 le_rfl).trans Cardinal.aleph0_mul_aleph0.le

/-- **Without the products the property fails**, already for the pair ω, ω² and two colours. -/
theorem plain_fails : ∃ c : Ordinal.{0} × Ordinal.{0} → Bool, ¬ ∃ h, Plain h ∧ ∃ d, ∀ g, Plain g → c (h (g (ω ^ (1 : Ordinal.{0}))), h (g (ω ^ (2 : Ordinal.{0})))) = d := by
  classical
  obtain ⟨N, hN⟩ := count.exists_injective_nat
  let N' (e : Ordinal.{0}) : ℕ := if h : e < K * ω then N ⟨e, h⟩ else 0
  refine ⟨fun q => decide (N' (log ω q.1) < N' (log ω q.2)), ?_⟩
  rintro ⟨h, H, d, C⟩
  let F (e : Ordinal.{0}) : Ordinal.{0} := log ω (h (ω ^ e))
  have Fl {e : Ordinal.{0}} (he : e < K * ω) : F e < K * ω := by
    have p : ω ^ e < W ^ (ω : Ordinal.{0}) := by rw [W_om]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr he
    have p0 : h (ω ^ e) ≠ 0 := (lt_of_le_of_lt zero_le (H.lt 0 _ (opow_pos _ omega0_pos) p)).ne'
    exact (opow_lt_opow_iff_right one_lt_omega0).mp ((opow_log_le_self _ p0).trans_lt (W_om ▸ H.low _ p))
  have D {a b : Ordinal.{0}} (ha : 0 < a) (hb : a < b) (l : b < K * ω) : decide (N' (F a) < N' (F b)) = d := by
    obtain ⟨P, e1, e2⟩ := plain_two ha hb l
    have := C _ P
    rwa [e1, e2] at this
  have o : (ω : Ordinal.{0}) < K * ω := by
    have : (ω : Ordinal.{0}) ≤ K := (opow_one ω).symm.le.trans <| opow_le_opow_right omega0_pos one_lt_omega0.le
    exact this.trans_lt K_le
  have nat (n : ℕ) : ((n + 1 : ℕ) : Ordinal.{0}) < K * ω := (natCast_lt_omega0 _).trans o
  have np (n : ℕ) : (0 : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.succ_pos n
  cases d with
  | true =>
    have up : StrictMono fun n : ℕ => N' (F ((n + 1 : ℕ) : Ordinal.{0})) := fun i k l => of_decide_eq_true (D (np i) (by exact_mod_cast Nat.succ_lt_succ l) (nat k))
    have := of_decide_eq_true (D (np (N' (F ω))) (natCast_lt_omega0 _) o)
    exact absurd (up.le_apply (x := N' (F ω))) (not_le.mpr this)
  | false =>
    have dn (n : ℕ) : N' (F ((n + 1 + 1 : ℕ) : Ordinal.{0})) < N' (F ((n + 1 : ℕ) : Ordinal.{0})) := by
      have l : ((n + 1 : ℕ) : Ordinal.{0}) < ((n + 1 + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.lt_succ_self _
      have := of_decide_eq_false (D (np n) l (nat (n+1)))
      refine lt_of_le_of_ne (not_lt.mp this) fun e => ?_
      have fl := plain_log H l (nat (n+1))
      simp only [N', dif_pos (Fl (nat n)), dif_pos (Fl (nat (n+1)))] at e
      exact fl.ne' (congrArg Subtype.val (hN e))
    exact not_strictAnti_of_wellFoundedLT (fun n : ℕ => N' (F ((n + 1 : ℕ) : Ordinal.{0}))) (strictAnti_nat_of_succ_lt dn)

end LogicUnity.CrossRepo.MainBenchUip
