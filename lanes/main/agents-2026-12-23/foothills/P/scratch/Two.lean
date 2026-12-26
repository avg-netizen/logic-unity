import LogicUnity.CrossRepo.RoadFoothillsAlternation
import LogicUnity.CrossRepo.RoadFoothillsOneGenerator

/-!
# Two universal quantifiers over points

`mul_iff_two`: with order, sums and `x ↦ ω ^ x`, two universal quantifiers over points define
multiplication of natural numbers. One variable `z` is the place in the row, the other one, `y`,
is the *next* entry; the entry before it is named by the term `ω + y + n`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTwo

open Ordinal RoadFoothillsAlternation RoadFoothillsOneGenerator

/-- After `z`, the first exponent in the rest of `X` is `y`. -/
def At (X z y : Ordinal.{0}) : Prop := z + ω ^ y ≤ X ∧ X < z + ω ^ (y + 1)

/-- The rule of the row, with two universal quantifiers `z`, `y`:
an exponent `ω + y + n` is followed by `y`; no exponent is finite and not `0`; no exponent lies
in `[y, y + n)` for a multiple `y ≥ ω` of `ω`. -/
def Rule (δ n X : Ordinal.{0}) : Prop :=
  X < δ ∧ ∀ z < δ, ∀ y < δ,
    (At X z (ω + y + n) → At X (z + ω ^ (ω + y + n)) y) ∧
    (At X z y → y = 0 ∨ ω ≤ y) ∧
    (y + ω = ω + y → ω ≤ y → z + ω ^ y ≤ X → z + ω ^ (y + n) ≤ X)

/-- The exponents of the row. -/
noncomputable def ex (n i : ℕ) : Ordinal.{0} := ω * (i : Ordinal.{0}) + ((n * i : ℕ) : Ordinal.{0})

theorem ex_succ (n i : ℕ) : ex n (i + 1) = ω + ex n i + n := (step_eq i n).symm

theorem ex_strictMono (n : ℕ) : StrictMono (ex n) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h1 : ex n i < ω * (i : Ordinal.{0}) + ω := (add_lt_add_iff_left _).2 (natCast_lt_omega0 _)
  refine h1.trans_le ?_
  have h2 : ω * (i : Ordinal.{0}) + ω = ω * ((i + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_succ, mul_add, mul_one]
  rw [h2]
  exact le_add_of_nonneg_right zero_le

theorem add_nat_inj {a b : Ordinal.{0}} (n : ℕ) (h : a + n = b + n) : a = b := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc] at h
    exact ih (Order.succ_injective (by simpa using h))

/-- Points that commute with `ω`. -/
theorem commute_iff {y : Ordinal.{0}} : y + ω = ω + y ↔ ∃ a : ℕ, y = ω * a := by
  constructor
  · intro h
    have h1 : y < ω * ω := by
      by_contra hc
      obtain ⟨r, rfl⟩ := exists_add_of_le (not_lt.1 hc)
      have h2 : ω + (ω * ω + r) = ω * ω + r := by
        rw [← add_assoc]
        congr 1
        calc ω + ω * ω = ω * (1 + ω) := by rw [mul_add, mul_one]
          _ = ω * ω := by rw [one_add_omega0]
      rw [h2] at h
      exact absurd h (lt_add_of_pos_right _ omega0_pos).ne'
    obtain ⟨a, ha⟩ := lt_omega0.1 ((lt_mul_iff_div_lt omega0_ne_zero).1 h1)
    obtain ⟨r, hr⟩ := lt_omega0.1 (mod_lt y omega0_ne_zero)
    have e : y = ω * (a : Ordinal.{0}) + (r : Ordinal.{0}) := by
      conv_lhs => rw [← div_add_mod y ω, ha, hr]
    have e1 : ω * ((a + 1 : ℕ) : Ordinal.{0}) + ((0 : ℕ) : Ordinal.{0}) =
        ω * ((a + 1 : ℕ) : Ordinal.{0}) + (r : Ordinal.{0}) := by
      have l : y + ω = ω * ((a + 1 : ℕ) : Ordinal.{0}) + ((0 : ℕ) : Ordinal.{0}) := by
        rw [e, add_assoc, natCast_add_omega0, Nat.cast_succ, mul_add, mul_one, Nat.cast_zero,
          add_zero]
      have r' : ω + y = ω * ((a + 1 : ℕ) : Ordinal.{0}) + (r : Ordinal.{0}) := by
        have : ((a + 1 : ℕ) : Ordinal.{0}) = 1 + a := by rw [add_comm a 1]; push_cast; rfl
        rw [e, this, mul_add, mul_one, add_assoc]
      rw [← l, ← r', h]
    have e2 := add_left_cancel e1
    refine ⟨a, ?_⟩
    rw [e, ← e2, Nat.cast_zero, add_zero]
  · rintro ⟨a, rfl⟩
    have h1 : (a : Ordinal.{0}) + 1 = 1 + a := by exact_mod_cast add_comm a 1
    calc ω * (a : Ordinal.{0}) + ω = ω * ((a : Ordinal.{0}) + 1) := by rw [mul_add, mul_one]
      _ = ω + ω * a := by rw [h1, mul_add, mul_one]

theorem at_lt {X z y : Ordinal.{0}} (h : At X z y) : z ≤ X ∧ y ≤ X := by
  refine ⟨(le_add_of_nonneg_right zero_le).trans h.1, ?_⟩
  exact (le_opow y).trans (le_add_self.trans h.1)

/-! ### The rule forces the progression -/

theorem rule_exponent {δ X : Ordinal.{0}} {n : ℕ}
    (h : Rule δ n X) (i : ℕ) : ∀ (j : ℕ) (z : Ordinal.{0}),
    At X z (ω * (i : Ordinal.{0}) + (j : Ordinal.{0})) → j = n * i := by
  obtain ⟨hX, hall⟩ := h
  induction i with
  | zero =>
    intro j z hz
    rw [Nat.cast_zero, mul_zero, zero_add] at hz
    obtain ⟨h1, h2⟩ := at_lt hz
    rcases (hall z (h1.trans_lt hX) _ (h2.trans_lt hX)).2.1 hz with h3 | h3
    · exact_mod_cast h3
    · exact absurd (natCast_lt_omega0 j) (not_lt.2 h3)
  | succ i ih =>
    intro j z hz
    obtain ⟨h1, h2⟩ := at_lt hz
    set y : Ordinal.{0} := ω * ((i + 1 : ℕ) : Ordinal.{0}) with hy
    have hyj : y ≤ y + j := le_add_of_nonneg_right zero_le
    have hωy : ω ≤ y := by
      rw [hy]
      calc ω = ω * 1 := (mul_one _).symm
        _ ≤ ω * ((i + 1 : ℕ) : Ordinal.{0}) :=
          mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)) ω
    have h3 := (hall z (h1.trans_lt hX) y ((hyj.trans h2).trans_lt hX)).2.2
      (commute_iff.2 ⟨_, rfl⟩) hωy
      ((add_le_add_right (opow_le_opow_right omega0_pos hyj) z).trans hz.1)
    have h4 : n ≤ j := by
      have h5 := (add_lt_add_iff_left z).1 (h3.trans_lt hz.2)
      have h6 := (opow_lt_opow_iff_right one_lt_omega0).1 h5
      rw [add_assoc, add_lt_add_iff_left] at h6
      have h7 : n < j + 1 := by exact_mod_cast h6
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h4
    have e : y + ((j + n : ℕ) : Ordinal.{0}) =
        ω + (ω * (i : Ordinal.{0}) + (j : Ordinal.{0})) + n := by
      have : ((i + 1 : ℕ) : Ordinal.{0}) = 1 + i := by rw [add_comm i 1]; push_cast; rfl
      rw [hy, this, mul_add, mul_one, Nat.cast_add]
      simp only [add_assoc]
    rw [e] at hz
    have hs : ω * (i : Ordinal.{0}) + (j : Ordinal.{0}) < δ := by
      refine lt_of_le_of_lt ?_ (((at_lt hz).2).trans_lt hX)
      exact (le_add_self : _ ≤ ω + _).trans (le_add_of_nonneg_right zero_le)
    have h5 := ih j _ ((hall z (h1.trans_lt hX) _ hs).1 hz)
    rw [h5, Nat.mul_succ]

/-! ### The progression satisfies the rule -/

/-- The part of the chain after the exponent with number `i`. -/
noncomputable def rest (f : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | i + 1 => chain f i

theorem at_chain {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (k : ℕ) :
    ∀ {z y : Ordinal.{0}}, At (chain f k) z y →
      ∃ i ≤ k, y = f i ∧ chain f k = z + ω ^ y + rest f i := by
  have key : ∀ (P c z y : Ordinal.{0}), c < ω ^ P → At (ω ^ P + c) z y →
      (y = P ∧ z + ω ^ y = ω ^ P) ∨ ∃ z', z = ω ^ P + z' ∧ At c z' y := by
    intro P c z y hc h
    rcases lt_or_ge z (ω ^ P) with hz | hz
    · left
      have hle : ω ^ P ≤ ω ^ P + c := le_add_of_nonneg_right zero_le
      rcases lt_trichotomy y P with g | g | g
      · exfalso
        have h1 : z + ω ^ (y + 1) ≤ ω ^ P := by
          have := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt g)
          exact (add_le_add_right this z).trans (add_omega0_opow hz).le
        exact absurd h.2 (not_lt.2 (h1.trans hle))
      · exact ⟨g, by rw [g]; exact add_omega0_opow hz⟩
      · exfalso
        have h1 : ω ^ P + c < ω ^ y := by
          have h2 := (opow_lt_opow_iff_right one_lt_omega0).2 g
          exact isPrincipal_add_omega0_opow y h2 (hc.trans h2)
        exact absurd h.1 (not_le.2 (h1.trans_le le_add_self))
    · right
      obtain ⟨z', rfl⟩ := exists_add_of_le hz
      refine ⟨z', rfl, ?_, ?_⟩
      · have := h.1; rwa [add_assoc, add_le_add_iff_left] at this
      · have := h.2; rwa [add_assoc, add_lt_add_iff_left] at this
  induction k with
  | zero =>
    intro z y h
    have h' : At (ω ^ f 0 + 0) z y := by rw [add_zero]; exact h
    rcases key _ _ _ _ (opow_pos _ omega0_pos) h' with ⟨g1, g2⟩ | ⟨z', _, g⟩
    · exact ⟨0, le_rfl, g1, by rw [g2]; simp [chain, rest]⟩
    · exact absurd g.1 (not_le.2 ((opow_pos _ omega0_pos).trans_le le_add_self))
  | succ k ih =>
    intro z y h
    rcases key _ _ _ _ (chain_lt hf k (hf (Nat.lt_succ_self k))) h with ⟨g1, g2⟩ | ⟨z', rfl, g⟩
    · exact ⟨k + 1, le_rfl, g1, by rw [g2]; rfl⟩
    · obtain ⟨i, hi, g1, g2⟩ := ih g
      refine ⟨i, hi.trans (Nat.le_succ k), g1, ?_⟩
      change ω ^ f (k + 1) + chain f k = _
      rw [g2]; simp only [add_assoc]

theorem chain_at {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (k : ℕ) (z : Ordinal.{0}) :
    At (z + chain f k) z (f k) := by
  refine ⟨add_le_add_right ?_ z, (add_lt_add_iff_left z).2 (chain_lt hf k (lt_add_one _))⟩
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_add_of_nonneg_right zero_le

theorem rule_chain {δ : Ordinal.{0}} {n : ℕ} (m : ℕ) (hm : chain (ex n) m < δ) :
    Rule δ n (chain (ex n) m) := by
  have hf := ex_strictMono n
  have ge : ∀ i, ω ≤ ex n (i + 1) := fun i => by
    rw [ex_succ, add_assoc]; exact le_add_of_nonneg_right zero_le
  refine ⟨hm, fun z _ y _ => ⟨fun h => ?_, fun h => ?_, fun h1 h2 h3 => ?_⟩⟩
  · obtain ⟨i, _, e1, e2⟩ := at_chain hf m h
    cases i with
    | zero =>
      exfalso
      have : ω ≤ ex n 0 := by
        rw [← e1, add_assoc]; exact le_add_of_nonneg_right zero_le
      simp [ex] at this
    | succ i =>
      rw [ex_succ] at e1
      have e3 := add_left_cancel (add_nat_inj n e1)
      rw [e2]
      rw [e3]
      exact chain_at hf i _
  · obtain ⟨i, _, e1, _⟩ := at_chain hf m h
    cases i with
    | zero => left; rw [e1]; simp [ex]
    | succ i => right; rw [e1]; exact ge i
  · by_contra h4
    obtain ⟨a, rfl⟩ := commute_iff.1 h1
    obtain ⟨r, hr⟩ := exists_add_of_le ((le_add_of_nonneg_right zero_le).trans h3)
    rw [hr, add_le_add_iff_left] at h3
    rw [hr, add_le_add_iff_left, not_le] at h4
    have hr0 : r ≠ 0 := by
      rintro rfl; exact absurd h3 (not_le.2 (opow_pos _ omega0_pos))
    have h5 : At (chain (ex n) m) z (log ω r) := by
      rw [hr]
      refine ⟨add_le_add_right (opow_log_le_self ω hr0) z, (add_lt_add_iff_left z).2 ?_⟩
      simpa using lt_opow_succ_log_self one_lt_omega0 r
    obtain ⟨i, _, e1, _⟩ := at_chain hf m h5
    have g1 : ω * (a : Ordinal.{0}) ≤ log ω r := (opow_le_iff_le_log one_lt_omega0 hr0).1 h3
    have g2 : log ω r < ω * (a : Ordinal.{0}) + n := (lt_opow_iff_log_lt one_lt_omega0 hr0).1 h4
    obtain ⟨t, ht⟩ := exists_add_of_le g1
    rw [ht, add_lt_add_iff_left] at g2
    obtain ⟨t, rfl⟩ := lt_omega0.1 (g2.trans (natCast_lt_omega0 n))
    have g3 : t < n := by exact_mod_cast g2
    rw [ht, ex] at e1
    have e2 := RoadFoothillsExp.uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) e1
    have e3 : a = i := by exact_mod_cast e2.1
    have e4 : t = n * i := by exact_mod_cast e2.2
    have hi : i ≠ 0 := by
      rintro rfl
      rw [e3, Nat.cast_zero, mul_zero] at h2
      exact absurd omega0_pos (not_lt.2 h2)
    have : n * 1 ≤ n * i := Nat.mul_le_mul_left n (Nat.one_le_iff_ne_zero.2 hi)
    omega

/-- **Two universal quantifiers over points define multiplication**, with order, sums and
`x ↦ ω ^ x`, below any epsilon number. -/
theorem mul_iff_two (o : Ordinal.{0}) (n m k : ℕ) :
    (∃ L < ε_ o, ∃ X X', L + ω = ω + L ∧ Rule (ε_ o) n X ∧ Rule (ε_ o) 1 X' ∧
      At X 0 (L + k) ∧ At X' 0 (L + m)) ↔ k = n * m := by
  have hω := omega0_lt_epsilon o
  have hpow : ∀ x < ε_ o, ω ^ x < ε_ o := fun x hx => by
    rw [← omega0_opow_epsilon o]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx
  have hadd : ∀ x < ε_ o, ∀ y < ε_ o, x + y < ε_ o := fun x hx y hy => by
    have h := isPrincipal_add_omega0_opow (ε_ o)
    rw [omega0_opow_epsilon] at h
    exact h hx hy
  constructor
  · rintro ⟨L, _, X, X', hL, h, h', a, a'⟩
    obtain ⟨i, rfl⟩ := commute_iff.1 hL
    have e1 := rule_exponent h i k 0 a
    have e2 := rule_exponent (n := 1) (by simpa using h') i m 0 a'
    rw [e1, e2, one_mul]
  · rintro rfl
    have small : ∀ p : ℕ, ∀ i : ℕ, ex p i < ε_ o ∧ chain (ex p) i < ε_ o := by
      intro p i
      induction i with
      | zero =>
        have h0 : ex p 0 = 0 := by simp [ex]
        refine ⟨by rw [h0]; exact omega0_pos.trans hω, ?_⟩
        change ω ^ ex p 0 < ε_ o
        rw [h0]; exact hpow _ (omega0_pos.trans hω)
      | succ i ih =>
        have h1 : ex p (i + 1) < ε_ o := by
          rw [ex_succ]
          exact hadd _ (hadd _ hω _ ih.1) _ ((natCast_lt_omega0 p).trans hω)
        exact ⟨h1, hadd _ (hpow _ h1) _ ih.2⟩
    refine ⟨ω * m, ?_, chain (ex n) m, chain (ex 1) m, commute_iff.2 ⟨m, rfl⟩,
      rule_chain m (small n m).2, ?_, ?_, ?_⟩
    · exact (le_add_of_nonneg_right zero_le).trans_lt (small n m).1
    · simpa using rule_chain m (small 1 m).2
    · simpa [ex] using chain_at (ex_strictMono n) m 0
    · simpa [ex] using chain_at (ex_strictMono 1) m 0

end LogicUnity.CrossRepo.RoadFoothillsTwo

#print axioms LogicUnity.CrossRepo.RoadFoothillsTwo.mul_iff_two
