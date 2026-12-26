import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sets of ordinals closed under addition: below `ω ^ 3` there are continuum many kinds

`Shows M k` is an existential statement about `(M, <, +)`. For every set `S` of
natural numbers there is a submonoid `M S` of the ordinals below `ω ^ 3`, with
`Shows (M S) (K l) ↔ l ∈ S`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSums

open Ordinal

/-- `ω² n + ω a + r`. -/
noncomputable def v (n a r : ℕ) : Ordinal.{0} := ω ^ (2 : Ordinal.{0}) * n + (ω * a + r)

theorem tail_lt (a r : ℕ) : ω * (a : Ordinal.{0}) + r < ω * ((a + 1 : ℕ) : Ordinal.{0}) := by
  have h : ((a + 1 : ℕ) : Ordinal.{0}) = a + 1 := by push_cast; rfl
  rw [h, mul_add, mul_one]
  exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 r)

theorem sq : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) = ω * ω := by
  have h : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, opow_add, opow_one]

theorem tail_lt_sq (a r : ℕ) : ω * (a : Ordinal.{0}) + r < ω ^ (2 : Ordinal.{0}) := by
  refine (tail_lt a r).trans_le ?_
  rw [sq]
  exact mul_le_mul_right (natCast_lt_omega0 _).le _

theorem v_lt_top (n a r : ℕ) :
    v n a r < ω ^ (2 : Ordinal.{0}) * ((n + 1 : ℕ) : Ordinal.{0}) := by
  have h : ((n + 1 : ℕ) : Ordinal.{0}) = n + 1 := by push_cast; rfl
  rw [h, mul_add, mul_one]
  exact (add_lt_add_iff_left _).2 (tail_lt_sq a r)

theorem v_lt_cube (n a r : ℕ) : v n a r < ω ^ (3 : Ordinal.{0}) := by
  refine (v_lt_top n a r).trans_le ?_
  have h : (3 : Ordinal.{0}) = 2 + 1 := two_add_one_eq_three.symm
  rw [h, opow_add, opow_one]
  exact mul_le_mul_right (natCast_lt_omega0 _).le _

theorem v_lt_of_n {n m : ℕ} (h : n < m) (a r b q : ℕ) : v n a r < v m b q := by
  refine (v_lt_top n a r).trans_le (le_trans ?_ (le_add_of_nonneg_right zero_le))
  exact mul_le_mul_right (Nat.cast_le.2 h) _

theorem v_lt_of_a {a b : ℕ} (h : a < b) (n r q : ℕ) : v n a r < v n b q := by
  refine (add_lt_add_iff_left _).2 ?_
  refine (tail_lt a r).trans_le (le_trans ?_ (le_add_of_nonneg_right zero_le))
  exact mul_le_mul_right (Nat.cast_le.2 h) _

theorem v_lt_of_r {r q : ℕ} (h : r < q) (n a : ℕ) : v n a r < v n a q :=
  (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 h))

theorem v_lt {n a r m b q : ℕ} :
    v n a r < v m b q ↔ n < m ∨ (n = m ∧ (a < b ∨ (a = b ∧ r < q))) := by
  constructor
  · intro h
    by_contra hc
    have key : v m b q ≤ v n a r := by
      rcases lt_trichotomy n m with h1 | h1 | h1
      · exact absurd (Or.inl h1) hc
      · subst h1
        rcases lt_trichotomy a b with h2 | h2 | h2
        · exact absurd (Or.inr ⟨rfl, Or.inl h2⟩) hc
        · subst h2
          rcases lt_trichotomy r q with h3 | h3 | h3
          · exact absurd (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩) hc
          · subst h3; exact le_rfl
          · exact (v_lt_of_r h3 _ _).le
        · exact (v_lt_of_a h2 _ _ _).le
      · exact (v_lt_of_n h1 _ _ _ _).le
    exact absurd h (not_lt.2 key)
  · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    · exact v_lt_of_n h _ _ _ _
    · exact v_lt_of_a h _ _ _
    · exact v_lt_of_r h _ _

theorem v_inj {n a r m b q : ℕ} : v n a r = v m b q ↔ n = m ∧ a = b ∧ r = q := by
  constructor
  · intro h
    have h1 := fun x => (v_lt.2 x : v n a r < v m b q).ne h
    have h2 := fun x => (v_lt.2 x : v m b q < v n a r).ne h.symm
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc
    all_goals
      by_cases hh : n < m ∨ (n = m ∧ (a < b ∨ (a = b ∧ r < q)))
      · exact h1 hh
      · exact h2 (by omega)
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem v_zero : v 0 0 0 = 0 := by simp [v]

theorem add_top (n a r m b q : ℕ) (hm : 0 < m) : v n a r + v m b q = v (n + m) b q := by
  have h1 : (ω * (a : Ordinal.{0}) + r) + (ω ^ (2 : Ordinal.{0}) * m + (ω * b + q))
      = ω ^ (2 : Ordinal.{0}) * m + (ω * b + q) := by
    refine add_of_omega0_opow_le (tail_lt_sq a r) (le_trans ?_ (le_add_of_nonneg_right zero_le))
    have h : ((1 : ℕ) : Ordinal.{0}) ≤ m := Nat.cast_le.2 hm
    calc ω ^ (2 : Ordinal.{0}) = ω ^ (2 : Ordinal.{0}) * ((1 : ℕ) : Ordinal.{0}) := by simp
      _ ≤ _ := mul_le_mul_right h _
  unfold v
  rw [add_assoc, h1, ← add_assoc, ← mul_add, ← Nat.cast_add]

theorem add_low (n a r s : ℕ) (hs : 0 < s) : v n a r + v 0 s 0 = v n (a + s) 0 := by
  have h1 : (r : Ordinal.{0}) + ω * s = ω * s := by
    have h2 : (r : Ordinal.{0}) < ω ^ (1 : Ordinal.{0}) := by
      rw [opow_one]; exact natCast_lt_omega0 r
    refine add_of_omega0_opow_le h2 ?_
    have h : ((1 : ℕ) : Ordinal.{0}) ≤ s := Nat.cast_le.2 hs
    calc ω ^ (1 : Ordinal.{0}) = ω * ((1 : ℕ) : Ordinal.{0}) := by simp
      _ ≤ _ := mul_le_mul_right h _
  have h3 : v 0 s 0 = ω * s := by simp [v]
  rw [h3]
  unfold v
  rw [add_assoc, add_assoc, h1, ← mul_add, ← Nat.cast_add]
  simp

/-- The submonoid of a set `D` of natural numbers: all `ω s`, all `ω² n + ω a`, and
`ω² n + ω a + 1` for `a ∈ D` (`n ≥ 1`). -/
noncomputable def mon (D : Set ℕ) : AddSubmonoid Ordinal.{0} where
  carrier := {x | ∃ n a r, (r = 0 ∨ (r = 1 ∧ 0 < n ∧ a ∈ D)) ∧ x = v n a r}
  zero_mem' := ⟨0, 0, 0, Or.inl rfl, v_zero.symm⟩
  add_mem' := by
    rintro x y ⟨n, a, r, h, rfl⟩ ⟨m, b, q, h', rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hq : q = 0 := by
        rcases h' with h' | ⟨_, h', _⟩
        · exact h'
        · exact absurd h' (lt_irrefl _)
      subst hq
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [v_zero, add_zero]; exact ⟨n, a, r, h, rfl⟩
      · exact ⟨n, a + b, 0, Or.inl rfl, add_low _ _ _ _ hb⟩
    · refine ⟨n + m, b, q, ?_, add_top _ _ _ _ _ _ hm⟩
      rcases h' with h' | ⟨h1, _, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, by omega, h3⟩

theorem mem_mon {D : Set ℕ} {x : Ordinal.{0}} :
    x ∈ mon D ↔ ∃ n a r, (r = 0 ∨ (r = 1 ∧ 0 < n ∧ a ∈ D)) ∧ x = v n a r := Iff.rfl

theorem mon_lt {D : Set ℕ} {x : Ordinal.{0}} (h : x ∈ mon D) : x < ω ^ (3 : Ordinal.{0}) := by
  obtain ⟨n, a, r, _, rfl⟩ := h
  exact v_lt_cube _ _ _

/-- `x` has a partner above it that every sum with `s` identifies with it. -/
def Double (M : AddSubmonoid Ordinal.{0}) (s x : Ordinal.{0}) : Prop :=
  ∃ x' ∈ M, x < x' ∧ x + s = x' + s

/-- An existential statement about `(M, <, +)`: three double points in the ratio `1 : k`. -/
def Shows (M : AddSubmonoid Ordinal.{0}) (k : ℕ) : Prop :=
  ∃ s ∈ M, ∃ x ∈ M, 0 < s ∧ s + x = x ∧ Double M s x ∧ Double M s (x + s) ∧
    Double M s (x + s + k • s)

theorem smul_low (k s : ℕ) : k • v 0 s 0 = v 0 (k * s) 0 := by
  induction k with
  | zero => simp [v_zero]
  | succ k ih =>
    rw [succ_nsmul, ih]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [v_zero]
    · rw [add_low _ _ _ _ hs]; congr 1; ring

theorem double_iff {D : Set ℕ} {n a r s : ℕ} (hs : 0 < s) (hn : 0 < n) :
    Double (mon D) (v 0 s 0) (v n a r) ↔ r = 0 ∧ a ∈ D := by
  constructor
  · rintro ⟨x', ⟨m, b, q, h, rfl⟩, hlt, he⟩
    rw [add_low _ _ _ _ hs, add_low _ _ _ _ hs, v_inj] at he
    rw [v_lt] at hlt
    obtain ⟨rfl, h1, -⟩ := he
    have hab : a = b := by omega
    subst hab
    rcases h with h | ⟨h2, _, h3⟩
    · omega
    · exact ⟨by omega, h3⟩
  · rintro ⟨rfl, h⟩
    refine ⟨v n a 1, ⟨n, a, 1, Or.inr ⟨rfl, hn, h⟩, rfl⟩, v_lt.2 (by omega), ?_⟩
    rw [add_low _ _ _ _ hs, add_low _ _ _ _ hs]

theorem shows_iff {D : Set ℕ} {k : ℕ} (hk : 0 < k) :
    Shows (mon D) k ↔ ∃ a t, 0 < t ∧ a ∈ D ∧ a + t ∈ D ∧ a + t + k * t ∈ D := by
  constructor
  · rintro ⟨s, ⟨m, t, q, hs, rfl⟩, x, ⟨n, a, r, hx, rfl⟩, h0, hab, h1, h2, h3⟩
    have hm : m = 0 := by
      by_contra hm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : v m t q ≤ v m t q + v 0 a r := le_add_of_nonneg_right zero_le
        rw [hab] at this
        exact absurd this (not_le.2 (v_lt_of_n (Nat.pos_of_ne_zero hm) _ _ _ _))
      · rw [add_top _ _ _ _ _ _ hn, v_inj] at hab
        omega
    subst hm
    have hq : q = 0 := by omega
    subst hq
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [v_zero] at h0; exact absurd h0 (lt_irrefl _)
      · exact ht
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hr : r = 0 := by omega
        subst hr
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [v_zero, add_zero] at hab; rw [hab] at h0; exact absurd h0 (lt_irrefl _)
        · rw [add_low _ _ _ _ ha, v_inj] at hab; omega
      · exact hn
    rw [add_low _ _ _ _ ht] at h2 h3
    rw [smul_low, add_low _ _ _ _ (Nat.mul_pos hk ht)] at h3
    exact ⟨a, t, ht, ((double_iff ht hn).1 h1).2, ((double_iff ht hn).1 h2).2,
      ((double_iff ht hn).1 h3).2⟩
  · rintro ⟨a, t, ht, h1, h2, h3⟩
    refine ⟨v 0 t 0, ⟨0, t, 0, Or.inl rfl, rfl⟩, v 1 a 0, ⟨1, a, 0, Or.inl rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← v_zero]; exact v_lt.2 (by omega)
    · rw [add_top _ _ _ _ _ _ Nat.one_pos]
    · exact (double_iff ht Nat.one_pos).2 ⟨rfl, h1⟩
    · rw [add_low _ _ _ _ ht]; exact (double_iff ht Nat.one_pos).2 ⟨rfl, h2⟩
    · rw [add_low _ _ _ _ ht, smul_low, add_low _ _ _ _ (Nat.mul_pos hk ht)]
      exact (double_iff ht Nat.one_pos).2 ⟨rfl, h3⟩

/-! ### The sparse sets -/

def N : ℕ → ℕ
  | 0 => 1
  | l + 1 => 32 * N l ^ 2

def K : ℕ → ℕ
  | 0 => 1
  | l + 1 => 4 * N l

theorem N_pos (l : ℕ) : 1 ≤ N l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => simp only [N]; nlinarith

theorem N_step (l : ℕ) : 32 * N l ≤ N (l + 1) := by
  have := N_pos l; simp only [N]; nlinarith

theorem N_mono {i j : ℕ} (h : i ≤ j) : N i ≤ N j :=
  monotone_nat_of_le_succ (fun l => by have := N_step l; omega) h

theorem K_le (l : ℕ) : K l ≤ N l := by
  cases l with
  | zero => exact le_rfl
  | succ l => have := N_step l; simp only [K]; omega

theorem K_pos (l : ℕ) : 1 ≤ K l := by
  cases l with
  | zero => exact le_rfl
  | succ l => have := N_pos l; simp only [K]; omega

theorem K_lt {i j : ℕ} (h : i < j) : 4 * N i ≤ K j := by
  cases j with
  | zero => omega
  | succ j => have := N_mono (Nat.lt_succ_iff.1 h); simp only [K]; omega

theorem K_strictMono : StrictMono K := fun i j h => by
  have h1 := K_lt h; have h2 := K_le i; have h3 := N_pos i; omega

/-- Three positions for every `l ∈ P`, in the ratio `1 : K (g l)`. -/
def pos (P : Set ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {a | ∃ l ∈ P, a = N l ∨ a = N l + 1 ∨ a = N l + 1 + K (g l)}

theorem pos_iff {P : Set ℕ} {g : ℕ → ℕ} (hg : ∀ l, g l ≤ l) (j : ℕ) :
    (∃ a t, 0 < t ∧ a ∈ pos P g ∧ a + t ∈ pos P g ∧ a + t + K j * t ∈ pos P g) ↔
      ∃ l ∈ P, g l = j := by
  constructor
  · rintro ⟨a, t, ht, ⟨i, hi, hx⟩, ⟨m, hm, hy⟩, ⟨l, hl, hz⟩⟩
    have hKj := K_pos j
    have hti : t ≤ K j * t := Nat.le_mul_of_pos_left _ hKj
    have c1 := K_strictMono.monotone (hg i)
    have c2 := K_strictMono.monotone (hg m)
    have c3 := K_strictMono.monotone (hg l)
    have b1 := K_le i; have b2 := K_le m; have b3 := K_le l
    have p1 := N_pos i; have p2 := N_pos m; have p3 := N_pos l
    have below : ∀ {p q : ℕ}, p < q → 32 * N p ≤ N q := fun {p q} h =>
      (N_step p).trans (N_mono h)
    have hml : m ≤ l := by
      by_contra h; have := below (not_le.1 h); omega
    have him : i ≤ m := by
      by_contra h; have := below (not_le.1 h); omega
    rcases Nat.lt_or_ge m l with h | h
    · -- the last point lies in a higher group
      exfalso
      obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
      have hp : N m ≤ N p := N_mono (by omega)
      have hNl : N (p + 1) = 32 * N p ^ 2 := rfl
      have pp := N_pos p
      have ht3 : t ≤ 3 * N p := by omega
      rcases Nat.lt_or_ge (p + 1) j with hj | hj
      · have := K_lt hj
        have : K j ≤ K j * t := Nat.le_mul_of_pos_right _ ht
        omega
      · have hK : K j ≤ 4 * N p := K_strictMono.monotone hj
        have h5 : K j * t ≤ 4 * N p * (3 * N p) := Nat.mul_le_mul hK ht3
        have h6 : 32 * N p ^ 2 ≤ a + t + K j * t := by omega
        have h7 : a + t ≤ 3 * N p := by omega
        have h8 : 4 * N p * (3 * N p) = 12 * N p ^ 2 := by ring
        have h9 : N p ≤ N p ^ 2 := Nat.le_self_pow two_ne_zero _
        omega
    · have hlm : m = l := le_antisymm hml h
      subst hlm
      rcases Nat.lt_or_ge i m with h' | h'
      · exfalso
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        have hp : N i ≤ N p := N_mono (by omega)
        have hs := N_step p
        have hKp : K (p + 1) = 4 * N p := rfl
        have pp := N_pos p
        omega
      · have him' : i = m := le_antisymm him h'
        subst him'
        have : K (g i) = K j := by
          have hk := K_pos (g i)
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
            rcases hz with hz | hz | hz <;> try omega
          have : t = 1 := by omega
          subst this; omega
        exact ⟨i, hi, K_strictMono.injective this⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨N l, 1, Nat.one_pos, ⟨l, h, Or.inl rfl⟩, ⟨l, h, Or.inr (Or.inl rfl)⟩,
      ⟨l, h, Or.inr (Or.inr (by omega))⟩⟩

/-- Continuum many kinds of submonoids of the ordinals below `ω ^ 3`: for every `l` an
existential statement, true in the submonoid of `S` for the members of `S` only. -/
theorem sums (S : Set ℕ) :
    (∀ x ∈ mon (pos S id), x < ω ^ (3 : Ordinal.{0})) ∧
      ∀ l, Shows (mon (pos S id)) (K l) ↔ l ∈ S :=
  ⟨fun _ h => mon_lt h, fun l =>
    (shows_iff (K_pos l)).trans ((pos_iff (fun _ => le_rfl) l).trans (by simp))⟩

/-- The same with a set of positions that is decidable whenever `h` is computable, while the
statements that hold are the members of the range of `h`. -/
theorem sums_range (h : ℕ → ℕ) (j : ℕ) :
    Shows (mon (pos {p | h p.unpair.2 = p.unpair.1} (fun p => p.unpair.1))) (K j) ↔
      j ∈ Set.range h := by
  refine (shows_iff (K_pos j)).trans ((pos_iff (fun p => Nat.unpair_left_le p) j).trans ?_)
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp⟩
  · rintro ⟨s, rfl⟩; exact ⟨Nat.pair (h s) s, by simp, by simp⟩

/-! ### Below `ω ^ 2` nothing of the kind happens -/

/-- `ω n + r`. -/
noncomputable def u (n r : ℕ) : Ordinal.{0} := ω * n + r

theorem u_eq (n r : ℕ) : u n r = v 0 n r := by simp [u, v]

theorem u_lt {n r m q : ℕ} : u n r < u m q ↔ n < m ∨ (n = m ∧ r < q) := by
  rw [u_eq, u_eq, v_lt]; omega

theorem u_add_top (n r m q : ℕ) (hm : 0 < m) : u n r + u m q = u (n + m) q := by
  have h1 : (r : Ordinal.{0}) + (ω * m + q) = ω * m + q := by
    have h2 : (r : Ordinal.{0}) < ω ^ (1 : Ordinal.{0}) := by
      rw [opow_one]; exact natCast_lt_omega0 r
    refine add_of_omega0_opow_le h2 (le_trans ?_ (le_add_of_nonneg_right zero_le))
    have h : ((1 : ℕ) : Ordinal.{0}) ≤ m := Nat.cast_le.2 hm
    calc ω ^ (1 : Ordinal.{0}) = ω * ((1 : ℕ) : Ordinal.{0}) := by simp
      _ ≤ _ := mul_le_mul_right h _
  unfold u
  rw [add_assoc, h1, ← add_assoc, ← mul_add, ← Nat.cast_add]

theorem u_add_low (n r q : ℕ) : u n r + u 0 q = u n (r + q) := by
  simp [u, add_assoc]

theorem exists_u {x : Ordinal.{0}} (h : x < ω ^ (2 : Ordinal.{0})) : ∃ n r, x = u n r := by
  rw [sq] at h
  obtain ⟨n, hn⟩ := lt_omega0.1 ((lt_mul_iff_div_lt omega0_ne_zero).1 h)
  obtain ⟨r, hr⟩ := lt_omega0.1 (mod_lt x omega0_ne_zero)
  exact ⟨n, r, by rw [u, ← hn, ← hr, div_add_mod]⟩

/-- A submonoid of the ordinals that has a nonzero element below `ω` and an element from `ω`
to `ω ^ 2` contains a copy of the whole of `ω ^ 2`, with order and addition. -/
theorem copy {M : AddSubmonoid Ordinal.{0}} {c t : Ordinal.{0}} (hc : c ∈ M) (hc0 : 0 < c)
    (hc1 : c < ω) (ht : t ∈ M) (ht0 : ω ≤ t) (ht1 : t < ω ^ (2 : Ordinal.{0})) :
    ∃ f : ℕ → ℕ → Ordinal.{0}, (∀ n r, f n r ∈ M) ∧
      (∀ n r m q, f n r < f m q ↔ u n r < u m q) ∧
      ∀ n r m q k p, f n r + f m q = f k p ↔ u n r + u m q = u k p := by
  obtain ⟨c, rfl⟩ := lt_omega0.1 hc1
  obtain ⟨a, e, rfl⟩ := exists_u ht1
  have hc2 : 0 < c := by exact_mod_cast hc0
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : u 0 e < ω := by simp [u]
      exact absurd ht0 (not_le.2 this)
    · exact ha
  let g : ℕ → ℕ → ℕ := fun n r => (if n = 0 then 0 else e) + r * c
  have hlow : ∀ r : ℕ, r • (c : Ordinal.{0}) = u 0 (r * c) := by
    intro r
    have h0 : ∀ q : ℕ, u 0 q = q := by intro q; simp [u]
    rw [h0]
    induction r with
    | zero => simp
    | succ r ih => rw [succ_nsmul, ih, ← Nat.cast_add, Nat.succ_mul]
  have htop : ∀ n : ℕ, (n + 1) • u a e = u ((n + 1) * a) e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ih, u_add_top _ _ _ _ ha]; congr 1; ring
  have hf : ∀ n r, n • u a e + r • (c : Ordinal.{0}) = u (n * a) (g n r) := by
    intro n r
    rw [hlow]
    cases n with
    | zero => simp [g, u]
    | succ n => rw [htop, u_add_low]; simp [g]
  have hlt : ∀ n r m q, u (n * a) (g n r) < u (m * a) (g m q) ↔ u n r < u m q := by
    intro n r m q
    rw [u_lt, u_lt, Nat.mul_lt_mul_right ha, Nat.mul_right_cancel_iff ha]
    refine or_congr Iff.rfl (and_congr_right ?_)
    rintro rfl
    simp only [g, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_right hc2]
  have hinj : ∀ n r m q, u (n * a) (g n r) = u (m * a) (g m q) ↔ u n r = u m q := by
    intro n r m q
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, hlt, hlt]
  refine ⟨fun n r => n • u a e + r • (c : Ordinal.{0}),
    fun n r => M.add_mem (M.nsmul_mem ht n) (M.nsmul_mem hc r), ?_, ?_⟩
  · intro n r m q; simp only [hf]; exact hlt _ _ _ _
  · intro n r m q k p
    simp only [hf]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h : u (n * a) (g n r) + u (0 * a) (g 0 q) = u (n * a) (g n (r + q)) := by
        rw [Nat.zero_mul, u_add_low]; congr 1; simp only [g, if_true]; ring
      rw [h, u_add_low, hinj]
    · have h : u (n * a) (g n r) + u (m * a) (g m q) = u ((n + m) * a) (g (n + m) q) := by
        rw [u_add_top _ _ _ _ (Nat.mul_pos hm ha)]
        have h1 : m ≠ 0 := by omega
        have h2 : n + m ≠ 0 := by omega
        simp only [g, h1, h2, if_false, Nat.add_mul]
      rw [h, u_add_top _ _ _ _ hm, hinj]

/-! ### With differences the sum is forced -/

/-- A sum on a well-order for which `x ↦ a + x` maps everything increasingly onto the points
from `a` on is the sum of ordinals: the place of `a + x` is the sum of the places. No
associativity is needed. -/
theorem place_add {A : Type} [LinearOrder A] [WellFoundedLT A] (p : A → A → A)
    (h1 : ∀ a, StrictMono (p a)) (h2 : ∀ a x, a ≤ p a x) (h3 : ∀ a b, a ≤ b → ∃ x, p a x = b)
    (a x : A) :
    typein (α := A) (· < ·) (p a x) = typein (α := A) (· < ·) a + typein (α := A) (· < ·) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_antisymm (le_of_forall_lt fun o ho => ?_) (le_of_forall_lt fun o ho => ?_)
    · obtain ⟨z, rfl⟩ := typein_surj (α := A) (· < ·) (ho.trans (typein_lt_type _ _))
      have hz : z < p a x := (typein_lt_typein (· < ·)).1 ho
      rcases lt_or_ge z a with h | h
      · exact ((typein_lt_typein (· < ·)).2 h).trans_le (le_add_of_nonneg_right zero_le)
      · obtain ⟨y, rfl⟩ := h3 a z h
        have hy : y < x := (h1 a).lt_iff_lt.1 hz
        rw [ih y hy]
        exact (add_lt_add_iff_left _).2 ((typein_lt_typein (· < ·)).2 hy)
    · rcases lt_or_ge o (typein (α := A) (· < ·) a) with h | h
      · refine h.trans_le (not_lt.1 fun hc => ?_)
        exact absurd ((typein_lt_typein (· < ·)).1 hc) (not_lt.2 (h2 a x))
      · obtain ⟨o', rfl⟩ := exists_add_of_le h
        have ho' := (add_lt_add_iff_left _).1 ho
        obtain ⟨y, rfl⟩ := typein_surj (α := A) (· < ·) (ho'.trans (typein_lt_type _ _))
        have hy : y < x := (typein_lt_typein (· < ·)).1 ho'
        rw [← ih y hy]
        exact (typein_lt_typein (· < ·)).2 (h1 a hy)

end LogicUnity.CrossRepo.RoadFoothillsSums

#print axioms LogicUnity.CrossRepo.RoadFoothillsSums.sums
#print axioms LogicUnity.CrossRepo.RoadFoothillsSums.sums_range
#print axioms LogicUnity.CrossRepo.RoadFoothillsSums.copy
#print axioms LogicUnity.CrossRepo.RoadFoothillsSums.place_add
