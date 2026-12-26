import LogicUnity.CrossRepo.RoadFoothillsExp

/-!
# One mark in a set of ordinals closed under addition that contains `1`

Members: all finite ordinals, all `ω a + r` with `r ≥ 1`, and `ω² n + ω a + r` with `r ≥ 1` or
`a ∈ D`. The mark is `y = ω + 1`, the least infinite member. It swallows all smaller members.
With `y` named, the differences of `D` can be read.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsOneMark

open Ordinal RoadFoothillsSums RoadFoothillsExp

theorem add_mid (n a r s q : ℕ) (hs : 0 < s) : v n a r + v 0 s q = v n (a + s) q := by
  have h1 : v 0 s q = v 0 s 0 + (q : Ordinal.{0}) := by simp [v]
  have h2 : v n (a + s) q = v n (a + s) 0 + (q : Ordinal.{0}) := by simp [v, add_assoc]
  rw [h1, h2, ← add_assoc, add_low _ _ _ _ hs]

theorem add_fin (n a r q : ℕ) : v n a r + v 0 0 q = v n a (r + q) := by
  simp [v, add_assoc]

/-- Which `ω² n + ω a + r` are members. -/
def Ok (D : Set ℕ) (n a r : ℕ) : Prop := 1 ≤ r ∨ (n = 0 ∧ a = 0) ∨ (1 ≤ n ∧ a ∈ D)

/-- The set, closed under addition. -/
noncomputable def mon (D : Set ℕ) : AddSubmonoid Ordinal.{0} where
  carrier := {x | ∃ n a r, Ok D n a r ∧ x = v n a r}
  zero_mem' := ⟨0, 0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), v_zero.symm⟩
  add_mem' := by
    rintro x y ⟨n, a, r, h, rfl⟩ ⟨m, b, q, h', rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · refine ⟨n, a, r + q, ?_, add_fin _ _ _ _⟩
        rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      · refine ⟨n, a + b, q, Or.inl ?_, add_mid _ _ _ _ _ hb⟩
        rcases h' with h' | ⟨-, h'⟩ | ⟨h', -⟩ <;> omega
    · refine ⟨n + m, b, q, ?_, add_top _ _ _ _ _ _ hm⟩
      rcases h' with h' | ⟨h', -⟩ | ⟨-, h'⟩
      · exact Or.inl h'
      · omega
      · exact Or.inr (Or.inr ⟨by omega, h'⟩)

theorem one_mem (D : Set ℕ) : (1 : Ordinal.{0}) ∈ mon D :=
  ⟨0, 0, 1, Or.inl le_rfl, by simp [v]⟩

/-- The mark `ω + 1`. -/
noncomputable def y : Ordinal.{0} := v 0 1 1

theorem y_eq : y = ω + 1 := by simp [y, v]

theorem y_mem (D : Set ℕ) : y ∈ mon D := ⟨0, 1, 1, Or.inl le_rfl, rfl⟩

/-- The mark swallows every smaller member. -/
theorem below {D : Set ℕ} {x : Ordinal.{0}} (hx : x ∈ mon D) (h : x < y) : x + y = y := by
  obtain ⟨n, a, r, h', rfl⟩ := hx
  unfold y at h ⊢
  rw [v_lt] at h
  have hn : n = 0 := by omega
  subst hn
  have ha : a = 0 := by
    rcases h' with h' | ⟨-, h'⟩ | ⟨h', -⟩ <;> omega
  subst ha
  rw [add_mid _ _ _ _ _ Nat.one_pos]

/-- `x` is a little smaller than some `u + y`. -/
def Small (M : AddSubmonoid Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∃ u ∈ M, x < u + y ∧ x + y = u + y + y

/-- An existential statement about order, sums and the mark. -/
def Shows (M : AddSubmonoid Ordinal.{0}) (j : ℕ) : Prop :=
  ∃ x ∈ M, ∃ z ∈ M, y + x = x ∧ Small M x ∧ Small M z ∧ z + y = x + (j + 1) • y

theorem small_iff {D : Set ℕ} {n a r : ℕ} (hn : 1 ≤ n) (hx : Ok D n a r) :
    Small (mon D) (v n a r) ↔ r = 0 ∧ 1 ≤ a ∧ a ∈ D := by
  unfold Small y
  constructor
  · rintro ⟨_, ⟨m, b, q, -, rfl⟩, h1, h2⟩
    rw [add_mid _ _ _ _ _ Nat.one_pos] at h1 h2
    rw [add_mid _ _ _ _ _ Nat.one_pos, add_mid _ _ _ _ _ Nat.one_pos, v_inj] at h2
    rw [v_lt] at h1
    have hr : r = 0 := by omega
    refine ⟨hr, by omega, ?_⟩
    rcases hx with h | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact h
  · rintro ⟨rfl, ha, hD⟩
    refine ⟨v n (a - 1) 1, ⟨n, a - 1, 1, Or.inl le_rfl, rfl⟩, ?_, ?_⟩
    · rw [add_mid _ _ _ _ _ Nat.one_pos, v_lt]; omega
    · rw [add_mid _ _ _ _ _ Nat.one_pos, add_mid _ _ _ _ _ Nat.one_pos,
        add_mid _ _ _ _ _ Nat.one_pos, v_inj]; omega

theorem smul_y (j : ℕ) : (j + 1) • y = v 0 (j + 1) 1 := by
  induction j with
  | zero => simp [y]
  | succ j ih => rw [succ_nsmul, ih]; exact add_mid _ _ _ _ _ Nat.one_pos

theorem shows_iff {D : Set ℕ} (hD : ∀ a ∈ D, 1 ≤ a) (j : ℕ) :
    Shows (mon D) j ↔ ∃ a ∈ D, a + j ∈ D := by
  constructor
  · rintro ⟨_, ⟨n, a, r, hx, rfl⟩, _, ⟨m, b, q, hz, rfl⟩, h0, h1, h2, h3⟩
    have hn : 1 ≤ n := by
      by_contra hn
      have hn : n = 0 := by omega
      subst hn
      unfold y at h0
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [add_fin, v_inj] at h0; omega
      · rw [add_mid _ _ _ _ _ ha, v_inj] at h0; omega
    rw [smul_y, add_mid _ _ _ _ _ (Nat.succ_pos _)] at h3
    unfold y at h3
    rw [add_mid _ _ _ _ _ Nat.one_pos, v_inj] at h3
    obtain ⟨rfl, h4, -⟩ := h3
    have h5 := ((small_iff hn hx).1 h1).2.2
    have h6 := ((small_iff hn hz).1 h2).2.2
    have : b = a + j := by omega
    exact ⟨a, h5, this ▸ h6⟩
  · rintro ⟨a, h1, h2⟩
    have o1 : Ok D 1 a 0 := Or.inr (Or.inr ⟨le_rfl, h1⟩)
    have o2 : Ok D 1 (a + j) 0 := Or.inr (Or.inr ⟨le_rfl, h2⟩)
    refine ⟨v 1 a 0, ⟨1, a, 0, o1, rfl⟩, v 1 (a + j) 0, ⟨1, a + j, 0, o2, rfl⟩, ?_,
      (small_iff le_rfl o1).2 ⟨rfl, hD _ h1, h1⟩, (small_iff le_rfl o2).2 ⟨rfl, hD _ h2, h2⟩, ?_⟩
    · exact add_top _ _ _ _ _ _ Nat.one_pos
    · rw [smul_y, add_mid _ _ _ _ _ (Nat.succ_pos _)]
      exact add_mid _ _ _ _ _ Nat.one_pos

theorem pairs_pos {Q : Set ℕ} {g : ℕ → ℕ} : ∀ a ∈ pairs Q g, 1 ≤ a := by
  rintro a ⟨l, -, h⟩
  have := N_pos l
  omega

/-- Continuum many kinds: with one mark, for every set `Q`, although `1` is a member. -/
theorem one_mark (Q : Set ℕ) (l : ℕ) : Shows (mon (pairs Q id)) (K l) ↔ l ∈ Q :=
  (shows_iff pairs_pos _).trans ((pairs_iff (fun _ => le_rfl) l).trans (by simp))

end LogicUnity.CrossRepo.RoadFoothillsOneMark

#print axioms LogicUnity.CrossRepo.RoadFoothillsOneMark.one_mark
#print axioms LogicUnity.CrossRepo.RoadFoothillsOneMark.below
