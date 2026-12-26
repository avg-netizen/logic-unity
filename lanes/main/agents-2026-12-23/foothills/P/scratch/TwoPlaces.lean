import LogicUnity.CrossRepo.RoadFoothillsOneGenerator

/-!
# Entries of points at two different common fixed points

`coef x w` counts how often the common fixed point `w` occurs as a summand of `x`. Statements about
the entries of several points at one place `w` are harmless (note, section 15). `mul_iff_places`:
if the entries at two neighbouring places may be compared for equality, multiplication is defined.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTwoPlaces

open Ordinal RoadFoothillsParts RoadFoothillsOneGenerator

/-- How often `ω ^ w` occurs in `x`; for a common fixed point `w` this is `w` itself. -/
noncomputable def coef (x w : Ordinal.{0}) : Ordinal.{0} := x / ω ^ w % ω

/-- `ω ^ f k * c k + … + ω ^ f 0 * c 0`. -/
noncomputable def comb (f : ℕ → Ordinal.{0}) (c : ℕ → ℕ) : ℕ → Ordinal.{0}
  | 0 => ω ^ f 0 * c 0
  | k + 1 => ω ^ f (k + 1) * c (k + 1) + comb f c k

theorem term_lt {a e : Ordinal.{0}} (h : a < e) (n : ℕ) : ω ^ a * n < ω ^ e :=
  calc ω ^ a * n < ω ^ a * ω := (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2
        (natCast_lt_omega0 n)
    _ = ω ^ (a + 1) := by rw [opow_add, opow_one]
    _ ≤ ω ^ e := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt h)

theorem comb_lt {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (c : ℕ → ℕ) (k : ℕ) :
    ∀ {e : Ordinal.{0}}, f k < e → comb f c k < ω ^ e := by
  induction k with
  | zero => exact fun h => term_lt h _
  | succ k ih =>
    intro e h
    exact isPrincipal_add_omega0_opow e (term_lt h _) (ih ((hf (Nat.lt_succ_self k)).trans h))

theorem comb_split {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (c : ℕ → ℕ) (i d : ℕ) :
    ∃ A R, R < ω ^ f i ∧ comb f c (i + d) = ω ^ f i * (ω * A + c i) + R := by
  induction d with
  | zero =>
    cases i with
    | zero => exact ⟨0, 0, opow_pos _ omega0_pos, by simp [comb]⟩
    | succ i => exact ⟨0, comb f c i, comb_lt hf c i (hf (Nat.lt_succ_self i)), by simp [comb]⟩
  | succ d ih =>
    obtain ⟨A, R, hR, h⟩ := ih
    have h1 : f i + 1 ≤ f (i + d + 1) := Order.add_one_le_of_lt (hf (by omega))
    refine ⟨ω ^ (f (i + d + 1) - (f i + 1)) * c (i + d + 1) + A, R, hR, ?_⟩
    change ω ^ f (i + d + 1) * c (i + d + 1) + comb f c (i + d) = _
    have h2 : ω ^ f (i + d + 1) = ω ^ f i * (ω * ω ^ (f (i + d + 1) - (f i + 1))) := by
      rw [← mul_assoc, ← opow_one_add_aux, ← opow_add, Ordinal.add_sub_cancel_of_le h1]
    rw [h, h2]
    simp only [mul_add, mul_assoc, add_assoc]
where
  opow_one_add_aux {a : Ordinal.{0}} : ω ^ (a + 1) = ω ^ a * ω := by rw [opow_add, opow_one]

theorem coef_comb {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (c : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) :
    coef (comb f c k) (f i) = c i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨A, R, hR, e⟩ := comb_split hf c i d
  rw [coef, e, mul_add_div _ (opow_pos _ omega0_pos).ne', div_eq_zero_of_lt hR, add_zero,
    mul_add_mod_self, mod_eq_of_lt (natCast_lt_omega0 _)]

/-- `w` is the common fixed point just before `w'`. -/
def Prev (m w w' : Ordinal.{0}) : Prop :=
  Atom m w ∧ Atom m w' ∧ w < w' ∧ ∀ v, Atom m v → v ≤ w ∨ w' ≤ v

/-- Three points `x`, `y`, `N` over the common fixed points up to `a`: `y` is `x + N` at each place,
`N` has the same entry at neighbouring places, and the entry of `x` is that of `y` one place
before. All quantifiers inside run through common fixed points. -/
def Table (m a x y N : Ordinal.{0}) : Prop :=
  Atom m a ∧ coef x (at' m 0) = 0 ∧ ∀ w, Atom m w → w ≤ a →
    (w = at' m 0 ∨ ∃ v, Prev m v w) ∧ coef y w = coef x w + coef N w ∧
      ∀ v, Prev m v w → coef N w = coef N v ∧ coef x w = coef y v

section
variable {m : Ordinal.{0}} (hm : 0 < m)
include hm

theorem prev_succ (i : ℕ) : Prev m (at' m i) (at' m (i + 1)) := by
  refine ⟨at_atom hm i, at_atom hm _, at_strictMono (Nat.lt_succ_self i), fun v hv => ?_⟩
  rcases le_or_gt v (at' m i) with h | h
  · exact Or.inl h
  · exact Or.inr (next_le hm hv h)

theorem prev_eq {v : Ordinal.{0}} {i : ℕ} (h : Prev m v (at' m (i + 1))) : v = at' m i := by
  obtain ⟨h1, _, h3, h4⟩ := h
  obtain ⟨g1, _, g3, g4⟩ := prev_succ hm i
  apply le_antisymm
  · exact (g4 v h1).resolve_right (not_le.2 h3)
  · exact (h4 _ g1).resolve_right (not_le.2 g3)

theorem table_val {a x y N : Ordinal.{0}} (h : Table m a x y N) {n : ℕ}
    (hn : coef N (at' m 0) = n) (i : ℕ) (hi : at' m i ≤ a) :
    coef N (at' m i) = n ∧ coef x (at' m i) = ((i * n : ℕ) : Ordinal.{0}) := by
  obtain ⟨_, h0, hall⟩ := h
  induction i with
  | zero => exact ⟨hn, by simpa using h0⟩
  | succ i ih =>
    have lt := at_strictMono (m := m) (Nat.lt_succ_self i)
    obtain ⟨i1, i2⟩ := ih (lt.le.trans hi)
    obtain ⟨g1, g2⟩ := (hall _ (at_atom hm _) hi).2.2 _ (prev_succ hm i)
    refine ⟨g1.trans i1, ?_⟩
    rw [g2, (hall _ (at_atom hm i) (lt.le.trans hi)).2.1, i1, i2, ← Nat.cast_add, Nat.succ_mul]

theorem table_finite {a x y N : Ordinal.{0}} (h : Table m a x y N) : ∃ L : ℕ, a = at' m L := by
  obtain ⟨ha, _, hall⟩ := h
  by_contra hc
  have big : ∀ i : ℕ, at' m i < a := by
    intro i
    induction i with
    | zero => exact lt_of_le_of_ne (at_zero_le hm ha) fun e => hc ⟨0, e.symm⟩
    | succ i ih => exact lt_of_le_of_ne (next_le hm ha ih) fun e => hc ⟨_, e.symm⟩
  obtain ⟨j, rfl⟩ := (atom_iff hm).1 ha
  have hj : ω ≤ j := by
    by_contra h1
    obtain ⟨L, rfl⟩ := lt_omega0.1 (not_le.1 h1)
    exact hc ⟨L, rfl⟩
  obtain ⟨h1, _⟩ := hall (veblen m ω) ((atom_iff hm).2 ⟨_, rfl⟩)
    ((veblen_right_strictMono m).monotone hj)
  have hlt : ∀ i : ℕ, at' m i < veblen m ω := fun i =>
    veblen_right_strictMono m (natCast_lt_omega0 i)
  rcases h1 with h1 | ⟨v, hv, _, hvw, hb⟩
  · exact absurd (hlt 0) (h1 ▸ lt_irrefl _)
  · obtain ⟨k, rfl⟩ := (atom_iff hm).1 hv
    obtain ⟨i, rfl⟩ := lt_omega0.1 ((veblen_right_strictMono m).lt_iff_lt.1 hvw)
    rcases hb _ (at_atom hm (i + 1)) with h2 | h2
    · exact absurd (at_strictMono (m := m) (Nat.lt_succ_self i)) (not_lt.2 h2)
    · exact absurd (hlt (i + 1)) (not_lt.2 h2)

theorem exists_table (L n : ℕ) : ∃ x y N, Table m (at' m L) x y N ∧ coef N (at' m 0) = n := by
  have hf : StrictMono (at' m) := at_strictMono
  refine ⟨comb (at' m) (fun i => i * n) L, comb (at' m) (fun i => (i + 1) * n) L,
    comb (at' m) (fun _ => n) L, ⟨at_atom hm L, ?_, fun w hw hwL => ?_⟩, ?_⟩
  · rw [coef_comb hf _ (Nat.zero_le L)]; simp
  · obtain ⟨j, rfl⟩ := (atom_iff hm).1 hw
    have hj : j ≤ (L : Ordinal.{0}) := (veblen_right_strictMono m).le_iff_le.1 hwL
    obtain ⟨i, rfl⟩ := lt_omega0.1 (hj.trans_lt (natCast_lt_omega0 L))
    have hi : i ≤ L := by exact_mod_cast hj
    change (at' m i = at' m 0 ∨ ∃ v, Prev m v (at' m i)) ∧
      coef _ (at' m i) = coef _ (at' m i) + coef _ (at' m i) ∧
      ∀ v, Prev m v (at' m i) → coef _ (at' m i) = coef _ v ∧ coef _ (at' m i) = coef _ v
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨_, prev_succ hm i⟩
    · rw [coef_comb hf _ hi, coef_comb hf _ hi, coef_comb hf _ hi, ← Nat.cast_add, Nat.succ_mul]
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        exact absurd hv.2.2.1 (not_lt.2 (at_zero_le hm hv.1))
      rw [prev_eq hm hv, coef_comb hf _ hi, coef_comb hf _ (Nat.le_of_succ_le hi),
        coef_comb hf _ hi, coef_comb hf _ (Nat.le_of_succ_le hi)]
      exact ⟨rfl, rfl⟩
  · exact coef_comb hf _ (Nat.zero_le L)

/-- **Equality of entries at two neighbouring places defines multiplication.** -/
theorem mul_iff_places (k n l : ℕ) : k = l * n ↔ ∃ a x y N x' y' N',
    Table m a x y N ∧ Table m a x' y' N' ∧ coef N (at' m 0) = n ∧ coef N' (at' m 0) = 1 ∧
      coef x a = k ∧ coef x' a = l := by
  constructor
  · rintro rfl
    obtain ⟨x, y, N, h, hn⟩ := exists_table hm l n
    obtain ⟨x', y', N', h', hn'⟩ := exists_table hm l 1
    refine ⟨at' m l, x, y, N, x', y', N', h, h', hn, by simpa using hn',
      (table_val hm h hn l le_rfl).2, ?_⟩
    simpa using (table_val hm h' hn' l le_rfl).2
  · rintro ⟨a, x, y, N, x', y', N', h, h', hn, hn', e, e'⟩
    obtain ⟨L, rfl⟩ := table_finite hm h
    rw [(table_val hm h hn L le_rfl).2] at e
    rw [(table_val hm h' (n := 1) (by simpa using hn') L le_rfl).2] at e'
    have e1 : L * n = k := by exact_mod_cast e
    have e2 : L * 1 = l := by exact_mod_cast e'
    rw [← e1, ← e2, Nat.mul_one]

end

end LogicUnity.CrossRepo.RoadFoothillsTwoPlaces

#print axioms LogicUnity.CrossRepo.RoadFoothillsTwoPlaces.mul_iff_places
