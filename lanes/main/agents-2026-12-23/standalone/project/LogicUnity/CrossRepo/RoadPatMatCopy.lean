-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatCopy; 271 of 315 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatAnc

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Patterns and Bashicu matrices: the ancestors after an expansion

The combinatorial part of the well-ordering proof (Hunter, arXiv 2307.04606, Lemma 2.5), as laws for one infinite array, with a proof by one induction on the rows.
* An array a, the last column C = L, the bad root r < L in the row m₀: r is an m₀-ancestor of L, `Anc a (m₀+1) r L`. `ps r L t j` = r + t·(L−r) + j: column j of the copy number t. `Ex a r L m₀` (`RoadPatMatDef`): the part before r, then all copies; the entry of row m in column j of copy t is raised by t·(a L m − a r m), if m < m₀ and r is column j or an m-ancestor of it. A[n] is the beginning of length r + (n+1)·(L−r).
* **`copy_within`**: the ancestors inside a copy are the same in each copy. **`copy_left`**: a column before r is an ancestor of column j of copy t iff of column j of copy 0. **`copy_cross`**: if column i of copy t′ < t is an ancestor, for k rows, of column j of copy t, then k ≤ m₀, it is one of the first column of copy t, and this is column j or one of its ancestors. **`copy_root`**: for k ≤ m₀, column i of copy t is an ancestor of the first column of copy t + 1 iff r + i is one of C in a.
* **`copy_far`**: if a column before copy t is an ancestor of column j of copy t + 1, then of column j of copy t.
-/

namespace LogicUnity.CrossRepo.PatMat

variable {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} {i i' j k m p q t t' x : ℕ}

/-- Column j of the copy number t. -/
def ps (r L t j : ℕ) : ℕ := r + t * (L - r) + j

/-- The entry of row m in column r + j is raised. -/
def Asc (a : ℕ → ℕ → ℕ) (r m₀ m j : ℕ) : Prop := m < m₀ ∧ (j = 0 ∨ Anc a (m + 1) r (r + j))

instance : Decidable (Asc a r m₀ m j) := inferInstanceAs (Decidable (m < m₀ ∧ (j = 0 ∨ Anc a (m + 1) r (r + j))))

theorem ps_zero (r L j : ℕ) : ps r L 0 j = r + j := by simp [ps]

theorem ps_one (h : r < L) : ps r L 1 0 = L := by simp [ps]; omega

theorem ps_succ (r L t : ℕ) : ps r L (t + 1) 0 = ps r L t (L - r) := by simp only [ps]; ring

theorem ps_lt_same : ps r L t i < ps r L t j ↔ i < j := by simp only [ps]; omega

theorem ps_lt (h : t' < t) (hi : i < L - r) : ps r L t' i < ps r L t j := by
  have : (t' + 1) * (L - r) ≤ t * (L - r) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this; simp only [ps]; omega

theorem lt_ps (h : p < r) (t j : ℕ) : p < ps r L t j := by simp only [ps]; omega

theorem ps_cases (h : r < L) (p : ℕ) : p < r ∨ ∃ t j, j < L - r ∧ p = ps r L t j := by
  rcases Nat.lt_or_ge p r with c | c
  · exact .inl c
  · refine .inr ⟨(p - r) / (L - r), (p - r) % (L - r), Nat.mod_lt _ (by omega), ?_⟩
    have := Nat.div_add_mod' (p - r) (L - r)
    simp only [ps]; omega

/-- A column between two columns of a copy, or before the next copy. -/
theorem ps_between (h1 : ps r L t i < x) (h2 : x < ps r L t j) : ∃ i', i < i' ∧ i' < j ∧ x = ps r L t i' := by
  refine ⟨x - (r + t * (L - r)), ?_⟩
  simp only [ps] at *; omega

theorem ex_lt (h : p < r) (m : ℕ) : Ex a r L m₀ p m = a p m := if_pos h

theorem ex_ps (hj : j < L - r) (t m : ℕ) : Ex a r L m₀ (ps r L t j) m = a (r + j) m + if Asc a r m₀ m j then t * (a L m - a r m) else 0 := by
  have e : ps r L t j - r = j + t * (L - r) := by simp only [ps]; omega
  have n : ¬ ps r L t j < r := by simp only [ps]; omega
  have e1 : (j + t * (L - r)) % (L - r) = j := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have e2 : (j + t * (L - r)) / (L - r) = t := by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  unfold Ex
  rw [if_neg n, e, e1, e2]
  rfl

theorem ex_old (h : p < L) (m : ℕ) : Ex a r L m₀ p m = a p m := by
  rcases Nat.lt_or_ge p r with c | c
  · exact ex_lt c m
  · have := ex_ps (a := a) (m₀ := m₀) (show p - r < L - r by omega) 0 m
    rw [ps_zero, show r + (p - r) = p by omega] at this
    simpa using this

theorem ex_ge (hj : j < L - r) (t m : ℕ) : a (r + j) m ≤ Ex a r L m₀ (ps r L t j) m := by rw [ex_ps hj]; exact Nat.le_add_right _ _

theorem ex_no (hj : j < L - r) (h : ¬ Asc a r m₀ m j) (t : ℕ) : Ex a r L m₀ (ps r L t j) m = a (r + j) m := by rw [ex_ps hj, if_neg h, Nat.add_zero]

theorem ex_yes (hj : j < L - r) (h : Asc a r m₀ m j) (t : ℕ) : Ex a r L m₀ (ps r L t j) m = a (r + j) m + t * (a L m - a r m) := by rw [ex_ps hj, if_pos h]

section

variable (hr : r < L) (hA : Anc a (m₀ + 1) r L)

include hr hA

omit hr in
theorem root_lt (h : m < m₀ + 1) : a r m < a L m := (hA.mono (show m + 1 ≤ m₀ + 1 by omega)).2.1

/-- The first column of the second copy is C, in the rows before m₀. -/
theorem ex_L (h : m < m₀) : Ex a r L m₀ L m = a L m := by
  have := ex_yes (a := a) (L := L) (show 0 < L - r by omega) (⟨h, .inl rfl⟩ : Asc a r m₀ m 0) 1
  rw [ps_one hr] at this
  have := root_lt hA (show m < m₀ + 1 by omega)
  simp only [Nat.add_zero, Nat.one_mul] at *; omega

omit hr hA in
theorem anc_old (h : q < L) (k p : ℕ) : Anc (Ex a r L m₀) k p q ↔ Anc a k p q := anc_congr fun _ h' m _ => ex_old (by omega) m

theorem anc_L (h : k ≤ m₀) (p : ℕ) : Anc (Ex a r L m₀) k p L ↔ Anc a k p L := anc_congr fun p' h' m h2 => by
  rcases h'.lt_or_eq with c | rfl
  · exact ex_old c m
  · exact ex_L hr hA (by omega)

local notation "e" => Ex a r L m₀

local notation "P" => ps r L

omit hA in
theorem asc_iff (hj : j < L - r) : Asc a r m₀ m j ↔ m < m₀ ∧ (j = 0 ∨ Anc e (m + 1) (P 0 0) (P 0 j)) := by
  rw [ps_zero, ps_zero, anc_old (by omega)]; rfl

theorem root_anc (h : k ≤ m₀) : Anc e k (P 0 0) (P 1 0) := by
  rw [ps_one hr, ps_zero, Nat.add_zero, anc_L hr hA h]; exact hA.mono (by omega)

/-- An ancestor of C after the bad root is not smaller than it in the next row. -/
theorem root_min (h : k ≤ m₀) (h' : Anc e k (P 0 i) (P 1 0)) : a r k ≤ a (r + i) k := by
  rw [ps_one hr, ps_zero, anc_L hr hA h] at h'
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact le_rfl
  · exact ((hA.mono (show k + 1 ≤ m₀ + 1 by omega)).min (by omega) h').le

/-- The laws for the first k rows. -/
structure Laws (a : ℕ → ℕ → ℕ) (r L m₀ k : ℕ) : Prop where
  within : ∀ t i j, i < L - r → j < L - r → (Anc (Ex a r L m₀) k (ps r L t i) (ps r L t j) ↔ Anc (Ex a r L m₀) k (ps r L 0 i) (ps r L 0 j))
  left : ∀ t p j, p < r → j < L - r → (Anc (Ex a r L m₀) k p (ps r L t j) ↔ Anc (Ex a r L m₀) k p (ps r L 0 j))
  cross : ∀ t' t i j, t' < t → i < L - r → j < L - r → Anc (Ex a r L m₀) k (ps r L t' i) (ps r L t j) →
    k ≤ m₀ ∧ Anc (Ex a r L m₀) k (ps r L t' i) (ps r L t 0) ∧ (j = 0 ∨ Anc (Ex a r L m₀) k (ps r L t 0) (ps r L t j))
  root : k ≤ m₀ → ∀ t i, i < L - r → (Anc (Ex a r L m₀) k (ps r L t i) (ps r L (t + 1) 0) ↔ Anc (Ex a r L m₀) k (ps r L 0 i) (ps r L 1 0))

/-- The first columns of the copies form a chain. -/
theorem Laws.chain (H : Laws a r L m₀ k) (h : k ≤ m₀) (l : t' < t) : Anc e k (P t' 0) (P t 0) := by
  have s (t : ℕ) : Anc e k (P t 0) (P (t + 1) 0) := (H.root h t 0 (by omega)).mpr (root_anc hr hA h)
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_ge t' t with c | c
    · exact (ih c).trans (s t)
    · obtain rfl : t' = t := by omega
      exact s t'

/-- A column of an earlier copy that is an ancestor comes from an ancestor of C. -/
theorem Laws.down (H : Laws a r L m₀ k) (l : t' < t) (hi : i < L - r) (hj : j < L - r) (h : Anc e k (P t' i) (P t j)) : Anc e k (P 0 i) (P 1 0) := by
  obtain ⟨c, h1, -⟩ := H.cross _ _ _ _ l hi hj h
  rw [← H.root c t' i hi]
  rcases Nat.lt_or_ge (t' + 1) t with d | d
  · exact h1.lin (H.chain hr hA c d) (ps_lt (by omega) hi)
  · obtain rfl : t = t' + 1 := by omega
    exact h1

theorem Laws.big (H : Laws a r L m₀ k) (l : t' < t) (hi : i < L - r) (hj : j < L - r) (h : Anc e k (P t' i) (P t j)) : a r k ≤ e (P t' i) k :=
  (root_min hr hA (H.cross _ _ _ _ l hi hj h).1 (H.down hr hA l hi hj h)).trans (ex_ge hi t' k)

omit hA in
theorem asc_down (hi : i < L - r) (hj : j < L - r) (h : Asc a r m₀ k j) (l : Anc e k (P 0 i) (P 0 j)) : Asc a r m₀ k i := by
  rw [asc_iff hr hi]; rw [asc_iff hr hj] at h
  refine ⟨h.1, or_iff_not_imp_left.mpr fun i0 => ?_⟩
  have ij := ps_lt_same.mp l.lt
  exact (h.2.resolve_left (by omega)).of_prev l (ps_lt_same.mpr (by omega))

omit hA in
theorem val_down (hi : i < L - r) (hj : j < L - r) (l : Anc e k (P 0 i) (P 0 j)) (h : e (P t i) k < e (P t j) k) : e (P 0 i) k < e (P 0 j) k := by
  by_cases c : Asc a r m₀ k j
  · have d := asc_down hr hi hj c l
    rw [ex_yes hi d, ex_yes hj c] at h; rw [ex_yes hi d, ex_yes hj c]; omega
  · rw [ex_no hj c] at h; rw [ex_no hj c]
    have := ex_ge (a := a) (m₀ := m₀) hi t k
    have e0 : e (P 0 i) k = a (r + i) k := by rw [ps_zero]; exact ex_old (by omega) k
    omega

omit hA in
theorem val_up (hi : i < L - r) (hj : j < L - r) (l : Anc e (k + 1) (P 0 i) (P 0 j)) (t : ℕ) : e (P t i) k < e (P t j) k := by
  have h := l.2.1
  have e0 {i : ℕ} (hi : i < L - r) : e (P 0 i) k = a (r + i) k := by rw [ps_zero]; exact ex_old (by omega) k
  rw [e0 hi, e0 hj] at h
  by_cases c : Asc a r m₀ k i
  · have d : Asc a r m₀ k j := by
      rw [asc_iff hr hi] at c; rw [asc_iff hr hj]
      refine ⟨c.1, .inr ?_⟩
      rcases c.2 with rfl | c
      · exact l
      · exact c.trans l
    rw [ex_yes hi c, ex_yes hj d]; omega
  · rw [ex_no hi c]; exact h.trans_le (ex_ge hj t k)

theorem laws (k : ℕ) : Laws a r L m₀ k := by
  induction k with
  | zero =>
    exact ⟨fun _ _ _ _ _ => ps_lt_same.trans ps_lt_same.symm, fun t p j h _ => iff_of_true (lt_ps h t j) (lt_ps h 0 j),
      fun t' t i j l hi _ _ => ⟨Nat.zero_le _, ps_lt l hi, (Nat.eq_zero_or_pos j).imp id fun h => ps_lt_same.mpr h⟩, fun _ t i hi => iff_of_true (ps_lt (by omega) hi) (ps_lt (by omega) hi)⟩
  | succ k H =>
    have e0 {i : ℕ} (hi : i < L - r) : e (P 0 i) k = a (r + i) k := by rw [ps_zero]; exact ex_old (by omega) k
    have s0 : 0 < L - r := by omega
    have W : ∀ t i j, i < L - r → j < L - r → (Anc e (k + 1) (P t i) (P t j) ↔ Anc e (k + 1) (P 0 i) (P 0 j)) := by
      intro t i j hi hj
      constructor
      · intro h
        have h0 := (H.within t i j hi hj).mp h.1
        refine ⟨h0, val_down hr hi hj h0 h.2.1, fun x _ hx hl => ?_⟩
        obtain ⟨i', l1, l2, rfl⟩ := ps_between hx hl.lt
        exact val_down hr hi (by omega) (h0.lin hl hx) (h.min (ps_lt_same.mpr l1) ((H.within t i' j (by omega) hj).mpr hl))
      · intro h
        refine ⟨(H.within t i j hi hj).mpr h.1, val_up hr hi hj h t, fun x _ hx hl => ?_⟩
        obtain ⟨i', l1, l2, rfl⟩ := ps_between hx hl.lt
        exact val_up hr hi (by omega) (h.of_prev ((H.within t i' j (by omega) hj).mp hl) (ps_lt_same.mpr l1)) t
    refine ⟨W, fun t p j hp hj => ⟨fun h => ?_, fun h => ?_⟩, fun t' t i j l hi hj h => ?_, fun hk t i hi => ?_⟩
    · -- a column before r, from copy t to copy 0
      have key {y : ℕ} (hy : y < L - r) (h1 : Anc e k (P t y) (P t j) ∨ y = j) : e p k < e (P 0 y) k := by
        have h2 : e p k < e (P t y) k := by
          rcases h1 with h1 | rfl
          · exact h.min (lt_ps hp _ _) h1
          · exact h.2.1
        by_cases c : Asc a r m₀ k y
        · have c' := (asc_iff hr hy).mp c
          have r1 : e p k < e (P 0 0) k := by
            have q1 : Anc e k (P 0 0) (P t j) ∨ P 0 0 = P t j := by
              have q2 : y = 0 ∨ Anc e k (P t 0) (P t y) := c'.2.imp id fun h => ((W t 0 y s0 hy).mpr h).1
              have q3 : P t 0 = P t j ∨ Anc e k (P t 0) (P t j) := by
                rcases q2 with rfl | q2 <;> rcases h1 with h1 | rfl
                · exact .inr h1
                · exact .inl rfl
                · exact .inr (q2.trans h1)
                · exact .inr q2
              rcases Nat.eq_zero_or_pos t with rfl | t0
              · exact q3.symm
              · have q4 := H.chain hr hA (by omega) t0
                rcases q3 with q3 | q3
                · rw [← q3]; exact .inl q4
                · exact .inl (q4.trans q3)
            rcases q1 with q1 | q1
            · exact h.min (lt_ps hp _ _) q1
            · rw [q1]; exact h.2.1
          rcases c'.2 with rfl | c2
          · exact r1
          · exact r1.trans c2.2.1
        · rw [ex_no hy c] at h2 ⊢; exact h2
      refine ⟨(H.left t p j hp hj).mp h.1, key hj (.inr rfl), fun x _ hx hl => ?_⟩
      rcases Nat.lt_or_ge x r with c | c
      · exact h.min hx ((H.left t x j c hj).mpr hl)
      · have lx := hl.lt
        rw [ps_zero] at lx
        have ex : x = P 0 (x - r) := by rw [ps_zero]; omega
        rw [ex] at hl ⊢
        exact key (by omega) (.inl ((H.within t _ j (by omega) hj).mpr hl))
    · -- from copy 0 to copy t
      have h1 := (H.left t p j hp hj).mpr h.1
      have r1 (c : j = 0 ∨ Anc e k (P t 0) (P t j)) : e p k < a r k := by
        rw [← Nat.add_zero r, ← e0 s0]
        rcases c with rfl | c
        · exact h.2.1
        · exact h.min (lt_ps hp _ _) ((H.within t 0 j s0 hj).mp c)
      refine ⟨h1, ?_, fun x _ hx hl => ?_⟩
      · have := h.2.1; rw [e0 hj] at this; exact this.trans_le (ex_ge hj t k)
      · rcases ps_cases hr x with c | ⟨t', i, hi, rfl⟩
        · exact h.min hx ((H.left t x j c hj).mp hl)
        · rcases lt_trichotomy t' t with c | rfl | c
          · exact (r1 (H.cross _ _ _ _ c hi hj hl).2.2).trans_le (H.big hr hA c hi hj hl)
          · have := h.min (lt_ps hp _ _) ((H.within t' i j hi hj).mp hl)
            rw [e0 hi] at this; exact this.trans_le (ex_ge hi t' k)
          · exact absurd hl.lt (not_lt.mpr (ps_lt c hj).le)
    · -- from an earlier copy
      obtain ⟨c, h1, h2⟩ := H.cross _ _ _ _ l hi hj h.1
      have b := H.big hr hA l hi hj h.1
      have h3 : Anc e (k + 1) (P t' i) (P t 0) := by
        rcases h2 with rfl | h2
        · exact h
        · exact h.of_prev h2 (ps_lt l hi)
      have k1 : k < m₀ := by
        by_contra n
        have := h3.2.1
        rw [ex_no s0 (fun h => n h.1)] at this
        simp only [Nat.add_zero] at this; omega
      refine ⟨k1, h3, or_iff_not_imp_left.mpr fun j0 => (W t 0 j s0 hj).mpr ?_⟩
      have h2 := h2.resolve_left j0
      have key {y : ℕ} (y0 : 0 < y) (hy : y < L - r) (h4 : Anc e k (P t y) (P t j) ∨ y = j) : e (P 0 0) k < e (P 0 y) k := by
        by_cases c : Asc a r m₀ k y
        · exact (((asc_iff hr hy).mp c).2.resolve_left (by omega)).2.1
        · have h5 : e (P t' i) k < e (P t y) k := by
            rcases h4 with h4 | rfl
            · exact h.min (ps_lt l hi) h4
            · exact h.2.1
          rw [ex_no hy c] at h5
          rw [e0 s0, e0 hy]; simp only [Nat.add_zero]; omega
      refine ⟨(H.within t 0 j s0 hj).mp h2, key (by omega) hj (.inr rfl), fun x _ hx hl => ?_⟩
      obtain ⟨y, l1, l2, rfl⟩ := ps_between hx hl.lt
      exact key l1 (by omega) (.inl ((H.within t y j (by omega) hj).mpr hl))
    · -- ancestors of the first column of the next copy
      have up {y : ℕ} (hy : y < L - r) (h : Anc e k (P 0 y) (P 1 0)) : Asc a r m₀ k y := by
        rw [asc_iff hr hy]
        exact ⟨by omega, (Nat.eq_zero_or_pos y).imp id fun h' => (root_anc hr hA hk).of_prev h (ps_lt_same.mpr h')⟩
      have v0 (t : ℕ) : e (P t 0) k = a r k + t * (a L k - a r k) := by
        have := ex_yes (a := a) (L := L) s0 (⟨by omega, .inl rfl⟩ : Asc a r m₀ k 0) t
        rwa [Nat.add_zero] at this
      have mu : (t + 1) * (a L k - a r k) = t * (a L k - a r k) + (a L k - a r k) := by ring
      have R := fun i hi => H.root (by omega) t i hi
      have last {x i : ℕ} (hx : P t i < x) (h : x < P (t + 1) 0) : ∃ y, i < y ∧ y < L - r ∧ x = P t y := by rw [ps_succ] at h; exact ps_between hx h
      constructor
      · intro h
        have h0 := (R i hi).mp h.1
        have h1 := h.2.1
        rw [v0, ex_yes hi (up hi h0), mu] at h1
        refine ⟨h0, by rw [v0, ex_yes hi (up hi h0)]; omega, fun x _ hx hl => ?_⟩
        obtain ⟨y, l1, l2, rfl⟩ : ∃ y, i < y ∧ y < L - r ∧ x = P 0 y := by have := hl.lt; rw [show 1 = 0 + 1 from rfl, ps_succ] at this; exact ps_between hx this
        have h2 := h.min (ps_lt_same.mpr l1) ((R y l2).mpr hl)
        rw [ex_yes hi (up hi h0), ex_yes l2 (up l2 hl)] at h2 ⊢; omega
      · intro h
        have h1 := h.2.1
        rw [v0, ex_yes hi (up hi h.1)] at h1
        refine ⟨(R i hi).mpr h.1, by rw [v0, ex_yes hi (up hi h.1), mu]; omega, fun x _ hx hl => ?_⟩
        obtain ⟨y, l1, l2, rfl⟩ := last hx hl.lt
        have h2 := h.min (ps_lt_same.mpr l1) ((R y l2).mp hl)
        rw [ex_yes hi (up hi h.1), ex_yes l2 (up l2 ((R y l2).mp hl))] at h2 ⊢; omega

/-! ### The laws, for use -/

/-- **Inside a copy** the ancestors are those of the bad part in a. -/
theorem copy_within (t : ℕ) (hi : i < L - r) (hj : j < L - r) : Anc e k (P t i) (P t j) ↔ Anc a k (r + i) (r + j) := by
  rw [(laws hr hA k).within t i j hi hj, ps_zero, ps_zero, anc_old (by omega)]

/-- **From the part before r** to a copy. -/
theorem copy_left (t : ℕ) (hp : p < r) (hj : j < L - r) : Anc e k p (P t j) ↔ Anc a k p (r + j) := by
  rw [(laws hr hA k).left t p j hp hj, ps_zero, anc_old (by omega)]

/-- **From a copy to a later one.** -/
theorem copy_cross (h : t' < t) (hi : i < L - r) (hj : j < L - r) (h' : Anc e k (P t' i) (P t j)) :
    k ≤ m₀ ∧ Anc a k (r + i) L ∧ (j = 0 ∨ Anc a k r (r + j)) := by
  have H := laws hr hA k
  obtain ⟨c, -, h2⟩ := H.cross _ _ _ _ h hi hj h'
  refine ⟨c, ?_, h2.imp id fun h2 => ?_⟩
  · have := H.down hr hA h hi hj h'; rwa [ps_one hr, ps_zero, anc_L hr hA c] at this
  · rwa [copy_within hr hA t (by omega) hj, Nat.add_zero] at h2

/-- **From before copy t** to copy t + 1: the same column is an ancestor in copy t. -/
theorem copy_far (hp : p < P t 0) (hj : j < L - r) (h : Anc e k p (P (t + 1) j)) : Anc e k p (P t j) := by
  have H := laws hr hA k
  rcases ps_cases hr p with c | ⟨t', i, hi, rfl⟩
  · exact (H.left t p j c hj).mpr ((H.left (t + 1) p j c hj).mp h)
  · have l : t' < t := by by_contra n; exact absurd hp (not_lt.mpr (by
      rcases (not_lt.mp n).lt_or_eq with d | rfl
      · exact (ps_lt d (by omega)).le
      · simp only [ps]; omega))
    obtain ⟨c, h1, h2⟩ := H.cross _ _ _ _ (by omega : t' < t + 1) hi hj h
    have h3 : Anc e k (P t' i) (P t 0) := h1.lin (H.chain hr hA c (Nat.lt_succ_self t)) hp
    rcases h2 with rfl | h2
    · exact h3
    · exact h3.trans ((H.within t 0 j (by omega) hj).mpr ((H.within (t + 1) 0 j (by omega) hj).mp h2))

end

end LogicUnity.CrossRepo.PatMat
