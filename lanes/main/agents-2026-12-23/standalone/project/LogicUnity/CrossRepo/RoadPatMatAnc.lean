-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatAnc; 100 of 125 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatDef

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Patterns and Bashicu matrices: the ancestors of a column

`Anc a k i j` (`RoadPatMatDef`): column i is an ancestor of column j for the first k rows, k = m + 1 for the m-ancestors.
* `Anc.trans`, `Anc.lin`, **`Anc.of_prev`**: the ancestors of a column form a chain; if i is an ancestor of l for k + 1 rows, then also of each column j between them that is an ancestor of l for k rows. `anc_congr`: only the entries up to column j, in the first k rows, matter.
* **`anc_iff_transGen`**: the m-ancestors are the parent, its parent, and so on, as in the definition of Hunter (arXiv 2307.04606, Definition 1.1).
* **`root_some`**, **`root_none`**: `root a L N` is the greatest row below N in which L has a parent, with this parent.
-/

namespace LogicUnity.CrossRepo.PatMat

variable {a b : ℕ → ℕ → ℕ} {i j k l m x N : ℕ}

theorem Anc.pred (h : Anc a (k + 1) i j) : Anc a k i j := h.1

theorem Anc.mono (h : Anc a k i j) (l : m ≤ k) : Anc a m i j := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp l; exact h
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with c | c
    · exact ih h.1 (by omega)
    · obtain rfl : m = k + 1 := by omega
      exact h

theorem Anc.lt (h : Anc a k i j) : i < j := h.mono (Nat.zero_le k)

/-- An ancestor is smaller, in the next row, than the ancestors after it. -/
theorem Anc.min (h : Anc a (k + 1) i j) (hx : i < x) (hj : Anc a k x j) : a i k < a x k := h.2.2 x hj.lt hx hj

theorem anc_succ : Anc a (k + 1) i j ↔ Anc a k i j ∧ a i k < a j k ∧ ∀ x, i < x → Anc a k x j → a i k < a x k :=
  ⟨fun h => ⟨h.1, h.2.1, fun _ hx hj => h.min hx hj⟩, fun h => ⟨h.1, h.2.1, fun x _ hx hj => h.2.2 x hx hj⟩⟩

theorem anc_chain (a : ℕ → ℕ → ℕ) (k : ℕ) : (∀ i j l, Anc a k i j → Anc a k j l → Anc a k i l) ∧ ∀ i j l, Anc a k i l → Anc a k j l → i < j → Anc a k i j := by
  induction k with
  | zero => exact ⟨fun _ _ _ h h' => lt_trans (α := ℕ) h h', fun _ _ _ _ _ h => h⟩
  | succ k ih =>
    obtain ⟨T, L⟩ := ih
    refine ⟨fun i j l h h' => ⟨T _ _ _ h.1 h'.1, h.2.1.trans h'.2.1, fun x _ hx hl => ?_⟩, fun i j l h h' c => ⟨L _ _ _ h.1 h'.1 c, h.min c h'.1, fun x _ hx hl => h.min hx (T _ _ _ hl h'.1)⟩⟩
    rcases lt_trichotomy x j with c | rfl | c
    · exact h.min hx (L _ _ _ hl h'.1 c)
    · exact h.2.1
    · exact h.2.1.trans (h'.min c hl)

theorem Anc.trans (h : Anc a k i j) (h' : Anc a k j l) : Anc a k i l := (anc_chain a k).1 _ _ _ h h'

theorem Anc.lin (h : Anc a k i l) (h' : Anc a k j l) (c : i < j) : Anc a k i j := (anc_chain a k).2 _ _ _ h h' c

/-- **An ancestor i of l is one of each j between them that is an ancestor of l with one row less.** -/
theorem Anc.of_prev (h : Anc a (k + 1) i l) (h' : Anc a k j l) (c : i < j) : Anc a (k + 1) i j :=
  ⟨h.1.lin h' c, h.min c h', fun _ _ hx hl => h.min hx (hl.trans h')⟩

theorem anc_congr (h : ∀ p ≤ j, ∀ m < k, a p m = b p m) : Anc a k i j ↔ Anc b k i j := by
  induction k generalizing i j with
  | zero => exact Iff.rfl
  | succ k ih =>
    have e {p q : ℕ} (l : q ≤ j) : Anc a k p q ↔ Anc b k p q := ih fun p' h1 m h2 => h p' (h1.trans l) m (by omega)
    rw [anc_succ, anc_succ, e le_rfl]
    refine and_congr_right fun h1 => ?_
    have li := h1.lt
    rw [h i li.le k (by omega), h j le_rfl k (by omega)]
    refine and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [e le_rfl]
    exact imp_congr_right fun h2 => by rw [h x h2.lt.le k (by omega)]

/-! ### Hunter's definition -/

theorem Par.anc (h : Par a m i j) : Anc a (m + 1) i j := ⟨h.1, h.2.1, fun x hj hx hl => h.2.1.trans_le (h.2.2 x hj hx hl)⟩

/-- A column with an ancestor has a parent, and the ancestor is the parent or before it. -/
theorem Anc.exists_par (h : Anc a (m + 1) i j) : ∃ p, Par a m p j ∧ i ≤ p := by
  have key : ∀ d i, j - i ≤ d → Anc a m i j → a i m < a j m → ∃ p, Par a m p j ∧ i ≤ p := by
    intro d
    induction d with
    | zero => intro i c h1 _; have := h1.lt; omega
    | succ d ih =>
      intro i c h1 h2
      by_cases q : ∃ x, x < j ∧ i < x ∧ Anc a m x j ∧ a x m < a j m
      · obtain ⟨x, q1, q2, q3, q4⟩ := q
        obtain ⟨p, p1, p2⟩ := ih x (by omega) q3 q4
        exact ⟨p, p1, by omega⟩
      · refine ⟨i, ⟨h1, h2, fun x q1 q2 q3 => ?_⟩, le_rfl⟩
        by_contra n
        exact q ⟨x, q1, q2, q3, by omega⟩
  exact key _ i le_rfl h.1 h.2.1

/-- **The m-ancestors are those of Hunter's definition**: the parent, its parent, and so on. -/
theorem anc_iff_transGen : Anc a (m + 1) i j ↔ Relation.TransGen (Par a m) i j := by
  constructor
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h
      obtain ⟨p, h1, h2⟩ := h.exists_par
      rcases h2.lt_or_eq with c | rfl
      · exact .tail (ih p h1.1.lt (h.of_prev h1.1 c)) h1
      · exact .single h1
  · intro h
    induction h with
    | single h => exact h.anc
    | tail _ h ih => exact ih.trans h.anc

/-! ### The bad root -/

theorem root_some {q : ℕ × ℕ} (h : root a l N = some q) : q.1 < N ∧ q.2 < l ∧ Par a q.1 q.2 l ∧ ∀ m, q.1 < m → m < N → ∀ i, ¬ Par a m i l := by
  induction N with
  | zero => simp [root] at h
  | succ n ih =>
    unfold root at h
    split at h
    · next r hr =>
      obtain rfl := Option.some.inj h
      have h1 : Par a n r l := by simpa using List.find?_some hr
      exact ⟨Nat.lt_succ_self n, h1.1.lt, h1, fun m c d => by simp only at c; omega⟩
    · next hr =>
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, h2, h3, fun m c d i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp d with d | rfl
      · exact h4 m c d i hi
      · exact absurd hi (by simpa using List.find?_eq_none.mp hr i (List.mem_range.mpr hi.1.lt))

theorem root_none (h : root a l N = none) : ∀ m < N, ∀ i, ¬ Par a m i l := by
  induction N with
  | zero => intro m c; omega
  | succ n ih =>
    unfold root at h
    split at h
    · exact absurd h (by simp)
    · next hr =>
      intro m d i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp d with d | rfl
      · exact ih h m d i hi
      · exact absurd hi (by simpa using List.find?_eq_none.mp hr i (List.mem_range.mpr hi.1.lt))

end LogicUnity.CrossRepo.PatMat
