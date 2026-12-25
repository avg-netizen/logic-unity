import LogicUnity.CrossRepo.RoadWeakBasePatStd

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 2: embedded iff covered, on ℕ

`Fk t`: the symbol k does not occur (terms over c, g, h, f). **`le_iff_cov`**: for such terms s is embedded in t iff `pat s` is covered by `pat t`.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatR
open LogicUnity.CrossRepo.WeakBase.Uni

set_option autoImplicit false
set_option linter.unusedVariables false

/-- The terms over c, g, h, f. -/
def Fk : KTm → Prop
  | .c => True
  | .g s => Fk s
  | .h p q => Fk p ∧ Fk q
  | .k _ _ => False
  | .f p q s => Fk p ∧ Fk q ∧ Fk s

/-! ### Covered gives embedded -/

theorem head_len {u : KTm} {d : ℕ} {w : List L} (h : Sits u d w) (hu : Fk u) : (ap w d).1 = sz u := by
  have := h 0 (sz_pos u)
  rw [Nat.add_zero] at this; rw [this]
  cases u with
  | c => rfl
  | g s => rw [sz_g]; rfl
  | h p q => rw [sz_h]; rfl
  | k _ _ => exact hu.elim
  | f p q s => rw [sz_f]; rfl
section
variable {w w' : List L} {h : ℕ → ℕ} (m : ∀ i j, i < j → j < w.length → h i < h j) (c1 : ∀ i j, i < w.length → j < w.length → R1 w i j → R1 w' (h i) (h j)) (c2 : ∀ i j, i < w.length → j < w.length → R2 w i j → R2 w' (h i) (h j))
include m c1 c2
omit m c2 in
/-- The end of the image of a block. -/
theorem last_lt {u : KTm} {d : ℕ} (hu : Fk u) (U : Sits u d w) (l : d + sz u ≤ w.length) : h (d + sz u - 1) < h d + (ap w' (h d)).1 := by
  have := sz_pos u; have e := head_len U hu
  exact (c1 d (d + sz u - 1) (by omega) (by omega) ⟨by omega, by omega⟩).2
omit m c2 in
/-- If the first point of a block goes into a part, the whole block does. -/
theorem dive {u a : KTm} {d e : ℕ} (hu : Fk u) (U : Sits u d w) (l : d + sz u ≤ w.length) (A : Sits a e w') (x : e ≤ h d) (y : h d < e + sz a) : h (d + sz u - 1) < e + sz a := by
  have t := ((pt_wd a (h d - e) (by omega)).move A (by omega)).top
  rw [show e + (h d - e) = h d by omega] at t
  exact (last_lt c1 hu U l).trans_le t
omit c1 in
/-- A successor goes to a successor. -/
theorem suc {d b x y z : ℕ} (l : d + b < w.length) (b0 : b ≠ 0) (e : (ap w d).2.1 = b ∨ (ap w d).2.2 = b) (g : ap w' (h d) = (x, y, z)) : (y ≠ 0 ∧ h (d + b) = h d + y) ∨ (z ≠ 0 ∧ h (d + b) = h d + z) := by
  have s := c2 d (d + b) (by omega) l (by rcases e with e | e; exacts [.inr (.inl ⟨by omega, by omega⟩), .inr (.inr ⟨by omega, by omega⟩)])
  have n := m d (d + b) (by omega) l
  unfold R2 at s; rw [g] at s
  rcases s with s | s | s
  · omega
  · exact .inl s
  · exact .inr s
omit c2 in
/-- A point with a further point above it in ≤₁ does not go to one that is maximal. -/
theorem nomax {d x y : ℕ} (l : d + 1 < w.length) (e : 1 < (ap w d).1) (g : ap w' (h d) = (1, x, y)) : False := by
  have s := (c1 d (d + 1) (by omega) l ⟨by omega, by omega⟩).2
  have n := m d (d + 1) (by omega) l
  rw [g] at s; simp only at s; omega
theorem emb_of (v : KTm) : ∀ u d e, Fk u → Fk v → Sits u d w → Sits v e w' → d + sz u ≤ w.length → e ≤ h d → h (d + sz u - 1) < e + sz v → KTm.Le u v := by
  have key (u : KTm) (d : ℕ) (hu : Fk u) (U : Sits u d w) (l : d + sz u ≤ w.length) : u = .c ∨ ∃ x y z b, b ≠ 0 ∧ d + b < w.length ∧ ap w d = (x, y, z) ∧ y = b := by
    cases u with
    | c => exact .inl rfl
    | g s => rw [sz_g] at l; exact .inr ⟨_, _, _, _, by omega, by omega, (sits_g U).1, rfl⟩
    | h p q => rw [sz_h] at l; exact .inr ⟨_, _, _, _, by omega, by omega, (sits_h U).1, rfl⟩
    | k _ _ => exact hu.elim
    | f p q s => rw [sz_f] at l; exact .inr ⟨_, _, _, _, by omega, by omega, (sits_f U).1, rfl⟩
  -- the first point does not go to a point without a successor
  have nomark (u : KTm) (d : ℕ) (hu : Fk u) (U : Sits u d w) (l : d + sz u ≤ w.length) (n : u ≠ .c) (x : ℕ) (g : ap w' (h d) = (x, 0, 0)) : False := by
    obtain ⟨x', y, z, b, b0, lb, e, rfl⟩ := (key u d hu U l).resolve_left n
    rcases suc m c2 lb b0 (.inl (by rw [e])) g with s | s
    exacts [s.1 rfl, s.1 rfl]
  induction v with
  | c =>
    intro u d e hu _ U V l x y
    by_cases n : u = .c
    · rw [n]; exact .c
    have a : sz KTm.c = 1 := rfl
    have := sz_pos u
    have hd : h d = e := by
      by_cases z : sz u = 1
      · rw [z, Nat.add_sub_cancel] at y; omega
      · have := m d (d + sz u - 1) (by omega) (by omega); omega
    exact (nomark u d hu U l n 1 (by rw [hd]; exact V 0 (by omega))).elim
  | k _ _ => intro u d e _ hv; exact hv.elim
  | g t a =>
    intro u d e hu hv U V l x y
    by_cases n : u = .c
    · rw [n]; exact KTm.c_le _
    obtain ⟨e0, e1, T, e2⟩ := sits_g V
    rw [sz_g] at y
    have := sz_pos u
    have y' : h d < e + (sz t + 3) := by
      by_cases z : sz u = 1
      · rwa [z, Nat.add_sub_cancel] at y
      · have := m d (d + sz u - 1) (by omega) (by omega); omega
    by_cases i1 : h d = e + 1
    · exact (nomark u d hu U l n _ (by rw [i1]; exact e1)).elim
    by_cases i2 : h d = e + sz t + 2
    · exact (nomark u d hu U l n _ (by rw [i2]; exact e2)).elim
    by_cases i0 : h d = e
    · have g0 := e0; rw [← i0] at g0
      cases u with
      | c => exact absurd rfl n
      | k _ _ => exact hu.elim
      | g s =>
        obtain ⟨f0, f1, S, f2⟩ := sits_g U
        rw [sz_g] at l y
        have s1 := suc m c2 (b := 1) (by omega) one_ne_zero (.inl (by rw [f0])) g0
        have s2 := suc m c2 (b := sz s + 2) (by omega) (by omega) (.inr (by rw [f0])) g0
        have m1 := m (d + 1) (d + (sz s + 2)) (by omega) (by omega)
        have m2 := m (d + 1) (d + 2) (by omega) (by omega)
        have := sz_pos s
        have m3 := m (d + 2 + sz s - 1) (d + (sz s + 2)) (by omega) (by omega)
        exact .g (a s (d + 2) (e + 2) hu hv S T (by omega) (by omega) (by omega))
      | h p q =>
        obtain ⟨f0, P, f1, Q⟩ := sits_h U
        rw [sz_h] at l
        have := sz_pos p; have := sz_pos q
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        have m1 := m d (d + 1) (by omega) (by omega)
        have m2 := m (d + 1) (d + (sz p + 1)) (by omega) (by omega)
        have r : h (d + sz p + 1) = e + sz t + 2 := by rw [add_assoc]; omega
        exact (nomax m c1 (d := d + sz p + 1) (by omega) (by rw [f1]; simp only; omega) (by rw [r]; exact e2)).elim
      | f p q s =>
        obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_f U
        rw [sz_f] at l
        have := sz_pos p; have := sz_pos q
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        have s2 := suc m c2 (b := sz p + sz q + 2) (by omega) (by omega) (.inr (by rw [f0])) g0
        have m1 := m d (d + 1) (by omega) (by omega)
        have m2 := m (d + 1) (d + (sz p + 1)) (by omega) (by omega)
        have m3 := m (d + (sz p + 1)) (d + (sz p + sz q + 2)) (by omega) (by omega)
        omega
    · have z := dive c1 hu U l T (by omega) (by omega)
      exact .g1 (a u d (e + 2) hu hv U T l (by omega) z)
  | h t t' a a' =>
    intro u d e hu hv U V l x y
    by_cases n : u = .c
    · rw [n]; exact KTm.c_le _
    obtain ⟨e0, T, e1, T'⟩ := sits_h V
    rw [sz_h] at y
    have := sz_pos u
    have y' : h d < e + (sz t + sz t' + 2) := by
      by_cases z : sz u = 1
      · rwa [z, Nat.add_sub_cancel] at y
      · have := m d (d + sz u - 1) (by omega) (by omega); omega
    by_cases i1 : h d = e + sz t + 1
    · exact (nomark u d hu U l n _ (by rw [i1]; exact e1)).elim
    by_cases i0 : h d = e
    · have g0 := e0; rw [← i0] at g0
      cases u with
      | c => exact absurd rfl n
      | k _ _ => exact hu.elim
      | g s =>
        obtain ⟨f0, f1, S, f2⟩ := sits_g U
        rw [sz_g] at l
        have s1 := suc m c2 (b := 1) (by omega) one_ne_zero (.inl (by rw [f0])) g0
        have s2 := suc m c2 (b := sz s + 2) (by omega) (by omega) (.inr (by rw [f0])) g0
        have m1 := m (d + 1) (d + (sz s + 2)) (by omega) (by omega)
        omega
      | h p q =>
        obtain ⟨f0, P, f1, Q⟩ := sits_h U
        rw [sz_h] at l y
        have := sz_pos p; have := sz_pos q
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        have m1 := m d (d + 1) (by omega) (by omega)
        have m2 := m (d + 1 + sz p - 1) (d + (sz p + 1)) (by omega) (by omega)
        have m3 := m (d + (sz p + 1)) (d + sz p + 2) (by omega) (by omega)
        rw [show d + (sz p + sz q + 2) - 1 = d + sz p + 2 + sz q - 1 by omega] at y
        exact .h (a p (d + 1) (e + 1) hu.1 hv.1 P T (by omega) (by omega) (by omega)) (a' q (d + sz p + 2) (e + sz t + 2) hu.2 hv.2 Q T' (by omega) (by omega) (by omega))
      | f p q s =>
        obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_f U
        rw [sz_f] at l
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        have s2 := suc m c2 (b := sz p + sz q + 2) (by omega) (by omega) (.inr (by rw [f0])) g0
        have m3 := m (d + (sz p + 1)) (d + (sz p + sz q + 2)) (by omega) (by omega)
        omega
    by_cases i2 : h d < e + sz t + 1
    · exact .h1 (a u d (e + 1) hu hv.1 U T l (by omega) (dive c1 hu U l T (by omega) (by omega)))
    · exact .h2 (a' u d (e + sz t + 2) hu hv.2 U T' l (by omega) (dive c1 hu U l T' (by omega) (by omega)))
  | f t t' t'' a a' a'' =>
    intro u d e hu hv U V l x y
    by_cases n : u = .c
    · rw [n]; exact KTm.c_le _
    obtain ⟨e0, T, e1, T', e2, T''⟩ := sits_f V
    rw [sz_f] at y
    have := sz_pos u
    have y' : h d < e + (sz t + sz t' + sz t'' + 3) := by
      by_cases z : sz u = 1
      · rwa [z, Nat.add_sub_cancel] at y
      · have := m d (d + sz u - 1) (by omega) (by omega); omega
    by_cases i1 : h d = e + sz t + 1
    · exact (nomark u d hu U l n _ (by rw [i1]; exact e1)).elim
    by_cases i3 : h d = e + sz t + sz t' + 2
    · exact (nomark u d hu U l n _ (by rw [i3]; exact e2)).elim
    by_cases i0 : h d = e
    · have g0 := e0; rw [← i0] at g0
      cases u with
      | c => exact absurd rfl n
      | k _ _ => exact hu.elim
      | g s =>
        obtain ⟨f0, f1, S, f2⟩ := sits_g U
        rw [sz_g] at l
        have := sz_pos s
        have s1 := suc m c2 (b := 1) (by omega) one_ne_zero (.inl (by rw [f0])) g0
        refine (nomax m c1 (d := d + 1) (x := 0) (y := 0) (by omega) (by rw [f1]; simp only; omega) ?_).elim
        rcases s1 with s1 | s1
        · rw [s1.2, i0]; exact e1
        · rw [s1.2, i0, ← add_assoc, ← add_assoc]; exact e2
      | h p q =>
        obtain ⟨f0, P, f1, Q⟩ := sits_h U
        rw [sz_h] at l
        have := sz_pos q
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        refine (nomax m c1 (d := d + (sz p + 1)) (x := 0) (y := 0) (by omega) (by rw [← add_assoc, f1]; simp only; omega) ?_).elim
        rcases s1 with s1 | s1
        · rw [s1.2, i0]; exact e1
        · rw [s1.2, i0, ← add_assoc, ← add_assoc]; exact e2
      | f p q s =>
        obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_f U
        rw [sz_f] at l y
        have := sz_pos p; have := sz_pos q; have := sz_pos s
        have s1 := suc m c2 (b := sz p + 1) (by omega) (by omega) (.inl (by rw [f0])) g0
        have s2 := suc m c2 (b := sz p + sz q + 2) (by omega) (by omega) (.inr (by rw [f0])) g0
        have m1 := m d (d + 1) (by omega) (by omega)
        have m2 := m (d + 1 + sz p - 1) (d + (sz p + 1)) (by omega) (by omega)
        have m3 := m (d + (sz p + 1)) (d + sz p + 2) (by omega) (by omega)
        have m4 := m (d + sz p + 2 + sz q - 1) (d + (sz p + sz q + 2)) (by omega) (by omega)
        have m5 := m (d + (sz p + sz q + 2)) (d + sz p + sz q + 3) (by omega) (by omega)
        have m6 := m (d + (sz p + 1)) (d + (sz p + sz q + 2)) (by omega) (by omega)
        rw [show d + (sz p + sz q + sz s + 3) - 1 = d + sz p + sz q + 3 + sz s - 1 by omega] at y
        exact .f (a p (d + 1) (e + 1) hu.1 hv.1 P T (by omega) (by omega) (by omega)) (a' q (d + sz p + 2) (e + sz t + 2) hu.2.1 hv.2.1 Q T' (by omega) (by omega) (by omega))
          (a'' s (d + sz p + sz q + 3) (e + sz t + sz t' + 3) hu.2.2 hv.2.2 S T'' (by omega) (by omega) (by omega))
    by_cases i2 : h d < e + sz t + 1
    · exact .f1 (a u d (e + 1) hu hv.1 U T l (by omega) (dive c1 hu U l T (by omega) (by omega)))
    by_cases i4 : h d < e + sz t + sz t' + 2
    · exact .f2 (a' u d (e + sz t + 2) hu hv.2.1 U T' l (by omega) (dive c1 hu U l T' (by omega) (by omega)))
    · exact .f3 (a'' u d (e + sz t + sz t' + 3) hu hv.2.2 U T'' l (by omega) (dive c1 hu U l T'' (by omega) (by omega)))
end

/-! ### Embedded gives covered -/

/-- A covering of the words, with a function on the numbers. -/
def Wc (u v : KTm) (h : ℕ → ℕ) : Prop := (∀ i j, i < j → j < sz u → h i < h j) ∧ (∀ i, i < sz u → h i < sz v) ∧ (∀ i j, i < sz u → R1 (wd u) i j → R1 (wd v) (h i) (h j)) ∧ ∀ i j, i < sz u → R2 (wd u) i j → R2 (wd v) (h i) (h j)
theorem top_wd {u : KTm} {k : ℕ} (h : k < sz u) : k + (ap (wd u) k).1 ≤ sz u := (pt_wd u k h).top
theorem r1_lt {u : KTm} {i j : ℕ} (h : i < sz u) (r : R1 (wd u) i j) : j < sz u := by have := top_wd h; have := r.2; omega
theorem r2_lt {u : KTm} {i j : ℕ} (h : i < sz u) (r : R2 (wd u) i j) : j < sz u := by
  have := top_wd h; have := (pt_wd u i h).in1; have := (pt_wd u i h).pos; unfold R2 at r; omega
/-- The relations at a point of a part are those of the part. -/
theorem piece {u v u' v' : KTm} {d e : ℕ} {h h' : ℕ → ℕ} (U : Sits u d (wd u')) (V : Sits v e (wd v')) (c : Wc u v h) (E : ∀ k, k < sz u → h' (d + k) = e + h k) :
    ∀ i j, d ≤ i → i < d + sz u → (R1 (wd u') i j → R1 (wd v') (h' i) (h' j)) ∧ (R2 (wd u') i j → R2 (wd v') (h' i) (h' j)) := by
  intro i j x y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le x
  have hk : k < sz u := by omega
  have t := top_wd hk; have o := pt_wd u k hk
  rw [E k hk]
  unfold R1 R2
  rw [U k hk, V (h k) (c.2.1 k hk)]
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ j by omega)
    rw [E l (by omega)]
    have := c.2.2.1 k l hk ⟨by omega, by omega⟩
    exact ⟨by have := this.1; omega, by have := this.2; omega⟩
  · intro r
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ j by omega)
    have lk : l < sz u := by have := o.in1; have := o.pos; omega
    rw [E l lk]
    have := c.2.2.2 k l hk (by unfold R2; omega)
    unfold R2 at this; omega
/-- A term in a part of a term. -/
theorem wc_in {u a v : KTm} {e : ℕ} {h : ℕ → ℕ} (A : Sits a e (wd v)) (l : e + sz a ≤ sz v) (c : Wc u a h) : ∃ h', Wc u v h' := by
  have E : ∀ k, k < sz u → (fun k => e + h k) (0 + k) = e + h k := fun k _ => by simp only [Nat.zero_add]
  have p := piece (h' := fun k => e + h k) (sits_self u) A c E
  refine ⟨fun k => e + h k, fun i j x y => by have := c.1 i j x y; simp only; omega, fun i x => by have := c.2.1 i x; simp only; omega, fun i j x r => (p i j (by omega) (by omega)).1 r, fun i j x r => (p i j (by omega) (by omega)).2 r⟩
/-- The relations at the first point: all points of the block, and the marks. -/
theorem at_root {u v : KTm} {h : ℕ → ℕ} {n n' b c b' c' : ℕ} (e : ap (wd u) 0 = (n, b, c)) (e' : ap (wd v) 0 = (n', b', c')) (nu : n = sz u) (nv : n' = sz v) (h0 : h 0 = 0) (rg : ∀ i, i < sz u → h i < sz v)
    (hb : b ≠ 0 → b' ≠ 0 ∧ h b = b') (hc : c ≠ 0 → c' ≠ 0 ∧ h c = c') (j : ℕ) : (R1 (wd u) 0 j → R1 (wd v) (h 0) (h j)) ∧ (R2 (wd u) 0 j → R2 (wd v) (h 0) (h j)) := by
  unfold R1 R2; rw [h0, e, e']; simp only [Nat.zero_add]
  constructor
  · rintro ⟨-, l⟩; exact ⟨Nat.zero_le _, nv ▸ rg j (nu ▸ l)⟩
  · rintro (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl h0
    · exact .inr (.inl (hb a))
    · exact .inr (.inr (hc a))
/-- The relations at a mark whose block has only one point. -/
theorem at_mark {u v : KTm} {h : ℕ → ℕ} {i i' x y z : ℕ} (e : ap (wd u) i = (1, 0, 0)) (e' : ap (wd v) i' = (x + 1, y, z)) (hi : h i = i') (j : ℕ) : (R1 (wd u) i j → R1 (wd v) (h i) (h j)) ∧ (R2 (wd u) i j → R2 (wd v) (h i) (h j)) := by
  unfold R1 R2; rw [hi, e, e']; simp only
  constructor
  · rintro ⟨a, b⟩; obtain rfl : j = i := by omega
    omega
  · rintro (rfl | ⟨a, -⟩ | ⟨a, -⟩)
    exacts [.inl hi, absurd rfl a, absurd rfl a]
/-- The relations at a mark with a block. -/
theorem at_block {u v : KTm} {h : ℕ → ℕ} {i i' n n' : ℕ} (e : ap (wd u) i = (n, 0, 0)) (e' : ap (wd v) i' = (n', 0, 0)) (hi : h i = i') (H : ∀ j, i ≤ j → j < i + n → i' ≤ h j ∧ h j < i' + n') (j : ℕ) :
    (R1 (wd u) i j → R1 (wd v) (h i) (h j)) ∧ (R2 (wd u) i j → R2 (wd v) (h i) (h j)) := by
  unfold R1 R2; rw [hi, e, e']; simp only
  constructor
  · rintro ⟨a, b⟩; exact H j a b
  · rintro (rfl | ⟨a, -⟩ | ⟨a, -⟩)
    exacts [.inl hi, absurd rfl a, absurd rfl a]
theorem wc_of {s t : KTm} (H : KTm.Le s t) : Fk t → ∃ h, Wc s t h := by
  induction H with
  | c => intro _; exact ⟨id, fun i j x _ => x, fun i x => x, fun i j _ r => r, fun i j _ r => r⟩
  | k _ _ _ _ => exact fun h => h.elim
  | k1 _ _ => exact fun h => h.elim
  | k2 _ _ => exact fun h => h.elim
  | @g1 s x _ a => intro ht; obtain ⟨h, c⟩ := a ht; have A := (sits_g (sits_self (.g x))).2.2.1; exact wc_in A (by rw [sz_g]; omega) c
  | @h1 s x y _ a => intro ht; obtain ⟨h, c⟩ := a ht.1; have A := (sits_h (sits_self (.h x y))).2.1; exact wc_in A (by rw [sz_h]; omega) c
  | @h2 s x y _ a => intro ht; obtain ⟨h, c⟩ := a ht.2; have A := (sits_h (sits_self (.h x y))).2.2.2; exact wc_in A (by rw [sz_h]; omega) c
  | @f1 s x y z _ a => intro ht; obtain ⟨h, c⟩ := a ht.1; have A := (sits_f (sits_self (.f x y z))).2.1; exact wc_in A (by rw [sz_f]; omega) c
  | @f2 s x y z _ a => intro ht; obtain ⟨h, c⟩ := a ht.2.1; have A := (sits_f (sits_self (.f x y z))).2.2.2.1; exact wc_in A (by rw [sz_f]; omega) c
  | @f3 s x y z _ a => intro ht; obtain ⟨h, c⟩ := a ht.2.2; have A := (sits_f (sits_self (.f x y z))).2.2.2.2.2; exact wc_in A (by rw [sz_f]; omega) c
  | @g x x' _ a =>
    intro ht
    obtain ⟨h, c⟩ := a ht
    obtain ⟨e0, e1, S, e2⟩ := sits_g (sits_self (.g x)); obtain ⟨f0, f1, T, f2⟩ := sits_g (sits_self (.g x'))
    simp only [Nat.zero_add] at e1 S e2 f1 T f2
    let H : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 1 else if i < sz x + 2 then 2 + h (i - 2) else sz x' + 2
    have H0 : H 0 = 0 := rfl
    have H1 : H 1 = 1 := rfl
    have HS (k : ℕ) (l : k < sz x) : H (2 + k) = 2 + h k := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 + k - 2 = k by omega]
    have H2 : H (sz x + 2) = sz x' + 2 := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have p := piece S T c HS
    have cs (i : ℕ) (l : i < sz (.g x)) : i = 0 ∨ i = 1 ∨ (∃ k, k < sz x ∧ i = 2 + k) ∨ i = sz x + 2 := by
      rw [sz_g] at l
      by_cases i = 0; · omega
      by_cases i = 1; · omega
      by_cases i = sz x + 2; · omega
      exact .inr (.inr (.inl ⟨i - 2, by omega, by omega⟩))
    have rg (i : ℕ) (l : i < sz (.g x)) : H i < sz (.g x') := by
      rw [sz_g]; rcases cs i l with rfl | rfl | ⟨k, hk, rfl⟩ | rfl
      · omega
      · omega
      · rw [HS k hk]; have := c.2.1 k hk; omega
      · omega
    have R (i j : ℕ) (l : i < sz (.g x)) : (R1 (wd (.g x)) i j → R1 (wd (.g x')) (H i) (H j)) ∧ (R2 (wd (.g x)) i j → R2 (wd (.g x')) (H i) (H j)) := by
      rcases cs i l with rfl | rfl | ⟨k, hk, rfl⟩ | rfl
      · exact at_root e0 f0 (sz_g x).symm (sz_g x').symm H0 rg (fun _ => ⟨one_ne_zero, H1⟩) (fun _ => ⟨by omega, H2⟩) j
      · refine at_block e1 f1 H1 (fun j x y => ?_) j
        by_cases j1 : j = 1
        · rw [j1, H1]; omega
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
          have := c.2.1 k (by omega); rw [HS k (by omega)]; omega
      · exact p _ j (by omega) (by omega)
      · exact at_mark (x := 0) e2 f2 H2 j
    refine ⟨H, fun i j l l' => ?_, rg, fun i j l => (R i j l).1, fun i j l => (R i j l).2⟩
    rcases cs i (by omega) with rfl | rfl | ⟨k, hk, rfl⟩ | rfl <;> rcases cs j l' with rfl | rfl | ⟨k', hk', rfl⟩ | rfl <;> (try rw [HS k hk]) <;> (try rw [HS k' hk']) <;> (try have t := c.2.1 k hk) <;> (try have t' := c.2.1 k' hk') <;> try omega
    have := c.1 k k' (by omega) hk'; omega
  | @h x y x' y' _ _ a b =>
    intro ht
    obtain ⟨h, c⟩ := a ht.1; obtain ⟨h', c'⟩ := b ht.2
    obtain ⟨e0, S, e1, S'⟩ := sits_h (sits_self (.h x y)); obtain ⟨f0, T, f1, T'⟩ := sits_h (sits_self (.h x' y'))
    simp only [Nat.zero_add] at S e1 S' T f1 T'
    let H : ℕ → ℕ := fun i => if i = 0 then 0 else if i < sz x + 1 then 1 + h (i - 1) else if i = sz x + 1 then sz x' + 1 else sz x' + 2 + h' (i - (sz x + 2))
    have H0 : H 0 = 0 := rfl
    have HS (k : ℕ) (l : k < sz x) : H (1 + k) = 1 + h k := by simp only [H]; rw [if_neg (by omega), if_pos (by omega), show 1 + k - 1 = k by omega]
    have H1 : H (sz x + 1) = sz x' + 1 := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
    have HS' (k : ℕ) (l : k < sz y) : H (sz x + 2 + k) = sz x' + 2 + h' k := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show sz x + 2 + k - (sz x + 2) = k by omega]
    have p := piece S T c HS; have p' := piece S' T' c' HS'
    have cs (i : ℕ) (l : i < sz (.h x y)) : i = 0 ∨ (∃ k, k < sz x ∧ i = 1 + k) ∨ i = sz x + 1 ∨ ∃ k, k < sz y ∧ i = sz x + 2 + k := by
      rw [sz_h] at l
      by_cases i = 0; · omega
      by_cases i = sz x + 1; · omega
      by_cases i < sz x + 1
      · exact .inr (.inl ⟨i - 1, by omega, by omega⟩)
      · exact .inr (.inr (.inr ⟨i - (sz x + 2), by omega, by omega⟩))
    have rg (i : ℕ) (l : i < sz (.h x y)) : H i < sz (.h x' y') := by
      rw [sz_h]; rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
      · omega
      · rw [HS k hk]; have := c.2.1 k hk; omega
      · omega
      · rw [HS' k hk]; have := c'.2.1 k hk; omega
    have R (i j : ℕ) (l : i < sz (.h x y)) : (R1 (wd (.h x y)) i j → R1 (wd (.h x' y')) (H i) (H j)) ∧ (R2 (wd (.h x y)) i j → R2 (wd (.h x' y')) (H i) (H j)) := by
      rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
      · exact at_root e0 f0 (sz_h x y).symm (sz_h x' y').symm H0 rg (fun _ => ⟨by omega, H1⟩) (fun h => absurd rfl h) j
      · exact p _ j (by omega) (by omega)
      · refine at_block e1 f1 H1 (fun j x1 y1 => ?_) j
        by_cases j1 : j = sz x + 1
        · rw [j1, H1]; omega
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show sz x + 2 ≤ j by omega)
          have := c'.2.1 k (by omega); rw [HS' k (by omega)]; omega
      · exact p' _ j (by omega) (by omega)
    refine ⟨H, fun i j l l' => ?_, rg, fun i j l => (R i j l).1, fun i j l => (R i j l).2⟩
    rcases cs i (by omega) with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ <;> rcases cs j l' with rfl | ⟨k', hk', rfl⟩ | rfl | ⟨k', hk', rfl⟩ <;> (try rw [HS k hk]) <;> (try rw [HS' k hk]) <;> (try rw [HS k' hk']) <;> (try rw [HS' k' hk']) <;>
      (try have t := c.2.1 k hk) <;> (try have t' := c'.2.1 k hk) <;> (try have u := c.2.1 k' hk') <;> try omega
    · have := c.1 k k' (by omega) hk'; omega
    · have := c'.1 k k' (by omega) hk'; omega
  | @f x y z x' y' z' _ _ _ a b g =>
    intro ht
    obtain ⟨h, c⟩ := a ht.1; obtain ⟨h', c'⟩ := b ht.2.1; obtain ⟨h'', c''⟩ := g ht.2.2
    obtain ⟨e0, S, e1, S', e2, S''⟩ := sits_f (sits_self (.f x y z)); obtain ⟨f0, T, f1, T', f2, T''⟩ := sits_f (sits_self (.f x' y' z'))
    simp only [Nat.zero_add] at S e1 S' e2 S'' T f1 T' f2 T''
    let H : ℕ → ℕ := fun i => if i = 0 then 0 else if i < sz x + 1 then 1 + h (i - 1) else if i = sz x + 1 then sz x' + 1 else if i < sz x + sz y + 2 then sz x' + 2 + h' (i - (sz x + 2)) else
      if i = sz x + sz y + 2 then sz x' + sz y' + 2 else sz x' + sz y' + 3 + h'' (i - (sz x + sz y + 3))
    have H0 : H 0 = 0 := rfl
    have HS (k : ℕ) (l : k < sz x) : H (1 + k) = 1 + h k := by simp only [H]; rw [if_neg (by omega), if_pos (by omega), show 1 + k - 1 = k by omega]
    have H1 : H (sz x + 1) = sz x' + 1 := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
    have HS' (k : ℕ) (l : k < sz y) : H (sz x + 2 + k) = sz x' + 2 + h' k := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show sz x + 2 + k - (sz x + 2) = k by omega]
    have H2 : H (sz x + sz y + 2) = sz x' + sz y' + 2 := by simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]
    have HS'' (k : ℕ) (l : k < sz z) : H (sz x + sz y + 3 + k) = sz x' + sz y' + 3 + h'' k := by
      simp only [H]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show sz x + sz y + 3 + k - (sz x + sz y + 3) = k by omega]
    have p := piece S T c HS; have p' := piece S' T' c' HS'; have p'' := piece S'' T'' c'' HS''
    have cs (i : ℕ) (l : i < sz (.f x y z)) : i = 0 ∨ (∃ k, k < sz x ∧ i = 1 + k) ∨ i = sz x + 1 ∨ (∃ k, k < sz y ∧ i = sz x + 2 + k) ∨ i = sz x + sz y + 2 ∨ ∃ k, k < sz z ∧ i = sz x + sz y + 3 + k := by
      rw [sz_f] at l
      by_cases i = 0; · omega
      by_cases i = sz x + 1; · omega
      by_cases i = sz x + sz y + 2; · omega
      by_cases i < sz x + 1
      · exact .inr (.inl ⟨i - 1, by omega, by omega⟩)
      by_cases i < sz x + sz y + 2
      · exact .inr (.inr (.inr (.inl ⟨i - (sz x + 2), by omega, by omega⟩)))
      · exact .inr (.inr (.inr (.inr (.inr ⟨i - (sz x + sz y + 3), by omega, by omega⟩))))
    have rg (i : ℕ) (l : i < sz (.f x y z)) : H i < sz (.f x' y' z') := by
      rw [sz_f]; rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
      · omega
      · rw [HS k hk]; have := c.2.1 k hk; omega
      · omega
      · rw [HS' k hk]; have := c'.2.1 k hk; omega
      · omega
      · rw [HS'' k hk]; have := c''.2.1 k hk; omega
    have R (i j : ℕ) (l : i < sz (.f x y z)) : (R1 (wd (.f x y z)) i j → R1 (wd (.f x' y' z')) (H i) (H j)) ∧ (R2 (wd (.f x y z)) i j → R2 (wd (.f x' y' z')) (H i) (H j)) := by
      rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
      · exact at_root e0 f0 (sz_f x y z).symm (sz_f x' y' z').symm H0 rg (fun _ => ⟨by omega, H1⟩) (fun _ => ⟨by omega, H2⟩) j
      · exact p _ j (by omega) (by omega)
      · exact at_mark (x := 0) e1 f1 H1 j
      · exact p' _ j (by omega) (by omega)
      · exact at_mark (x := 0) e2 f2 H2 j
      · exact p'' _ j (by omega) (by omega)
    refine ⟨H, fun i j l l' => ?_, rg, fun i j l => (R i j l).1, fun i j l => (R i j l).2⟩
    rcases cs i (by omega) with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ <;> rcases cs j l' with rfl | ⟨k', hk', rfl⟩ | rfl | ⟨k', hk', rfl⟩ | rfl | ⟨k', hk', rfl⟩ <;>
      (try rw [HS k hk]) <;> (try rw [HS' k hk]) <;> (try rw [HS'' k hk]) <;> (try rw [HS k' hk']) <;> (try rw [HS' k' hk']) <;> (try rw [HS'' k' hk']) <;>
      (try have t := c.2.1 k hk) <;> (try have t' := c'.2.1 k hk) <;> (try have t'' := c''.2.1 k hk) <;> try omega
    · have := c.1 k k' (by omega) hk'; omega
    · have := c'.1 k k' (by omega) hk'; omega
    · have := c''.1 k k' (by omega) hk'; omega

/-! ### The theorem -/

/-- **Embedded iff covered**, for the terms over c, g, h, f; so also for those over c, g, f. -/
theorem le_iff_cov {s t : KTm} (hs : Fk s) (ht : Fk t) : KTm.Le s t ↔ Cov (pat s) (pat t) := by
  constructor
  · intro H
    obtain ⟨h, a, b, c, d⟩ := wc_of H ht
    have mo : ∀ x y : Fin (wd s).length, x < y → h x < h y := fun x y l => a x y l y.2
    refine ⟨fun x => ⟨h x, b x x.2⟩, fun x y e => ?_, fun x y l => ?_, fun x y r => c x y x.2 r, fun x y r => d x y x.2 r⟩
    · have e : h x = h y := congrArg Fin.val e
      rcases lt_trichotomy x y with l | l | l
      · exact absurd e (mo x y l).ne
      · exact l
      · exact absurd e (mo y x l).ne'
    · rcases l.lt_or_eq with l | rfl
      · exact (mo x y l).le
      · exact le_rfl
  · rintro ⟨h, inj, a, c, d⟩
    let g : ℕ → ℕ := fun i => if l : i < (wd s).length then (h ⟨i, l⟩ : ℕ) else 0
    have G (i : ℕ) (l : i < (wd s).length) : g i = h ⟨i, l⟩ := dif_pos l
    have := sz_pos s
    refine emb_of (w := wd s) (w' := wd t) (h := g) (fun i j l l' => ?_) (fun i j l l' r => ?_) (fun i j l l' r => ?_) t s 0 0 hs ht (sits_self s) (sits_self t) (by unfold sz; omega) (Nat.zero_le _) ?_
    · rw [G i (l.trans l'), G j l']
      exact lt_of_le_of_ne (a ⟨i, l.trans l'⟩ ⟨j, l'⟩ l.le) fun e => l.ne (congrArg Fin.val (inj (Fin.ext e)))
    · rw [G i l, G j l']; exact c ⟨i, l⟩ ⟨j, l'⟩ r
    · rw [G i l, G j l']; exact d ⟨i, l⟩ ⟨j, l'⟩ r
    · have l : 0 + sz s - 1 < (wd s).length := by unfold sz at this ⊢; omega
      rw [G _ l]; have := (h ⟨_, l⟩).2; unfold sz at this ⊢; omega
end LogicUnity.CrossRepo.WeakBase.PatR
