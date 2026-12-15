import LogicUnity.CrossRepo.RnFirstPairWitness

/-!
# The hard-wall shift isomorphism for pure R₂

Setting: `presents (· ≤ 2) false rows`. An ordinal `H` is a *hard wall* when no
point at or below `H` reaches any point above `H` in row one.

**Theorem (`shift_iff`).** If `H` is a hard wall then, for every `a ≤ β`,

  `rows k (H + a) (H + β) ↔ rows k a β`   for `k = 1, 2`.

So `z ↦ H + z` is an exact `{≤, rows 1, rows 2}` isomorphism of the whole
ordinal line onto the part at or above `H`.

Proof: transfinite induction on `β`. Both directions reduce a formula over one
side to a formula over the other side with the same quantifier prefix. The
reduction is semantic. A **type-definability lemma** (`definable`) states that
every predicate of an `N`-tuple that is invariant under the atomic
`{≤, rows 1, rows 2}`-type of the tuple, on any domain, is defined there by a
single matrix (a finite disjunction of complete atomic diagrams). With it:

* `lift2` (offsets to shifted points): low witnesses (at most `H`) are frozen,
  low universal witnesses are absorbed into the defined predicate, and only
  offsets above `H` are quantified, over `[0, γ)`.
* `lower2` (shifted points to offsets): the formula is relativized to `≥ H`
  with `H` as an extra parameter.

The atom bookkeeping across the wall is `sameType_shift` / `sameType_unshift`.
This formalizes Theorem 1 of the Gemini memo
`2026-12-14-rn-hard-wall-shift-and-an-family-blueprint.md`, checked by hand in
A-R1033; the Σ₂ CNF split of the memo is replaced by type-definability.
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal

abbrev Mx := OriginalProblems.Patterns.Matrix

/-! ### 1. The pure-R₂ language: atomic types and definability -/

section Language

variable (rows : Rows)

/-- Evaluation in the pure-R₂ language. -/
abbrev ev (p : Mx) (v : ℕ → Ord) : Prop := p.eval rows (· ≤ 2) false v

/-- Equal atomic `{≤, rows 1, rows 2}`-types on the first `N` slots. -/
def SameType (N : ℕ) (u w : ℕ → Ord) : Prop :=
  ∀ i < N, ∀ j < N, (u i ≤ u j ↔ w i ≤ w j) ∧
    (rows 1 (u i) (u j) ↔ rows 1 (w i) (w j)) ∧ (rows 2 (u i) (u j) ↔ rows 2 (w i) (w j))

variable {rows}

theorem SameType.mono {N M : ℕ} {u w : ℕ → Ord} (h : SameType rows N u w) (hM : M ≤ N) :
    SameType rows M u w :=
  fun i hi j hj => h i (hi.trans_le hM) j (hj.trans_le hM)

theorem sameType_of_eq {N : ℕ} {u w : ℕ → Ord} (h : ∀ i < N, u i = w i) :
    SameType rows N u w := by
  intro i hi j hj
  rw [h i hi, h j hj]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Matrices only see the atomic type of their scoped slots. -/
theorem eval_congr (hR : presents (· ≤ 2) false rows) :
    ∀ (p : Mx) (m : ℕ) (u w : ℕ → Ord), p.inScope m → SameType rows m u w →
      (ev rows p u ↔ ev rows p w)
  | .eqn i j, _, u, w, hs, h => by
      simp only [ev, OriginalProblems.Patterns.Matrix.eval]
      rw [le_antisymm_iff, le_antisymm_iff, (h i hs.1 j hs.2).1, (h j hs.2 i hs.1).1]
  | .le i j, _, _, _, hs, h => (h i hs.1 j hs.2).1
  | .row k i j, _, u, w, hs, h => by
      simp only [ev, OriginalProblems.Patterns.Matrix.eval]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | hk
      · rw [hR.1, hR.1]
        exact and_congr_right fun _ => (h i hs.1 j hs.2).1
      · exact and_congr_right fun _ => (h i hs.1 j hs.2).2.1
      · exact and_congr_right fun _ => (h i hs.1 j hs.2).2.2
      · exact iff_of_false (fun h' => by have := h'.1; omega)
          (fun h' => by have := h'.1; omega)
  | .add _ _ _, _, _, _, _, _ => by
      simp only [ev, OriginalProblems.Patterns.Matrix.eval]
      exact iff_of_false (fun h' => Bool.false_ne_true h'.1)
        (fun h' => Bool.false_ne_true h'.1)
  | .neg p, m, u, w, hs, h => not_congr (eval_congr hR p m u w hs h)
  | .conj p q, m, u, w, hs, h =>
      and_congr (eval_congr hR p m u w hs.1 h) (eval_congr hR q m u w hs.2 h)

/-- Matrices only see the values of their scoped slots. -/
theorem eval_congr_eq (hR : presents (· ≤ 2) false rows) (p : Mx) {m : ℕ} {u w : ℕ → Ord}
    (hs : p.inScope m) (h : ∀ i < m, u i = w i) : ev rows p u ↔ ev rows p w :=
  eval_congr hR p m u w hs (sameType_of_eq h)

end Language

/-- The true sentence `x₀ ≤ x₀`. -/
def tt : Mx := .le 0 0

/-- The false sentence. -/
def ff : Mx := .neg tt

def conjL : List Mx → Mx
  | [] => tt
  | p :: ps => .conj p (conjL ps)

def disjL : List Mx → Mx
  | [] => ff
  | p :: ps => .neg (.conj (.neg p) (.neg (disjL ps)))

def lit (b : Bool) (p : Mx) : Mx := if b then p else .neg p

section Definability

variable {rows : Rows}

theorem ev_tt (v : ℕ → Ord) : ev rows tt v := le_refl (v 0)

theorem ev_conjL (v : ℕ → Ord) : ∀ l : List Mx, ev rows (conjL l) v ↔ ∀ p ∈ l, ev rows p v
  | [] => iff_of_true (ev_tt v) (fun _ h => absurd h List.not_mem_nil)
  | p :: ps => by
      change ev rows p v ∧ ev rows (conjL ps) v ↔ _
      rw [ev_conjL v ps, List.forall_mem_cons]

theorem ev_disjL (v : ℕ → Ord) : ∀ l : List Mx, ev rows (disjL l) v ↔ ∃ p ∈ l, ev rows p v
  | [] => iff_of_false (fun h => h (ev_tt v)) (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)
  | p :: ps => by
      change ¬ (¬ ev rows p v ∧ ¬ ev rows (disjL ps) v) ↔ _
      rw [ev_disjL v ps, List.exists_mem_cons_iff, not_and_or, not_not, not_not]

theorem conjL_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (conjL l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      conjL_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem disjL_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (disjL l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      disjL_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem lit_scope {N : ℕ} (b : Bool) {p : Mx} (h : p.inScope N) : (lit b p).inScope N := by
  cases b <;> simpa [lit, OriginalProblems.Patterns.Matrix.inScope] using h

theorem ev_lit (b : Bool) (p : Mx) (v : ℕ → Ord) :
    ev rows (lit b p) v ↔ (ev rows p v ↔ b = true) := by
  cases b <;> simp [lit, ev, OriginalProblems.Patterns.Matrix.eval]

/-- Atomic tables on `N` slots. -/
abbrev Tbl (N : ℕ) := Fin N → Fin N → Bool × Bool × Bool

variable (rows) in
noncomputable def tbl (N : ℕ) (u : ℕ → Ord) : Tbl N := fun i j =>
  (decide (u i ≤ u j), decide (rows 1 (u i) (u j)), decide (rows 2 (u i) (u j)))

def cell (i j : ℕ) (b : Bool × Bool × Bool) : Mx :=
  .conj (lit b.1 (.le i j)) (.conj (lit b.2.1 (.row 1 i j)) (lit b.2.2 (.row 2 i j)))

def pairsN (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)

theorem mem_pairsN {N : ℕ} (i j : Fin N) : (i, j) ∈ pairsN N := by
  simp [pairsN]

/-- The complete atomic diagram of a table. -/
def diag {N : ℕ} (T : Tbl N) : Mx :=
  conjL ((pairsN N).map fun ij => cell ij.1 ij.2 (T ij.1 ij.2))

theorem diag_scope {N : ℕ} (hN : 0 < N) (T : Tbl N) : (diag T).inScope N := by
  apply conjL_scope hN
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
  exact ⟨lit_scope _ ⟨i.isLt, j.isLt⟩,
    lit_scope _ ⟨i.isLt, j.isLt⟩, lit_scope _ ⟨i.isLt, j.isLt⟩⟩

theorem ev_cell (i j : ℕ) (b : Bool × Bool × Bool) (u : ℕ → Ord) :
    ev rows (cell i j b) u ↔
      ((u i ≤ u j ↔ b.1 = true) ∧ (rows 1 (u i) (u j) ↔ b.2.1 = true) ∧
        (rows 2 (u i) (u j) ↔ b.2.2 = true)) := by
  change ev rows (lit b.1 (.le i j)) u ∧ ev rows (lit b.2.1 (.row 1 i j)) u ∧
    ev rows (lit b.2.2 (.row 2 i j)) u ↔ _
  rw [ev_lit, ev_lit, ev_lit]
  simp [ev, OriginalProblems.Patterns.Matrix.eval]

theorem decide_eq_iff (P : Prop) (b : Bool) : decide P = b ↔ (P ↔ b = true) := by
  cases b <;> simp

theorem ev_diag {N : ℕ} (T : Tbl N) (u : ℕ → Ord) :
    ev rows (diag T) u ↔ tbl rows N u = T := by
  rw [diag, ev_conjL]
  constructor
  · intro h
    funext i j
    have hc := (ev_cell (rows := rows) i j (T i j) u).1
      (h _ (List.mem_map.2 ⟨(i, j), mem_pairsN i j, rfl⟩))
    simp only [tbl]
    rcases hT : T i j with ⟨a, b, c⟩
    rw [hT] at hc
    simp only [Prod.mk.injEq, decide_eq_iff]
    exact hc
  · rintro rfl p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
    rw [ev_cell]
    simp [tbl]

theorem sameType_of_tbl {N : ℕ} {u w : ℕ → Ord} (h : tbl rows N u = tbl rows N w) :
    SameType rows N u w := by
  intro i hi j hj
  have e := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  simp only [tbl, Prod.mk.injEq, decide_eq_decide] at e
  exact e

/-- **Type-definability.** A predicate of `N`-tuples that is invariant under the
atomic type on a domain `D` is defined on `D` by one matrix. -/
theorem definable {N : ℕ} (hN : 0 < N) (D : Set (ℕ → Ord)) (P : (ℕ → Ord) → Prop)
    (hinv : ∀ u ∈ D, ∀ w ∈ D, SameType rows N u w → (P u ↔ P w)) :
    ∃ χ : Mx, χ.inScope N ∧ ∀ w ∈ D, (ev rows χ w ↔ P w) := by
  let good : Finset (Tbl N) := Finset.univ.filter fun T => ∃ u ∈ D, tbl rows N u = T ∧ P u
  refine ⟨disjL (good.toList.map diag), ?_, ?_⟩
  · apply disjL_scope hN
    intro p hp
    obtain ⟨T, _, rfl⟩ := List.mem_map.1 hp
    exact diag_scope hN T
  · intro w hw
    rw [ev_disjL]
    constructor
    · rintro ⟨p, hp, hev⟩
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
      rw [ev_diag] at hev
      subst hev
      obtain ⟨u, hu, hut, hPu⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hT)).2
      exact (hinv u hu w hw (sameType_of_tbl hut)).1 hPu
    · intro hP
      refine ⟨diag (tbl rows N w), List.mem_map.2 ⟨_, Finset.mem_toList.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, rfl, hP⟩), rfl⟩, ?_⟩
      exact (ev_diag _ _).2 rfl

end Definability

/-! ### 2. Hard walls and atoms across a wall -/

section Shift

variable {rows : Rows}

/-- No point at or below `H` reaches beyond `H` in row one. -/
def HardWall (rows : Rows) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ rows 1 u y

theorem rows_le (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : k ≤ 2) {a b : Ord}
    (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

theorem rows2_rows1 (hR : presents (· ≤ 2) false rows) {a b : Ord} (h : rows 2 a b) :
    rows 1 a b :=
  Proofs.N61.presented_row_down hR (show (1 : ℕ) ≤ 2 by decide) (show (2 : ℕ) ≤ 2 by decide)
    (by decide) h

theorem rows_refl (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2)
    (a : Ord) : rows k a a :=
  (hR.2 k hk hk2 a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem HardWall.not_rows {H : Ord} (hH : HardWall rows H) (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {u y : Ord} (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hH u hu y hy
  · exact fun h => hH u hu y hy (rows2_rows1 hR h)

theorem lt_add_pos (H : Ord) {x : Ord} (hx : 0 < x) : H < H + x := by
  simpa only [add_zero] using (add_lt_add_iff_left H).2 hx

theorem sub_lt_of_lt_add' {H x γ : Ord} (hle : H ≤ x) (h : x < H + γ) : x - H < γ := by
  apply (add_lt_add_iff_left H).1
  rwa [Ordinal.add_sub_cancel_of_le hle]

/-- `0` is a hard wall: `∃ x, x = x` holds below every positive bound. -/
theorem hardWall_zero (hR : presents (· ≤ 2) false rows) : HardWall rows 0 := by
  intro u hu y hy h
  have hu0 : u = 0 := nonpos_iff_eq_zero.1 hu
  subst hu0
  have key := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) 0 y).1 h).2 [1] (by simp) 0
    (.neg (.eqn 0 0)) (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hy' : sigma rows (· ≤ 2) false y (.neg (.eqn 0 0)) [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hy, by simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
  obtain ⟨a, ha, _⟩ := key.2 hy'
  exact not_lt_zero (ha 0)

/-- The shift is an isomorphism on all pairs with target below `β`. -/
def ShiftBelow (rows : Rows) (H β : Ord) : Prop :=
  ∀ a b, a ≤ b → b < β →
    (rows 1 (H + a) (H + b) ↔ rows 1 a b) ∧ (rows 2 (H + a) (H + b) ↔ rows 2 a b)

theorem ShiftBelow.row {H β : Ord} (hS : ShiftBelow rows H β) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {a b : Ord} (hab : a ≤ b) (hb : b < β) : rows k (H + a) (H + b) ↔ rows k a b := by
  rcases hk with rfl | rfl
  · exact (hS a b hab hb).1
  · exact (hS a b hab hb).2

theorem SameType.row {N : ℕ} {u w : ℕ → Ord} (h : SameType rows N u w) {i j : ℕ} (hi : i < N)
    (hj : j < N) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    rows k (u i) (u j) ↔ rows k (w i) (w j) := by
  rcases hk with rfl | rfl
  · exact (h i hi j hj).2.1
  · exact (h i hi j hj).2.2

theorem sameType_of_rows {N : ℕ} {u w : ℕ → Ord}
    (h : ∀ i < N, ∀ j < N, (u i ≤ u j ↔ w i ≤ w j) ∧
      ∀ k, (k = 1 ∨ k = 2) → (rows k (u i) (u j) ↔ rows k (w i) (w j))) :
    SameType rows N u w := fun i hi j hj =>
  ⟨(h i hi j hj).1, (h i hi j hj).2 1 (Or.inl rfl), (h i hi j hj).2 2 (Or.inr rfl)⟩

/-- **Atoms across a wall.** Slots frozen at or below `H` and slots shifted by
`H` have the same atomic type as soon as the offsets do (zero offsets are
detected separately: `H + 0 = H` is itself a low point). -/
theorem sameType_shift (hR : presents (· ≤ 2) false rows) {H β : Ord}
    (hH : HardWall rows H) (hS : ShiftBelow rows H β) {N : ℕ}
    {E E' w w' : ℕ → Ord} (M : ℕ → Prop)
    (hE : ∀ i < N, (M i → E i = E' i ∧ E i ≤ H) ∧ (¬ M i → E i = H + w i ∧ E' i = H + w' i))
    (hw : ∀ i < N, w i < β) (hw' : ∀ i < N, w' i < β)
    (hz : ∀ i < N, ¬ M i → (w i = 0 ↔ w' i = 0)) (hT : SameType rows N w w') :
    SameType rows N E E' := by
  apply sameType_of_rows
  intro i hi j hj
  by_cases hMi : M i <;> by_cases hMj : M j
  · obtain ⟨ei, -⟩ := (hE i hi).1 hMi
    obtain ⟨ej, -⟩ := (hE j hj).1 hMj
    rw [ei, ej]
    exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨ei, hiH⟩ := (hE i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    by_cases h0 : w j = 0
    · have h0' : w' j = 0 := (hz j hj hMj).1 h0
      rw [ei, ej, ej', h0, h0']
      exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
    · have h0' : w' j ≠ 0 := fun h => h0 ((hz j hj hMj).2 h)
      have hiH' : E' i ≤ H := by rw [← ei]; exact hiH
      have hlt : H < E j := by rw [ej]; exact lt_add_pos H (pos_iff_ne_zero.2 h0)
      have hlt' : H < E' j := by rw [ej']; exact lt_add_pos H (pos_iff_ne_zero.2 h0')
      refine ⟨iff_of_true (hiH.trans hlt.le) (hiH'.trans hlt'.le), fun k hk => ?_⟩
      exact iff_of_false (hH.not_rows hR (by omega) (by omega) hiH hlt)
        (hH.not_rows hR (by omega) (by omega) hiH' hlt')
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, hjH⟩ := (hE j hj).1 hMj
    by_cases h0 : w i = 0
    · have h0' : w' i = 0 := (hz i hi hMi).1 h0
      rw [ei, ei', ej, h0, h0']
      exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
    · have h0' : w' i ≠ 0 := fun h => h0 ((hz i hi hMi).2 h)
      have hjH' : E' j ≤ H := by rw [← ej]; exact hjH
      have hlt : E j < E i := hjH.trans_lt (by rw [ei]; exact lt_add_pos H (pos_iff_ne_zero.2 h0))
      have hlt' : E' j < E' i :=
        hjH'.trans_lt (by rw [ei']; exact lt_add_pos H (pos_iff_ne_zero.2 h0'))
      refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk => ?_⟩
      exact iff_of_false (fun h => not_le.2 hlt (rows_le hR (by omega) h))
        (fun h => not_le.2 hlt' (rows_le hR (by omega) h))
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨(hT i hi j hj).1, fun k hk => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := (hT i hi j hj).1.1 hle
      rw [hS.row hk hle (hw j hj), hS.row hk hle' (hw' j hj)]
      exact hT.row hi hj hk
    · have hle' : ¬ w' i ≤ w' j := fun h => hle ((hT i hi j hj).1.2 h)
      exact iff_of_false
        (fun h => hle ((add_le_add_iff_left H).1 (rows_le hR (by omega) h)))
        (fun h => hle' ((add_le_add_iff_left H).1 (rows_le hR (by omega) h)))

/-- **Atoms back across a wall.** Points in `[H, H + β)` with the same type have
offsets with the same type. -/
theorem sameType_unshift (hR : presents (· ≤ 2) false rows) {H β : Ord}
    (hS : ShiftBelow rows H β) {N : ℕ} {E E' : ℕ → Ord}
    (hE : ∀ i < N, H ≤ E i ∧ E i < H + β) (hE' : ∀ i < N, H ≤ E' i ∧ E' i < H + β)
    (hT : SameType rows N E E') :
    SameType rows N (fun i => E i - H) (fun i => E' i - H) := by
  have hrec : ∀ {F : ℕ → Ord}, (∀ i < N, H ≤ F i ∧ F i < H + β) → ∀ i < N,
      H + (F i - H) = F i ∧ F i - H < β := fun hF i hi =>
    ⟨Ordinal.add_sub_cancel_of_le (hF i hi).1, sub_lt_of_lt_add' (hF i hi).1 (hF i hi).2⟩
  apply sameType_of_rows
  intro i hi j hj
  obtain ⟨ei, bi⟩ := hrec hE i hi
  obtain ⟨ej, bj⟩ := hrec hE j hj
  obtain ⟨ei', bi'⟩ := hrec hE' i hi
  obtain ⟨ej', bj'⟩ := hrec hE' j hj
  have hle_iff : E i - H ≤ E j - H ↔ E' i - H ≤ E' j - H :=
    calc E i - H ≤ E j - H ↔ H + (E i - H) ≤ H + (E j - H) := (add_le_add_iff_left H).symm
      _ ↔ E i ≤ E j := by rw [ei, ej]
      _ ↔ E' i ≤ E' j := (hT i hi j hj).1
      _ ↔ H + (E' i - H) ≤ H + (E' j - H) := by rw [ei', ej']
      _ ↔ E' i - H ≤ E' j - H := add_le_add_iff_left H
  refine ⟨hle_iff, fun k hk => ?_⟩
  by_cases hle : E i - H ≤ E j - H
  · rw [← hS.row hk hle bj, ← hS.row hk (hle_iff.1 hle) bj', ei, ej, ei', ej']
    exact hT.row hi hj hk
  · exact iff_of_false (fun h => hle (rows_le hR (by omega) h))
      (fun h => hle (hle_iff.2 (rows_le hR (by omega) h)))

end Shift

/-! ### 3. Quantifier prefixes -/

section Prefix

variable {rows : Rows}

open RnFirstPairWitness (push sigma_two)

theorem push_lt {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : i < k) :
    push k x v i = x ⟨i, h⟩ := by
  simp [push, h]

theorem push_ge {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : k ≤ i) :
    push k x v i = v (i - k) := by
  simp [push, show ¬ i < k by omega]

theorem sigma_one_eq (bound : Ord) (p : Mx) (m : ℕ) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound p [m] v ↔
      sigma rows (· ≤ 2) false bound (.neg p) [m, 0] v := by
  simp [sigma, OriginalProblems.Patterns.Matrix.eval]

theorem sigma_m0 (bound : Ord) (p : Mx) (m : ℕ) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound p [m, 0] v ↔
      sigma rows (· ≤ 2) false bound (.neg p) [m] v := by
  simp [sigma, OriginalProblems.Patterns.Matrix.eval]

variable (rows) in
/-- Equivalence of all prefixes of length at most `k`, parameters below `a`. -/
def SigEq (k : ℕ) (a b : Ord) : Prop :=
  ∀ blocks : List ℕ, blocks.length ≤ k → ∀ (n : ℕ) (p : Mx), p.inScope (blocks.sum + n) →
    ∀ v : ℕ → Ord, (∀ i < n, v i < a) →
      (sigma rows (· ≤ 2) false a p blocks v ↔ sigma rows (· ≤ 2) false b p blocks v)

variable (rows) in
/-- The same, in two-block form `[m1, m2]` (with `m2 = 0` unless `k = 2`). -/
def SigEq2 (k : ℕ) (a b : Ord) : Prop :=
  ∀ m1 m2 n : ℕ, (k = 2 ∨ m2 = 0) → ∀ p : Mx, p.inScope (m2 + (m1 + n)) →
    ∀ v : ℕ → Ord, (∀ i < n, v i < a) →
      (sigma rows (· ≤ 2) false a p [m1, m2] v ↔ sigma rows (· ≤ 2) false b p [m1, m2] v)

theorem sigEq_of_two {k : ℕ} {a b : Ord} (hk : k ≤ 2) (h : SigEq2 rows k a b) :
    SigEq rows k a b := by
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    rw [sigma_one_eq, sigma_one_eq]
    refine h m 0 n (Or.inr rfl) _ ?_ v hv
    have e : 0 + (m + n) = [m].sum + n := by simp
    show p.inScope (0 + (m + n))
    rw [e]
    exact hs
  | [m1, m2], hl =>
    have hk2 : k = 2 := by simp at hl; omega
    refine h m1 m2 n (Or.inl hk2) p ?_ v hv
    have e : m2 + (m1 + n) = [m1, m2].sum + n := by simp; omega
    rw [e]
    exact hs
  | _ :: _ :: _ :: _, hl => exact absurd hl (by simp; omega)

theorem two_of_sigEq {k : ℕ} {a b : Ord} (hk : 0 < k) (h : SigEq rows k a b) :
    SigEq2 rows k a b := by
  intro m1 m2 n hm p hs v hv
  rcases hm with rfl | rfl
  · refine h [m1, m2] (by simp) n p ?_ v hv
    have e : [m1, m2].sum + n = m2 + (m1 + n) := by simp; omega
    rw [e]
    exact hs
  · rw [sigma_m0, sigma_m0]
    refine h [m1] (by simp; omega) n (.neg p) ?_ v hv
    have e : [m1].sum + n = 0 + (m1 + n) := by simp
    show p.inScope ([m1].sum + n)
    rw [e]
    exact hs

end Prefix


/-! ### 4. Transfer through the wall -/

section Transfer

variable {rows : Rows}

open RnFirstPairWitness (push sigma_two)

/-- **Lift.** A two-block statement about shifted points reduces to one about
offsets: low existential witnesses are frozen, low universal witnesses are
absorbed into a type-invariant predicate, and that predicate is a matrix. -/
theorem lift2 (hR : presents (· ≤ 2) false rows) {H β α γ1 γ2 : Ord}
    (hH : HardWall rows H) (hS : ShiftBelow rows H β)
    (hα : 0 < α) (hαβ : α ≤ β) (h1 : 0 < γ1) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {m1 m2 n : ℕ}
    (hT : ∀ χ : Mx, χ.inScope (m2 + (m1 + (n + 1))) → ∀ u : ℕ → Ord, (∀ i < n + 1, u i < α) →
      sigma rows (· ≤ 2) false γ1 χ [m1, m2] u → sigma rows (· ≤ 2) false γ2 χ [m1, m2] u)
    (p : Mx) (hs : p.inScope (m2 + (m1 + n))) (v : ℕ → Ord) (hv : ∀ i < n, v i < H + α) :
    sigma rows (· ≤ 2) false (H + γ1) p [m1, m2] v →
      sigma rows (· ≤ 2) false (H + γ2) p [m1, m2] v := by
  rw [sigma_two, sigma_two]
  rintro ⟨x, hx, hall⟩
  set N := m2 + (m1 + (n + 1)) with hN
  let vs : ℕ → Ord := fun i => if i < n then (if v i ≤ H then 0 else v i - H) else 0
  let E0 : ℕ → Ord := push m1 x v
  let env : (Fin m2 → Prop) → (Fin m2 → Ord) → (ℕ → Ord) → ℕ → Ord := fun Sy yl w =>
    push m2 (fun t => if Sy t then yl t else H + w t.val)
      (fun i => if E0 i ≤ H then E0 i else H + w (m2 + i))
  let Θ : (ℕ → Ord) → Prop := fun w => ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → Ord),
    (∀ t, Sy t → yl t ≤ H) → ev rows p (env Sy yl w)
  let D : Set (ℕ → Ord) := {w | (∀ i < N, w i < β) ∧ w (m2 + (m1 + n)) = 0}
  have hinv : ∀ u ∈ D, ∀ w ∈ D, SameType rows N u w → (Θ u ↔ Θ w) := by
    intro u hu w hw hT'
    refine forall_congr' fun Sy => forall_congr' fun yl => imp_congr_right fun hyl => ?_
    apply eval_congr hR p _ _ _ hs
    refine (sameType_shift hR hH hS (N := N)
      (fun i => if h : i < m2 then Sy ⟨i, h⟩ else E0 (i - m2) ≤ H) ?_ hu.1 hw.1 ?_ hT').mono
      (by omega)
    · intro i _
      by_cases him : i < m2
      · simp only [him, dite_true, env, push_lt _ _ him]
        refine ⟨fun hSy => ?_, fun hSy => ?_⟩
        · simp [hSy, hyl _ hSy]
        · simp [hSy]
      · have hge : m2 ≤ i := by omega
        have e : m2 + (i - m2) = i := by omega
        simp only [him, dite_false, env, push_ge _ _ hge, e]
        refine ⟨fun hl => ?_, fun hl => ?_⟩
        · simp [hl]
        · simp [hl]
    · intro i hi _
      have h := (hT' i hi (m2 + (m1 + n)) (by omega)).1
      rw [hu.2, hw.2] at h
      rw [← nonpos_iff_eq_zero, ← nonpos_iff_eq_zero]
      exact h
  obtain ⟨χ, hχs, hχ⟩ := definable (rows := rows) (show 0 < N by omega) D Θ hinv
  have hagree : ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → Ord) (Y : Fin m2 → Ord)
      (X' : Fin m1 → Ord), ∀ i < m2 + (m1 + n),
      env Sy yl (push m2 Y (push m1 X' vs)) i =
        push m2 (fun t => if Sy t then yl t else H + Y t)
          (push m1 (fun t => if x t ≤ H then x t else H + X' t) v) i := by
    intro Sy yl Y X' i hi
    by_cases h2' : i < m2
    · simp only [env, push_lt _ _ h2']
    · have hge : m2 ≤ i := by omega
      simp only [env, push_ge _ _ hge]
      have e : m2 + (i - m2) = i := by omega
      rw [e, push_ge _ _ hge]
      by_cases h1' : i - m2 < m1
      · simp only [E0, push_lt _ _ h1']
      · have hge1 : m1 ≤ i - m2 := by omega
        have hs' : i - m2 - m1 < n := by omega
        simp only [E0, push_ge _ _ hge1, vs, if_pos hs']
        by_cases hvl : v (i - m2 - m1) ≤ H
        · simp only [if_pos hvl]
        · simp only [if_neg hvl]
          exact Ordinal.add_sub_cancel_of_le (le_of_lt (not_le.1 hvl))
  let X : Fin m1 → Ord := fun t => if x t ≤ H then 0 else x t - H
  have hXlt : ∀ t, X t < γ1 := by
    intro t
    by_cases h : x t ≤ H
    · simp only [X, if_pos h]
      exact h1
    · simp only [X, if_neg h]
      exact sub_lt_of_lt_add' (le_of_lt (not_le.1 h)) (hx t)
  have hvs : ∀ i < n + 1, vs i < α := by
    intro i hi
    by_cases hin : i < n
    · simp only [vs, if_pos hin]
      by_cases hvl : v i ≤ H
      · simp only [if_pos hvl]
        exact hα
      · simp only [if_neg hvl]
        exact sub_lt_of_lt_add' (le_of_lt (not_le.1 hvl)) (hv i hin)
    · simp only [vs, if_neg hin]
      exact hα
  have hmemD : ∀ (Y : Fin m2 → Ord) (X' : Fin m1 → Ord), (∀ t, Y t < β) → (∀ t, X' t < β) →
      push m2 Y (push m1 X' vs) ∈ D := by
    intro Y X' hY hX'
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases h2' : i < m2
      · rw [push_lt _ _ h2']
        exact hY _
      · rw [push_ge _ _ (by omega)]
        by_cases h1' : i - m2 < m1
        · rw [push_lt _ _ h1']
          exact hX' _
        · rw [push_ge _ _ (by omega)]
          exact (hvs _ (by omega)).trans_le hαβ
    · rw [push_ge _ _ (by omega), push_ge _ _ (by omega)]
      simp [vs]
  have hxX : (fun t => if x t ≤ H then x t else H + X t) = x := by
    funext t
    by_cases h : x t ≤ H
    · simp only [if_pos h]
    · simp only [X, if_neg h]
      exact Ordinal.add_sub_cancel_of_le (le_of_lt (not_le.1 h))
  have hstart : sigma rows (· ≤ 2) false γ1 χ [m1, m2] vs := by
    rw [sigma_two]
    refine ⟨X, hXlt, fun Y hY => ?_⟩
    refine (hχ _ (hmemD Y X (fun t => (hY t).trans_le h1β)
      (fun t => (hXlt t).trans_le h1β))).2 ?_
    intro Sy yl hyl
    refine (eval_congr_eq hR p hs (hagree Sy yl Y X)).2 ?_
    rw [hxX]
    apply hall
    intro t
    by_cases hSy : Sy t
    · simp only [if_pos hSy]
      exact (hyl t hSy).trans_lt (lt_add_pos H h1)
    · simp only [if_neg hSy]
      exact (add_lt_add_iff_left H).2 (hY t)
  obtain ⟨X', hX', hall'⟩ := (sigma_two _ _ _ _ _ _ _ _).1 (hT χ hχs vs hvs hstart)
  refine ⟨fun t => if x t ≤ H then x t else H + X' t, ?_, ?_⟩
  · intro t
    by_cases h : x t ≤ H
    · simp only [if_pos h]
      exact h.trans_lt (lt_add_pos H h2)
    · simp only [if_neg h]
      exact (add_lt_add_iff_left H).2 (hX' t)
  · intro y hy
    let Y : Fin m2 → Ord := fun t => if y t ≤ H then 0 else y t - H
    have hYlt : ∀ t, Y t < γ2 := by
      intro t
      by_cases h : y t ≤ H
      · simp only [Y, if_pos h]
        exact h2
      · simp only [Y, if_neg h]
        exact sub_lt_of_lt_add' (le_of_lt (not_le.1 h)) (hy t)
    have hΘ := (hχ _ (hmemD Y X' (fun t => (hYlt t).trans_le h2β)
      (fun t => (hX' t).trans_le h2β))).1 (hall' Y hYlt)
    have hp := hΘ (fun t => y t ≤ H) y (fun _ h => h)
    replace hp := (eval_congr_eq hR p hs (hagree _ y Y X')).1 hp
    have hyY : (fun t => if y t ≤ H then y t else H + Y t) = y := by
      funext t
      by_cases h : y t ≤ H
      · simp only [if_pos h]
      · simp only [Y, if_neg h]
        exact Ordinal.add_sub_cancel_of_le (le_of_lt (not_le.1 h))
    rwa [hyY] at hp

/-- **Lower.** A two-block statement about offsets is the relativization to
`≥ H` of a statement about shifted points, with `H` as an extra parameter. -/
theorem lower2 (hR : presents (· ≤ 2) false rows) {H β α γ1 γ2 : Ord}
    (hS : ShiftBelow rows H β)
    (hα : 0 < α) (hαβ : α ≤ β) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {m1 m2 n : ℕ}
    (hT : ∀ p : Mx, p.inScope (m2 + (m1 + (n + 1))) → ∀ v : ℕ → Ord,
      (∀ i < n + 1, v i < H + α) →
      sigma rows (· ≤ 2) false (H + γ1) p [m1, m2] v →
        sigma rows (· ≤ 2) false (H + γ2) p [m1, m2] v)
    (χ : Mx) (hs : χ.inScope (m2 + (m1 + n))) (u : ℕ → Ord) (hu : ∀ i < n, u i < α) :
    sigma rows (· ≤ 2) false γ1 χ [m1, m2] u → sigma rows (· ≤ 2) false γ2 χ [m1, m2] u := by
  rw [sigma_two, sigma_two]
  rintro ⟨X, hX, hall⟩
  set N := m2 + (m1 + (n + 1)) with hN
  have hβ : 0 < β := h2.trans_le h2β
  let vH : ℕ → Ord := fun i => if i < n then H + u i else H
  let D : Set (ℕ → Ord) :=
    {E | (∀ i < N, E i < H + β) ∧ ∀ i < n + 1, E (m2 + (m1 + i)) = vH i}
  let Pr : (ℕ → Ord) → Prop := fun E => (∀ t < m1, H ≤ E (m2 + t)) ∧
    ((∀ t < m2, H ≤ E t) → ev rows χ (fun i => E i - H))
  have hparD : ∀ E ∈ D, ∀ i, m2 + m1 ≤ i → i < m2 + (m1 + n) → H ≤ E i := by
    intro E hE i hi1 hi2
    have e : m2 + (m1 + (i - m2 - m1)) = i := by omega
    have h := hE.2 (i - m2 - m1) (by omega)
    rw [e] at h
    rw [h]
    simp only [vH, if_pos (show i - m2 - m1 < n by omega)]
    exact le_self_add
  have hinv : ∀ E ∈ D, ∀ E' ∈ D, SameType rows N E E' → (Pr E ↔ Pr E') := by
    intro E hE E' hE' hT'
    have hz : E (m2 + (m1 + n)) = H := by rw [hE.2 n (by omega)]; simp [vH]
    have hz' : E' (m2 + (m1 + n)) = H := by rw [hE'.2 n (by omega)]; simp [vH]
    have hguard : ∀ i < N, (H ≤ E i ↔ H ≤ E' i) := by
      intro i hi
      have h := (hT' (m2 + (m1 + n)) (by omega) i hi).1
      rwa [hz, hz'] at h
    have hg1 : (∀ t < m1, H ≤ E (m2 + t)) ↔ (∀ t < m1, H ≤ E' (m2 + t)) :=
      forall_congr' fun t => forall_congr' fun ht => hguard _ (by omega)
    have hg2 : (∀ t < m2, H ≤ E t) ↔ (∀ t < m2, H ≤ E' t) :=
      forall_congr' fun t => forall_congr' fun ht => hguard _ (by omega)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [← hg1, ← hg2]
    refine and_congr_right fun hxg => imp_congr_right fun hyg => ?_
    have hall_g : ∀ i < m2 + (m1 + n), H ≤ E i := by
      intro i hi
      by_cases h2' : i < m2
      · exact hyg i h2'
      · by_cases h1' : i < m2 + m1
        · have e : m2 + (i - m2) = i := by omega
          have := hxg (i - m2) (by omega)
          rwa [e] at this
        · exact hparD E hE i (by omega) hi
    have hall_g' : ∀ i < m2 + (m1 + n), H ≤ E' i := fun i hi =>
      (hguard i (by omega)).1 (hall_g i hi)
    apply eval_congr hR χ _ _ _ hs
    exact sameType_unshift hR hS (fun i hi => ⟨hall_g i hi, hE.1 i (by omega)⟩)
      (fun i hi => ⟨hall_g' i hi, hE'.1 i (by omega)⟩) (hT'.mono (by omega))
  obtain ⟨p, hps, hp⟩ := definable (rows := rows) (show 0 < N by omega) D Pr hinv
  have hvH : ∀ i < n + 1, vH i < H + α := by
    intro i hi
    by_cases hin : i < n
    · simp only [vH, if_pos hin]
      exact (add_lt_add_iff_left H).2 (hu i hin)
    · simp only [vH, if_neg hin]
      exact lt_add_pos H hα
  have hmem : ∀ (y : Fin m2 → Ord) (x : Fin m1 → Ord), (∀ t, y t < H + β) →
      (∀ t, x t < H + β) → push m2 y (push m1 x vH) ∈ D := by
    intro y x hy hx
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h2' : i < m2
      · rw [push_lt _ _ h2']
        exact hy _
      · rw [push_ge _ _ (by omega)]
        by_cases h1' : i - m2 < m1
        · rw [push_lt _ _ h1']
          exact hx _
        · rw [push_ge _ _ (by omega)]
          exact (hvH _ (by omega)).trans_le ((add_le_add_iff_left H).2 hαβ)
    · rw [push_ge _ _ (by omega), push_ge _ _ (by omega)]
      congr 1
      omega
  have hsub : ∀ (y : Fin m2 → Ord) (x : Fin m1 → Ord) (Y : Fin m2 → Ord) (X' : Fin m1 → Ord),
      (∀ t, y t = H + Y t) → (∀ t, x t = H + X' t) → ∀ i < m2 + (m1 + n),
      push m2 y (push m1 x vH) i - H = push m2 Y (push m1 X' u) i := by
    intro y x Y X' hyY hxX i hi
    by_cases h2' : i < m2
    · rw [push_lt y _ h2', push_lt Y _ h2', hyY, Ordinal.add_sub_cancel]
    · have hge : m2 ≤ i := by omega
      rw [push_ge y _ hge, push_ge Y _ hge]
      by_cases h1' : i - m2 < m1
      · rw [push_lt x _ h1', push_lt X' _ h1', hxX, Ordinal.add_sub_cancel]
      · have hge1 : m1 ≤ i - m2 := by omega
        rw [push_ge x _ hge1, push_ge X' _ hge1]
        simp only [vH, if_pos (show i - m2 - m1 < n by omega)]
        exact Ordinal.add_sub_cancel _ _
  have hguard_x : ∀ (y : Fin m2 → Ord) (x : Fin m1 → Ord),
      (∀ t < m1, H ≤ push m2 y (push m1 x vH) (m2 + t)) ↔ ∀ t, H ≤ x t := by
    intro y x
    constructor
    · intro h t
      have := h t.val t.isLt
      rwa [push_ge _ _ (by omega), show m2 + t.val - m2 = t.val by omega, push_lt _ _ t.isLt]
        at this
    · intro h t ht
      rw [push_ge _ _ (by omega), show m2 + t - m2 = t by omega, push_lt _ _ ht]
      exact h _
  have hguard_y : ∀ (y : Fin m2 → Ord) (x : Fin m1 → Ord),
      (∀ t < m2, H ≤ push m2 y (push m1 x vH) t) ↔ ∀ t, H ≤ y t := by
    intro y x
    constructor
    · intro h t
      have := h t.val t.isLt
      rwa [push_lt _ _ t.isLt] at this
    · intro h t ht
      rw [push_lt _ _ ht]
      exact h _
  have hstart : sigma rows (· ≤ 2) false (H + γ1) p [m1, m2] vH := by
    rw [sigma_two]
    refine ⟨fun t => H + X t, fun t => (add_lt_add_iff_left H).2 (hX t), fun y hy => ?_⟩
    refine (hp _ (hmem y _ (fun t => (hy t).trans_le ((add_le_add_iff_left H).2 h1β))
      (fun t => (add_lt_add_iff_left H).2 ((hX t).trans_le h1β)))).2 ?_
    refine ⟨(hguard_x y _).2 fun t => le_self_add, fun hyg => ?_⟩
    have hyg' := (hguard_y y _).1 hyg
    refine (eval_congr_eq hR χ hs (hsub y _ (fun t => y t - H) X
      (fun t => (Ordinal.add_sub_cancel_of_le (hyg' t)).symm) (fun t => rfl))).2 ?_
    exact hall _ (fun t => sub_lt_of_lt_add' (hyg' t) (hy t))
  obtain ⟨x', hx', hall'⟩ := (sigma_two _ _ _ _ _ _ _ _).1 (hT p hps vH hvH hstart)
  have hD' : ∀ y : Fin m2 → Ord, (∀ t, y t < H + γ2) → push m2 y (push m1 x' vH) ∈ D :=
    fun y hy => hmem y x' (fun t => (hy t).trans_le ((add_le_add_iff_left H).2 h2β))
      (fun t => (hx' t).trans_le ((add_le_add_iff_left H).2 h2β))
  have hxg : ∀ t, H ≤ x' t := by
    have hy0 : ∀ _t : Fin m2, H < H + γ2 := fun _ => lt_add_pos H h2
    exact (hguard_x _ x').1 ((hp _ (hD' (fun _ => H) hy0)).1 (hall' _ hy0)).1
  refine ⟨fun t => x' t - H, fun t => sub_lt_of_lt_add' (hxg t) (hx' t), fun Y hY => ?_⟩
  have hyY : ∀ t, H + Y t < H + γ2 := fun t => (add_lt_add_iff_left H).2 (hY t)
  have hPr := (hp _ (hD' (fun t => H + Y t) hyY)).1 (hall' _ hyY)
  have h := hPr.2 ((hguard_y _ x').2 fun t => le_self_add)
  exact (eval_congr_eq hR χ hs (hsub _ _ Y (fun t => x' t - H) (fun t => rfl)
    (fun t => (Ordinal.add_sub_cancel_of_le (hxg t)).symm))).1 h

/-- **Hard-wall shift theorem.** Above a hard wall `H`, the shift `z ↦ H + z`
is an exact isomorphism for rows one and two. -/
theorem shift_iff (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    ∀ β a : Ord, a ≤ β →
      (rows 1 (H + a) (H + β) ↔ rows 1 a β) ∧ (rows 2 (H + a) (H + β) ↔ rows 2 a β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  have hS : ShiftBelow rows H β := fun a b hab hb => ih b hb a hab
  intro a haβ
  suffices key : ∀ k, (k = 1 ∨ k = 2) → (rows k (H + a) (H + β) ↔ rows k a β) from
    ⟨key 1 (Or.inl rfl), key 2 (Or.inr rfl)⟩
  intro k hk
  have hk0 : 0 < k := by omega
  have hk2 : k ≤ 2 := by omega
  rcases haβ.lt_or_eq with hlt | rfl
  · rcases eq_zero_or_pos a with rfl | ha0
    · rw [add_zero]
      exact iff_of_false (hH.not_rows hR hk0 hk2 le_rfl (lt_add_pos H hlt))
        ((hardWall_zero hR).not_rows hR hk0 hk2 le_rfl hlt)
    · have hβ0 : 0 < β := ha0.trans hlt
      rw [hR.2 k hk0 hk2, hR.2 k hk0 hk2]
      refine and_congr (iff_of_true ((add_le_add_iff_left H).2 haβ) haβ) ?_
      constructor
      · intro h
        have h2 := two_of_sigEq hk0 h
        apply sigEq_of_two hk2
        intro m1 m2 n hm χ hs u hu
        exact ⟨lower2 hR hS ha0 haβ haβ hβ0 le_rfl
            (fun p hps v hv => (h2 m1 m2 (n + 1) hm p hps v hv).1) χ hs u hu,
          lower2 hR hS ha0 haβ le_rfl ha0 haβ
            (fun p hps v hv => (h2 m1 m2 (n + 1) hm p hps v hv).2) χ hs u hu⟩
      · intro h
        have h2 := two_of_sigEq hk0 h
        apply sigEq_of_two hk2
        intro m1 m2 n hm p hs v hv
        exact ⟨lift2 hR hH hS ha0 haβ ha0 haβ hβ0 le_rfl
            (fun χ hχ u hu => (h2 m1 m2 (n + 1) hm χ hχ u hu).1) p hs v hv,
          lift2 hR hH hS ha0 haβ hβ0 le_rfl ha0 haβ
            (fun χ hχ u hu => (h2 m1 m2 (n + 1) hm χ hχ u hu).2) p hs v hv⟩
  · exact iff_of_true (rows_refl hR hk0 hk2 _) (rows_refl hR hk0 hk2 _)

theorem shift_row (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H)
    {k : ℕ} (hk : k = 1 ∨ k = 2) {a b : Ord} (hab : a ≤ b) :
    rows k (H + a) (H + b) ↔ rows k a b := by
  rcases hk with rfl | rfl
  · exact (shift_iff hR hH b a hab).1
  · exact (shift_iff hR hH b a hab).2

/-- Hard walls are closed under ordinal addition. -/
theorem hardWall_add (hR : presents (· ≤ 2) false rows) {H H' : Ord}
    (hH : HardWall rows H) (hH' : HardWall rows H') : HardWall rows (H + H') := by
  intro u hu y hy h
  rcases le_or_gt u H with huH | huH
  · exact hH u huH y (le_self_add.trans_lt hy) h
  · have hHy : H ≤ y := le_self_add.trans hy.le
    have hu' : H + (u - H) = u := Ordinal.add_sub_cancel_of_le huH.le
    have hy' : H + (y - H) = y := Ordinal.add_sub_cancel_of_le hHy
    have hab : u - H ≤ y - H := by
      rw [← add_le_add_iff_left H, hu', hy']
      exact rows_le hR (by decide) h
    have ha : u - H ≤ H' := by
      rw [← add_le_add_iff_left H, hu']
      exact hu
    have hb : H' < y - H := by
      rw [← add_lt_add_iff_left H, hy']
      exact hy
    rw [← hu', ← hy'] at h
    exact hH' _ ha _ hb ((shift_row hR hH (Or.inl rfl) hab).1 h)

end Transfer


end LogicUnity.CrossRepo.RnSerialCalibration

#print axioms LogicUnity.CrossRepo.RnSerialCalibration.definable
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.shift_iff
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.hardWall_add
