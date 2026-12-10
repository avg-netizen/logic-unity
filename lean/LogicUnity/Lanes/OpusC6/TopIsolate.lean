import LogicUnity.Lanes.OpusC4.Isolate
import LogicUnity.TrackC.ProofsAlternation
import LogicUnity.Lanes.OpusC4.DeadState

/-!
# LogicUnity.Lanes.OpusC6.TopIsolate

Lane `lanes/opus/C-top`, conjecture LU-C-C5′ (isolating the top intermediate state).

* `isolate_eval_below` — in an upper triangular interpretation, isolating `m` changes no
  entry `(a, b)` with `b < m` of any word.
* `isolate_eval_col`, `isolate_eval_row` — column and row `m` of a nonempty word vanish.
* `top_isolate_weak_iff` — **reduction of (W)**: for the top intermediate state (every state
  above `m` is the last one), isolation keeps weak orientation iff every rule keeps its
  `(a, last)` entry inequality for the rows `a < m`.
* `eval_pair_through` — for a two-letter word and `a ≠ m ≠ b`, the original entry is the
  isolated entry plus the single through-`m` term `x(a,m) · y(m,b)` (no hypotheses).
-/

namespace LogicUnity.Lanes.OpusC6

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC4 Matrix

variable {d : ℕ}

theorem isolate_eval_below (I : MatrixInterp d) (hT : I.IsUpperTriangular) (m : Fin (d + 1))
    (hml : m ≠ Fin.last d) :
    ∀ (w : List Sym) (a b : Fin (d + 1)), b < m →
      (isolate I m hml).eval w a b = I.eval w a b := by
  intro w
  induction w with
  | nil => intro a b _; rfl
  | cons σ w ih =>
    intro a b hb
    simp only [MatrixInterp.eval, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih k b hb, isolate_mat]
    split_ifs with h
    · rcases h with h | h
      · subst h
        rcases lt_or_ge k a with hk | hk
        · rw [hT σ a k hk, zero_mul]
        · rw [I.eval_upper hT w k b (lt_of_lt_of_le hb hk), mul_zero]; ring
      · subst h
        rw [I.eval_upper hT w k b hb, mul_zero]; ring
    · rfl

theorem isolate_eval_col (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d) :
    ∀ (w : List Sym), w ≠ [] → ∀ a, (isolate I m hml).eval w a m = 0 := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons σ w ih =>
    intro _ a
    by_cases hw : w = []
    · subst hw
      simp only [MatrixInterp.eval, Matrix.mul_one]
      exact isolate_col I m hml σ a
    · simp only [MatrixInterp.eval, Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun k _ => by rw [ih hw k, mul_zero])

theorem isolate_eval_row (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d) :
    ∀ (w : List Sym), w ≠ [] → ∀ b, (isolate I m hml).eval w m b = 0 := by
  intro w hw b
  cases w with
  | nil => exact absurd rfl hw
  | cons σ w =>
    simp only [MatrixInterp.eval, Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun k _ => by rw [isolate_mat, if_pos (Or.inl rfl), zero_mul])

theorem Rule.lhs_ne_nil (r : Rule) : r.lhs ≠ [] := by cases r <;> simp [Rule.lhs]
theorem Rule.rhs_ne_nil (r : Rule) : r.rhs ≠ [] := by cases r <;> simp [Rule.rhs]

/-- **Reduction of (W) for the top intermediate state.** Upper triangular, weakly orienting;
`m` is the top intermediate state (every state above it is the last one). Then the isolated
interpretation orients weakly iff, for every rule and every row `a < m`, the `(a, last)`
entry inequality survives isolation. All other entries are either unchanged (`b < m`), zero
on both sides (row or column `m`), or the bottom row. -/
theorem top_isolate_weak_iff (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d) :
    (isolate I m hml).WeaklyOrients ↔
      ∀ (r : Rule) (a : Fin (d + 1)), a < m →
        (isolate I m hml).eval r.rhs a (Fin.last d) ≤
          (isolate I m hml).eval r.lhs a (Fin.last d) := by
  constructor
  · intro h r a _; exact h r a (Fin.last d)
  · intro h r a b
    rcases lt_trichotomy b m with hb | hb | hb
    · rw [isolate_eval_below I hT m hml _ a b hb, isolate_eval_below I hT m hml _ a b hb]
      exact hw r a b
    · subst hb
      rw [isolate_eval_col I _ hml _ (Rule.lhs_ne_nil r),
        isolate_eval_col I _ hml _ (Rule.rhs_ne_nil r)]
    · have hbl := htop b hb
      subst hbl
      rcases lt_trichotomy a m with ha | ha | ha
      · exact h r a ha
      · subst ha
        rw [isolate_eval_row I _ hml _ (Rule.lhs_ne_nil r),
          isolate_eval_row I _ hml _ (Rule.rhs_ne_nil r)]
      · have hal := htop a ha
        subst hal
        rw [MatrixInterp.eval_bottom, MatrixInterp.eval_bottom]

/-- **Two-letter words: one through-`m` term.** For `a ≠ m` and `b ≠ m`, the entry of `x y`
is the isolated entry plus `x(a,m) · y(m,b)`. No triangularity needed. -/
theorem eval_pair_through (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (x y : Sym) (a b : Fin (d + 1)) (ha : a ≠ m) (hb : b ≠ m) :
    I.eval [x, y] a b = (isolate I m hml).eval [x, y] a b + I.mat x a m * I.mat y m b := by
  simp only [MatrixInterp.eval, Matrix.mul_one, Matrix.mul_apply]
  have key : ∀ k, I.mat x a k * I.mat y k b =
      (isolate I m hml).mat x a k * (isolate I m hml).mat y k b +
        (if k = m then I.mat x a m * I.mat y m b else 0) := by
    intro k
    rw [isolate_mat, isolate_mat]
    by_cases hk : k = m
    · subst hk; simp [ha, hb]
    · simp [ha, hb, hk]
  rw [Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The through-`m` part of the `(a, last)` entry of a word: what isolation removes. -/
noncomputable def throughTop (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (w : List Sym) (a : Fin (d + 1)) : ℝ :=
  I.eval w a (Fin.last d) - (isolate I m hml).eval w a (Fin.last d)

/-- **(W) and (S) from the through-`m` comparison.** Upper triangular, weakly orienting, `m`
the top intermediate state. If for every rule and every row `a < m` the lhs loses no more
through `m` than the rhs (`throughTop lhs ≤ throughTop rhs`), then isolating `m` keeps weak
orientation (W) and no `(0, last)` gap shrinks (S). (At `a = 0` the hypothesis is exactly
(S); it is (W) at `(a, last)` with the original slack discarded.) -/
theorem top_WS_of_through (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (m : Fin (d + 1)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (hP : ∀ (r : Rule) (a : Fin (d + 1)), a < m →
      throughTop I m hml r.lhs a ≤ throughTop I m hml r.rhs a) :
    (isolate I m hml).WeaklyOrients ∧
      ∀ r : Rule,
        I.eval r.lhs 0 (Fin.last d) - I.eval r.rhs 0 (Fin.last d) ≤
          (isolate I m hml).eval r.lhs 0 (Fin.last d) -
            (isolate I m hml).eval r.rhs 0 (Fin.last d) := by
  have h0 : (0 : Fin (d + 1)) < m := by
    rcases Fin.eq_zero_or_eq_succ m with h | ⟨k, rfl⟩
    · exact absurd h hm0
    · exact Fin.succ_pos k
  refine ⟨(top_isolate_weak_iff I hT hw m hml htop).2 ?_, ?_⟩
  · intro r a ha
    have h1 := hP r a ha
    have h2 := hw r a (Fin.last d)
    unfold throughTop at h1
    linarith
  · intro r
    have h1 := hP r 0 h0
    unfold throughTop at h1
    linarith

/-- **Dimension 4, top state.** Upper triangular, first entries ≥ 1, weakly orienting. If in
the marker-normalized interpretation the through-state-3 comparison holds for every rule and
every row `a < 3`, no rule is strict. -/
theorem dim4_no_strict_of_top_through (I : MatrixInterp 4) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hP : ∀ (r : Rule) (a : Fin 5), a < 3 →
      throughTop (normMarkers I) 3 (by decide) r.lhs a ≤
        throughTop (normMarkers I) 3 (by decide) r.rhs a) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  have htop : ∀ b : Fin 5, (3 : Fin 5) < b → b = Fin.last 4 := by
    intro b hb; fin_cases b <;> simp_all
  obtain ⟨hW, hS⟩ := top_WS_of_through (normMarkers I) (normMarkers_triangular I hT)
    (normMarkers_weak I hw) 3 (by decide) (by decide) htop hP
  exact dim4_no_strict_of_WS I h00 3 (by decide) (by decide) hW hS

/-- **Exact form of LU-C-C5′ for the top state.** Upper triangular, weakly orienting, `m`
the top intermediate state. Isolating `m` satisfies (W) and (S) iff (i) at row 0 every rule's
lhs loses no more through `m` than its rhs, and (ii) at every row `a < m` the through-`m`
excess of the lhs is covered by the rule's original `(a, last)` slack. -/
theorem top_WS_iff (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d) :
    ((isolate I m hml).WeaklyOrients ∧
      ∀ r : Rule,
        I.eval r.lhs 0 (Fin.last d) - I.eval r.rhs 0 (Fin.last d) ≤
          (isolate I m hml).eval r.lhs 0 (Fin.last d) -
            (isolate I m hml).eval r.rhs 0 (Fin.last d)) ↔
    ((∀ r : Rule, throughTop I m hml r.lhs 0 ≤ throughTop I m hml r.rhs 0) ∧
      ∀ (r : Rule) (a : Fin (d + 1)), a < m →
        throughTop I m hml r.lhs a - throughTop I m hml r.rhs a ≤
          I.eval r.lhs a (Fin.last d) - I.eval r.rhs a (Fin.last d)) := by
  rw [top_isolate_weak_iff I hT hw m hml htop]
  unfold throughTop
  constructor
  · rintro ⟨hW, hS⟩
    exact ⟨fun r => by have := hS r; linarith, fun r a ha => by have := hW r a ha; linarith⟩
  · rintro ⟨h0, hW⟩
    exact ⟨fun r a ha => by have := hW r a ha; linarith, fun r => by have := h0 r; linarith⟩

end LogicUnity.Lanes.OpusC6

#print axioms LogicUnity.Lanes.OpusC6.isolate_eval_below
#print axioms LogicUnity.Lanes.OpusC6.isolate_eval_col
#print axioms LogicUnity.Lanes.OpusC6.isolate_eval_row
#print axioms LogicUnity.Lanes.OpusC6.top_isolate_weak_iff
#print axioms LogicUnity.Lanes.OpusC6.eval_pair_through
#print axioms LogicUnity.Lanes.OpusC6.top_WS_of_through
#print axioms LogicUnity.Lanes.OpusC6.dim4_no_strict_of_top_through
#print axioms LogicUnity.Lanes.OpusC6.top_WS_iff
