import LogicUnity.TrackC.ProofsReal

/-!
# LogicUnity.Lanes.OpusC.Diagonal

Diagonal of an upper triangular weakly orienting interpretation at one state `i`.

* `digit_diag_eqs` — the six digit rules hold with equality on the diagonal:
  `f·1 = 0·t`, `f·2 = 1·f`, `t·0 = 1·t`, `t·1 = 2·f` (the other two are trivial).
  (The four weak inequalities add up to the identity `0 = 0`.)
* `unequal_diag_cases` — if `f_i ≠ t_i` then exactly one of the patterns
  (A) `f_i = 0`, `0_i = 0`, `1_i = 0`  (`t_i > 0`, `2_i` free);
  (B) `t_i = 0`, `1_i = 0`, `2_i = 0`  (`f_i > 0`, `0_i` free);
  (C) `0 < f_i`, `0 < t_i`, `0_i = 1_i = 2_i = 0`.
  holds. In pattern (A) the digit `2` need not vanish (see the report), so the claim
  "`1_i = 2_i = 0`" holds in patterns (B), (C) only.
-/

namespace LogicUnity.Lanes.OpusC

open LogicUnity.TrackC Matrix

variable {d : ℕ}

/-- The diagonal inequality of a two-letter rule `a b → c e` in an upper triangular
interpretation. -/
theorem diag_rule (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (r : Rule) (a b c e : Sym) (hl : r.lhs = [a, b]) (hr : r.rhs = [c, e]) (i : Fin (d + 1)) :
    I.mat c i i * I.mat e i i ≤ I.mat a i i * I.mat b i i := by
  have h := hw r i i
  rw [hl, hr, eval_cons_cons, eval_cons_cons, diag_mul_of_triangular I hT,
    diag_mul_of_triangular I hT] at h
  exact h

/-- **The digit rules are equalities on the diagonal** (upper triangular, any dimension). -/
theorem digit_diag_eqs (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (i : Fin (d + 1)) :
    I.mat .f i i * I.mat .d1 i i = I.mat .d0 i i * I.mat .t i i ∧
    I.mat .f i i * I.mat .d2 i i = I.mat .d1 i i * I.mat .f i i ∧
    I.mat .t i i * I.mat .d0 i i = I.mat .d1 i i * I.mat .t i i ∧
    I.mat .t i i * I.mat .d1 i i = I.mat .d2 i i * I.mat .f i i := by
  have h1 := diag_rule I hT hw .f1 .f .d1 .d0 .t rfl rfl i
  have h2 := diag_rule I hT hw .f2 .f .d2 .d1 .f rfl rfl i
  have h3 := diag_rule I hT hw .t0 .t .d0 .d1 .t rfl rfl i
  have h4 := diag_rule I hT hw .t1 .t .d1 .d2 .f rfl rfl i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The unequal case on the diagonal.** -/
theorem unequal_diag_cases (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hne : I.mat .f i i ≠ I.mat .t i i) :
    (I.mat .f i i = 0 ∧ I.mat .d0 i i = 0 ∧ I.mat .d1 i i = 0) ∨
    (I.mat .t i i = 0 ∧ I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0) ∨
    (0 < I.mat .f i i ∧ 0 < I.mat .t i i ∧
      I.mat .d0 i i = 0 ∧ I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0) := by
  obtain ⟨e1, e2, e3, e4⟩ := digit_diag_eqs I hT hw i
  set f := I.mat .f i i
  set t := I.mat .t i i
  set z := I.mat .d0 i i
  set o := I.mat .d1 i i
  set w := I.mat .d2 i i
  have hf : 0 ≤ f := I.nonneg _ _ _
  have ht : 0 ≤ t := I.nonneg _ _ _
  have hz : 0 ≤ z := I.nonneg _ _ _
  have ho : 0 ≤ o := I.nonneg _ _ _
  have hw2 : 0 ≤ w := I.nonneg _ _ _
  rcases hf.lt_or_eq with hfp | hf0
  · rcases ht.lt_or_eq with htp | ht0
    · -- both positive: f·2 = 1·f gives 2 = 1; t·0 = 1·t gives 0 = 1; f·1 = 0·t gives 1·(f - t) = 0
      right; right
      have hw1 : w = o := by
        have : f * (w - o) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hfp.ne'
        · linarith
      have hz1 : z = o := by
        have : t * (z - o) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h htp.ne'
        · linarith
      have ho0 : o = 0 := by
        have : o * (f - t) = 0 := by rw [hz1] at e1; linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd (by linarith) hne
      exact ⟨hfp, htp, by rw [hz1, ho0], ho0, by rw [hw1, ho0]⟩
    · -- t = 0
      right; left
      have ho0 : o = 0 := by
        have : f * o = 0 := by rw [e1, ← ht0]; ring
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hfp.ne'
        · exact h
      have hw0 : w = 0 := by
        have : f * w = 0 := by rw [e2, ho0]; ring
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hfp.ne'
        · exact h
      exact ⟨ht0.symm, ho0, hw0⟩
  · -- f = 0
    left
    have htp : 0 < t := lt_of_le_of_ne ht (fun h => hne (by rw [← hf0, ← h]))
    have hz0 : z = 0 := by
      have : z * t = 0 := by rw [← e1, ← hf0]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h htp.ne'
    have ho0 : o = 0 := by
      have : o * t = 0 := by rw [← e3, hz0]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h htp.ne'
    exact ⟨hf0.symm, hz0, ho0⟩

end LogicUnity.Lanes.OpusC

#print axioms LogicUnity.Lanes.OpusC.digit_diag_eqs
#print axioms LogicUnity.Lanes.OpusC.unequal_diag_cases
