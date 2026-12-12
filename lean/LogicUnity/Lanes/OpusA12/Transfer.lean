import LogicUnity.Lanes.OpusA12.AddAtom

/-!
# OpusA12 / A-n1: evaluation transfer along the two-level map

All atom cases of N1 assembled through `OpusA3.eval_transfer`: any matrix evaluated at an
assignment of `Valid` codes has the same truth value at level `a` and at level `Q`
(rows `0, 1`).  This is the inner step of the two-level move, with hA, hB open.
-/

namespace LogicUnity.Lanes.OpusA12

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

theorem tmap_eval (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1)
    {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQ : ω ^ Q = Q) (ha : ω ^ a = a) (hQa : Q < a)
    (hV : a < veblen (ω * 2) 0) (hDQ : D ≤ Q)
    (hA : ∀ q ≤ p₀, ∀ ε < D, R 1 (a * ω) (a * ω + (a * q + ε)))
    (hB : ∀ q ≤ p₀, ∀ ε < D, R 1 (Q * ω) (Q * ω + (Q * q + ε)))
    {m : ℕ} {κ : ℕ → Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hκ : ∀ i < m, Valid Q D p₀ (κ i)) :
    ∀ p : Matrix, p.inScope m →
      (p.eval R allowed true (fun i => val a (κ i)) ↔
        p.eval R allowed true (fun i => val Q (κ i))) :=
  eval_transfer
    (fun k i j hi hj => and_congr_right fun hk => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hal k hk) with rfl | rfl
      · rw [hR.1, hR.1]; exact tmap_le_iff hQa hDQ (hκ i hi) (hκ j hj)
      · exact tmap_row_iff hR h1 hQ ha hQa hV hDQ hA hB (hκ i hi) (hκ j hj))
    (fun i j hi hj => tmap_eq_iff hQa hDQ (hκ i hi) (hκ j hj))
    (fun i j hi hj => tmap_le_iff hQa hDQ (hκ i hi) (hκ j hj))
    (fun i j l hi hj hl => tmap_add_iff hQ ha hQa hDQ (hκ i hi) (hκ j hj) (hκ l hl))

end LogicUnity.Lanes.OpusA12

#print axioms LogicUnity.Lanes.OpusA12.tmap_eval
