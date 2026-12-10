import LogicUnity.Lanes.OpusA.ReachOmega
import LogicUnity.TrackA.BridgeArc
import Proofs.N27.Presents

/-!
# LogicUnity.Lanes.OpusA.BridgeReflect

Both sides of the single-arc translation of notes A-R36 for the shapes `a·k` and `b`
(`b` indecomposable), with the reflection side now a theorem about the rows defined by
`OriginalProblems.Patterns.presents` — as a **lower bound**.

* `bridge_arc_mul m` (`k = m + 2`): the translated rows `arcTermSucc (replicate m 0)` have
  Qi's rank `φ(k−1, 0)` (application side, from `BridgeArc.bridge_succ`), and every
  realization of `a ≤₁ a·k` in any presenting row system has `φ(k−1, 0) ≤ a`.
* `bridge_arc_principal`: the rows `arcTerm [1]` have rank `φ(ω, 0)`, and every
  realization of `a <₁ b` with `b` additively principal has `φ(ω, 0) ≤ a`.
* `canon_*`: the same lower bounds for the canonical rows `Proofs.N27.canon (· ≤ 1) true`
  (which exist and are unique by N27), so the statements are not vacuous in their
  hypotheses on `R`.

What is not proved: that `φ(k−1, 0)` (resp. `φ(ω,0)`) *realizes* the pattern, i.e.
`R 1 a (a·k)` at `a = φ(k−1, 0)`.  That upper bound is the oracle's (PORAL) and the
literature's (Carlson; Wilken), not a theorem here.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order LogicUnity.TrackA.Raw

theorem shapeOrd_replicate_zero : ∀ n : ℕ, shapeOrd (List.replicate n 0) = n
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, shapeOrd, shapeOrd_replicate_zero n, Nat.cast_zero, opow_zero,
        Nat.cast_succ]
      rw [← Nat.cast_one (R := Ordinal), ← Nat.cast_add, ← Nat.cast_add, add_comm]

theorem not_isSuccLimit_natCast (n : ℕ) : ¬ IsSuccLimit (n : Ordinal.{0}) := fun h =>
  absurd (omega0_le_of_isSuccLimit h) (not_le.2 (natCast_lt_omega0 n))

/-- **Two-sided, finite shapes `a ≤₁ a·k`, `k = m + 2`.** -/
theorem bridge_arc_mul (m : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc (List.replicate m 0))))
        (veblen ((m + 1 : ℕ) : Ordinal.{0}) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a : Ord, 0 < a → R 1 a (a * ((m + 2 : ℕ) : Ord)) →
        veblen ((m + 1 : ℕ) : Ord) 0 ≤ a := by
  refine ⟨?_, fun allowed R hR h1 a ha h => veblen_zero_le_of_reach_mul hR h1 m ha h⟩
  have := bridge_succ (List.replicate m 0)
    (by rw [shapeOrd_replicate_zero]; exact not_isSuccLimit_natCast m)
  rwa [shapeOrd_replicate_zero, ← Nat.cast_one (R := Ordinal), ← Nat.cast_add,
    add_comm 1 m] at this

/-- **Two-sided, `a <₁ b` with `b` additively principal.** -/
theorem bridge_arc_principal :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTerm [1]))) (veblen ω 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a b : Ord, 0 < a → a < b → IsPrincipal (· + ·) b → R 1 a b → veblen ω 0 ≤ a := by
  refine ⟨?_, fun allowed R hR h1 a b ha hab hb h =>
    veblen_omega_le_of_reach_principal hR h1 ha hab hb h⟩
  have := bridge_append_pos [] 0
  simpa [shapeOrd] using this

theorem shapeOrd_omega_add (n : ℕ) :
    shapeOrd ([1] ++ List.replicate n 0) = ω + (n : Ordinal.{0}) := by
  simp [shapeOrd, shapeOrd_replicate_zero]

/-- **Two-sided, shapes `b + a·(m+1)`** (`b` additively principal above `a`). -/
theorem bridge_arc_omega_add (m : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc ([1] ++ List.replicate (m + 1) 0))))
        (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a b : Ord, 0 < a → a < b → IsPrincipal (· + ·) b →
        R 1 a (b + a * ((m + 1 : ℕ) : Ord)) → veblen (ω + ((m + 1 : ℕ) : Ord)) 0 ≤ a := by
  refine ⟨?_, fun allowed R hR h1 a b ha hab hb h =>
    veblen_omega_add_le_of_reach hR h1 (m + 1) ha hab hb h⟩
  have hsucc : ω + ((m + 1 : ℕ) : Ordinal.{0}) = Order.succ (ω + (m : Ordinal.{0})) := by
    rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
  have := bridge_succ ([1] ++ List.replicate (m + 1) 0)
    (by rw [shapeOrd_omega_add, hsucc]; exact Order.not_isSuccLimit_succ _)
  rwa [shapeOrd_omega_add, ← add_assoc, one_add_omega0] at this

/-- The canonical additive rows of order one. -/
noncomputable abbrev canon1 : Rows := Proofs.N27.canon (· ≤ 1) true

theorem canon1_presents : presents (· ≤ 1) true canon1 :=
  Proofs.N27.presents_canon _ _

theorem canon_veblen_zero_le_of_reach_mul (m : ℕ) {a : Ord} (ha : 0 < a)
    (h : canon1 1 a (a * ((m + 2 : ℕ) : Ord))) : veblen ((m + 1 : ℕ) : Ord) 0 ≤ a :=
  veblen_zero_le_of_reach_mul canon1_presents (le_refl 1) m ha h

theorem canon_epsilon_zero_le_of_reach_double {a : Ord} (ha : 0 < a)
    (h : canon1 1 a (a + a)) : veblen 1 0 ≤ a :=
  epsilon_zero_le_of_reach_double canon1_presents (le_refl 1) ha h

theorem canon_veblen_omega_le_of_reach_principal {a b : Ord} (ha : 0 < a) (hab : a < b)
    (hb : IsPrincipal (· + ·) b) (h : canon1 1 a b) : veblen ω 0 ≤ a :=
  veblen_omega_le_of_reach_principal canon1_presents (le_refl 1) ha hab hb h

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.bridge_arc_mul
#print axioms LogicUnity.Lanes.OpusA.bridge_arc_principal
#print axioms LogicUnity.Lanes.OpusA.bridge_arc_omega_add
#print axioms LogicUnity.Lanes.OpusA.canon_veblen_zero_le_of_reach_mul
#print axioms LogicUnity.Lanes.OpusA.canon_epsilon_zero_le_of_reach_double
#print axioms LogicUnity.Lanes.OpusA.canon_veblen_omega_le_of_reach_principal
