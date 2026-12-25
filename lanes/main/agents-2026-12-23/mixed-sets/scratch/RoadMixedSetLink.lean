import LogicUnity.CrossRepo.RoadMixedDseClo

/-!
# Mixed sets, part 1: rows that follow from rows

The points are critical names, as numbers. No hypothesis on F.

* **`link`** (the link lemma): let x₀ → x₁ → x₂ hold, and the rows (x₀, x₁, x₂, c, e, e')/3 and (x₀, x₁, x₂, e, n, n')/3, with c < e < e' ≤ n < n' and x₂ < e. Then
  (x₀, x₁, x₂, c, n, n')/3 holds. If k, f, g are words for the three rows, then (g·k)·f does it, except that it may send x₂ below n'; the last point is then raised (`raise_row`).
* **`five`**: the rows (x₀, …, x₅)/3 and (x₃, x₄, x₅, x₆) give (x₀, x₁, x₂, x₄, x₅, x₆)/3.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open Proofs.III25 LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits

set_option autoImplicit false

namespace Dse

/-- A row of three points. -/
theorem row3 {N : ℕ} {w : LTerm} {a b c : ℕ} : Row N w [a, b, c] 1 ↔ sigN N w = a ∧ actN N w a = b ∧ actN N w b = c := by
  constructor
  · rintro ⟨⟨_, s⟩, r⟩; exact ⟨s, r 0 (by simp), r 1 (by simp)⟩
  · rintro ⟨s, p, q⟩
    refine ⟨⟨by simp, s⟩, fun i hi => ?_⟩
    have : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
    interval_cases i <;> assumption
/-- A row of four points. -/
theorem row4 {N : ℕ} {w : LTerm} {a b c d : ℕ} : Row N w [a, b, c, d] 1 ↔ sigN N w = a ∧ actN N w a = b ∧ actN N w b = c ∧ actN N w c = d := by
  constructor
  · rintro ⟨⟨_, s⟩, r⟩; exact ⟨s, r 0 (by simp), r 1 (by simp), r 2 (by simp)⟩
  · rintro ⟨s, p, q, t⟩
    refine ⟨⟨by simp, s⟩, fun i hi => ?_⟩
    have : i < 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
    interval_cases i <;> assumption
/-- A row of six points with step 3. -/
theorem row6 {N : ℕ} {w : LTerm} {a b c d e f : ℕ} :
    Row N w [a, b, c, d, e, f] 3 ↔ sigN N w = a ∧ actN N w a = d ∧ actN N w b = e ∧ actN N w c = f := by
  constructor
  · rintro ⟨⟨_, s⟩, r⟩; exact ⟨s, r 0 (by simp), r 1 (by simp), r 2 (by simp)⟩
  · rintro ⟨s, p, q, t⟩
    refine ⟨⟨by simp, s⟩, fun i hi => ?_⟩
    have : i < 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
    interval_cases i <;> assumption

/-- **The link lemma.** A link that names e, where e names c, may as well name c. -/
theorem link {a b d c e e' n n' : ℕ} (ab : a < b) (bd : b < d) (de : d < e) (ce : c < e) (ee : e < e') (en : e' ≤ n) (nn : n < n')
    (hk : (witness [a, b, d] 1).isSome = true) (hf : (witness [a, b, d, c, e, e'] 3).isSome = true)
    (hg : (witness [a, b, d, e, n, n'] 3).isSome = true) : (witness [a, b, d, c, n, n'] 3).isSome = true := by
  have B : ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ n') → ∀ x ∈ xs, x < n' + 1 := fun h x m => Nat.lt_succ_of_le (h x m)
  obtain ⟨k, hk⟩ := (witness_at (N := n' + 1) (B (by simp; omega)) 1).mp hk
  obtain ⟨f, hf⟩ := (witness_at (N := n' + 1) (B (by simp; omega)) 3).mp hf
  obtain ⟨g, hg⟩ := (witness_at (N := n' + 1) (B (by simp; omega)) 3).mp hg
  obtain ⟨ks, k0, k1⟩ := row3.mp hk
  obtain ⟨fs, f0, f1, f2⟩ := row6.mp hf
  obtain ⟨-, g0, g1, g2⟩ := row6.mp hg
  have ps : sigN (n' + 1) (.dot g k) = e := by rw [sigN_app, ks, g0]
  have p0 : actN (n' + 1) (.dot g k) e = n := by have := actN_app (n' + 1) g k a; rwa [g0, k0, g1] at this
  have p1 : actN (n' + 1) (.dot g k) n = n' := by have := actN_app (n' + 1) g k b; rwa [g1, k1, g2] at this
  have fix : ∀ x < e, actN (n' + 1) (.dot g k) x = x := fun x l => actN_fix (ps.symm ▸ l)
  have lo : n < actN (n' + 1) (.dot g k) e' := by
    have s := step_strict_before_cap (N := n' + 1) (k := e) (a := .dot g k) (by omega)
    rw [p0] at s
    exact s.trans_le (actN_mono _ _ ee)
  have hi : actN (n' + 1) (.dot g k) e' ≤ n' := (actN_mono _ _ en).trans_eq p1
  refine raise_row (s := [a, b, d, c, n]) (y := actN (n' + 1) (.dot g k) e') (by simp) (by simp; omega) (by omega) hi ?_
  refine (witness_at (N := n' + 1) (B (by simp; omega)) 3).mpr ⟨.dot (.dot g k) f, row6.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [sigN_app, fs, fix a (by omega)]
  · have := actN_app (n' + 1) (.dot g k) f a; rwa [fix a (by omega), f0, fix c ce] at this
  · have := actN_app (n' + 1) (.dot g k) f b; rwa [fix b (by omega), f1, p0] at this
  · have := actN_app (n' + 1) (.dot g k) f d; rwa [fix d (by omega), f2] at this

/-- **Another row for the fifth place.** -/
theorem five {a b d x y z t : ℕ} (ab : a < b) (bd : b < d) (dx : d < x) (xy : x < y) (yz : y < z) (zt : z < t)
    (hk : (witness [a, b, d, x, y, z] 3).isSome = true) (hh : (witness [x, y, z, t] 1).isSome = true) :
    (witness [a, b, d, y, z, t] 3).isSome = true := by
  have B : ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ t) → ∀ x ∈ xs, x < t + 1 := fun h x m => Nat.lt_succ_of_le (h x m)
  obtain ⟨k, hk⟩ := (witness_at (N := t + 1) (B (by simp; omega)) 3).mp hk
  obtain ⟨h, hh⟩ := (witness_at (N := t + 1) (B (by simp; omega)) 1).mp hh
  obtain ⟨ks, k0, k1, k2⟩ := row6.mp hk
  obtain ⟨hs, h0, h1, h2⟩ := row4.mp hh
  have fix : ∀ u < x, actN (t + 1) h u = u := fun u l => actN_fix (hs.symm ▸ l)
  refine (witness_at (N := t + 1) (B (by simp; omega)) 3).mpr ⟨.dot h k, row6.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [sigN_app, ks, fix a (by omega)]
  · have := actN_app (t + 1) h k a; rwa [fix a (by omega), k0, h0] at this
  · have := actN_app (t + 1) h k b; rwa [fix b (by omega), k1, h1] at this
  · have := actN_app (t + 1) h k d; rwa [fix d (by omega), k2, h2] at this

end Dse
end LogicUnity.CrossRepo.MainBench
