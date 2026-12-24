import LogicUnity.CrossRepo.PointerCoverMixed
/-! What the word of a move denotes: `amount r d w` with d = 1, r 0 = x. For the page: [0] is x, [0,0] is x·2, [0,1] is x·ω, [0,1,0] is x·ω + x, [0,1,1] is x·ω², [0,1,2] is x·ω^ω. -/
open LogicUnity.CrossRepo.PointerCover.Stack Ordinal Flow
open scoped Ordinal
namespace Amt
theorem nil (r : ℕ → K) (d : ℕ) : amount r d [] = 0 := rfl
/-- a letter that points back to the first letter, after a nonempty word t: ω times the value of t -/
theorem back (r : ℕ → K) (d : ℕ) {t : List ℕ} (h : 0 < t.length) : amount r d (t ++ [d]) = amount r d t * ω := by
  rw [amount, call _ _ h, rep_ord]; rfl
variable (r : ℕ → K)
theorem w0 : amount r 1 [0] = r 0 := by simpa [nil] using amount_atom r [] (show 0 < 1 by decide)
theorem w00 : amount r 1 [0,0] = r 0 * 2 := by
  have := amount_atom r [0] (show 0 < 1 by decide)
  rw [w0] at this; simpa [mul_two, mul_add, ← one_add_one_eq_two] using this
theorem w01 : amount r 1 [0,1] = r 0 * ω := by simpa [w0] using back r 1 (t := [0]) (by decide)
theorem w010 : amount r 1 [0,1,0] = r 0 * ω + r 0 := by
  have := amount_atom r [0,1] (show 0 < 1 by decide)
  rw [w01] at this; simpa using this
theorem w011 : amount r 1 [0,1,1] = r 0 * ω ^ (2:K) := by
  have := back r 1 (t := [0,1]) (by decide)
  rw [w01, mul_assoc] at this; rw [show (2:K) = 1 + 1 from one_add_one_eq_two.symm, opow_add, opow_one]; simpa using this
theorem ones (n : ℕ) : amount r 1 (0 :: List.replicate n 1) = r 0 * ω ^ (n:K) := by
  induction n with
  | zero => simpa using w0 r
  | succ n ih =>
    have := back r 1 (t := 0 :: List.replicate n 1) (by simp)
    rw [ih, mul_assoc, ← opow_succ] at this
    simpa [List.replicate_succ', Nat.cast_succ] using this
theorem w012 : amount r 1 [0,1,2] = r 0 * ω ^ (ω:K) := by
  have e : Script.read 1 [0,1,2] = .loop (.seq (.say 0) .nil) (.loop (.say 1) (.say 0)) := by decide
  have s : (Script.loop (.say 1) (.say 0)).size = (ω:K) := by simp [Script.size]
  rw [amount, Script.out, e, Script.eval, s, Script.eval, up, rep_ord]
  change (rates 1 r 0 + 0) * _ = _
  rw [add_zero, show rates 1 r 0 = r 0 from if_pos (by decide)]
#print axioms w01
#print axioms ones
end Amt
#print axioms Amt.w012
#print axioms Amt.w011
