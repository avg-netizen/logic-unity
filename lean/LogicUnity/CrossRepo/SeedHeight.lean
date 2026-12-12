import LogicUnity.CrossRepo.SeedLiteral
import LogicUnity.CrossRepo.SeedTower
import Proofs.III25.DyadicProjection
import Mathlib.Data.Nat.Find

/-!
Critical indices of the literal dyadic tables are the dyadic valuations of
their residues, capped at the table exponent. A projected row's period
controls each output valuation threshold.
-/

namespace LogicUnity.CrossRepo.Seed.Literal

open Proofs.III25

variable {n : ℕ}

/-- The residue zero has height `n`. Every live height is an ordinary
dyadic valuation. -/
def height (a : Fin (2^n)) : Fin (n+1) :=
  ⟨Nat.findGreatest (fun j => 2^j ∣ a.val) n, Nat.lt_succ_of_le (Nat.findGreatest_le n)⟩

theorem height_iff_dvd (a : Fin (2^n)) {j : ℕ} (hj : j ≤ n) :
    j ≤ (height a).val ↔ 2^j ∣ a.val := by
  change j ≤ Nat.findGreatest (fun i => 2^i ∣ a.val) n ↔ _
  have d := Nat.findGreatest_spec (P := fun i => 2^i ∣ a.val) (Nat.zero_le n)
    (by simp : 2^0 ∣ a.val)
  exact ⟨fun h => (Nat.pow_dvd_pow 2 h).trans d,
    Nat.le_findGreatest (P := fun i => 2^i ∣ a.val) hj⟩

theorem height_row (a j : ℕ) (hj : j ≤ n) :
    j ≤ (height (row n a)).val ↔ 2^j ∣ a := by
  rw [height_iff_dvd _ hj]
  have e : (row n a).val ≡ a [MOD 2^n] := Nat.mod_mod _ _
  exact e.dvd_iff (Nat.pow_dvd_pow 2 hj)

def rep (i : Fin (n+1)) : Fin (2^n) := row n (2^i.val)

theorem height_rep (i : Fin (n+1)) : height (rep i) = i := by
  apply Fin.ext
  have eq (j : ℕ) (hj : j ≤ n) : j ≤ (height (rep i)).val ↔ j ≤ i.val :=
    (height_row (2^i.val) j hj).trans (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2))
  exact le_antisymm ((eq _ (Nat.le_of_lt_succ (height (rep i)).isLt)).mp le_rfl)
    ((eq _ (Nat.le_of_lt_succ i.isLt)).mpr le_rfl)

/-- At precision `j`, the first hit in the projected row is a power of
two. Its exponent is the exact input threshold for output height `j`. -/
theorem height_app_threshold (a : Fin (2^n)) {j : ℕ} (hj : j ≤ n) :
    ∃ i ≤ j, ∀ b, j ≤ (height (app a b)).val ↔ i ≤ (height b).val := by
  have mp : 0 < (2:ℕ)^j := Nat.two_pow_pos _
  have ap := positiveResidue_pos (2^j) (label a)
  have aN := positiveResidue_le mp (label a)
  obtain ⟨p, hp⟩ := firstHit_any_row ap aN
  have pd := (topColumn_iff_periods_dvd (2^j)).mp (dyadic_top j) _ _ ap aN hp
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp pd
  refine ⟨i, hi, fun b => ?_⟩
  have hbi := hi.trans hj
  rw [height_iff_dvd _ hj, height_iff_dvd _ hbi,
    ← label_dvd hj (app a b), ← label_dvd hbi b, label_app]
  exact projected_hit mp (Nat.pow_dvd_pow 2 hj) (dyadic_top j)
    (label_pos a) (label_le a) (label_pos b) (label_le b) hp

theorem height_app_congr (a : Fin (2^n)) {b c : Fin (2^n)} (h : height b = height c) :
    height (app a b) = height (app a c) := by
  apply Fin.ext
  have eq (j : ℕ) (hj : j ≤ n) :
      j ≤ (height (app a b)).val ↔ j ≤ (height (app a c)).val := by
    obtain ⟨i, _, hi⟩ := height_app_threshold a hj
    rw [hi b, hi c, h]
  exact le_antisymm ((eq _ (Nat.le_of_lt_succ (height (app a b)).isLt)).mp le_rfl)
    ((eq _ (Nat.le_of_lt_succ (height (app a c)).isLt)).mpr le_rfl)

def criticalAction (n : ℕ) : CriticalAction (Fin (2^n)) (Fin (n+1)) where
  app := app
  comp := comp
  crit := height
  rep := rep
  section_eq := height_rep
  descent a b := height_app_congr a (height_rep (height b)).symm
  compose := composition
  exchange := exchange

def criticalCycle (n : ℕ) : CriticalCycle (criticalAction n) n where
  row := row n
  onto a := ⟨label a, row_label a⟩
  period _ _ h := Fin.ext h
  gen := gen n
  next := next n
  height := Fin.val
  valuation := height_row

end LogicUnity.CrossRepo.Seed.Literal
