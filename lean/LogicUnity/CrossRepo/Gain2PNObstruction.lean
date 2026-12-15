import LogicUnity.CrossRepo.Gain2PNHereditary
import Mathlib.Tactic.NormNum

/-!
# The full PN carrier does not make every forest argument monotone

The ordinary empty-forest operation is independent of atoms. It is not
monotone on the raw PN carrier with its original all-arguments pointwise
order. This is an obstruction to treating arbitrary raw numeral families
as hereditary arguments; it is not a counterexample to the intended
naturality law on denotable hereditary material.
-/

namespace LogicUnity.CrossRepo.Gain2PNObstruction
open Ordinal
open LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest
open LogicUnity.CrossRepo.Gain2PNUniform

noncomputable local instance : DecidableEq O := Classical.decEq O

noncomputable def low : PN O
  | 0 => fun _ _ => (0 : O)
  | 1 => fun _ _ (x : O) => if x = 0 then (3 : O) else (2 : O)
  | _+2 => fun F => F

noncomputable def high : PN O
  | 0 => fun _ _ => (1 : O)
  | 1 => fun _ _ (x : O) => if x = 0 then (3 : O) else (2 : O)
  | _+2 => fun F => F

theorem low_succ_eq_high (e : ℕ) : low (e+1) = high (e+1) := by
  cases e <;> rfl

theorem low_le_high : (pnBase ordBase).le low high := by
  intro e
  cases e with
  | zero =>
    intro G x
    change (0 : O) ≤ 1
    exact zero_le
  | succ e =>
    rw [← low_succ_eq_high]
    exact Le.refl ordBase (e+1+2) _

theorem forestNil_low (Atm : AtomFam) (G : Fn O 1) (x : O) :
    forestNil Atm ordBase none low 0 G x = (3 : O) := by
  simp [forestNil, low]

theorem forestNil_high (Atm : AtomFam) (G : Fn O 1) (x : O) :
    forestNil Atm ordBase none high 0 G x = (2 : O) := by
  simp [forestNil, high]

/-- The original full pointwise order reverses under the empty-forest operation
on these two raw numeral families, for every choice of atoms. -/
theorem forestNil_not_pointwise_mono (Atm : AtomFam) :
    ¬ (∀ N M : PN O, (pnBase ordBase).le N M →
      (pnBase ordBase).le (forestNil Atm ordBase none N)
        (forestNil Atm ordBase none M)) := by
  intro h
  have bad := h low high low_le_high 0 succF zeroF
  rw [forestNil_low, forestNil_high] at bad
  change (3 : O) ≤ 2 at bad
  have hb : (3 : ℕ) ≤ 2 := by exact_mod_cast bad
  omega

/-- Hence the hereditary calculus whose base contains every raw PN object cannot
assume that its actual empty-forest denotation is HM. -/
theorem forestNil_not_HM (Atm : AtomFam) :
    ¬ HM (pnSupBase ordinalBase) 1 (forestNil Atm ordBase none) := by
  intro h
  apply forestNil_not_pointwise_mono Atm
  intro N M hNM
  exact h.1 N M trivial trivial hNM

theorem sem_nil_forest_not_HM (Atm : AtomFam) (n : ℕ) :
    ¬ HM (pnSupBase ordinalBase) 1 (sem Atm (.nil : Tm .fo) n none O ordBase) :=
  forestNil_not_HM Atm


theorem low_level_one_not_HM : ¬ HM ordinalBase 3 (low 1) := by
  intro h
  have hf := (h.2 (P ordBase 0) (HM_P 0)).2 (fun x => x) (HM_id 0)
  have hz : LeH ordinalBase 0 (0 : O) (1 : O) := zero_le
  have bad := hf.1 (0 : O) (1 : O) trivial trivial hz
  change (if (0 : O) = 0 then (3 : O) else 2) ≤
    (if (1 : O) = 0 then (3 : O) else 2) at bad
  simp only [one_ne_zero, if_false] at bad
  have hb : (3 : ℕ) ≤ 2 := by exact_mod_cast bad
  omega

theorem low_not_good : ¬ Gain2PNHereditary.GoodPN ordinalBase low :=
  fun h => low_level_one_not_HM (h 1)

theorem high_not_good : ¬ Gain2PNHereditary.GoodPN ordinalBase high := by
  intro h
  apply low_level_one_not_HM
  have hh := h 1
  rw [show high 1 = low 1 from (low_succ_eq_high 0).symm] at hh
  exact hh

end LogicUnity.CrossRepo.Gain2PNObstruction
