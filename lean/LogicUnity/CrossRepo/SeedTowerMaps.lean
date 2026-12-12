import LogicUnity.CrossRepo.SeedHeight
import LogicUnity.CrossRepo.SeedFactor

/-! The literal dyadic critical actions form a tower under residue
projection on rows and truncation on critical indices. -/

namespace LogicUnity.CrossRepo.Seed.Literal

open Proofs.III25

variable {n k l : ℕ}

def project (k : ℕ) {n : ℕ} (a : Fin (2^n)) : Fin (2^k) := row k a.val

def truncate (k : ℕ) {n : ℕ} (x : Fin (n+1)) : Fin (k+1) :=
  ⟨min k x.val, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem project_self (a : Fin (2^n)) : project n a = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem project_row (hk : k ≤ n) (i : ℕ) : project k (row n i) = row k i :=
  Fin.ext (Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 hk))

theorem project_gen (hk : k ≤ n) : project k (gen n) = gen k := project_row hk 1

theorem project_project (hl : l ≤ k) (a : Fin (2^n)) :
    project l (project k a) = project l a := project_row hl a.val

theorem truncate_self (x : Fin (n+1)) : truncate n x = x :=
  Fin.ext (min_eq_right (Nat.le_of_lt_succ x.isLt))

theorem truncate_truncate (hl : l ≤ k) (x : Fin (n+1)) :
    truncate l (truncate k x) = truncate l x := by
  apply Fin.ext
  change min l (min k x.val) = min l x.val
  rw [← min_assoc, min_eq_left hl]

private theorem label_project (hk : k ≤ n) (a : Fin (2^n)) :
    label (project k a) = PositiveResidue (2^k) (label a) := by
  have h : PositiveResidue (2^k) (label a) ≡ label a [MOD 2^k] := by
    unfold PositiveResidue Nat.ModEq
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (label_pos a)]
  have e : row k (PositiveResidue (2^k) (label a)) = project k a :=
    Fin.ext (h.trans ((label_mod a).of_dvd (Nat.pow_dvd_pow 2 hk)))
  rw [← e]
  exact label_row (positiveResidue_pos _ _) (positiveResidue_le (Nat.two_pow_pos _) _)

theorem project_app (hk : k ≤ n) (a b : Fin (2^n)) :
    project k (app a b) = app (project k a) (project k b) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (row k) label from row_label)
  rw [label_project hk, label_app, label_app, label_project hk, label_project hk]
  exact dyadic_projection k (Nat.pow_dvd_pow 2 hk) _ _ (label_pos a) (label_le a)
    (label_pos b) (label_le b)

theorem project_comp (hk : k ≤ n) (a b : Fin (2^n)) :
    project k (comp a b) = comp (project k a) (project k b) := by
  have e : app (project k (comp a b)) (gen k) =
      app (comp (project k a) (project k b)) (gen k) := by
    rw [← project_gen hk, ← project_app hk, composition, project_app hk,
      project_app hk, project_gen hk, composition]
  rw [successor, successor] at e
  have h := Nat.ModEq.add_right_cancel' 1 (n := 2^k) (congrArg Fin.val e)
  exact Fin.ext ((Nat.mod_eq_of_lt (project k _).isLt).symm.trans
    (h.trans (Nat.mod_eq_of_lt (comp _ _).isLt)))

theorem truncate_height (hk : k ≤ n) (a : Fin (2^n)) :
    truncate k (height a) = height (project k a) := by
  apply Fin.ext
  have eq (j : ℕ) (hj : j ≤ k) :
      j ≤ (truncate k (height a)).val ↔ j ≤ (height (project k a)).val := by
    change j ≤ min k (height a).val ↔ j ≤ (height (row k a.val)).val
    rw [le_min_iff, and_iff_right hj, height_iff_dvd _ (hj.trans hk), height_row _ _ hj]
  exact le_antisymm ((eq _ (Nat.le_of_lt_succ (truncate k (height a)).isLt)).mp le_rfl)
    ((eq _ (Nat.le_of_lt_succ (height (project k a)).isLt)).mpr le_rfl)

theorem project_rep (hk : k ≤ n) (x : Fin (n+1)) :
    project k (rep x) = rep (truncate k x) := by
  change project k (row n (2^x.val)) = row k (2^min k x.val)
  rw [project_row hk]
  rcases le_total x.val k with h | h
  · rw [min_eq_right h]
  · apply Fin.ext
    change 2^x.val % 2^k = 2^min k x.val % 2^k
    rw [min_eq_left h, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h), Nat.mod_self]

theorem truncate_act (hk : k ≤ n) (a : Fin (2^n)) (x : Fin (n+1)) :
    truncate k ((criticalAction n).act a x) =
      (criticalAction k).act (project k a) (truncate k x) := by
  change truncate k (height (app a (rep x))) = height (app (project k a) (rep (truncate k x)))
  rw [truncate_height hk, project_app hk, project_rep hk]

theorem cycle_project_eq (hk : k ≤ n) (a : Fin (2^n)) :
    (criticalCycle n).project k a = project k a := by
  have e : (criticalCycle n).row a.val = a := project_self a
  apply Fin.ext
  change ((criticalCycle n).project k a).val = a.val % 2^k
  simpa only [e] using (criticalCycle n).project_row hk a.val

/-- The abstract stable factor gives the same action as the smaller
literal table, including its representatives. -/
theorem factor_eq (hk : k ≤ n) (s : (criticalCycle n).Stable k) :
    (criticalCycle n).factor hk s = criticalAction k := by
  have lift (a : Fin (2^k)) : project k (row n a.val) = a :=
    (project_row hk _).trans (project_self a)
  unfold CriticalCycle.factor criticalAction
  rw [CriticalAction.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a b
    change (criticalCycle n).project k (app (row n a.val) (row n b.val)) = app a b
    rw [cycle_project_eq hk, project_app hk, lift, lift]
  · funext a b
    change (criticalCycle n).project k (comp (row n a.val) (row n b.val)) = comp a b
    rw [cycle_project_eq hk, project_comp hk, lift, lift]
  · funext a
    change truncate k (height (row n a.val)) = height a
    rw [truncate_height hk, lift]
  · funext x
    change (criticalCycle n).project k (row n (2^x.val)) = row k (2^x.val)
    rw [cycle_project_eq hk, project_row hk]

end LogicUnity.CrossRepo.Seed.Literal
