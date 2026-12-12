import LogicUnity.CrossRepo.SeedTower
import Proofs.III25.DyadicLD

/-!
The dyadic literal table in residue coordinates. The positive labels
of Lineages III25 run from one to the table size, with the last label
represented here by residue zero. The generator column is a full cycle,
so a composition of left translations is determined by its value there.
-/

namespace LogicUnity.CrossRepo.Seed.Literal

open Proofs.III25

variable {n : ℕ}

def row (n i : ℕ) : Fin (2^n) := ⟨i % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

def gen (n : ℕ) := row n 1

def label (a : Fin (2^n)) := if a.val = 0 then 2^n else a.val

theorem label_pos (a : Fin (2^n)) : 0 < label a := by
  unfold label
  split
  · exact Nat.two_pow_pos n
  · omega

theorem label_le (a : Fin (2^n)) : label a ≤ 2^n := by
  unfold label
  split
  · exact le_rfl
  · exact a.isLt.le

theorem label_mod (a : Fin (2^n)) : label a ≡ a.val [MOD 2^n] := by
  unfold label
  split
  · rename_i h
    rw [h]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  · exact Nat.ModEq.refl _

theorem label_dvd {k : ℕ} (hk : k ≤ n) (a : Fin (2^n)) :
    2^k ∣ label a ↔ 2^k ∣ a.val :=
  (label_mod a).dvd_iff (Nat.pow_dvd_pow _ hk)

theorem row_label (a : Fin (2^n)) : row n (label a) = a :=
  Fin.ext (Eq.trans (label_mod a) (Nat.mod_eq_of_lt a.isLt))

theorem label_row {i : ℕ} (hi : 0 < i) (hu : i ≤ 2^n) : label (row n i) = i := by
  unfold label row
  dsimp
  rcases hu.eq_or_lt with eq | lt
  · simp [eq]
  · simp [Nat.mod_eq_of_lt lt, hi.ne']

def app (a b : Fin (2^n)) : Fin (2^n) :=
  row n (value (2^n) (label a) (label b))

theorem label_app (a b : Fin (2^n)) :
    label (app a b) = value (2^n) (label a) (label b) := by
  have h := value_range (label_pos a) (label_le a) (label_pos b) (label_le b)
  exact label_row h.1 h.2.1

theorem ld (a b c : Fin (2^n)) : app a (app b c) = app (app a b) (app a c) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (row n) label from row_label)
  simp only [label_app]
  exact dyadic_left_distrib n (label_pos a) (label_le a) (label_pos b) (label_le b)
    (label_pos c) (label_le c)

theorem successor (a : Fin (2^n)) : app a (gen n) = row n (a.val+1) := by
  have h : label (gen n) = 1 := label_row (by decide) (Nat.two_pow_pos n)
  unfold app
  rw [h]
  have e : row n (label a + 1) = row n (a.val+1) := Fin.ext ((label_mod a).add_right 1)
  rw [← e]
  rcases (label_le a).eq_or_lt with eq | lt
  · rw [eq, (value_source _).top (by decide) (Nat.two_pow_pos n)]
    exact Fin.ext (by simp [row])
  · rw [(value_source _).first (label_pos a) lt]

theorem next (n i : ℕ) : app (row n i) (gen n) = row n (i+1) := by
  rw [successor]
  exact Fin.ext (Nat.mod_add_mod _ _ _)

/-- The positive label lets us take the cyclic predecessor without a
special case for zero. -/
def pred (a : Fin (2^n)) := row n (label a - 1)

theorem pred_gen (a : Fin (2^n)) : app (pred a) (gen n) = a := by
  unfold pred
  rw [next, Nat.sub_add_cancel (label_pos a), row_label]

def comp (a b : Fin (2^n)) := pred (app a (app b (gen n)))

theorem exchange (a b : Fin (2^n)) : comp (app a b) a = comp a b :=
  congrArg pred (ld a b (gen n)).symm

/-- Every row occurs as a positive iterate, even at height zero. -/
theorem gen_induction {P : Fin (2^n) → Prop} (base : P (gen n))
    (step : ∀ x, P x → P (app x (gen n))) (c : Fin (2^n)) : P c := by
  have all (i : ℕ) : P (row n (i+1)) := by
    induction i with
    | zero => exact base
    | succ i ih => rw [← next]; exact step _ ih
  simpa only [Nat.sub_add_cancel (label_pos c), row_label] using all (label c - 1)

/-- Both sides preserve application by LD. The choice of predecessor
makes them agree on the generator. -/
theorem composition (a b c : Fin (2^n)) : app (comp a b) c = app a (app b c) := by
  have base : app (comp a b) (gen n) = app a (app b (gen n)) := pred_gen _
  induction c using gen_induction with
  | base => exact base
  | step x ih =>
    rw [ld (comp a b), ih, base, ld b, ld a (app b x)]

end LogicUnity.CrossRepo.Seed.Literal
