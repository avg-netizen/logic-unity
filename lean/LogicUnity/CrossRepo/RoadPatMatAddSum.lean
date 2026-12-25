import LogicUnity.CrossRepo.RnAdditiveComponents
import LogicUnity.CrossRepo.RoadPatMatRefl

/-!
# Last terms, leading terms, and the relations between sums

`last y` is the last term of the normal form of `y`: the least nonzero `s` with `d + s = y`. `lead y` is the first one.
For `x < y` the relation `T R 1 x y` says `last x <₁ last x + (y - x)`; `T R 2` adds `last x < last y`; `T R (k+1)` for
`k ≥ 2` adds `last x <ₖ last y` to `T R 2`. If `x = d + s` with `s = last x` and `y = d + v`, then `last x + (y - x) = v` (`T_one_iff`).

* `T_shift` (S): `T R k (d + u) (d + u') ↔ T R k u u'`, for all `d` and `u ≠ 0`.
* `T_between` (I): `T R 1 x z` and `x < y ≤ z` give `T R 1 x y`.
* `lt_lead`: `x + y = y`, `y ≠ 0` give `x < lead y`.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnAdditiveComponents (additive_rowOne_eq_of_zero_or_not_principal)

/-- The last term of the normal form. -/
noncomputable def last (y : Ord) : Ord := sInf {s | s ≠ 0 ∧ ∃ d, d + s = y}

/-- The first term of the normal form. -/
noncomputable def lead (y : Ord) : Ord := ω ^ log ω y

theorem last_spec {y : Ord} (h : y ≠ 0) : last y ≠ 0 ∧ ∃ d, d + last y = y :=
  csInf_mem (s := {s : Ord | s ≠ 0 ∧ ∃ d, d + s = y}) ⟨y, h, 0, zero_add y⟩

theorem last_ne {y : Ord} (h : y ≠ 0) : last y ≠ 0 := (last_spec h).1

theorem last_split {y : Ord} (h : y ≠ 0) : ∃ d, d + last y = y := (last_spec h).2

theorem last_le_tail {s d : Ord} (h : s ≠ 0) : last (d + s) ≤ s :=
  csInf_le' (s := {t : Ord | t ≠ 0 ∧ ∃ e, e + t = d + s}) ⟨h, d, rfl⟩

theorem last_pos {y : Ord} (h : y ≠ 0) : 0 < last y := pos_iff_ne_zero.2 (last_ne h)

theorem last_le {y : Ord} (h : y ≠ 0) : last y ≤ y := by
  have := last_le_tail (d := 0) h; rwa [zero_add] at this

theorem last_principal {y : Ord} (h : y ≠ 0) : IsPrincipal (· + ·) (last y) := by
  obtain ⟨-, d, hd⟩ := last_spec h
  rw [isPrincipal_add_iff_add_lt_ne_self]
  intro x hx z hz e
  have hz0 : z ≠ 0 := by rintro rfl; rw [add_zero] at e; exact hx.ne e
  have := last_le_tail (d := d + x) hz0
  rw [add_assoc, e, hd] at this
  exact this.not_gt hz

theorem last_add {d y : Ord} (h : y ≠ 0) : last (d + y) = last y := by
  have h' : d + y ≠ 0 := fun e => h (by
    have : y ≤ d + y := le_add_self
    exact le_antisymm (e ▸ this) bot_le)
  obtain ⟨-, g, hg⟩ := last_spec h
  obtain ⟨s0, e, he⟩ := last_spec h'
  have l1 : last (d + y) ≤ last y := by
    have := last_le_tail (d := d + g) (last_spec h).1
    rwa [add_assoc, hg] at this
  refine le_antisymm l1 ?_
  rcases le_total d e with hde | hed
  · have e1 : (e - d) + last (d + y) = y := by
      have : d + ((e - d) + last (d + y)) = d + y := by rw [← add_assoc, Ordinal.add_sub_cancel_of_le hde, he]
      exact add_left_cancel this
    have := last_le_tail (d := e - d) s0
    rwa [e1] at this
  · have e1 : last (d + y) = (d - e) + y := by
      have : e + last (d + y) = e + ((d - e) + y) := by rw [← add_assoc, Ordinal.add_sub_cancel_of_le hed, he]
      exact add_left_cancel this
    calc last y ≤ y := last_le h
      _ ≤ (d - e) + y := le_add_self
      _ = _ := e1.symm

theorem last_of_principal {p : Ord} (h : p ≠ 0) (hp : IsPrincipal (· + ·) p) : last p = p := by
  obtain ⟨s0, d, hd⟩ := last_spec h
  refine le_antisymm (last_le h) (not_lt.1 fun hs => ?_)
  have hdp : d ≤ p := by conv_rhs => rw [← hd]
                         exact le_self_add
  rcases hdp.lt_or_eq with h1 | h1
  · exact (hp h1 hs).ne hd
  · rw [h1] at hd
    exact s0 (add_left_cancel (hd.trans (add_zero p).symm))

theorem last_sum (d : Ord) {p : Ord} (h : p ≠ 0) (hp : IsPrincipal (· + ·) p) : last (d + p) = p :=
  (last_add h).trans (last_of_principal h hp)

theorem lead_principal (y : Ord) : IsPrincipal (· + ·) (lead y) := isPrincipal_add_omega0_opow _

theorem lead_pos (y : Ord) : 0 < lead y := opow_pos _ omega0_pos

theorem lead_le {y : Ord} (h : y ≠ 0) : lead y ≤ y := opow_log_le_self ω h

theorem lead_of_principal {p : Ord} (h : p ≠ 0) (hp : IsPrincipal (· + ·) p) : lead p = p := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h0 | ⟨e, he⟩
  · exact absurd h0 h
  · simp only at he
    rw [← he, lead, log_opow one_lt_omega0]

/-- What is absorbed by `y` lies below the first term of `y`. -/
theorem lt_lead {x y : Ord} (h : y ≠ 0) (e : x + y = y) : x < lead y := by
  by_contra hc
  have h1 : lead y + y ≤ y := (add_le_add_left (not_lt.1 hc) y).trans_eq e
  have h2 : ∀ n : ℕ, lead y * n + y ≤ y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, add_assoc]
      exact (add_le_add_right h1 _).trans ih
  have h3 : y < lead y * ω := by
    rw [lead, ← opow_succ]; exact lt_opow_succ_log_self one_lt_omega0 y
  obtain ⟨c, hc, hyc⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 h3
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc
  exact (hyc.trans_le le_self_add).not_ge (h2 n)

/-! ### The relations -/

/-- The order (`k = 0`) and the relations of the rows `1, 2, 3, …`. -/
def T (R : Rows) : ℕ → Ord → Ord → Prop
  | 0, x, y => x < y
  | 1, x, y => x < y ∧ R 1 (last x) (last x + (y - x))
  | 2, x, y => (x < y ∧ R 1 (last x) (last x + (y - x))) ∧ last x < last y
  | k + 3, x, y => ((x < y ∧ R 1 (last x) (last x + (y - x))) ∧ last x < last y) ∧ R (k + 2) (last x) (last y)

variable {R : Rows} {A : ℕ → Prop}

theorem T_zero_def {x y : Ord} : T R 0 x y ↔ x < y := Iff.rfl

theorem T_one_def {x y : Ord} : T R 1 x y ↔ x < y ∧ R 1 (last x) (last x + (y - x)) := Iff.rfl

theorem T_two_def {x y : Ord} : T R 2 x y ↔ T R 1 x y ∧ last x < last y := Iff.rfl

theorem T_three_def {k : ℕ} {x y : Ord} : T R (k + 3) x y ↔ T R 2 x y ∧ R (k + 2) (last x) (last y) := Iff.rfl

theorem T_lt : ∀ {k : ℕ} {x y : Ord}, T R k x y → x < y
  | 0, _, _, h => T_zero_def.1 h
  | 1, _, _, h => (T_one_def.1 h).1
  | 2, _, _, h => (T_one_def.1 (T_two_def.1 h).1).1
  | _ + 3, _, _, h => (T_one_def.1 (T_two_def.1 (T_three_def.1 h).1).1).1

/-- The form of the definition with the common part `d` of the two sums. -/
theorem T_one_iff {d s v : Ord} (h : s ≠ 0) (hs : IsPrincipal (· + ·) s) :
    T R 1 (d + s) (d + v) ↔ s < v ∧ R 1 s v := by
  rw [T_one_def, last_sum d h hs]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := lt_of_add_lt_add_left h1
    rw [Ordinal.add_sub_add_cancel, Ordinal.add_sub_cancel_of_le h1.le] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [Ordinal.add_sub_add_cancel, Ordinal.add_sub_cancel_of_le h1.le]
    exact ⟨(add_lt_add_iff_left d).2 h1, h2⟩

/-- **(S)**: a common part on the left changes nothing. -/
theorem T_shift : ∀ {k : ℕ} {d u u' : Ord}, u ≠ 0 → (T R k (d + u) (d + u') ↔ T R k u u')
  | 0, d, u, u', _ => by rw [T_zero_def, T_zero_def, add_lt_add_iff_left]
  | 1, d, u, u', h => by rw [T_one_def, T_one_def, last_add h, Ordinal.add_sub_add_cancel, add_lt_add_iff_left]
  | 2, d, u, u', h => by
    rw [T_two_def, T_two_def, T_shift (k := 1) h, last_add h]
    refine and_congr_right fun H => ?_
    rw [last_add (bot_le.trans_lt (T_lt H)).ne']
  | k + 3, d, u, u', h => by
    rw [T_three_def, T_three_def, T_shift (k := 2) h, last_add h]
    refine and_congr_right fun H => ?_
    rw [last_add (bot_le.trans_lt (T_lt H)).ne']

/-- **(I)**. -/
theorem T_between (hR : presents A true R) (h1 : A 1) {x y z : Ord} (h : T R 1 x z) (hxy : x < y) (hyz : y ≤ z) :
    T R 1 x y :=
  T_one_def.2 ⟨hxy, rowOne_between hR h1 le_self_add
    (add_le_add_right (Ordinal.sub_le.2 (hyz.trans (Ordinal.le_add_sub z x))) _) (T_one_def.1 h).2⟩

theorem principal_of_row (hR : presents A true R) (h1 : A 1) {x y : Ord} (h : R 1 x y) (hxy : x < y) :
    x ≠ 0 ∧ IsPrincipal (· + ·) x := by
  constructor
  · intro h0; exact hxy.ne' (additive_rowOne_eq_of_zero_or_not_principal hR h1 (.inl h0) h)
  · by_contra h0; exact hxy.ne' (additive_rowOne_eq_of_zero_or_not_principal hR h1 (.inr h0) h)

theorem row_principal (hR : presents A true R) (h1 : A 1) {a b : Ord} (h : a < b) (e : R 1 a b) :
    IsPrincipal (· + ·) a := (principal_of_row hR h1 e h).2

end LogicUnity.CrossRepo.PatMat.Add
