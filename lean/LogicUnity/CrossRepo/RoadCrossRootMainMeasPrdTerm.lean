import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinCopy

/-!
# Taking one of the first letters out

A letter is a point ω^(ω^f), f = κ + g with κ a seed or 0 and g < ω^ω. It is given by the term (κ, g). `fn j`: the j-th letter ω^(ω^j), j < ω.
`cc D`: the letters move down so that the letter number D is not used any more: the finite numbers beyond D go down by 1, and in the infinite exponents the
power ω^D is taken out as in `collapse`. If D itself is not used then
* the order stays (`cc_nlt`), seeds stay seeds (`cc_nil`), and no letter moves up (`cc_le`);
* x^(fn j) = y goes over to cc x^(fn (cl D j)) = cc y, true or false (`cc_mj`), with one exception: j = 0, x and y the letters D - 1 and D + 1.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos W_le)
open LogicUnity.CrossRepo.MainMeasSum (val_append)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val val_lt W_principal W_strict Nm nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasFin (cl co ct ct_nlt ct_nf co_nil ct_mj co_le co_cons dg val_rep Dc cl_inj)

set_option autoImplicit false

universe v

variable {I : Type v}

theorem W0 : W.{0} 0 = 1 := pow_zero _
theorem W1 : W.{0} 1 = ω := pow_one _

/-- **The letter number j.** -/
def fn (j : ℕ) : Nm I := (none, List.replicate j 0)

theorem fn_val (j : ℕ) : val.{0} (fn (I := I) j).2 = j := by
  change val (List.replicate j 0) = _
  rw [val_rep, W0, one_mul]

theorem fn_nf (j : ℕ) : nf (fn (I := I) j) = fn j := (nf_iff _).mpr (List.pairwise_replicate.mpr (.inr le_rfl))

/-- The term is one of these letters. -/
def IsF (t : Nm I) : Prop := t.1 = none ∧ ∀ k ∈ t.2, k = 0

theorem isF_fn (j : ℕ) : IsF (fn (I := I) j) := ⟨rfl, fun _ hk => List.eq_of_mem_replicate hk⟩

theorem IsF.eq {t : Nm I} (H : IsF t) : t = fn t.2.length := Prod.ext H.1 (List.eq_replicate_of_mem H.2)

theorem fn_len (j : ℕ) : (fn (I := I) j).2.length = j := List.length_replicate

theorem fn_inj {i j : ℕ} (e : fn (I := I) i = fn j) : i = j := by rw [← fn_len (I := I) i, e, fn_len]

/-- The other exponents without a seed are infinite. -/
theorem big_val {t : Nm I} (n : nf t = t) (H : ¬ IsF t) (z : t.1 = none) : ω ≤ val.{0} t.2 := by
  have d := (nf_iff t).mp n
  obtain ⟨o, l⟩ := t
  cases l with
  | nil => exact absurd ⟨z, fun _ h => absurd h List.not_mem_nil⟩ H
  | cons a l =>
    have a1 : 1 ≤ a := by
      by_contra c
      refine H ⟨z, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := (List.pairwise_cons.mp d).1 k hk; omega
    rw [← W1]
    exact (W_le a1).trans le_self_add

theorem big_co {t : Nm I} {D N : ℕ} (hD : 1 ≤ D) (n : nf t = t) (H : ¬ IsF t) (z : t.1 = none) : (N : Ordinal.{0}) ≤ val (co D N t.2) := by
  have d := (nf_iff t).mp n
  obtain ⟨o, l⟩ := t
  cases l with
  | nil => exact absurd ⟨z, fun _ h => absurd h List.not_mem_nil⟩ H
  | cons a l =>
    have a1 : 1 ≤ a := by
      by_contra c
      refine H ⟨z, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := (List.pairwise_cons.mp d).1 k hk; omega
    change (N : Ordinal.{0}) ≤ val (co D N (a :: l))
    rw [co_cons, val_append]
    refine le_trans ?_ le_self_add
    unfold dg
    split_ifs with e
    · rw [val_rep]; exact Ordinal.le_mul_right _ (W_pos _)
    · rw [val, val, add_zero]
      refine (natCast_lt_omega0 N).le.trans ?_
      rw [← W1]
      refine W_le ?_
      unfold cl; split_ifs <;> omega

open Classical in
/-- **The new letter.** -/
noncomputable def cc (D N : ℕ) (t : Nm I) : Nm I := if IsF t then fn (cl D t.2.length) else ct D N t

theorem cc_fn (D N j : ℕ) : cc D N (fn (I := I) j) = fn (cl D j) := by rw [cc, if_pos (isF_fn j), fn_len]

theorem cc_not {D N : ℕ} {t : Nm I} (H : ¬ IsF t) : cc D N t = ct D N t := if_neg H

variable [LinearOrder I]

theorem cc_nf {D N : ℕ} (hD : 1 ≤ D) {t : Nm I} (n : nf t = t) : nf (cc D N t) = cc D N t := by
  by_cases H : IsF t
  · rw [cc, if_pos H]; exact fn_nf _
  · rw [cc_not H]; exact ct_nf hD n

theorem cl_lt {D i j : ℕ} (hi : i ≠ D) (hj : j ≠ D) (l : i < j) : cl D i < cl D j := by
  unfold cl; split_ifs <;> omega

theorem cl_le (D j : ℕ) : cl D j ≤ j := by unfold cl; split_ifs <;> omega

theorem cl_pos {D j : ℕ} (hD : 1 ≤ D) (hj : 1 ≤ j) (n : j ≠ D) : 1 ≤ cl D j := by unfold cl; split_ifs <;> omega

omit [LinearOrder I] in
/-- Seeds stay seeds, and other letters do not become seeds. -/
theorem cc_nil {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) {t : Nm I} (ne : t ≠ fn D) : (cc D N t).2 = [] ↔ t.2 = [] := by
  by_cases H : IsF t
  · obtain ⟨j, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    have j0 : j ≠ D := fun e => ne (e ▸ rfl)
    rw [cc_fn]
    change List.replicate _ 0 = [] ↔ List.replicate _ 0 = []
    rw [List.replicate_eq_nil_iff, List.replicate_eq_nil_iff]
    unfold cl; split_ifs <;> omega
  · rw [cc_not H]; exact co_nil hN t.2

/-- Exponentiation by the letter number j ≥ 1 absorbs finite numbers. -/
theorem mj_abs {j : ℕ} (hj : 1 ≤ j) (a : ℕ) : mj j (fn (I := I) a) = mj j (none, []) := by
  refine (mj_iff (nf_idem _)).mpr ⟨rfl, ?_⟩
  change _ = val.{0} (mj j (fn (I := I) a)).2
  have e := ((mj_iff (t := fn (I := I) a) (t' := mj j (fn a)) (nf_idem _)).mp rfl).2
  rw [← e, fn_val, val, zero_add]
  refine ((W_principal j).add_eq_right_of_le ?_ le_rfl).symm
  exact (natCast_lt_omega0 a).trans_le (W1 ▸ W_le hj)

/-- **The order stays.** -/
theorem cc_nlt {D N : ℕ} (hD : 1 ≤ D) {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') (ne : t ≠ fn D) (ne' : t' ≠ fn D)
    (c : t.2.count (D-1) < N) (c1 : t.2.length < N) (l : nlt t t' = true) : nlt (cc D N t) (cc D N t') = true := by
  by_cases H : IsF t <;> by_cases H' : IsF t'
  · obtain ⟨j, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    obtain ⟨j', rfl⟩ : ∃ j, t' = fn j := ⟨_, H'.eq⟩
    rw [cc_fn, cc_fn]
    rw [nlt_iff] at l ⊢
    change val.{0} (fn (I := I) _).2 < val (fn (I := I) _).2 at l
    change val.{0} (fn (I := I) _).2 < val (fn (I := I) _).2
    rw [fn_val, fn_val, Nat.cast_lt] at l ⊢
    exact cl_lt (fun e => ne (e ▸ rfl)) (fun e => ne' (e ▸ rfl)) l
  · obtain ⟨j, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    rw [fn_len] at c1
    rw [cc_fn, cc_not H', nlt_iff]
    obtain ⟨_ | i, l'⟩ := t'
    · change val.{0} (fn (I := I) _).2 < val (co D N l')
      rw [fn_val]
      exact (Nat.cast_lt.mpr ((cl_le D j).trans_lt c1)).trans_le (big_co hD n' H' rfl)
    · trivial
  · obtain ⟨j', rfl⟩ : ∃ j, t' = fn j := ⟨_, H'.eq⟩
    rw [nlt_iff] at l
    obtain ⟨_ | i, l'⟩ := t
    · have l : val.{0} l' < val (fn (I := I) j').2 := l
      rw [fn_val] at l
      exact absurd (l.trans (natCast_lt_omega0 _)) (not_lt.mpr (big_val n H rfl))
    · exact l.elim
  · rw [cc_not H, cc_not H']
    exact ct_nlt hD (by omega) n n' c l

/-- **No letter moves up.** -/
theorem cc_le {D N : ℕ} (hD : 1 ≤ D) (t : Nm I) : nlt t (cc D N t) = false := by
  rw [← Bool.not_eq_true, nlt_iff]
  by_cases H : IsF t
  · obtain ⟨j, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    rw [cc_fn]
    change ¬ val.{0} (fn (I := I) _).2 < val (fn (I := I) _).2
    rw [fn_val, fn_val, Nat.cast_lt, not_lt]
    exact cl_le D j
  · rw [cc_not H]
    obtain ⟨_ | i, l⟩ := t
    · exact not_lt.mpr (co_le hD l)
    · rintro (c | ⟨-, c⟩)
      exacts [lt_irrefl _ c, not_lt.mpr (co_le hD l) c]

theorem fin_absurd {a j b : ℕ} (hj : 1 ≤ j) : (a : Ordinal.{0}) + W j ≠ b := fun e =>
  absurd ((W1 ▸ W_le hj : ω ≤ W j).trans (le_add_self.trans e.le)) (not_le.mpr (natCast_lt_omega0 b))

/-- **Powers stay**, true or false. -/
theorem cc_mj {D N j : ℕ} (hD : 1 ≤ D) (hj : j ≠ D) {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') (ne : t ≠ fn D) (ne' : t' ≠ fn D)
    (c : t.2.length + 1 < N) (c' : t'.2.length + 1 < N) (no : ¬ (j = 0 ∧ t = fn (D-1) ∧ t' = fn (D+1))) :
    t' = mj j t ↔ cc D N t' = mj (cl D j) (cc D N t) := by
  have cn : t.2.count (D-1) + 1 < N := lt_of_le_of_lt (Nat.add_le_add_right List.count_le_length 1) c
  have cn' : t'.2.count (D-1) < N := lt_of_le_of_lt List.count_le_length (by omega)
  have key : t' = mj j t ↔ t'.1 = t.1 ∧ val.{0} t.2 + W j = val t'.2 := mj_iff n'
  have key' : cc D N t' = mj (cl D j) (cc D N t) ↔ (cc D N t').1 = (cc D N t).1 ∧ val.{0} (cc D N t).2 + W (cl D j) = val (cc D N t').2 := mj_iff (cc_nf hD n')
  by_cases H : IsF t <;> by_cases H' : IsF t'
  · obtain ⟨a, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    obtain ⟨b, rfl⟩ : ∃ j, t' = fn j := ⟨_, H'.eq⟩
    have a0 : a ≠ D := fun e => ne (e ▸ rfl)
    have b0 : b ≠ D := fun e => ne' (e ▸ rfl)
    rw [key, key', cc_fn, cc_fn, fn_val, fn_val, fn_val, fn_val]
    refine and_congr (iff_of_true rfl rfl) ?_
    rcases Nat.eq_zero_or_pos j with rfl | j1
    · have z : cl D 0 = 0 := if_pos (by omega)
      rw [z, W0, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj, Nat.cast_inj]
      have no : ¬ (a = D - 1 ∧ b = D + 1) := fun e => no ⟨rfl, by rw [e.1], by rw [e.2]⟩
      unfold cl; split_ifs <;> omega
    · exact iff_of_false (fin_absurd j1) (fin_absurd (cl_pos hD j1 hj))
  · obtain ⟨a, rfl⟩ : ∃ j, t = fn j := ⟨_, H.eq⟩
    rw [fn_len] at c
    rcases Nat.eq_zero_or_pos j with rfl | j1
    · have z : cl D 0 = 0 := if_pos (by omega)
      rw [key, key', cc_fn, fn_val, fn_val, cc_not H', z, W0]
      refine iff_of_false (fun e => ?_) fun e => ?_
      · have := big_val n' H' e.1
        rw [← e.2, ← Nat.cast_one, ← Nat.cast_add] at this
        exact absurd this (not_le.mpr (natCast_lt_omega0 _))
      · have : (N : Ordinal.{0}) ≤ val (co D N t'.2) := big_co hD n' H' e.1
        have e2 : ((cl D a : ℕ) : Ordinal.{0}) + 1 = val (co D N t'.2) := e.2
        rw [← e2, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at this
        have := cl_le D a
        omega
    · rw [cc_fn, cc_not H', mj_abs j1, mj_abs (cl_pos hD j1 hj)]
      exact ct_mj (t := ((none, []) : Nm I)) hD (by omega) hj rfl n' (by simp; omega) cn'
  · obtain ⟨b, rfl⟩ : ∃ j, t' = fn j := ⟨_, H'.eq⟩
    rw [fn_len] at c'
    rw [key, key', cc_fn, fn_val, fn_val, cc_not H]
    refine iff_of_false (fun e => ?_) fun e => ?_
    · exact absurd ((big_val n H e.1.symm).trans (le_self_add.trans e.2.le)) (not_le.mpr (natCast_lt_omega0 _))
    · have := (big_co (N := N) hD n H (Eq.symm e.1)).trans (le_self_add.trans e.2.le)
      rw [Nat.cast_le] at this
      have := cl_le D b
      omega
  · rw [cc_not H, cc_not H']
    exact ct_mj hD (by omega) hj n n' cn cn'

end LogicUnity.CrossRepo.MainMeasPrd
