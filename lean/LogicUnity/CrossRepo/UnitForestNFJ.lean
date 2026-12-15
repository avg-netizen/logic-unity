import LogicUnity.TrackA.Phi20Limit

/-!
# LogicUnity.CrossRepo.UnitForestNFJ

Closed form of the iteration hierarchy `J` at an arbitrary base (Gemini memo
2026-12-15, §2, checked by hand and formalized here).

* `J 0 a = a + ω ^ a` (definition, `J_zero`);
* `J 1 a = ε_ ζ`, where `ζ` is least with `a < ε_ ζ` (`J_one_eq_eps_of_least`);
* `J l a = J l (J 1 a)` for `2 ≤ l` (`J_eq_J_one_of_two_le`);
* `J (1 + β) a = ε_ (ζ + ω ^ β)` for `1 ≤ β` (`J_one_add_eq_of_least`).

`nextEps a` is the least such `ζ` (`lt_eps_iff_nextEps_le`).
-/

namespace LogicUnity.CrossRepo.UnitForestNF

open Ordinal Order
open LogicUnity.TrackA

/-- The least index `ζ` with `a < ε_ ζ`. -/
noncomputable def nextEps (a : Ordinal.{0}) : Ordinal.{0} := sInf {ζ | a < ε_ ζ}

theorem lt_eps_self_succ (a : Ordinal.{0}) : a < ε_ (a + 1) :=
  lt_of_lt_of_le (lt_add_one a) (right_le_veblen 1 (a + 1))

theorem lt_eps_iff_nextEps_le (a ζ : Ordinal.{0}) : a < ε_ ζ ↔ nextEps a ≤ ζ := by
  have hne : ({ζ | a < ε_ ζ} : Set Ordinal.{0}).Nonempty := ⟨a + 1, lt_eps_self_succ a⟩
  constructor
  · intro h; exact csInf_le' h
  · intro h
    have hmem : a < ε_ (nextEps a) := csInf_mem hne
    exact lt_of_lt_of_le hmem (eps_mono h)

/-- An ordinal fixed by `ω ^ ·` is an epsilon number. -/
theorem exists_eps_of_opow_eq {s : Ordinal.{0}} (h : ω ^ s = s) : ∃ η, ε_ η = s := by
  have hmem : s ∈ Set.range (veblen 1) := (mem_range_veblen one_ne_zero).2 (fun b hb => by
    have hb0 : b = 0 := Order.lt_one_iff.1 hb
    subst hb0
    rw [veblen_zero_apply]; exact h)
  exact hmem

theorem g_iter_lt_of_lt_eps {a ζ : Ordinal.{0}} (h : a < ε_ ζ) :
    ∀ n : ℕ, (J 0)^[n] a < ε_ ζ
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', J_zero]
    exact add_opow_lt_eps (g_iter_lt_of_lt_eps h n)

/-- **`J 1` passes to the next epsilon number** above an arbitrary base. -/
theorem J_one_eq_eps_of_least {a ζ : Ordinal.{0}} (h : ∀ η, a < ε_ η ↔ ζ ≤ η) :
    J 1 a = ε_ ζ := by
  rw [J_one]
  set S := ⨆ n : ℕ, (J 0)^[n] a with hS
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (g_iter_lt_of_lt_eps ((h ζ).2 le_rfl) n).le
  · have hfix : ω ^ S ≤ S := by
      rw [hS, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      have h1 : ω ^ (J 0)^[n] a ≤ (J 0)^[n + 1] a := by
        rw [Function.iterate_succ_apply', J_zero]; exact le_add_self
      exact h1.trans (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] a) (n + 1))
    have hfix' : ω ^ S = S := le_antisymm hfix (right_le_opow S one_lt_omega0)
    obtain ⟨η, hη⟩ := exists_eps_of_opow_eq hfix'
    have haS : a < S := by
      have h1 : a < (J 0)^[1] a := by simpa using lt_J 0 a
      exact lt_of_lt_of_le h1 (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] a) 1)
    rw [← hη] at haS ⊢
    exact eps_mono ((h η).1 haS)

theorem J_one_eq_eps_nextEps (a : Ordinal.{0}) : J 1 a = ε_ (nextEps a) :=
  J_one_eq_eps_of_least fun η => lt_eps_iff_nextEps_le a η

/-- From index 2 on, `J l a` does not see the difference between `a` and `J 1 a`. -/
theorem J_eq_J_one_of_two_le (a : Ordinal.{0}) :
    ∀ l : Ordinal.{0}, 2 ≤ l → J l a = J l (J 1 a) := by
  intro l
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro h
    exact absurd h (not_le.2 (by norm_num))
  | add_one l ih =>
    intro h
    rw [J_add_one, J_add_one]
    have h1 : 1 ≤ l := by
      have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
      rw [h2] at h
      exact Order.lt_add_one_iff.1 (lt_of_lt_of_le (lt_add_one 1) h)
    rcases h1.lt_or_eq with h1 | h1
    · have h2 : (2 : Ordinal.{0}) ≤ l := by
        have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
        rw [h2]; exact Order.add_one_le_of_lt h1
      have e := ih h2
      have key : ∀ n : ℕ, (J l)^[n + 1] a = (J l)^[n + 1] (J 1 a) := fun n => by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          exact (lt_J 1 a).le.trans (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] (J 1 a)) 0)
        | succ n => rw [key n]; exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] (J 1 a)) (n + 1)
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          have : J 1 a ≤ (J l)^[1] a := by
            rw [Function.iterate_one, e]; exact (lt_J l _).le
          exact this.trans (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) 1)
        | succ n => rw [← key n]; exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) (n + 1)
    · subst h1
      have key : ∀ n : ℕ, (J 1)^[n] (J 1 a) = (J 1)^[n + 1] a := fun n => by
        rw [Function.iterate_succ_apply]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] (J 1 a)) n)
        rw [key n]
        exact J_iter_mono 1 a (Nat.le_succ n)
      · apply Ordinal.iSup_le
        intro n
        rw [key n]
        exact Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] a) (n + 1)
  | limit l hl ih =>
    intro _
    have h2l : (2 : Ordinal.{0}) < l := lt_of_lt_of_le two_lt_omega (omega0_le_of_isSuccLimit hl)
    rw [J_limit hl, J_limit hl]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      rcases le_or_gt 2 μ.1 with h | h
      · rw [ih μ.1 μ.2 h]
        exact Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 (J 1 a)) μ
      · calc J μ.1 a ≤ J 2 a := J_mono a h.le
          _ = J 2 (J 1 a) := ih 2 h2l le_rfl
          _ ≤ _ := Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 (J 1 a)) ⟨2, h2l⟩
    · apply Ordinal.iSup_le
      intro μ
      rcases le_or_gt 2 μ.1 with h | h
      · rw [← ih μ.1 μ.2 h]
        exact Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 a) μ
      · calc J μ.1 (J 1 a) ≤ J 2 (J 1 a) := J_mono _ h.le
          _ = J 2 a := (ih 2 h2l le_rfl).symm
          _ ≤ _ := Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 a) ⟨2, h2l⟩

/-- **Closed form of `J` for indices `1 + β`, `β ≥ 1`**, at an arbitrary base. -/
theorem J_one_add_eq_of_least {a ζ β : Ordinal.{0}} (h : ∀ η, a < ε_ η ↔ ζ ≤ η)
    (hβ : 1 ≤ β) : J (1 + β) a = ε_ (ζ + ω ^ β) := by
  have h2 : (2 : Ordinal.{0}) ≤ 1 + β := by
    have : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
    rw [this]; exact add_le_add_right hβ 1
  rw [J_eq_J_one_of_two_le a _ h2, J_one_eq_eps_of_least h, J_eps]

/-- The three-case closed form of the memo (Theorem 2.3), with `nextEps`. -/
theorem J_closed_form (a : Ordinal.{0}) :
    J 0 a = a + ω ^ a ∧ J 1 a = ε_ (nextEps a) ∧
      ∀ β : Ordinal.{0}, 1 ≤ β → J (1 + β) a = ε_ (nextEps a + ω ^ β) :=
  ⟨J_zero a, J_one_eq_eps_nextEps a,
    fun _ hβ => J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le a η) hβ⟩

end LogicUnity.CrossRepo.UnitForestNF

#print axioms LogicUnity.CrossRepo.UnitForestNF.J_closed_form
