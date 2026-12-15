import LogicUnity.CrossRepo.VeblenLink

/-! # Blocks of copy markers over a finitary Veblen base

A forest operator `g` *sits over* an epsilon base `Φ` (`Base Φ g`) if either `g`
calibrates a base `f` with `f = Φ` or `deriv f = Φ`, or `g` steps in the range of `Φ`
(`NextRange Φ g`). The three cases are exactly what a block of copy markers leaves
behind:

* `block`: `α ≠ 0` iterations of the stem `B (e+1)` over an operator sitting over `Φ`
  sit over `Sec (e+1) Φ α` (calibrated at successor `α`, stepping at limit `α`);
* `unitB`: one more `B (e+1)` over an operator sitting over `Φ` returns, at `x`, the
  least value of `Sec e Φ (ω^ω^x)` above `x`;
* `secV`: a section of a finitary Veblen base that still has enough zero coordinates is
  the finitary Veblen function with one more coordinate filled.

No threshold enters: base change (`Sec_deriv`, and `veblenWith_rebase` at arity 0)
absorbs the difference between `f` and `deriv f`. -/
namespace LogicUnity.CrossRepo.VeblenLink

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.CrossRepo.FiniteArityVeblen
open LogicUnity.Lanes.AstraA5 (NextRange not_limit_succ calibrate_next)
open LogicUnity.Lanes.AstraA3 (iter_zero iter_succ iter_one iter_add)
open LogicUnity.TrackA (Hier Delta lt_Hier)
open LogicUnity.CrossRepo.FiniteArityVeblenSurj (lead_eq)

/-- How a forest operator sits over an epsilon base. -/
def Base (Φ g : Op) : Prop :=
  (∃ f, Calibrates f g ∧ EpsilonBase f ∧ (f = Φ ∨ deriv f = Φ)) ∨ NextRange Φ g

theorem Base.exp {Φ g : Op} (h : Base Φ g) : Exp g := by
  rcases h with ⟨f, c, -⟩ | h
  · exact c.expansive
  · exact fun s => (h s).1.1

theorem epsilonBase_Sec {Φ : Op} (hΦ : EpsilonBase Φ) (m : ℕ) (a : O) :
    EpsilonBase (Sec m Φ a) := by
  have s := sec_props m hΦ.normal hΦ.positive a
  refine ⟨s.1, s.2.1, fun z hz => hΦ.epsilon z ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rwa [sec_zero m hΦ.normal hΦ.positive] at hz
  · have := s.2.2.1 (pos_iff_ne_zero.2 ha) z
    rwa [hz] at this

theorem epsilonBase_F : EpsilonBase (fun x : O => ω ^ x) :=
  ⟨(calibrates 0).normal, (calibrates 0).positive, (calibrates 0).epsilon⟩

theorem base_action : Base (fun x : O => ω ^ x) (action 0) :=
  Or.inl ⟨_, calibrates 0, epsilonBase_F, Or.inl rfl⟩

/-- Replace a stepping operator by its calibrated marker: the copy stems cannot tell. -/
theorem base_cal {Φ g : Op} (hΦ : EpsilonBase Φ) (h : Base Φ g) :
    ∃ f g', Calibrates f g' ∧ EpsilonBase f ∧ (f = Φ ∨ deriv f = Φ) ∧
      (∀ e, B (e+1) g = B (e+1) g') ∧ (∀ e α, α ≠ 0 → it (B (e+1)) α g = it (B (e+1)) α g') := by
  rcases h with ⟨f, c, hf, e⟩ | h
  · exact ⟨f, g, c, hf, e, fun _ => rfl, fun _ _ _ => rfl⟩
  · have hg : Exp g := Base.exp (Or.inr h)
    have c := calibrate_next hΦ.normal hΦ.positive hΦ.epsilon h
    have hd : ∀ e, B (e+1) g = B (e+1) (Delta g) := fun e => ((good_all e).delta hg).symm
    refine ⟨Φ, Delta g, c, hΦ, Or.inl rfl, hd, fun e α hα => ?_⟩
    have one : (1 : O) ≤ α := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hα)
    rw [← Ordinal.add_sub_cancel_of_le one, ← iter_add (raises_B (e+1)) hg,
      ← iter_add (raises_B (e+1)) c.expansive, iter_one, iter_one, hd e]

theorem sec_base {f Φ : Op} (hf : EpsilonBase f) (e : f = Φ ∨ deriv f = Φ) (d : ℕ) {a : O}
    (ha : a ≠ 0) : Sec (d+1) f a = Sec (d+1) Φ a := by
  rcases e with rfl | rfl
  · rfl
  · exact (Sec_deriv d hf ha).symm

/-- **A block of `α ≠ 0` copy markers of depth `e+1`.** -/
theorem block {Φ g : Op} (hΦ : EpsilonBase Φ) (h : Base Φ g) (e : ℕ) {α : O} (hα : α ≠ 0) :
    Base (Sec (e+1) Φ α) (it (B (e+1)) α g) := by
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal hΦ h
  rw [hit e α hα]
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hl
  · exact (hα rfl).elim
  · rw [Order.succ_eq_add_one]
    refine Or.inl ⟨Lv (Sd e) f (β+1), ?_, epsilonBase_Lv e hf _, Or.inr ?_⟩
    · have cal := (calibrationG (good_all e) c (β+1)).1
      have w : wrkG (B (e+1)) g' (β+1) = it (B (e+1)) (β+1) g' := by
        unfold wrkG; rw [if_neg (not_limit_succ β)]
      rwa [w] at cal
    · rw [deriv_Lv_succ e hf β, ← Sec_eq_rh hf.normal hf.positive,
        sec_base hf ef e (by simp)]
  · have H := it_B_limit e c hl
    rw [sec_base hf ef e hl.ne_bot] at H
    exact Or.inr H

/-- At a limit number of iterations the block steps in the range of the new section. -/
theorem block_limit {Φ g : Op} (hΦ : EpsilonBase Φ) (h : Base Φ g) (e : ℕ) {α : O}
    (hl : IsSuccLimit α) : NextRange (Sec (e+1) Φ α) (it (B (e+1)) α g) := by
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal hΦ h
  rw [hit e α hl.ne_bot]
  have H := it_B_limit e c hl
  rwa [sec_base hf ef e hl.ne_bot] at H

/-- Every finitary Veblen function over an epsilon base is an epsilon base. -/
theorem epsilonBase_V : ∀ (L : List O) {f : Op}, EpsilonBase f → EpsilonBase (V f L)
  | [], _, hf => hf
  | a :: L, f, hf => by
    rw [V_cons]; exact epsilonBase_V L (epsilonBase_Sec hf _ a)

/-- **One more copy stem, read at a unit.** -/
theorem unitB {Φ g : Op} (hΦ : EpsilonBase Φ) (h : Base Φ g) (e : ℕ) (x : O) :
    IsLeast {z | x < z ∧ z ∈ Set.range (Sec e Φ (ω ^ ω ^ x))} (B (e+1) g x) := by
  obtain ⟨f, g', c, hf, ef, hB, -⟩ := base_cal hΦ h
  rw [hB e]
  have H := B_next_Sec c x e
  have big : ω ≤ ω ^ ω ^ x := by
    have := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
    rwa [opow_one] at this
  have ne : (ω ^ ω ^ x : O) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have eq : Sec e f (ω ^ ω ^ x) = Sec e Φ (ω ^ ω ^ x) := by
    cases e with
    | zero =>
      rcases ef with rfl | rfl
      · rfl
      · simp only [sec_zero_len]
        rw [← veblenWith_one hf.normal, veblenWith_rebase hf.normal, one_add_of_omega0_le big]
    | succ k => exact sec_base hf ef k ne
  rwa [eq] at H

/-- Filling one more coordinate of a finitary Veblen base. -/
theorem secV (P : List O) {r e : ℕ} (hr : e + 1 ≤ r) (α : O) :
    Sec e (V (fun x : O => ω ^ x) (P ++ List.replicate r 0)) α =
      V (fun x : O => ω ^ x) (P ++ List.replicate (r - (e+1)) 0 ++ α :: List.replicate e 0) := by
  have hF := epsilonBase_F
  set Q := P ++ List.replicate (r - (e+1)) 0
  have w := W_props hF.normal hF.positive Q (e+1)
  have split : P ++ List.replicate r 0 = Q ++ List.replicate (e+1) 0 := by
    rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
  rw [split, V_append, V_append, List.length_replicate, V_zeros w.1 w.2,
    show (α :: List.replicate e 0).length = e + 1 by simp, lead_eq w.1 w.2]

end LogicUnity.CrossRepo.VeblenLink

#print axioms LogicUnity.CrossRepo.VeblenLink.base_cal
#print axioms LogicUnity.CrossRepo.VeblenLink.block
#print axioms LogicUnity.CrossRepo.VeblenLink.unitB
#print axioms LogicUnity.CrossRepo.VeblenLink.block_limit
#print axioms LogicUnity.CrossRepo.VeblenLink.epsilonBase_V
#print axioms LogicUnity.CrossRepo.VeblenLink.secV
