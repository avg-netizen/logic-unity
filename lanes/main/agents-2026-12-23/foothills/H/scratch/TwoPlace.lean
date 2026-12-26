import LogicUnity.CrossRepo.RoadFoothillsTerms

/-!
# Sets of ordinals closed under sums and the two-place Veblen function

Writing `g` for `0` at every place, levels included, is a map of all nonzero ordinals below `Γ₀`
that keeps order, sums and `(a, x) ↦ veblen a x`. Any `g` will do. So every nonempty set closed
under the two operations contains a copy of all nonzero ordinals below `Γ₀`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTwoPlace

open Ordinal RoadFoothillsTerms

theorem level_lt {e : Ordinal.{0}} (h : ω ^ e < Γ₀) : invVeblen₁ e < ω ^ e := by
  have h1 : invVeblen₁ e ≤ e := invVeblen₁_le e
  have h2 : e ≤ ω ^ e := right_le_opow _ one_lt_omega0
  refine lt_of_le_of_ne (h1.trans h2) fun h3 => ?_
  have h4 : veblen (ω ^ e) 0 ≤ ω ^ e := by
    conv_lhs => rw [← h3]
    conv_rhs => rw [← veblen_invVeblen₁_invVeblen₂ e]
    exact (veblen_right_strictMono _).monotone zero_le
  exact absurd (gamma_zero_le_of_veblen_le h4) (not_le.2 h)

/-! ### The shift -/

open Classical in
/-- Write `g` for every argument `0` of a Veblen function, at every depth. -/
noncomputable def S (g : Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} :=
  if _h : x ≠ 0 ∧ x < Γ₀ then
    veblen (if invVeblen₁ (log ω x) = 0 then g else S g (invVeblen₁ (log ω x)))
        (if invVeblen₂ (log ω x) = 0 then g else S g (invVeblen₂ (log ω x))) *
      (x / ω ^ log ω x) + S g (x % ω ^ log ω x)
  else 0
termination_by x
decreasing_by
  · exact (level_lt ((opow_log_le_self ω _h.1).trans_lt _h.2)).trans_le (opow_log_le_self ω _h.1)
  · exact (invVeblen₂_lt _).trans_le (opow_log_le_self ω _h.1)
  · exact mod_opow_log_lt_self ω _h.1

open Classical in
/-- The new arguments. -/
noncomputable def H (g b : Ordinal.{0}) : Ordinal.{0} := if b = 0 then g else S g b

/-- The new value of `ω ^ e`. -/
noncomputable def A (g e : Ordinal.{0}) : Ordinal.{0} := veblen (H g (invVeblen₁ e)) (H g (invVeblen₂ e))

theorem S_eq (g x : Ordinal.{0}) (hx : x < Γ₀) : S g x = T (A g) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, S, dif_neg (by simp)]
    · have h1 := mod_opow_log_lt_self ω h0
      rw [S, dif_pos ⟨h0, hx⟩, ih _ h1 (h1.trans hx)]
      conv_rhs => unfold T
      rw [CNF.ne_zero h0]
      rfl

theorem S_opow (g e : Ordinal.{0}) (he : ω ^ e < Γ₀) : S g (ω ^ e) = A g e := by
  have h : ω ^ e = ω ^ e * ((1 : ℕ) : Ordinal.{0}) + 0 := by simp
  rw [S_eq _ _ he]
  conv_lhs => rw [h]
  rw [T_form _ Nat.one_pos (opow_pos _ omega0_pos), T_zero]; simp

theorem A_opow (g e : Ordinal.{0}) : ∃ h : Ordinal.{0}, A g e = ω ^ h := by
  obtain ⟨h, hh⟩ := veblen_mem_range_opow (H g (invVeblen₁ e)) (H g (invVeblen₂ e))
  exact ⟨h, hh.symm⟩

theorem A_pos (g e : Ordinal.{0}) : 0 < A g e := veblen_pos

theorem absorb {g a e : Ordinal.{0}} (h : A g a < A g e) (n : ℕ) :
    A g a * n + A g e = A g e := by
  obtain ⟨i, hi⟩ := A_opow g a
  obtain ⟨j, hj⟩ := A_opow g e
  refine finite_mul_absorb (A_pos g a).ne' ?_ n
  rw [hi, hj] at h ⊢
  rw [log_opow one_lt_omega0, log_opow one_lt_omega0]
  exact (opow_lt_opow_iff_right one_lt_omega0).1 h

theorem steep {g : Ordinal.{0}} {E : Set Ordinal.{0}}
    (hh : ∀ a ∈ E, ∀ e ∈ E, a < e → A g a < A g e) : Steep (A g) E ω := by
  refine ⟨fun e _ => A_pos g e, fun a ha e he hae n _ => ?_⟩
  rw [← absorb (hh a ha e he hae) (n + 1)]
  exact le_add_of_nonneg_right zero_le

theorem one_lt_gamma : (1 : Ordinal.{0}) < Γ₀ := by exact_mod_cast natCast_lt_gamma 1

theorem S_one (g : Ordinal.{0}) : S g 1 = veblen g g := by
  have := S_opow g 0 (by rw [opow_zero]; exact one_lt_gamma)
  rw [opow_zero] at this
  rw [this]; simp [A, H]

theorem H_lt_of {g z : Ordinal.{0}} (h : ∀ x < z, S g x < S g z)
    {b : Ordinal.{0}} (hb : b < z) : H g b < H g z := by
  have hz : z ≠ 0 := (lt_of_le_of_lt zero_le hb).ne'
  unfold H
  rw [if_neg hz]
  split_ifs with h0
  · refine (lt_veblen g).trans_le ?_
    rw [← S_one]
    rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hz)).lt_or_eq with h1 | h1
    · exact (h 1 h1).le
    · rw [h1]
  · exact h b hb

theorem le_H {g z : Ordinal.{0}} (h : ∀ x < z, S g x < S g z) : g ≤ H g z := by
  by_cases hz : z = 0
  · simp [H, hz]
  · have := (H_lt_of h (pos_iff_ne_zero.2 hz)).le
    simpa [H] using this

theorem S_lt (g : Ordinal.{0}) (y : Ordinal.{0}) (hy : y < Γ₀) : ∀ x < y, S g x < S g y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro x hxy
    have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hxy).ne'
    have ih' : ∀ z < y, ∀ x < z, S g x < S g z := fun z hz => ih z hz (hz.trans hy)
    set d := log ω y with hd
    have hdy : ω ^ d ≤ y := opow_log_le_self ω hy0
    have hdG : ω ^ d < Γ₀ := hdy.trans_lt hy
    have low : ∀ a e, a < e → e < d → A g a < A g e := by
      intro a e hae hed
      have h1 := (opow_lt_opow_iff_right one_lt_omega0).2 hae
      have h2 := ((opow_lt_opow_iff_right one_lt_omega0).2 hed).trans_le hdy
      rw [← S_opow g a ((h1.trans h2).trans hy), ← S_opow g e (h2.trans hy)]
      exact ih' _ h2 _ h1
    have hz : invVeblen₂ d < y := (invVeblen₂_lt d).trans_le hdy
    have hc : invVeblen₁ d < y := (level_lt hdG).trans_le hdy
    have top : ∀ e < d, A g e < A g d := by
      intro e
      induction e using WellFoundedLT.induction with
      | ind e ihe =>
      intro hed
      have hlt : ω ^ e < ω ^ d := (opow_lt_opow_iff_right one_lt_omega0).2 hed
      have heG : ω ^ e < Γ₀ := hlt.trans hdG
      have h1 : veblen (invVeblen₁ e) (invVeblen₂ e) < veblen (invVeblen₁ d) (invVeblen₂ d) := by
        rw [veblen_invVeblen₁_invVeblen₂, veblen_invVeblen₁_invVeblen₂]; exact hlt
      rcases veblen_lt_veblen_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · unfold A
        rw [h2]
        exact veblen_right_strictMono _ (H_lt_of (ih' _ hz) h3)
      · refine veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨H_lt_of (ih' _ hc) h2, ?_⟩))
        change H g (invVeblen₂ e) < A g d
        rw [veblen_invVeblen₁_invVeblen₂] at h3
        by_cases hb : invVeblen₂ e = 0
        · have h6 : H g (invVeblen₂ e) = g := by simp [H, hb]
          rw [h6]
          exact (lt_veblen g).trans_le ((veblen_left_monotone _ (le_H (ih' _ hc))).trans
            ((veblen_right_strictMono _).monotone (le_H (ih' _ hz))))
        · have h6 : H g (invVeblen₂ e) = T (A g) (invVeblen₂ e) := by
            rw [← S_eq g _ (hz.trans hy |> fun _ => ((invVeblen₂_lt e).trans heG))]; simp [H, hb]
          rw [h6]
          refine T_bound (E := {f | f < e ∨ f = d}) (N := ω) (steep ?_) (Or.inr rfl) _
            (P_all fun f hf => Or.inl ?_) h3
          · rintro a (ha | rfl) f (hf | rfl) haf
            · exact low a f haf (hf.trans hed)
            · exact ihe a ha haf
            · exact absurd (haf.trans (hf.trans hed)) (lt_irrefl _)
            · exact absurd haf (lt_irrefl _)
          · exact hf.trans_lt ((lt_opow_iff_log_lt one_lt_omega0 hb).1 (invVeblen₂_lt e))
      · rw [veblen_invVeblen₁_invVeblen₂] at h3
        have hby : invVeblen₁ e < y := ((level_lt heG).trans hlt).trans_le hdy
        refine veblen_lt_veblen_iff.2 (Or.inr (Or.inr ⟨H_lt_of (ih' _ hby) h2, ?_⟩))
        change A g e < H g (invVeblen₂ d)
        have h5 : invVeblen₂ d ≠ 0 := (lt_of_le_of_lt zero_le h3).ne'
        have h6 : H g (invVeblen₂ d) = S g (invVeblen₂ d) := by simp [H, h5]
        rw [h6, ← S_opow g e heG]
        exact ih' _ hz _ h3
    rw [S_eq g x (hxy.trans hy), S_eq g y hy]
    refine T_lt (E := Set.Iic d) (N := ω) (steep ?_) (P_all fun e he => ?_)
      (P_all fun e he => he) hxy
    · intro a _ e he hae
      rcases (Set.mem_Iic.1 he).lt_or_eq with h | h
      · exact low a e hae h
      · rw [h] at hae ⊢; exact top a hae
    · exact Set.mem_Iic.2 (he.trans (log_mono_right _ hxy.le))

theorem A_lt {g a e : Ordinal.{0}} (h : a < e) (he : ω ^ e < Γ₀) : A g a < A g e := by
  have h1 := (opow_lt_opow_iff_right one_lt_omega0).2 h
  rw [← S_opow g a (h1.trans he), ← S_opow g e he]
  exact S_lt g _ he _ h1

theorem add_lt_gamma {x y : Ordinal.{0}} (hx : x < Γ₀) (hy : y < Γ₀) : x + y < Γ₀ := by
  have h := isPrincipal_add_omega0_opow Γ₀
  have h1 : ω ^ Γ₀ = Γ₀ := by
    have := veblen_gamma_zero 0
    rw [← veblen_zero_apply, ← this]
    exact veblen_veblen_of_lt (gamma_pos) 0
  rw [h1] at h
  exact h hx hy

/-- Sums are kept. -/
theorem S_add (g : Ordinal.{0}) {x y : Ordinal.{0}} (hx : x < Γ₀) (hy : y < Γ₀) (h0 : y ≠ 0) :
    S g (x + y) = S g x + S g y := by
  rw [S_eq g (x + y) (add_lt_gamma hx hy), S_eq g x hx, S_eq g y hy]
  exact T_add (E := Set.univ) (N := ω) h0 (P_all fun e _ => Set.mem_univ e)
    fun a _ ha n => absorb (A_lt ha ((opow_log_le_self ω h0).trans_lt hy)) n

/-- The two-place function is kept, fixed points included. -/
theorem S_veblen (g : Ordinal.{0}) {a x : Ordinal.{0}} (ha : a ≠ 0) (hx : x ≠ 0)
    (hG : veblen a x < Γ₀) : S g (veblen a x) = veblen (S g a) (S g x) := by
  rcases (right_le_veblen a x).lt_or_eq with h | h
  · obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have he' : veblen a x = ω ^ e := he.symm
    obtain ⟨h1, h2⟩ := (veblen_eq_opow_iff h).1 he'
    rw [he', S_opow g e (he' ▸ hG), A, h1, h2, H, if_neg ha, H, if_neg hx]
  · obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have hxe : x = ω ^ e := h.trans he.symm
    have hxG : x < Γ₀ := h ▸ hG
    rw [← h]
    have h1 : a < invVeblen₁ e := by
      by_contra hc
      have h2 : veblen a (veblen (invVeblen₁ e) (invVeblen₂ e)) =
          veblen (invVeblen₁ e) (invVeblen₂ e) := by
        rw [veblen_invVeblen₁_invVeblen₂, ← hxe]; exact h.symm
      have h3 := (veblen_veblen_eq_veblen_iff (not_lt.1 hc)).1 h2
      have h4 := veblen_eq_self_of_le (not_lt.1 hc) h3
      have h5 := invVeblen₂_lt e
      rw [← veblen_invVeblen₁_invVeblen₂, h4] at h5
      exact lt_irrefl _ h5
    have h2 : S g a < H g (invVeblen₁ e) := by
      have h3 : invVeblen₁ e ≠ 0 := (lt_of_le_of_lt zero_le h1).ne'
      rw [H, if_neg h3]
      exact S_lt g _ ((level_lt (hxe ▸ hxG)).trans (hxe ▸ hxG)) _ h1
    rw [hxe, S_opow g e (hxe ▸ hxG), A, veblen_veblen_of_lt h2]

/-- **Every nonempty set of ordinals closed under sums and the two-place function
`(a, x) ↦ veblen a x` contains a copy of all nonzero ordinals below `Γ₀`.** -/
theorem shift (M : Set Ordinal.{0}) (hne : M.Nonempty)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) (hv : ∀ a ∈ M, ∀ x ∈ M, veblen a x ∈ M) :
    ∃ f : Ordinal.{0} → Ordinal.{0}, (∀ x < Γ₀, x ≠ 0 → f x ∈ M) ∧
      (∀ y < Γ₀, ∀ x < y, f x < f y) ∧
      (∀ x < Γ₀, ∀ y < Γ₀, y ≠ 0 → f (x + y) = f x + f y) ∧
      ∀ a x, a ≠ 0 → x ≠ 0 → veblen a x < Γ₀ → f (veblen a x) = veblen (f a) (f x) := by
  obtain ⟨g, hgM⟩ := hne
  have hmul : ∀ a ∈ M, ∀ n : ℕ, a * ((n + 1 : ℕ) : Ordinal.{0}) ∈ M := fun a ha n => by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [cast_succ, mul_add, mul_one]; exact hadd _ ih _ ha
  refine ⟨S g, ?_, S_lt g, fun x hx y hy h0 => S_add g hx hy h0,
    fun a x ha hx hG => S_veblen g ha hx hG⟩
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx h0
    obtain ⟨e, c, r, hc, hr, hxe, he⟩ := form h0
    have hle : ω ^ e ≤ x := by rw [he]; exact opow_log_le_self ω h0
    have hH : ∀ b, b < x → H g b ∈ M := by
      intro b hb
      unfold H
      split_ifs with hb0
      · exact hgM
      · exact ih b hb (hb.trans hx) hb0
    have hA : A g e ∈ M :=
      hv _ (hH _ ((level_lt (hle.trans_lt hx)).trans_le hle)) _
        (hH _ ((invVeblen₂_lt e).trans_le hle))
    obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
    have hrx : r < x := by rw [hxe]; exact rest_lt hc hr
    have hsum := hmul _ hA n
    rw [S_eq g x hx, hxe, T_form _ hc hr, ← S_eq g r (hrx.trans hx)]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [S_eq g 0 (hrx.trans hx), T_zero, add_zero]; exact hsum
    · exact hadd _ hsum _ (ih r hrx (hrx.trans hx) hr0)

end LogicUnity.CrossRepo.RoadFoothillsTwoPlace

#print axioms LogicUnity.CrossRepo.RoadFoothillsTwoPlace.shift
