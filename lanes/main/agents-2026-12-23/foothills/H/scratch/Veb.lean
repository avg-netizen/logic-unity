import LogicUnity.CrossRepo.RoadFoothillsTerms

/-!
# Sets of ordinals closed under sums and some Veblen functions

`shift`: all levels at once. Writing `g` for the argument `0` at every depth is a map of all
nonzero ordinals that keeps order, sums and every function `veblen a`. So a nonempty set closed
under sums and all `veblen a`, `a < m`, contains a copy of all nonzero ordinals below `veblen m 0`.

`wild`: if one level is left out below a level that is present, then closed sets that contain
`0` can have any set of numbers written into them.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsVeb

open Ordinal RoadFoothillsTerms

/-! ### The shift -/

open Classical in
/-- Write `g` for every argument `0` of a Veblen function, at every depth. -/
noncomputable def S (g : Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} :=
  if _h : x ≠ 0 then
    veblen (invVeblen₁ (log ω x))
        (if invVeblen₂ (log ω x) = 0 then g else S g (invVeblen₂ (log ω x))) *
      (x / ω ^ log ω x) + S g (x % ω ^ log ω x)
  else 0
termination_by x
decreasing_by
  · exact (invVeblen₂_lt _).trans_le (opow_log_le_self ω _h)
  · exact mod_opow_log_lt_self ω _h

open Classical in
/-- The new arguments. -/
noncomputable def H (g b : Ordinal.{0}) : Ordinal.{0} := if b = 0 then g else S g b

/-- The new value of `ω ^ e`. -/
noncomputable def A (g e : Ordinal.{0}) : Ordinal.{0} := veblen (invVeblen₁ e) (H g (invVeblen₂ e))

theorem S_eq (g x : Ordinal.{0}) : S g x = T (A g) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, S, dif_neg (by simp)]
    · rw [S, dif_pos h0, ih _ (mod_opow_log_lt_self ω h0)]
      conv_rhs => unfold T
      rw [CNF.ne_zero h0]
      rfl

theorem S_opow (g e : Ordinal.{0}) : S g (ω ^ e) = A g e := by
  have h : ω ^ e = ω ^ e * ((1 : ℕ) : Ordinal.{0}) + 0 := by simp
  rw [S_eq]
  conv_lhs => rw [h]
  rw [T_form _ Nat.one_pos (opow_pos _ omega0_pos), T_zero]; simp

theorem A_opow (g e : Ordinal.{0}) : ∃ h : Ordinal.{0}, A g e = ω ^ h := by
  obtain ⟨h, hh⟩ := veblen_mem_range_opow (invVeblen₁ e) (H g (invVeblen₂ e))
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

theorem S_one (g : Ordinal.{0}) : S g 1 = ω ^ g := by
  have := S_opow g 0
  rw [opow_zero] at this
  rw [this]; simp [A, H]

theorem H_lt_of {g z : Ordinal.{0}} (hg : g < ω ^ g) (h : ∀ x < z, S g x < S g z)
    {b : Ordinal.{0}} (hb : b < z) : H g b < H g z := by
  have hz : z ≠ 0 := (lt_of_le_of_lt zero_le hb).ne'
  unfold H
  rw [if_neg hz]
  split_ifs with h0
  · refine hg.trans_le ?_
    rw [← S_one]
    rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hz)).lt_or_eq with h1 | h1
    · exact (h 1 h1).le
    · rw [h1]
  · exact h b hb

theorem S_lt {g : Ordinal.{0}} (hg : g < ω ^ g) (y : Ordinal.{0}) : ∀ x < y, S g x < S g y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro x hxy
    have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hxy).ne'
    set d := log ω y with hd
    have hdy : ω ^ d ≤ y := opow_log_le_self ω hy0
    have low : ∀ a e, a < e → e < d → A g a < A g e := by
      intro a e hae hed
      rw [← S_opow, ← S_opow]
      exact ih _ (((opow_lt_opow_iff_right one_lt_omega0).2 hed).trans_le hdy) _
        ((opow_lt_opow_iff_right one_lt_omega0).2 hae)
    have hz : invVeblen₂ d < y := (invVeblen₂_lt d).trans_le hdy
    have top : ∀ e < d, A g e < A g d := by
      intro e
      induction e using WellFoundedLT.induction with
      | ind e ihe =>
      intro hed
      have h1 : veblen (invVeblen₁ e) (invVeblen₂ e) < veblen (invVeblen₁ d) (invVeblen₂ d) := by
        rw [veblen_invVeblen₁_invVeblen₂, veblen_invVeblen₁_invVeblen₂]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 hed
      rcases veblen_lt_veblen_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · unfold A
        rw [h2]
        exact veblen_right_strictMono _ (H_lt_of hg (ih _ hz) h3)
      · unfold A
        refine veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨h2, ?_⟩))
        change H g (invVeblen₂ e) < A g d
        rw [veblen_invVeblen₁_invVeblen₂] at h3
        by_cases hb : invVeblen₂ e = 0
        · have h4 : g ≤ H g (invVeblen₂ d) := by
            by_cases h5 : invVeblen₂ d = 0
            · simp [H, h5]
            · have := (H_lt_of hg (ih _ hz) (pos_iff_ne_zero.2 h5)).le
              simpa [H] using this
          have h6 : H g (invVeblen₂ e) = g := by simp [H, hb]
          rw [h6]
          refine hg.trans_le ?_
          rw [← veblen_zero_apply]
          exact (veblen_left_monotone _ zero_le).trans
            ((veblen_right_strictMono _).monotone h4)
        · have h6 : H g (invVeblen₂ e) = T (A g) (invVeblen₂ e) := by
            rw [← S_eq]; simp [H, hb]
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
        unfold A
        refine veblen_lt_veblen_iff.2 (Or.inr (Or.inr ⟨h2, ?_⟩))
        change A g e < H g (invVeblen₂ d)
        have h5 : invVeblen₂ d ≠ 0 := (lt_of_le_of_lt zero_le h3).ne'
        have h6 : H g (invVeblen₂ d) = S g (invVeblen₂ d) := by simp [H, h5]
        rw [h6, ← S_opow]
        exact ih _ hz _ h3
    rw [S_eq g x, S_eq g y]
    refine T_lt (E := Set.Iic d) (N := ω) (steep ?_) (P_all fun e he => ?_)
      (P_all fun e he => he) hxy
    · intro a _ e he hae
      rcases (Set.mem_Iic.1 he).lt_or_eq with h | h
      · exact low a e hae h
      · rw [h] at hae ⊢; exact top a hae
    · exact Set.mem_Iic.2 (he.trans (log_mono_right _ hxy.le))

theorem A_lt {g : Ordinal.{0}} (hg : g < ω ^ g) {a e : Ordinal.{0}} (h : a < e) :
    A g a < A g e := by
  rw [← S_opow, ← S_opow]
  exact S_lt hg _ _ ((opow_lt_opow_iff_right one_lt_omega0).2 h)

/-- Sums are kept. -/
theorem S_add {g : Ordinal.{0}} (hg : g < ω ^ g) {x y : Ordinal.{0}} (hy : y ≠ 0) :
    S g (x + y) = S g x + S g y := by
  rw [S_eq g (x + y), S_eq g x, S_eq g y]
  exact T_add (E := Set.univ) (N := ω) hy (P_all fun e _ => Set.mem_univ e)
    fun a _ ha n => absorb (A_lt hg ha) n

/-- Every Veblen function is kept, fixed points included. -/
theorem S_veblen (g a : Ordinal.{0}) {x : Ordinal.{0}} (hx : x ≠ 0) :
    S g (veblen a x) = veblen a (S g x) := by
  rcases (right_le_veblen a x).lt_or_eq with h | h
  · obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have he' : veblen a x = ω ^ e := he.symm
    obtain ⟨h1, h2⟩ := (veblen_eq_opow_iff h).1 he'
    rw [he', S_opow, A, h1, h2, H, if_neg hx]
  · rw [← h]
    obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have hxe : x = ω ^ e := h.trans he.symm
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
    rw [hxe, S_opow, A, veblen_veblen_of_lt h1]

/-- **Every nonempty set of ordinals closed under sums and the functions `veblen a`, `a < m`
(`0 < m`), contains a copy of all nonzero ordinals below `veblen m 0`**, with order, sums and
the graphs of these functions. -/
theorem shift {m : Ordinal.{0}} (hm : 0 < m) (M : Set Ordinal.{0}) (hne : M.Nonempty)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) (hv : ∀ a < m, ∀ x ∈ M, veblen a x ∈ M) :
    ∃ f : Ordinal.{0} → Ordinal.{0}, (∀ x < veblen m 0, x ≠ 0 → f x ∈ M) ∧
      (∀ x y, x < y → f x < f y) ∧ (∀ x y, y ≠ 0 → f (x + y) = f x + f y) ∧
      ∀ a x, x ≠ 0 → f (veblen a x) = veblen a (f x) := by
  obtain ⟨g₀, hg₀⟩ := hne
  have h1 : ω ^ g₀ ∈ M := by rw [← veblen_zero_apply]; exact hv 0 hm g₀ hg₀
  have hpos : 0 < ω ^ g₀ := opow_pos _ omega0_pos
  obtain ⟨g, hgM, hg⟩ : ∃ g ∈ M, g < ω ^ g := by
    refine ⟨ω ^ g₀ + ω ^ g₀, hadd _ h1 _ h1, lt_of_le_of_ne (right_le_opow _ one_lt_omega0) ?_⟩
    intro h
    have h2 : ω ^ g₀ < ω ^ g₀ + ω ^ g₀ := lt_add_of_pos_right _ hpos
    have h3 := isPrincipal_add_omega0_opow (ω ^ g₀ + ω ^ g₀) (h ▸ h2) (h ▸ h2)
    exact h3.ne h
  have hmul : ∀ a ∈ M, ∀ n : ℕ, a * ((n + 1 : ℕ) : Ordinal.{0}) ∈ M := fun a ha n => by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [cast_succ, mul_add, mul_one]; exact hadd _ ih _ ha
  refine ⟨S g, ?_, fun x y => S_lt hg y x, fun x y => S_add hg, fun a x => S_veblen g a⟩
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx h0
    obtain ⟨e, c, r, hc, hr, hxe, he⟩ := form h0
    have hle : ω ^ e ≤ x := by rw [he]; exact opow_log_le_self ω h0
    have hA : A g e ∈ M := by
      refine hv _ ?_ _ ?_
      · by_contra hcon
        refine absurd (hle.trans_lt hx) (not_lt.2 ?_)
        rw [← veblen_invVeblen₁_invVeblen₂]
        exact (veblen_left_monotone _ (not_lt.1 hcon)).trans
          ((veblen_right_strictMono _).monotone zero_le)
      · unfold H
        split_ifs with hb
        · exact hgM
        · have : invVeblen₂ e < x := (invVeblen₂_lt e).trans_le hle
          exact ih _ this (this.trans hx) hb
    obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
    have hrx : r < x := by rw [hxe]; exact rest_lt hc hr
    have hsum := hmul _ hA n
    rw [S_eq g x, hxe, T_form _ hc hr, ← S_eq g r]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [S_eq g 0, T_zero, add_zero]; exact hsum
    · exact hadd _ hsum _ (ih r hrx (hrx.trans hx) hr0)

/-! ### A level that is left out -/

/-- The closure of `0` and one point for every `d ∈ D` under sums and `veblen b`, `b ∈ L`.
The extra point is the first value of `veblen c` above `veblen a d`. -/
inductive C (L : Set Ordinal.{0}) (c a : Ordinal.{0}) (D : Set ℕ) : Ordinal.{0} → Prop
  | zero : C L c a D 0
  | extra (d : ℕ) : d ∈ D → C L c a D (veblen c (veblen a d + 1))
  | add (x y) : C L c a D x → C L c a D y → C L c a D (x + y)
  | app (b x) : b ∈ L → C L c a D x → C L c a D (veblen b x)

theorem extra_between {c a : Ordinal.{0}} (h : c < a) (d : Ordinal.{0}) :
    veblen a d < veblen c (veblen a d + 1) ∧ veblen c (veblen a d + 1) < veblen a (d + 1) := by
  constructor
  · exact (lt_add_of_pos_right _ zero_lt_one).trans_le (right_le_veblen _ _)
  · refine veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨h, ?_⟩))
    obtain ⟨e, he⟩ := veblen_mem_range_opow a (d + 1)
    have h1 : veblen a d < veblen a (d + 1) :=
      veblen_right_strictMono _ (lt_add_of_pos_right _ zero_lt_one)
    have h2 : (1 : Ordinal.{0}) < veblen a (d + 1) :=
      (Order.one_le_iff_pos.2 veblen_pos).trans_lt h1
    have h3 := isPrincipal_add_omega0_opow e
    change ω ^ e = _ at he
    rw [he] at h3
    exact h3 h1 h2

/-- Members of the closure that are fixed by all levels below `c` are values of `veblen a` or
extra points. -/
theorem fixed {L : Set Ordinal.{0}} {c a : Ordinal.{0}} {D : Set ℕ} (hc : 0 < c)
    (hL : ∀ b ∈ L, b < c ∨ a ≤ b) {x : Ordinal.{0}} (hx : C L c a D x)
    (hfix : ∀ b < c, veblen b x = x) :
    (∃ y, x = veblen a y) ∨ ∃ d ∈ D, x = veblen c (veblen a (d : ℕ) + 1) := by
  induction hx with
  | zero => have := hfix 0 hc; simp at this
  | extra d hd => exact Or.inr ⟨d, hd, rfl⟩
  | add x y _ _ ihx ihy =>
    have h0 := hfix 0 hc
    rw [veblen_zero_apply] at h0
    have h1 := isPrincipal_add_omega0_opow (x + y)
    rw [h0] at h1
    by_cases hx : x < x + y
    · by_cases hy : y < x + y
      · exact absurd (h1 hx hy) (lt_irrefl _)
      · have : x + y = y := le_antisymm (not_lt.1 hy) le_add_self
        rw [this] at hfix ⊢; exact ihy hfix
    · have : x + y = x := le_antisymm (not_lt.1 hx) (le_add_of_nonneg_right zero_le)
      rw [this] at hfix ⊢; exact ihx hfix
  | app b x hb _ ih =>
    rcases hL b hb with h | h
    · have h1 : veblen b x = x := (veblen_injective b) (hfix b h)
      rw [h1] at hfix ⊢; exact ih hfix
    · rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨veblen b x, (veblen_veblen_of_lt h x).symm⟩
      · exact Or.inl ⟨x, rfl⟩

/-- **A level left out.** Let `c ≥ 1` be no level of `L`, `a ∈ L` a level above it, no level of
`L` between, and all levels below `c` present. The closed set `C L c a D` contains `0`, and it
has a member between `veblen a d` and `veblen a (d + 1)` that all levels below `c` fix exactly
for `d ∈ D`. -/
theorem wild {L : Set Ordinal.{0}} {c a : Ordinal.{0}} (hc : 0 < c) (hca : c < a)
    (hL : ∀ b ∈ L, b < c ∨ a ≤ b) (D : Set ℕ) (d : ℕ) :
    (∃ x, C L c a D x ∧ (∀ b < c, veblen b x = x) ∧ veblen a d < x ∧ x < veblen a (d + 1)) ↔
      d ∈ D := by
  constructor
  · rintro ⟨x, hx, hfix, h1, h2⟩
    rcases fixed hc hL hx hfix with ⟨y, rfl⟩ | ⟨d', hd', rfl⟩
    · have h3 := (veblen_right_strictMono a).lt_iff_lt.1 h1
      have h4 := (veblen_right_strictMono a).lt_iff_lt.1 h2
      exact absurd (Order.add_one_le_of_lt h3) (not_le.2 h4)
    · obtain ⟨h3, h4⟩ := extra_between hca (d' : Ordinal.{0})
      have h5 := (veblen_right_strictMono a).lt_iff_lt.1 (h3.trans h2)
      have h6 := (veblen_right_strictMono a).lt_iff_lt.1 (h1.trans h4)
      rw [← cast_succ, Nat.cast_lt] at h5 h6
      have : d = d' := by omega
      exact this ▸ hd'
  · intro hd
    obtain ⟨h1, h2⟩ := extra_between hca (d : Ordinal.{0})
    exact ⟨_, C.extra d hd, fun b hb => veblen_veblen_of_lt hb _, h1, h2⟩

end LogicUnity.CrossRepo.RoadFoothillsVeb

#print axioms LogicUnity.CrossRepo.RoadFoothillsVeb.shift
#print axioms LogicUnity.CrossRepo.RoadFoothillsVeb.wild
