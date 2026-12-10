import LogicUnity.TrackA.GammaPattern

/-! The relative Veblen calibration of the marker hierarchy. The induction is the
one in TrackA.MarkerHier, parameterized by its starting operator and normal function. -/

namespace LogicUnity.Lanes.AstraA.Relative
open Ordinal Order LogicUnity.TrackA
abbrev O := Ordinal.{0}

def Points (f : O → O) (o t : Ordinal.{0}) : Set Ordinal.{0} := {θ | t < θ ∧ ∀ j < o, veblenWith f j θ = θ}

variable {f : O → O} (hf : IsNormal f)

include hf in
theorem fpc_succ {o t θ : Ordinal.{0}} : θ ∈ Points f (o + 1) t ↔ t < θ ∧ veblenWith f o θ = θ :=
  ⟨fun h => ⟨h.1, h.2 o (lt_add_one o)⟩,
    fun h => ⟨h.1, fun _ hj => (veblenWith_eq_self_of_le hf) (Order.lt_add_one_iff.1 hj) h.2⟩⟩

theorem fpc_mono {o o' t θ : Ordinal.{0}} (h : o ≤ o') (hθ : θ ∈ Points f o' t) : θ ∈ Points f o t :=
  ⟨hθ.1, fun j hj => hθ.2 j (lt_of_lt_of_le hj h)⟩

section step

variable {o : Ordinal.{0}} (ho : o ≠ 0) {g : Ordinal.{0} → Ordinal.{0}}
  (hg : ∀ t, IsLeast (Points f o t) (g t))

include hf ho hg

omit hf ho in
theorem lt_g (t : Ordinal.{0}) : t < g t := (hg t).1.1

theorem g_veblen (β : Ordinal.{0}) : g (veblenWith f o β) = veblenWith f o (β + 1) := by
  refine (hg _).unique ⟨⟨(veblenWith_lt_veblenWith_iff_right hf).2 (lt_add_one β),
    fun j hj => veblenWith_veblenWith_of_lt hf hj _⟩, ?_⟩
  rintro σ ⟨hl, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblenWith hf ho).2 hσ
  exact (veblenWith_le_veblenWith_iff_right hf).2 (Order.add_one_le_of_lt ((veblenWith_lt_veblenWith_iff_right hf).1 hl))

/-- Closed form of the hierarchy over `g`, from index 1 on. -/
theorem closed_form {c : Ordinal.{0}} (hc : 1 ≤ c) (x : Ordinal.{0}) :
    ∃ β, g x = veblenWith f o β ∧ β ≤ x + 1 ∧ Hier g c x = veblenWith f o (β + ω ^ c) := by
  obtain ⟨β, hβ⟩ := (mem_range_veblenWith hf ho).2 (hg x).1.2
  have hle : g x ≤ veblenWith f o (x + 1) :=
    (hg x).2 ⟨lt_of_lt_of_le (lt_add_one x) (right_le_veblenWith hf _ _),
      fun j hj => veblenWith_veblenWith_of_lt hf hj _⟩
  refine ⟨β, hβ.symm, (veblenWith_le_veblenWith_iff_right hf).1 (hβ ▸ hle), ?_⟩
  rw [← Hier_absorb (lt_g hg) c hc x, ← hβ]
  exact Hier_closed g (isNormal_veblenWith hf o) (g_veblen hf ho hg) c β

end step
include hf

/-- The supremum of the iterates of an operator that dominates `φ(o, ·)` and stays below
the fixed points of `φ(o, ·)` is the next fixed point of `φ(o, ·)`. -/
theorem lfp_of_bounds {o : Ordinal.{0}} {D' : Ordinal.{0} → Ordinal.{0}} (hexp : ∀ x, x < D' x)
    (H1 : ∀ x, 1 ≤ x → veblenWith f o x ≤ D' x)
    (H2 : ∀ θ, veblenWith f o θ = θ → ∀ x, x < θ → D' x < θ) (t : Ordinal.{0}) :
    IsLeast {θ | t < θ ∧ veblenWith f o θ = θ} (Hier D' 1 t) := by
  have hmono : Monotone fun n : ℕ => D'^[n] t := monotone_nat_of_le_succ fun n => by
    show D'^[n] t ≤ D'^[n + 1] t
    rw [Function.iterate_succ_apply']; exact (hexp _).le
  refine ⟨⟨lt_Hier hexp 1 t, ?_⟩, ?_⟩
  · apply le_antisymm _ (right_le_veblenWith hf _ _)
    rw [Hier_one, (isNormal_veblenWith hf o).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have hpos : (1 : Ordinal.{0}) ≤ D'^[n + 1] t := by
      rw [Function.iterate_succ_apply']
      exact Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (hexp _))
    have h1 : veblenWith f o (D'^[n] t) ≤ veblenWith f o (D'^[n + 1] t) :=
      (veblenWith_le_veblenWith_iff_right hf).2 (hmono (Nat.le_succ n))
    have h2 : veblenWith f o (D'^[n + 1] t) ≤ D'^[n + 2] t := by
      rw [Function.iterate_succ_apply' D' (n + 1)]
      exact H1 _ hpos
    exact (h1.trans h2).trans (Ordinal.le_iSup (fun n : ℕ => D'^[n] t) (n + 2))
  · rintro θ ⟨ht, hθ⟩
    rw [Hier_one]
    apply Ordinal.iSup_le
    intro n
    have : D'^[n] t < θ := by
      induction n with
      | zero => exact ht
      | succ n ih => rw [Function.iterate_succ_apply']; exact H2 θ hθ _ ih
    exact this.le

/-- One more marker: from "next common fixed point below level `o`" to the next fixed
point of `φ(o, ·)`. -/
theorem step_of_g (hωf : ∀ z, f z = z → ω ^ z = z) {o : Ordinal.{0}} (ho : o ≠ 0) {g D' : Ordinal.{0} → Ordinal.{0}}
    (hg : ∀ t, IsLeast (Points f o t) (g t)) (hexp : ∀ x, x < D' x)
    (hD : ∀ x, 1 ≤ x → D' x = Hier g (ω ^ x) x) (hD0 : D' 0 ≤ Hier g 1 0) (t : Ordinal.{0}) :
    IsLeast (Points f (o + 1) t) (Hier D' 1 t) := by
  have key := lfp_of_bounds hf (o := o) hexp
    (fun x hx => by
      obtain ⟨β, _, _, e⟩ := closed_form hf ho hg (c := ω ^ x)
        (Order.one_le_iff_pos.2 (opow_pos x omega0_pos)) x
      rw [hD x hx, e]
      refine (veblenWith_le_veblenWith_iff_right hf).2 (le_trans ?_ le_add_self)
      exact (right_le_opow x one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
    (fun θ hθ x hx => by
      have hpow : ω ^ θ = θ := by
        have := (veblenWith_eq_self_of_le hf) (zero_le : (0 : Ordinal.{0}) ≤ o) hθ
        rw [veblenWith_zero] at this
        exact hωf θ this
      have hprin : IsPrincipal (· + ·) θ := by rw [← hpow]; exact isPrincipal_add_omega0_opow θ
      have hopow : ∀ {y : Ordinal.{0}}, y < θ → ω ^ y < θ := fun {y} hy => by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
        rwa [hpow] at this
      have hθpos : (0 : Ordinal.{0}) < θ := lt_of_le_of_lt zero_le hx
      have h1θ : (1 : Ordinal.{0}) < θ := by
        have := hopow hθpos
        simpa using this
      rcases eq_or_ne x 0 with h0 | h0
      · subst h0
        obtain ⟨β, _, hβ, e⟩ := closed_form hf ho hg (c := 1) le_rfl 0
        refine lt_of_le_of_lt hD0 ?_
        rw [e]
        have hβθ : β < θ := lt_of_le_of_lt hβ (by simpa using h1θ)
        have hω : ω ^ (1 : Ordinal.{0}) < θ := hopow h1θ
        exact lt_of_lt_of_eq ((veblenWith_lt_veblenWith_iff_right hf).2 (hprin hβθ hω)) hθ
      · have hx1 : (1 : Ordinal.{0}) ≤ x := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)
        obtain ⟨β, _, hβ, e⟩ := closed_form hf ho hg (c := ω ^ x)
          (Order.one_le_iff_pos.2 (opow_pos x omega0_pos)) x
        rw [hD x hx1, e]
        have hβθ : β < θ := lt_of_le_of_lt hβ (hprin hx h1θ)
        exact lt_of_lt_of_eq
          ((veblenWith_lt_veblenWith_iff_right hf).2 (hprin hβθ (hopow (hopow hx)))) hθ) t
  exact ⟨(fpc_succ hf).2 key.1, fun θ hθ => key.2 ((fpc_succ hf).1 hθ)⟩

omit hf in
private theorem le_iter {g : O → O} (exp : ∀ x, x < g x) (i t : O) :
    MH g i t ≤ Hier (MH g i) 1 t := by
  have h := Hier_idx_mono (lt_MH exp i) t (zero_le : (0 : O) ≤ 1)
  rwa [Hier_zero] at h

/-- **The transfer step iterated `i` times.** -/
theorem relative_main {g : O → O} (exp : ∀ x, x < g x)
    (hωf : ∀ z, f z = z → ω ^ z = z)
    (start : ∀ t, IsLeast {θ | t < θ ∧ f θ = θ} (Hier g 1 t)) (i : Ordinal.{0}) :
    (¬ IsSuccLimit i → ∀ t, IsLeast (Points f (1 + i) t) (Hier (MH g i) 1 t)) ∧
    (IsSuccLimit i → ∀ t, IsLeast (Points f (1 + i) t) (MH g i t)) := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    refine ⟨fun _ t => ?_, fun h => absurd rfl h.ne_bot⟩
    rw [MH_zero, add_zero]
    have h := start t
    rw [← veblenWith_zero f] at h
    simpa only [zero_add] using (show IsLeast (Points f (0 + 1) t) (Hier g 1 t) from
      ⟨(fpc_succ hf).2 h.1, fun θ hθ => h.2 ((fpc_succ hf).1 hθ)⟩)
  | add_one i ih =>
    refine ⟨fun _ t => ?_, fun h => absurd (h.add_one_lt (lt_add_one i)) (lt_irrefl _)⟩
    have ho : (1 : Ordinal.{0}) + i ≠ 0 := by
      intro h
      have : (1 : Ordinal.{0}) ≤ 1 + i := le_self_add
      rw [h] at this
      exact absurd this (by norm_num)
    rw [← add_assoc]
    by_cases hlim : IsSuccLimit i
    · -- over a limit: `MH g i` is itself the step
      refine step_of_g hf hωf ho (ih.2 hlim) (lt_MH exp (i + 1)) (fun x _ => ?_) ?_ t
      · rw [MH_add_one]; rfl
      · rw [MH_add_one]
        show Hier (MH g i) (ω ^ (0 : Ordinal.{0})) 0 ≤ _
        rw [opow_zero]
    · -- over a successor or zero: the step is the supremum of the iterates of `MH g i`
      refine step_of_g hf hωf (g := fun t => Hier (MH g i) 1 t) ho (ih.1 hlim) (lt_MH exp (i + 1))
        (fun x hx => ?_) ?_ t
      · have hω : ω ≤ ω ^ x := by
          have := opow_le_opow_right omega0_pos hx
          simpa using this
        rw [MH_add_one]
        show Hier (MH g i) (ω ^ x) x = Hier (fun t => Hier (MH g i) 1 t) (ω ^ x) x
        have e := Hier_add (lt_MH exp i) 1 (ω ^ x) x
        rw [one_add_of_omega0_le hω] at e
        exact e.symm
      · rw [MH_add_one]
        show Hier (MH g i) (ω ^ (0 : Ordinal.{0})) 0 ≤ Hier (fun t => Hier (MH g i) 1 t) 1 0
        rw [opow_zero]
        have := Hier_idx_mono (g := fun t => Hier (MH g i) 1 t) (fun x => lt_Hier (lt_MH exp i) 1 x) 0
          (zero_le : (0 : Ordinal.{0}) ≤ 1)
        rwa [Hier_zero] at this
  | limit l hl ih =>
    refine ⟨fun h => absurd hl h, fun _ t => ?_⟩
    have h0 : (0 : Ordinal.{0}) < l := pos_iff_ne_zero.2 hl.ne_bot
    have hl1 : (1 : Ordinal.{0}) + l = l := one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)
    have hlt : ∀ μ, μ < l → 1 + μ < l := fun μ hμ =>
      lt_of_le_of_lt (one_add_le_add_one μ) (hl.add_one_lt hμ)
    haveI : Nonempty (Set.Iio l) := ⟨⟨0, h0⟩⟩
    rw [hl1]
    refine ⟨⟨lt_MH exp l t, fun j hj => ?_⟩, ?_⟩
    · apply le_antisymm _ (right_le_veblenWith hf _ _)
      rw [MH_limit g hl, (isNormal_veblenWith hf j).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro μ
      -- a successor index above both `μ` and `j`
      have hν : max μ.1 j + 1 < l := hl.add_one_lt (max_lt μ.2 hj)
      have hνnl : ¬ IsSuccLimit (max μ.1 j + 1) := fun h =>
        absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)
      have hy := (ih _ hν).1 hνnl t
      have hfix : veblenWith f j (Hier (MH g (max μ.1 j + 1)) 1 t) = Hier (MH g (max μ.1 j + 1)) 1 t :=
        hy.1.2 j (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) le_add_self)
      have h1 : MH g μ.1 t ≤ Hier (MH g (max μ.1 j + 1)) 1 t :=
        (MH_idx_mono exp t ((le_max_left _ _).trans (lt_add_one _).le)).trans (le_iter exp _ t)
      have h2 : Hier (MH g (max μ.1 j + 1)) 1 t ≤ MH g (max μ.1 j + 1 + 1) t := by
        have e : MH g (max μ.1 j + 1 + 1) t = Hier (MH g (max μ.1 j + 1)) (ω ^ t) t := by
          rw [MH_add_one g (max μ.1 j + 1)]; rfl
        rw [e]
        exact Hier_idx_mono (lt_MH exp _) t (Order.one_le_iff_pos.2 (opow_pos t omega0_pos))
      calc veblenWith f j (MH g μ.1 t) ≤ veblenWith f j (Hier (MH g (max μ.1 j + 1)) 1 t) :=
            (veblenWith_le_veblenWith_iff_right hf).2 h1
        _ = Hier (MH g (max μ.1 j + 1)) 1 t := hfix
        _ ≤ MH g (max μ.1 j + 1 + 1) t := h2
        _ ≤ _ := Ordinal.le_iSup (fun κ : Set.Iio l => MH g κ.1 t) ⟨_, hl.add_one_lt hν⟩
    · rintro θ hθ
      rw [MH_limit g hl]
      apply Ordinal.iSup_le
      intro μ
      have hθ' : θ ∈ Points f (1 + μ.1) t := fpc_mono (hlt μ.1 μ.2).le hθ
      by_cases hμ : IsSuccLimit μ.1
      · exact (ih μ.1 μ.2).2 hμ t |>.2 hθ'
      · exact (le_iter exp μ.1 t).trans ((ih μ.1 μ.2).1 hμ t |>.2 hθ')


end LogicUnity.Lanes.AstraA.Relative

#print axioms LogicUnity.Lanes.AstraA.Relative.relative_main
