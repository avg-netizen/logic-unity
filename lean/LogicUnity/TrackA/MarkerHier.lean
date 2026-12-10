import LogicUnity.TrackA.TransferRange

/-!
# LogicUnity.TrackA.MarkerHier

The transfer step iterated transfinitely (notes A-R29): the analytic core of the valuation
of marker forests (LU-A-D13).

`Delta g t = Hier g (ω ^ t) t` is one transfer marker over the operator `g`.  `DD i` is
the marker iterated `i` times over the start operator `t ↦ t + ω ^ t`, with pointwise
suprema at limits; `DD k = D k` for natural `k` (`TransferValues.lean`).

* `DD_main` — for every ordinal `i`: if `i` is a limit, `DD i t` is the least common fixed
  point above `t` of all `φ(j, ·)`, `j < i` — the next value of `φ(i, ·)`; otherwise the
  supremum of the iterates of `DD i` from `t` is the least common fixed point above `t`
  of all `φ(j, ·)`, `j < 1 + i`.
* `DD_limit_zero` — `DD l 0 = veblen l 0` for a limit `l`: a marker with children of value
  `κ ≥ 1` at an empty node gives `φ(ω ^ κ, 0)` (`marker_children_value`).
* `Hier_DD_one_zero` — `Hier (DD i) 1 0 = veblen (1 + i) 0` for `i` not a limit.
* `value_omega_omega`, `value_omega_succ` — the two values of LU-A-C9's alternatives as
  operator values: `φ(ω, ω)` and `φ(ω + 1, 0)`.
* `pendSeq_succ`, `iSup_pendSeq` — the sequence of a pending copy, `u₀ = 0`,
  `u_{j+1} = DD (ω ^ ω ^ u_j) u_j`, is `φ(ω,0), φ(φ(ω,0),0), …` and its supremum is `Γ₀`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- One transfer marker over the operator `g`. -/
noncomputable def Delta (g : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  fun t => Hier g (ω ^ t) t

/-- The marker iterated `i` times over the start operator, suprema at limits. -/
noncomputable def DD (i : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn i (fun t => t + ω ^ t) (fun _ F => Delta F)
    (fun l _ IH t => ⨆ μ : Set.Iio l, IH μ.1 μ.2 t)

theorem DD_zero : DD 0 = fun t => t + ω ^ t := by
  unfold DD; rw [limitRecOn_zero]

theorem DD_add_one (i : Ordinal.{0}) : DD (i + 1) = Delta (DD i) := by
  unfold DD; rw [limitRecOn_add_one]

theorem DD_limit {l : Ordinal.{0}} (h : IsSuccLimit l) (t : Ordinal.{0}) :
    DD l t = ⨆ μ : Set.Iio l, DD μ.1 t := by
  unfold DD; rw [limitRecOn_limit _ _ _ _ h]

theorem DD_nat : ∀ k : ℕ, DD (k : Ordinal.{0}) = D k
  | 0 => by rw [Nat.cast_zero, DD_zero]; rfl
  | k + 1 => by
    rw [Nat.cast_succ, DD_add_one, DD_nat k]; rfl

theorem lt_DD : ∀ (i t : Ordinal.{0}), t < DD i t := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro t; rw [DD_zero]; exact lt_add_of_pos_right t (opow_pos t omega0_pos)
  | add_one i ih =>
    intro t
    rw [DD_add_one]
    exact lt_Hier ih _ t
  | limit l hl ih =>
    intro t
    have h0 : (0 : Ordinal.{0}) < l := pos_iff_ne_zero.2 hl.ne_bot
    rw [DD_limit hl]
    exact lt_of_lt_of_le (ih 0 h0 t)
      (Ordinal.le_iSup (fun μ : Set.Iio l => DD μ.1 t) ⟨0, h0⟩)

theorem DD_le_succ (i t : Ordinal.{0}) : DD i t ≤ DD (i + 1) t := by
  rw [DD_add_one]
  have := Hier_idx_mono (lt_DD i) t (zero_le : (0 : Ordinal.{0}) ≤ ω ^ t)
  rwa [Hier_zero] at this

theorem DD_idx_mono (t : Ordinal.{0}) : ∀ {μ ν : Ordinal.{0}}, μ ≤ ν → DD μ t ≤ DD ν t := by
  intro μ ν
  induction ν using Ordinal.limitRecOn with
  | zero => intro h; rw [nonpos_iff_eq_zero.1 h]
  | add_one ν ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · exact (ih (Order.lt_add_one_iff.1 h)).trans (DD_le_succ ν t)
    · rw [h]
  | limit ν hl ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · rw [DD_limit hl]; exact Ordinal.le_iSup (fun κ : Set.Iio ν => DD κ.1 t) ⟨μ, h⟩
    · rw [h]

theorem DD_le_iter (i t : Ordinal.{0}) : DD i t ≤ Hier (DD i) 1 t := by
  have := Hier_idx_mono (lt_DD i) t (zero_le : (0 : Ordinal.{0}) ≤ 1)
  rwa [Hier_zero] at this

/-! ### Common fixed points -/

/-- The common fixed points of `φ(j, ·)`, `j < o`, above `t`. -/
def FPc (o t : Ordinal.{0}) : Set Ordinal.{0} := {θ | t < θ ∧ ∀ j < o, veblen j θ = θ}

theorem fpc_succ {o t θ : Ordinal.{0}} : θ ∈ FPc (o + 1) t ↔ t < θ ∧ veblen o θ = θ :=
  ⟨fun h => ⟨h.1, h.2 o (lt_add_one o)⟩,
    fun h => ⟨h.1, fun _ hj => veblen_eq_self_of_le (Order.lt_add_one_iff.1 hj) h.2⟩⟩

theorem fpc_mono {o o' t θ : Ordinal.{0}} (h : o ≤ o') (hθ : θ ∈ FPc o' t) : θ ∈ FPc o t :=
  ⟨hθ.1, fun j hj => hθ.2 j (lt_of_lt_of_le hj h)⟩

section step

variable {o : Ordinal.{0}} (ho : o ≠ 0) {g : Ordinal.{0} → Ordinal.{0}}
  (hg : ∀ t, IsLeast (FPc o t) (g t))

include ho hg

omit ho in
theorem lt_g (t : Ordinal.{0}) : t < g t := (hg t).1.1

theorem g_veblen (β : Ordinal.{0}) : g (veblen o β) = veblen o (β + 1) := by
  refine (hg _).unique ⟨⟨veblen_lt_veblen_iff_right.2 (lt_add_one β),
    fun j hj => veblen_veblen_of_lt hj _⟩, ?_⟩
  rintro σ ⟨hl, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblen ho).2 hσ
  exact veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hl))

/-- Closed form of the hierarchy over `g`, from index 1 on. -/
theorem closed_form {c : Ordinal.{0}} (hc : 1 ≤ c) (x : Ordinal.{0}) :
    ∃ β, g x = veblen o β ∧ β ≤ x + 1 ∧ Hier g c x = veblen o (β + ω ^ c) := by
  obtain ⟨β, hβ⟩ := (mem_range_veblen ho).2 (hg x).1.2
  have hle : g x ≤ veblen o (x + 1) :=
    (hg x).2 ⟨lt_of_lt_of_le (lt_add_one x) (right_le_veblen _ _),
      fun j hj => veblen_veblen_of_lt hj _⟩
  refine ⟨β, hβ.symm, veblen_le_veblen_iff_right.1 (hβ ▸ hle), ?_⟩
  rw [← Hier_absorb (lt_g hg) c hc x, ← hβ]
  exact Hier_closed g (isNormal_veblen o) (g_veblen ho hg) c β

end step

/-- The supremum of the iterates of an operator that dominates `φ(o, ·)` and stays below
the fixed points of `φ(o, ·)` is the next fixed point of `φ(o, ·)`. -/
theorem lfp_of_bounds {o : Ordinal.{0}} {D' : Ordinal.{0} → Ordinal.{0}} (hexp : ∀ x, x < D' x)
    (H1 : ∀ x, 1 ≤ x → veblen o x ≤ D' x)
    (H2 : ∀ θ, veblen o θ = θ → ∀ x, x < θ → D' x < θ) (t : Ordinal.{0}) :
    IsLeast {θ | t < θ ∧ veblen o θ = θ} (Hier D' 1 t) := by
  have hmono : Monotone fun n : ℕ => D'^[n] t := monotone_nat_of_le_succ fun n => by
    show D'^[n] t ≤ D'^[n + 1] t
    rw [Function.iterate_succ_apply']; exact (hexp _).le
  refine ⟨⟨lt_Hier hexp 1 t, ?_⟩, ?_⟩
  · apply le_antisymm _ (right_le_veblen _ _)
    rw [Hier_one, (isNormal_veblen o).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have hpos : (1 : Ordinal.{0}) ≤ D'^[n + 1] t := by
      rw [Function.iterate_succ_apply']
      exact Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (hexp _))
    have h1 : veblen o (D'^[n] t) ≤ veblen o (D'^[n + 1] t) :=
      veblen_le_veblen_iff_right.2 (hmono (Nat.le_succ n))
    have h2 : veblen o (D'^[n + 1] t) ≤ D'^[n + 2] t := by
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
theorem step_of_g {o : Ordinal.{0}} (ho : o ≠ 0) {g D' : Ordinal.{0} → Ordinal.{0}}
    (hg : ∀ t, IsLeast (FPc o t) (g t)) (hexp : ∀ x, x < D' x)
    (hD : ∀ x, 1 ≤ x → D' x = Hier g (ω ^ x) x) (hD0 : D' 0 ≤ Hier g 1 0) (t : Ordinal.{0}) :
    IsLeast (FPc (o + 1) t) (Hier D' 1 t) := by
  have key := lfp_of_bounds (o := o) hexp
    (fun x hx => by
      obtain ⟨β, _, _, e⟩ := closed_form ho hg (c := ω ^ x)
        (Order.one_le_iff_pos.2 (opow_pos x omega0_pos)) x
      rw [hD x hx, e]
      refine veblen_le_veblen_iff_right.2 (le_trans ?_ le_add_self)
      exact (right_le_opow x one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
    (fun θ hθ x hx => by
      have hpow : ω ^ θ = θ := by
        have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ o) hθ
        rwa [veblen_zero_apply] at this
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
        obtain ⟨β, _, hβ, e⟩ := closed_form ho hg (c := 1) le_rfl 0
        refine lt_of_le_of_lt hD0 ?_
        rw [e]
        have hβθ : β < θ := lt_of_le_of_lt hβ (by simpa using h1θ)
        have hω : ω ^ (1 : Ordinal.{0}) < θ := hopow h1θ
        exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 (hprin hβθ hω)) hθ
      · have hx1 : (1 : Ordinal.{0}) ≤ x := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)
        obtain ⟨β, _, hβ, e⟩ := closed_form ho hg (c := ω ^ x)
          (Order.one_le_iff_pos.2 (opow_pos x omega0_pos)) x
        rw [hD x hx1, e]
        have hβθ : β < θ := lt_of_le_of_lt hβ (hprin hx h1θ)
        exact lt_of_lt_of_eq
          (veblen_lt_veblen_iff_right.2 (hprin hβθ (hopow (hopow hx)))) hθ) t
  exact ⟨fpc_succ.2 key.1, fun θ hθ => key.2 (fpc_succ.1 hθ)⟩

/-- **The transfer step iterated `i` times.** -/
theorem DD_main (i : Ordinal.{0}) :
    (¬ IsSuccLimit i → ∀ t, IsLeast (FPc (1 + i) t) (Hier (DD i) 1 t)) ∧
    (IsSuccLimit i → ∀ t, IsLeast (FPc (1 + i) t) (DD i t)) := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    refine ⟨fun _ t => ?_, fun h => absurd rfl h.ne_bot⟩
    have key := lfp_of_bounds (o := 0) (D' := DD 0) (lt_DD 0)
      (fun x _ => by rw [veblen_zero_apply, DD_zero]; exact le_add_self)
      (fun θ hθ x hx => by
        rw [veblen_zero_apply] at hθ
        have hprin : IsPrincipal (· + ·) θ := by rw [← hθ]; exact isPrincipal_add_omega0_opow θ
        have h2 : ω ^ x < θ := by
          have := (opow_lt_opow_iff_right one_lt_omega0).2 hx
          rwa [hθ] at this
        rw [DD_zero]
        exact hprin hx h2) t
    have e : (1 : Ordinal.{0}) + 0 = 0 + 1 := by simp
    rw [e]
    exact ⟨fpc_succ.2 key.1, fun θ hθ => key.2 (fpc_succ.1 hθ)⟩
  | add_one i ih =>
    refine ⟨fun _ t => ?_, fun h => absurd (h.add_one_lt (lt_add_one i)) (lt_irrefl _)⟩
    have ho : (1 : Ordinal.{0}) + i ≠ 0 := by
      intro h
      have : (1 : Ordinal.{0}) ≤ 1 + i := le_self_add
      rw [h] at this
      exact absurd this (by norm_num)
    rw [← add_assoc]
    by_cases hlim : IsSuccLimit i
    · -- over a limit: `DD i` is itself the step
      refine step_of_g ho (ih.2 hlim) (lt_DD (i + 1)) (fun x _ => ?_) ?_ t
      · rw [DD_add_one]; rfl
      · rw [DD_add_one]
        show Hier (DD i) (ω ^ (0 : Ordinal.{0})) 0 ≤ _
        rw [opow_zero]
    · -- over a successor or zero: the step is the supremum of the iterates of `DD i`
      refine step_of_g (g := fun t => Hier (DD i) 1 t) ho (ih.1 hlim) (lt_DD (i + 1))
        (fun x hx => ?_) ?_ t
      · have hω : ω ≤ ω ^ x := by
          have := opow_le_opow_right omega0_pos hx
          simpa using this
        rw [DD_add_one]
        show Hier (DD i) (ω ^ x) x = Hier (fun t => Hier (DD i) 1 t) (ω ^ x) x
        have e := Hier_add (lt_DD i) 1 (ω ^ x) x
        rw [one_add_of_omega0_le hω] at e
        exact e.symm
      · rw [DD_add_one]
        show Hier (DD i) (ω ^ (0 : Ordinal.{0})) 0 ≤ Hier (fun t => Hier (DD i) 1 t) 1 0
        rw [opow_zero]
        have := Hier_idx_mono (g := fun t => Hier (DD i) 1 t) (fun x => lt_Hier (lt_DD i) 1 x) 0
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
    refine ⟨⟨lt_DD l t, fun j hj => ?_⟩, ?_⟩
    · apply le_antisymm _ (right_le_veblen _ _)
      rw [DD_limit hl, (isNormal_veblen j).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro μ
      -- a successor index above both `μ` and `j`
      have hν : max μ.1 j + 1 < l := hl.add_one_lt (max_lt μ.2 hj)
      have hνnl : ¬ IsSuccLimit (max μ.1 j + 1) := fun h =>
        absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)
      have hy := (ih _ hν).1 hνnl t
      have hfix : veblen j (Hier (DD (max μ.1 j + 1)) 1 t) = Hier (DD (max μ.1 j + 1)) 1 t :=
        hy.1.2 j (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) le_add_self)
      have h1 : DD μ.1 t ≤ Hier (DD (max μ.1 j + 1)) 1 t :=
        (DD_idx_mono t ((le_max_left _ _).trans (lt_add_one _).le)).trans (DD_le_iter _ t)
      have h2 : Hier (DD (max μ.1 j + 1)) 1 t ≤ DD (max μ.1 j + 1 + 1) t := by
        have e : DD (max μ.1 j + 1 + 1) t = Hier (DD (max μ.1 j + 1)) (ω ^ t) t := by
          rw [DD_add_one (max μ.1 j + 1)]; rfl
        rw [e]
        exact Hier_idx_mono (lt_DD _) t (Order.one_le_iff_pos.2 (opow_pos t omega0_pos))
      calc veblen j (DD μ.1 t) ≤ veblen j (Hier (DD (max μ.1 j + 1)) 1 t) :=
            veblen_le_veblen_iff_right.2 h1
        _ = Hier (DD (max μ.1 j + 1)) 1 t := hfix
        _ ≤ DD (max μ.1 j + 1 + 1) t := h2
        _ ≤ _ := Ordinal.le_iSup (fun κ : Set.Iio l => DD κ.1 t) ⟨_, hl.add_one_lt hν⟩
    · rintro θ hθ
      rw [DD_limit hl]
      apply Ordinal.iSup_le
      intro μ
      have hθ' : θ ∈ FPc (1 + μ.1) t := fpc_mono (hlt μ.1 μ.2).le hθ
      by_cases hμ : IsSuccLimit μ.1
      · exact (ih μ.1 μ.2).2 hμ t |>.2 hθ'
      · exact (DD_le_iter μ.1 t).trans ((ih μ.1 μ.2).1 hμ t |>.2 hθ')

/-! ### Values -/

/-- **`l` markers (`l` a limit) at an empty node: `φ(l, 0)`.** -/
theorem DD_limit_zero {l : Ordinal.{0}} (hl : IsSuccLimit l) : DD l 0 = veblen l 0 := by
  have h := (DD_main l).2 hl 0
  rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)] at h
  refine h.unique ⟨⟨veblen_pos, fun j hj => veblen_veblen_of_lt hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblen hl.ne_bot).2 hσ
  exact veblen_le_veblen_iff_right.2 zero_le

/-- `i` markers (`i` not a limit) and a leaf limit row at an empty node: `φ(1 + i, 0)`. -/
theorem Hier_DD_one_zero {i : Ordinal.{0}} (hi : ¬ IsSuccLimit i) :
    Hier (DD i) 1 0 = veblen (1 + i) 0 := by
  have ho : (1 : Ordinal.{0}) + i ≠ 0 := by
    intro h
    have : (1 : Ordinal.{0}) ≤ 1 + i := le_self_add
    rw [h] at this
    exact absurd this (by norm_num)
  refine ((DD_main i).1 hi 0).unique ⟨⟨veblen_pos, fun j hj => veblen_veblen_of_lt hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblen ho).2 hσ
  exact veblen_le_veblen_iff_right.2 zero_le

/-- A marker with a leaf child: `φ(ω, 0)` (`Θ_ω`). -/
theorem DD_omega_zero : DD ω 0 = veblen ω 0 := DD_limit_zero isSuccLimit_omega0

/-- A marker with a leaf child, then a leaf limit row: `φ(ω, ω)`. -/
theorem value_omega_omega : Hier (DD ω) 1 0 = veblen ω ω := by
  have hg : ∀ t, IsLeast (FPc ω t) (DD ω t) := fun t => by
    have h := (DD_main ω).2 isSuccLimit_omega0 t
    rwa [one_add_omega0] at h
  obtain ⟨β, hβ, _, e⟩ := closed_form omega0_ne_zero hg (c := 1) le_rfl 0
  have h0 : β = 0 := by
    rw [DD_omega_zero] at hβ
    exact (veblen_injective ω hβ).symm
  rw [e, h0, zero_add, opow_one]

/-- A marker with a leaf child, a marker, then a leaf limit row: `φ(ω + 1, 0)`. -/
theorem value_omega_succ : Hier (DD (ω + 1)) 1 0 = veblen (ω + 1) 0 := by
  have h := Hier_DD_one_zero (i := ω + 1)
    (fun h => absurd (h.add_one_lt (lt_add_one ω)) (lt_irrefl _))
  rwa [← add_assoc, one_add_omega0] at h

/-- At a fixed point `Γ` of `α ↦ φ(α, 0)` the hierarchy closes: `DD Γ 0 = Γ`. -/
theorem DD_fixed {Γ : Ordinal.{0}} (hl : IsSuccLimit Γ) (h : veblen Γ 0 = Γ) : DD Γ 0 = Γ := by
  rw [DD_limit_zero hl, h]

/-- Below such a fixed point every value `DD i 0` stays below it. -/
theorem DD_lt_fixed {Γ : Ordinal.{0}} (hl : IsSuccLimit Γ) (h : veblen Γ 0 = Γ) {i : Ordinal.{0}}
    (hi : i < Γ) : DD i 0 < Γ := by
  have h1 : DD i 0 < DD (i + 1) 0 := by
    rw [DD_add_one]
    show DD i 0 < Hier (DD i) (ω ^ (0 : Ordinal.{0})) 0
    rw [opow_zero, Hier_one]
    have h2 : DD i 0 < (DD i)^[2] 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]; exact lt_DD i _
    exact lt_of_lt_of_le h2 (Ordinal.le_iSup (fun n : ℕ => (DD i)^[n] 0) 2)
  have h3 : DD (i + 1) 0 ≤ DD Γ 0 := DD_idx_mono 0 (Order.add_one_le_of_lt hi)
  rw [DD_fixed hl h] at h3
  exact lt_of_lt_of_le h1 h3

/-- **A marker with children of value `κ ≥ 1` at an empty node: `φ(ω ^ κ, 0)`.** -/
theorem marker_children_value {κ : Ordinal.{0}} (hκ : κ ≠ 0) :
    DD (ω ^ κ) 0 = veblen (ω ^ κ) 0 :=
  DD_limit_zero (isSuccLimit_opow_left isSuccLimit_omega0 hκ)

/-- `l` markers (`l` a limit) at a node of value `l`, if `l` is not a fixed point of
`α ↦ φ(α, 0)`: `φ(l, 0)`. -/
theorem DD_self {u : Ordinal.{0}} (hl : IsSuccLimit u) (h : u < veblen u 0) :
    DD u u = veblen u 0 := by
  have hm := (DD_main u).2 hl u
  rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)] at hm
  refine hm.unique ⟨⟨h, fun j hj => veblen_veblen_of_lt hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblen hl.ne_bot).2 hσ
  exact veblen_le_veblen_iff_right.2 zero_le

/-! ### The sequence of a pending copy (LU-A-C11)

In the pattern `N(0) N(3) N(0) N(0) C(2,6)` the unit is repeated, and the marker of each
copy has a child whose value is the value `u` of the node so far: the copy is
`DD (ω ^ ω ^ u)` applied to `u`. -/

/-- `u₀ = 0`, `u_{j+1} = DD (ω ^ ω ^ u_j) u_j`. -/
noncomputable def pendSeq : ℕ → Ordinal.{0}
  | 0 => 0
  | j + 1 => DD (ω ^ ω ^ pendSeq j) (pendSeq j)

/-- `φ(ω, 0)`, `φ(φ(ω, 0), 0)`, … -/
noncomputable def gamSeq : ℕ → Ordinal.{0}
  | 0 => veblen ω 0
  | n + 1 => veblen (gamSeq n) 0

theorem omega_le_eps0 : (ω : Ordinal.{0}) ≤ veblen 1 0 := by
  have h : ω ^ veblen (1 : Ordinal.{0}) 0 = veblen 1 0 := by
    have := veblen_veblen_of_lt (o₁ := 0) (o₂ := (1 : Ordinal.{0})) zero_lt_one (0 : Ordinal.{0})
    rwa [veblen_zero_apply] at this
  have := opow_le_opow_right omega0_pos
    (Order.one_le_iff_pos.2 (veblen_pos : (0 : Ordinal.{0}) < veblen 1 0))
  rwa [opow_one, h] at this

theorem gamSeq_facts : ∀ n : ℕ, ∃ a : Ordinal.{0}, 0 < a ∧ a < gamSeq n ∧ gamSeq n = veblen a 0
  | 0 => ⟨ω, omega0_pos,
      lt_of_le_of_lt omega_le_eps0 (veblen_zero_lt_veblen_zero.2 one_lt_omega0), rfl⟩
  | n + 1 => by
    obtain ⟨a, ha, hlt, e⟩ := gamSeq_facts n
    refine ⟨gamSeq n, lt_trans ha hlt, ?_, rfl⟩
    show gamSeq n < veblen (gamSeq n) 0
    conv_lhs => rw [e]
    exact veblen_zero_lt_veblen_zero.2 hlt

theorem gamSeq_eps (n : ℕ) : ω ^ gamSeq n = gamSeq n := by
  obtain ⟨a, ha, _, e⟩ := gamSeq_facts n
  rw [e]
  have := veblen_veblen_of_lt (o₁ := 0) (o₂ := a) ha (0 : Ordinal.{0})
  rwa [veblen_zero_apply] at this

/-- **The values of the copies are the tower.** -/
theorem pendSeq_succ : ∀ j : ℕ, pendSeq (j + 1) = gamSeq j
  | 0 => by
    show DD (ω ^ ω ^ (0 : Ordinal.{0})) 0 = veblen ω 0
    rw [opow_zero, opow_one]; exact DD_omega_zero
  | j + 1 => by
    show DD (ω ^ ω ^ pendSeq (j + 1)) (pendSeq (j + 1)) = veblen (gamSeq j) 0
    rw [pendSeq_succ j, gamSeq_eps, gamSeq_eps]
    obtain ⟨a, ha, hlt, e⟩ := gamSeq_facts j
    have hne : gamSeq j ≠ 0 := (lt_trans ha hlt).ne'
    have hlim : IsSuccLimit (gamSeq j) := by
      have := isSuccLimit_opow_left isSuccLimit_omega0 hne
      rwa [gamSeq_eps] at this
    have hself : gamSeq j < veblen (gamSeq j) 0 := by
      conv_lhs => rw [e]
      exact veblen_zero_lt_veblen_zero.2 hlt
    exact DD_self hlim hself

/-- **Their supremum is the Feferman–Schütte ordinal `Γ₀`.** -/
theorem iSup_gamSeq : ⨆ n : ℕ, gamSeq n = Γ₀ := by
  have hΓ : veblen Γ₀ 0 = Γ₀ := veblen_gamma_zero 0
  have h1 : (1 : Ordinal.{0}) ≤ Γ₀ := by
    rw [← hΓ]; exact Order.one_le_iff_pos.2 veblen_pos
  have hω : (ω : Ordinal.{0}) ≤ Γ₀ := by
    refine omega_le_eps0.trans ?_
    rw [← hΓ]; exact veblen_zero_le_veblen_zero.2 h1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    induction n with
    | zero =>
      show veblen ω 0 ≤ Γ₀
      rw [← hΓ]; exact veblen_zero_le_veblen_zero.2 hω
    | succ n ih =>
      show veblen (gamSeq n) 0 ≤ Γ₀
      rw [← hΓ]; exact veblen_zero_le_veblen_zero.2 ih
  · rw [gamma_zero_eq_nfp]
    apply nfp_le
    intro n
    have h : (fun a : Ordinal.{0} => veblen a 0)^[n] 0 ≤ gamSeq n := by
      induction n with
      | zero => exact zero_le
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact veblen_zero_le_veblen_zero.2 ih
    exact h.trans (Ordinal.le_iSup gamSeq n)

/-- The values of the copies in LU-A-C11's pattern have supremum `Γ₀`. -/
theorem iSup_pendSeq : ⨆ j : ℕ, pendSeq (j + 1) = Γ₀ := by
  have : (fun j : ℕ => pendSeq (j + 1)) = gamSeq := funext pendSeq_succ
  rw [this]; exact iSup_gamSeq

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.DD_main
#print axioms LogicUnity.TrackA.value_omega_omega
#print axioms LogicUnity.TrackA.DD_lt_fixed
#print axioms LogicUnity.TrackA.iSup_pendSeq
