import LogicUnity.TrackA.MarkerValues

/-!
# LogicUnity.TrackA.MarkerBound

The upper bound for marker forests (notes A-R31): every well-formed term of `U4` has
value — hence rank — below the Feferman–Schütte ordinal `Γ₀`.

`SS a t` is the next common fixed point of `φ(j, ·)`, `j ≤ a`, above `t`.  The operator of
a limit forest is bounded by a hierarchy `Hier (SS a) c` with `a, c < Γ₀`: an ordinary
limit row raises the index `c`, a marker with children of value `κ` raises the level `a`
(and the index) by `ω ^ κ` (`MH_SS_le`, `gamma_bound`).

* `t4_lt_gamma` — `Ok x → t4 x < Γ₀`.
* `rank4_lt_gamma` — `Ok x → HasRankU4 x α → α < Γ₀`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U4

/-! ### The steps `SS a` -/

theorem fpc_nonempty (o t : Ordinal.{0}) : (FPc o t).Nonempty :=
  ⟨veblen o (t + 1), lt_of_lt_of_le (lt_add_one t) (right_le_veblen _ _),
    fun _ hj => veblen_veblen_of_lt hj _⟩

/-- The next common fixed point of `φ(j, ·)`, `j ≤ a`, above `t`. -/
noncomputable def SS (a t : Ordinal.{0}) : Ordinal.{0} := sInf (FPc (a + 1) t)

theorem SS_isLeast (a t : Ordinal.{0}) : IsLeast (FPc (a + 1) t) (SS a t) :=
  ⟨csInf_mem (fpc_nonempty _ _), fun _ hθ => csInf_le' hθ⟩

theorem succ_ne_zero' (a : Ordinal.{0}) : a + 1 ≠ 0 := by
  intro h
  have : (1 : Ordinal.{0}) ≤ a + 1 := le_add_self
  rw [h] at this
  exact absurd this (by norm_num)

theorem lt_SS (a t : Ordinal.{0}) : t < SS a t := (SS_isLeast a t).1.1

theorem SS_mono (a : Ordinal.{0}) : Monotone (SS a) := fun t t' h =>
  (SS_isLeast a t).2 ⟨lt_of_le_of_lt h (lt_SS a t'), (SS_isLeast a t').1.2⟩

theorem SS_level_mono {a a' : Ordinal.{0}} (h : a ≤ a') (t : Ordinal.{0}) : SS a t ≤ SS a' t :=
  (SS_isLeast a t).2 (fpc_mono (add_le_add_left h 1) (SS_isLeast a' t).1)

/-- A bound for the hierarchy over `SS a`, at every index. -/
theorem Hier_SS_le (a c x : Ordinal.{0}) :
    Hier (SS a) c x ≤ veblen (a + 1) (x + 1 + ω ^ c) := by
  rcases eq_or_ne c 0 with h0 | h0
  · subst h0
    rw [Hier_zero]
    have h1 : SS a x ≤ veblen (a + 1) (x + 1) :=
      (SS_isLeast a x).2 ⟨lt_of_lt_of_le (lt_add_one x) (right_le_veblen _ _),
        fun _ hj => veblen_veblen_of_lt hj _⟩
    exact h1.trans (veblen_le_veblen_iff_right.2 le_self_add)
  · obtain ⟨β, _, hβ, e⟩ := closed_form (succ_ne_zero' a) (SS_isLeast a)
      (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)) x
    rw [e]
    exact veblen_le_veblen_iff_right.2 (add_le_add_left hβ _)

/-- Monotone in level and index. -/
theorem Hier_SS_mono {a a' c c' : Ordinal.{0}} (ha : a ≤ a') (hc : c ≤ c') (t : Ordinal.{0}) :
    Hier (SS a) c t ≤ Hier (SS a') c' t :=
  (Hier_le_of_le (SS_level_mono ha) (SS_mono a') c t).trans (Hier_idx_mono (lt_SS a') t hc)

/-- One marker over a level-`a` hierarchy is bounded at level `a + 1`. -/
theorem diag_bound_ord (a c t : Ordinal.{0}) :
    Hier (SS a) (c + ω ^ t) t ≤ Hier (SS (a + 1)) (c + 1) t := by
  have h1 : (1 : Ordinal.{0}) ≤ c + 1 := le_add_self
  obtain ⟨β, _, _, e⟩ := closed_form (succ_ne_zero' (a + 1)) (SS_isLeast (a + 1)) h1 t
  set θ := Hier (SS (a + 1)) (c + 1) t with hθ
  have hfix : veblen (a + 1) θ = θ := by
    rw [e]
    exact veblen_veblen_of_lt (lt_add_one _) _
  have hpow : ω ^ θ = θ := by
    have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ a + 1) hfix
    rwa [veblen_zero_apply] at this
  have hprin : IsPrincipal (· + ·) θ := by rw [← hpow]; exact isPrincipal_add_omega0_opow θ
  have hopow : ∀ {y : Ordinal.{0}}, y < θ → ω ^ y < θ := fun {y} hy => by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
    rwa [hpow] at this
  have htθ : t < θ := lt_Hier (lt_SS (a + 1)) _ t
  have hcθ : c < θ := by
    have h2 : c + 1 ≤ θ := by
      rw [e]
      exact ((right_le_opow (c + 1) one_lt_omega0).trans le_add_self).trans (right_le_veblen _ _)
    exact lt_of_lt_of_le (lt_add_one c) h2
  have h1θ : (1 : Ordinal.{0}) < θ := by
    have := hopow (lt_of_le_of_lt zero_le htθ)
    simpa using this
  have hidx : t + 1 + ω ^ (c + ω ^ t) < θ :=
    hprin (hprin htθ h1θ) (hopow (hprin hcθ (hopow htθ)))
  exact (Hier_SS_le a _ t).trans (lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hidx) hfix).le

/-! ### Comparison of marker hierarchies -/

theorem MH_mono {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x) (hm : Monotone g) :
    ∀ i : Ordinal.{0}, Monotone (MH g i) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rw [MH_zero]; exact hm
  | add_one i ih =>
    intro t t' h
    rw [MH_add_one]
    show Hier (MH g i) (ω ^ t) t ≤ Hier (MH g i) (ω ^ t') t'
    exact (Hier_mono ih _ h).trans
      (Hier_idx_mono (lt_MH hg i) t' (opow_le_opow_right omega0_pos h))
  | limit l hl ih =>
    intro t t' h
    rw [MH_limit g hl, MH_limit g hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 h).trans (Ordinal.le_iSup (fun ν : Set.Iio l => MH g ν.1 t') μ)

/-- A marker hierarchy over a smaller operator is smaller. -/
theorem MH_le_of_le {g g' : Ordinal.{0} → Ordinal.{0}} (hle : ∀ x, g x ≤ g' x)
    (hg' : ∀ x, x < g' x) (hm : Monotone g') :
    ∀ i t : Ordinal.{0}, MH g i t ≤ MH g' i t := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro t; rw [MH_zero, MH_zero]; exact hle t
  | add_one i ih =>
    intro t
    rw [MH_add_one, MH_add_one]
    exact Hier_le_of_le ih (MH_mono hg' hm i) _ t
  | limit l hl ih =>
    intro t
    rw [MH_limit g hl, MH_limit g' hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 t).trans (Ordinal.le_iSup (fun ν : Set.Iio l => MH g' ν.1 t) μ)

/-- `i` markers over a level-`a` hierarchy are bounded at level `a + i`. -/
theorem MH_SS_le (a c : Ordinal.{0}) :
    ∀ i t : Ordinal.{0}, MH (Hier (SS a) c) i t ≤ Hier (SS (a + i)) (c + i) t := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro t; rw [MH_zero, add_zero, add_zero]
  | add_one i ih =>
    intro t
    rw [MH_add_one]
    show Hier (MH (Hier (SS a) c) i) (ω ^ t) t ≤ _
    refine (Hier_le_of_le ih (Hier_mono (SS_mono (a + i)) (c + i)) _ t).trans ?_
    rw [Hier_add (lt_SS (a + i)) (c + i) _ t, ← add_assoc, ← add_assoc]
    exact diag_bound_ord (a + i) (c + i) t
  | limit l hl ih =>
    intro t
    rw [MH_limit _ hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 t).trans
      (Hier_SS_mono ((add_le_add_iff_left a).2 μ.2.le) ((add_le_add_iff_left c).2 μ.2.le) t)

/-! ### `Γ₀` -/

theorem veblen_gam : veblen (Γ₀ : Ordinal.{0}) 0 = Γ₀ := veblen_gamma_zero 0

theorem gam_pos : (0 : Ordinal.{0}) < Γ₀ := by
  rw [← veblen_gam]; exact veblen_pos

theorem veblen_lt_gam {a y : Ordinal.{0}} (ha : a < Γ₀) (hy : y < Γ₀) : veblen a y < Γ₀ := by
  have hfix : veblen a Γ₀ = Γ₀ := by
    have := veblen_veblen_of_lt ha (0 : Ordinal.{0})
    rwa [veblen_gam] at this
  exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hy) hfix

theorem opow_gam : ω ^ (Γ₀ : Ordinal.{0}) = Γ₀ := by
  have := veblen_veblen_of_lt gam_pos (0 : Ordinal.{0})
  rwa [veblen_gam, veblen_zero_apply] at this

theorem prin_gam : IsPrincipal (· + ·) (Γ₀ : Ordinal.{0}) := by
  rw [← opow_gam]; exact isPrincipal_add_omega0_opow _

theorem opow_lt_gam {y : Ordinal.{0}} (h : y < Γ₀) : ω ^ y < Γ₀ := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h
  rwa [opow_gam] at this

theorem one_lt_gam : (1 : Ordinal.{0}) < Γ₀ := by
  have := opow_lt_gam gam_pos
  simpa using this

/-! ### The bound -/

/-- Values of items are below `Γ₀`; operators of limit forests are bounded by a hierarchy
over some `SS a` with level and index below `Γ₀`. -/
theorem gamma_bound (x : U4) :
    (Ok x → t4 x < Γ₀) ∧
    (OkF x → ∃ a c : Ordinal.{0}, a < Γ₀ ∧ c < Γ₀ ∧ ∀ t, op4 x t ≤ Hier (SS a) c t) := by
  induction x with
  | nil =>
    refine ⟨fun _ => gam_pos, fun _ => ⟨0, 0, gam_pos, gam_pos, fun t => ?_⟩⟩
    rw [Hier_zero]
    -- t + ω ^ t is below the next ε-number
    have hθ := (SS_isLeast 0 t).1
    have hpow : ω ^ SS 0 t = SS 0 t := by
      have := hθ.2 0 (by norm_num)
      rwa [veblen_zero_apply] at this
    have hprin : IsPrincipal (· + ·) (SS 0 t) := by
      rw [← hpow]; exact isPrincipal_add_omega0_opow _
    have h2 : ω ^ t < SS 0 t := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 hθ.1
      rwa [hpow] at this
    exact (hprin hθ.1 h2).le
  | child i k ihi ihk =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact prin_gam (ihi.1 hi) (opow_lt_gam (ihk.1 hk))
    · cases h with
      | root hl hk =>
        obtain ⟨a, c, ha, hc, hb⟩ := ihi.2 hl
        refine ⟨a, c + ω ^ t4 k, ha, prin_gam hc (opow_lt_gam (ihk.1 hk)), fun t => ?_⟩
        show Hier (op4 i) (ω ^ t4 k) t ≤ _
        refine (Hier_le_of_le hb (Hier_mono (SS_mono a) c) _ t).trans ?_
        rw [Hier_add (lt_SS a) c _ t]
  | unit i l ihi ihl =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      obtain ⟨a, c, ha, hc, hb⟩ := ihl.2 hl
      have ht := ihi.1 hi
      show op4 l (t4 i) < Γ₀
      refine lt_of_le_of_lt ((hb _).trans (Hier_SS_le a c _)) ?_
      exact veblen_lt_gam (prin_gam ha one_lt_gam)
        (prin_gam (prin_gam ht one_lt_gam) (opow_lt_gam hc))
  | tr i k ihi ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h with
    | tr hl hk =>
      obtain ⟨a, c, ha, hc, hb⟩ := ihi.2 hl
      have hκ : ω ^ t4 k < Γ₀ := opow_lt_gam (ihk.1 hk)
      refine ⟨a + ω ^ t4 k, c + ω ^ t4 k, prin_gam ha hκ, prin_gam hc hκ, fun t => ?_⟩
      show MH (op4 i) (ω ^ t4 k) t ≤ _
      exact (MH_le_of_le hb (fun x => lt_Hier (lt_SS a) c x) (Hier_mono (SS_mono a) c) _ t).trans
        (MH_SS_le a c _ t)

/-- **Every marker forest has value below `Γ₀`.** -/
theorem t4_lt_gamma {x : U4} (h : Ok x) : t4 x < Γ₀ := (gamma_bound x).1 h

/-- **Every rank of a well-formed marker forest is below `Γ₀`.** -/
theorem rank4_lt_gamma {x : U4} (h : Ok x) {α : Ordinal.{0}} (hα : HasRankU4 x α) : α < Γ₀ := by
  rw [(hasRankU4_iff h α).1 hα]; exact t4_lt_gamma h

/-- The ranks of well-formed marker forests have supremum exactly `Γ₀`. -/
theorem rank4_sup :
    (∀ (x : U4) (α : Ordinal.{0}), Ok x → HasRankU4 x α → α < Γ₀) ∧
    (∀ α : Ordinal.{0}, α < Γ₀ → ∃ x : U4, Ok x ∧ ∃ β, α < β ∧ HasRankU4 x β) :=
  ⟨fun _ _ h hα => rank4_lt_gamma h hα, fun _ h => tower_cofinal h⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.t4_lt_gamma
#print axioms LogicUnity.TrackA.rank4_sup
