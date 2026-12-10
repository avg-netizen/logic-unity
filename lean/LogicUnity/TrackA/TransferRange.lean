import LogicUnity.TrackA.TransferBound
import LogicUnity.TrackA.UnitRange

/-!
# LogicUnity.TrackA.TransferRange

The exact range of the ranks of patterns with transfer rows (notes A-R24).

* `forest_of_index` — over `j` markers, every hierarchy index `d ≥ 1` is the operator of
  a well-formed limit forest (its ordinary limit rows spell `d` as a sum of powers of ω).
* `t3_surjective` — every ordinal below `φ(ω, 0)` is the value of a well-formed term.
* `rank3_range` — `(∃ x, Ok x ∧ HasRankU3 x α) ↔ α < veblen ω 0`.
* `rank3_range_top` — the same for the terms of whole patterns (`Top`).
-/

namespace LogicUnity.TrackA

open Ordinal Order U3

theorem op3_child (l k : U3) : op3 (child l k) = Hier (op3 l) (ω ^ t3 k) := rfl

theorem t3_unit (i l : U3) : t3 (unit i l) = op3 l (t3 i) := rfl

theorem t3_child (i k : U3) : t3 (child i k) = t3 i + ω ^ t3 k := rfl

/-- Over `j` markers, every index `d ≥ 1` below `α` is realized by a limit forest, given
terms for all values below `α`. -/
theorem forest_of_index (j : ℕ) {α : Ordinal.{0}}
    (ih : ∀ e, e < α → ∃ κ : U3, Ok κ ∧ t3 κ = e) :
    ∀ d : Ordinal.{0}, 0 < d → d < α → ∃ F : U3, OkF F ∧ op3 F = Hier (D j) d := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ihd =>
    intro hpos hd
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp d hpos
    have hc : c < α := by
      have h1 : ω ^ c ≤ d := by rw [e]; exact le_add_self
      exact lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans h1) hd
    obtain ⟨κ, hκ, tκ⟩ := ih c hc
    rcases eq_or_ne ζ 0 with h0 | h0
    · refine ⟨child (trs j) κ, OkF.root (okF_trs j) hκ, ?_⟩
      rw [op3_child, op3_trs, tκ, e, h0, zero_add]
    · obtain ⟨F, hF, oF⟩ := ihd ζ hζ (pos_iff_ne_zero.2 h0) (hζ.trans hd)
      refine ⟨child F κ, OkF.root hF hκ, ?_⟩
      rw [op3_child, oF, tκ, e]
      funext x
      exact Hier_add (lt_D j) ζ (ω ^ c) x

/-- **Every ordinal below `φ(ω, 0)` is the value of a well-formed term.** -/
theorem t3_surjective :
    ∀ α : Ordinal.{0}, α < veblen ω 0 → ∃ x : U3, Ok x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Ok.nil, h0.symm ▸ rfl⟩
    have hpos : 0 < α := pos_iff_ne_zero.2 h0
    by_cases hfix : ω ^ α = α
    · -- an epsilon number: Veblen normal form φ(j+1, γ) with γ < α
      obtain ⟨o, γ, hv, hγ⟩ : ∃ o γ, veblen o γ = α ∧ γ < α :=
        ⟨invVeblen₁ α, invVeblen₂ α,
          by have := veblen_invVeblen₁_invVeblen₂ α; rwa [hfix] at this,
          by have := invVeblen₂_lt α; rwa [hfix] at this⟩
      have ho0 : o ≠ 0 := by
        rintro rfl
        rw [veblen_zero_apply] at hv
        have h2 := (opow_lt_opow_iff_right one_lt_omega0).2 hγ
        rw [hv, hfix] at h2
        exact lt_irrefl _ h2
      have hoω : o < ω := by
        by_contra hcon
        have hle : ω ≤ o := not_lt.1 hcon
        have h1 : veblen ω 0 ≤ veblen o γ :=
          (veblen_zero_le_veblen_zero.2 hle).trans (veblen_le_veblen_iff_right.2 zero_le)
        rw [hv] at h1
        exact absurd hα (not_lt.2 h1)
      obtain ⟨n, rfl⟩ := lt_omega0.1 hoω
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact ho0 Nat.cast_zero)
      rw [Nat.cast_succ] at hv
      have hprin : IsPrincipal (· + ·) α := by
        rw [← hfix]; exact isPrincipal_add_omega0_opow α
      have h1α : (1 : Ordinal.{0}) < α := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        rwa [opow_zero, hfix] at this
      rcases eq_or_ne γ 0 with g0 | g0
      · subst g0
        exact ⟨unitK j, Ok.unit Ok.nil (OkF.root (okF_trs j) Ok.nil), (t3_unitK j).trans hv⟩
      · obtain ⟨β, c, e, hβ⟩ := right_decomp γ (pos_iff_ne_zero.2 g0)
        have hx0 : veblen ((j : Ordinal.{0}) + 1) β < α := by
          rw [← hv]; exact veblen_lt_veblen_iff_right.2 hβ
        obtain ⟨i, hi, ti⟩ := ih _ hx0 (hx0.trans hα)
        have hc : c < α := by
          have h1 : ω ^ c ≤ γ := by rw [e]; exact le_add_self
          exact lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans h1) hγ
        have hd : 1 + c < α := hprin h1α hc
        obtain ⟨F, hF, oF⟩ := forest_of_index j (fun e' he' => ih e' he' (he'.trans hα))
          (1 + c) (lt_of_lt_of_le zero_lt_one le_self_add) hd
        refine ⟨unit i F, Ok.unit hi hF, ?_⟩
        have e2 : Hier (D j) (1 + c) (veblen ((j : Ordinal.{0}) + 1) β) =
            Hier (S j) c (veblen ((j : Ordinal.{0}) + 1) β) := (Hier_add (lt_D j) 1 c _).symm
        rw [t3_unit, oF, ti, e2, ← hv, e]
        exact Hier_closed (S j) (isNormal_veblen _) (S_veblen (S_isLeast j)) c β
    · -- not an epsilon number: split off the last term of the normal form
      obtain ⟨ζ, c, e, hζ⟩ := right_decomp α hpos
      have hc : c < α := by
        have h1 : ω ^ c ≤ α := by rw [e]; exact le_add_self
        have h2 : c ≤ α := (right_le_opow c one_lt_omega0).trans h1
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [h] at h1
          exact absurd (le_antisymm h1 (right_le_opow α one_lt_omega0)) hfix
      obtain ⟨i, hi, ti⟩ := ih ζ hζ (hζ.trans hα)
      obtain ⟨k, hk, tk⟩ := ih c hc (hc.trans hα)
      refine ⟨child i k, Ok.child hi hk, ?_⟩
      rw [t3_child, ti, tk]; exact e.symm

/-- **The ranks of patterns with transfer rows are exactly the ordinals below
`φ(ω, 0)`.** -/
theorem rank3_range (α : Ordinal.{0}) :
    (∃ x : U3, Ok x ∧ HasRankU3 x α) ↔ α < veblen ω 0 :=
  ⟨fun ⟨_, h, hα⟩ => rank3_lt_phiOmega h hα, fun h => by
    obtain ⟨x, hx, e⟩ := t3_surjective α h
    exact ⟨x, hx, e ▸ theorem_J3 hx⟩⟩

/-! ### Placement: the terms of whole patterns

A unit (a continuation row) can only sit at a node of depth at least two: its row needs
the parent of its node. So the term of a whole pattern is a sequence of roots (`Top`)
whose own items carry no unit (`Mid`); below that every well-formed term occurs. -/

/-- The items of a root: children only. -/
inductive Mid : U3 → Prop
  | nil : Mid nil
  | child {i k : U3} : Mid i → Ok k → Mid (child i k)

/-- The term of a whole pattern: a sequence of roots. -/
inductive Top : U3 → Prop
  | nil : Top nil
  | child {i k : U3} : Top i → Mid k → Top (child i k)

theorem Mid.ok {x : U3} (h : Mid x) : Ok x := by
  induction h with
  | nil => exact Ok.nil
  | child _ hk ih => exact Ok.child ih hk

theorem Top.ok {x : U3} (h : Top x) : Ok x := by
  induction h with
  | nil => exact Ok.nil
  | child _ hk ih => exact Ok.child ih hk.ok

theorem exp_lt_of_decomp {α ζ c b : Ordinal.{0}} (e : α = ζ + ω ^ c) (h : α < b) : c < b :=
  lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans (e ▸ le_add_self)) h

theorem mid_surjective :
    ∀ α : Ordinal.{0}, α < veblen ω 0 → ∃ x : U3, Mid x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Mid.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, tk⟩ := t3_surjective c (exp_lt_of_decomp e hα)
    refine ⟨child i k, Mid.child hi hk, ?_⟩
    rw [t3_child, ti, tk]; exact e.symm

/-- **Every ordinal below `φ(ω, 0)` is the value of the term of a whole pattern.** -/
theorem top_surjective :
    ∀ α : Ordinal.{0}, α < veblen ω 0 → ∃ x : U3, Top x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Top.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, tk⟩ := mid_surjective c (exp_lt_of_decomp e hα)
    refine ⟨child i k, Top.child hi hk, ?_⟩
    rw [t3_child, ti, tk]; exact e.symm

/-- **The ranks of whole patterns with rows `N`, `C`, `T` are exactly the ordinals below
`φ(ω, 0)`.** -/
theorem rank3_range_top (α : Ordinal.{0}) :
    (∃ x : U3, Top x ∧ HasRankU3 x α) ↔ α < veblen ω 0 :=
  ⟨fun ⟨_, h, hα⟩ => rank3_lt_phiOmega h.ok hα, fun h => by
    obtain ⟨x, hx, e⟩ := top_surjective α h
    exact ⟨x, hx, e ▸ theorem_J3 hx.ok⟩⟩

theorem top_theta (k : ℕ) : Top (theta k) :=
  Top.child Top.nil (Mid.child Mid.nil (Ok.unit Ok.nil (OkF.root (okF_trs k) Ok.nil)))

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.rank3_range
#print axioms LogicUnity.TrackA.rank3_range_top
