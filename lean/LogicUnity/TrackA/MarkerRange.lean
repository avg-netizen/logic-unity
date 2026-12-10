import LogicUnity.TrackA.MarkerBound

/-!
# LogicUnity.TrackA.MarkerRange

The exact range of the ranks of marker forests (notes A-R31).

Whole-pattern terms: `Top4` (a sequence of roots whose own items are children), with
`Wf` below (items), `WfF` (limit forests) and `Kids` (the children of a root or of a
marker: children only).  These are well-formed in the sense of `RankFour.lean`.

* `marker_forest` — every count `i` is spelled by markers with children: a limit forest
  with operator `DD i`.
* `wf_surjective`, `top4_surjective` — every ordinal below `Γ₀` is a value.
* `rank4_range` — `(∃ x, Top4 x ∧ HasRankU4 x α) ↔ α < Γ₀`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U4

mutual
/-- Items of a node below the roots. -/
inductive Wf : U4 → Prop
  | nil : Wf nil
  | child {i k : U4} : Wf i → Wf k → Wf (child i k)
  | unit {i l : U4} : Wf i → WfF l → Wf (unit i l)
/-- Limit forests: limit rows, and markers whose items are children. -/
inductive WfF : U4 → Prop
  | nil : WfF nil
  | root {l k : U4} : WfF l → Wf k → WfF (child l k)
  | tr {l k : U4} : WfF l → Kids k → WfF (tr l k)
/-- Children only (the items of a root, or of a marker). -/
inductive Kids : U4 → Prop
  | nil : Kids nil
  | child {i k : U4} : Kids i → Wf k → Kids (child i k)
end

/-- The term of a whole pattern: a sequence of roots. -/
inductive Top4 : U4 → Prop
  | nil : Top4 nil
  | child {i k : U4} : Top4 i → Kids k → Top4 (child i k)

theorem wf_ok (x : U4) : (Wf x → Ok x) ∧ (WfF x → OkF x) ∧ (Kids x → Ok x) := by
  induction x with
  | nil => exact ⟨fun _ => Ok.nil, fun _ => OkF.nil, fun _ => Ok.nil⟩
  | child i k ihi ihk =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact Ok.child (ihi.1 hi) (ihk.1 hk)
    · cases h with
      | root hl hk => exact OkF.root (ihi.2.1 hl) (ihk.1 hk)
    · cases h with
      | child hi hk => exact Ok.child (ihi.2.2 hi) (ihk.1 hk)
  | unit i l ihi ihl =>
    refine ⟨fun h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h with
    | unit hi hl => exact Ok.unit (ihi.1 hi) (ihl.2.1 hl)
  | tr i k ihi ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | tr hl hk => exact OkF.tr (ihi.2.1 hl) (ihk.2.2 hk)

theorem Top4.ok {x : U4} (h : Top4 x) : Ok x := by
  induction h with
  | nil => exact Ok.nil
  | child _ hk ih => exact Ok.child ih ((wf_ok _).2.2 hk)

theorem start_lt (x : Ordinal.{0}) : x < (fun t : Ordinal.{0} => t + ω ^ t) x :=
  lt_add_of_pos_right x (opow_pos x omega0_pos)

/-! ### Building blocks, given terms for all smaller values -/

section blocks

variable {α : Ordinal.{0}} (ih : ∀ e, e < α → ∃ x : U4, Wf x ∧ t4 x = e)

include ih

/-- Children with any value below `α`. -/
theorem kids_of : ∀ κ : Ordinal.{0}, κ < α → ∃ K : U4, Kids K ∧ t4 K = κ := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ihκ =>
    intro hκ
    rcases eq_or_ne κ 0 with h0 | h0
    · exact ⟨nil, Kids.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp κ (pos_iff_ne_zero.2 h0)
    obtain ⟨K, hK, tK⟩ := ihκ ζ hζ (hζ.trans hκ)
    obtain ⟨X, hX, tX⟩ := ih c (exp_lt_of_decomp e hκ)
    refine ⟨child K X, Kids.child hK hX, ?_⟩
    show t4 K + ω ^ t4 X = κ
    rw [tK, tX]; exact e.symm

/-- **Markers spell any count**: a limit forest whose operator is `DD i`. -/
theorem marker_forest : ∀ i : Ordinal.{0}, i < α → ∃ F : U4, WfF F ∧ op4 F = DD i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ihi =>
    intro hi
    rcases eq_or_ne i 0 with h0 | h0
    · exact ⟨nil, WfF.nil, h0.symm ▸ DD_zero.symm⟩
    obtain ⟨ζ, κ, e, hζ⟩ := right_decomp i (pos_iff_ne_zero.2 h0)
    obtain ⟨F, hF, oF⟩ := ihi ζ hζ (hζ.trans hi)
    obtain ⟨K, hK, tK⟩ := kids_of ih κ (exp_lt_of_decomp e hi)
    refine ⟨tr F K, WfF.tr hF hK, ?_⟩
    show MH (op4 F) (ω ^ t4 K) = DD i
    rw [oF, tK, ← MH_start ζ, MH_add start_lt, MH_start, ← e]

/-- Ordinary limit rows spell any index. -/
theorem roots_index {F : U4} (hF : WfF F) : ∀ d : Ordinal.{0}, d < α →
    ∃ F' : U4, WfF F' ∧ ∀ x, op4 F' x = Hier (op4 F) d x := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ihd =>
    intro hd
    rcases eq_or_ne d 0 with h0 | h0
    · exact ⟨F, hF, fun x => by rw [h0, Hier_zero]⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp d (pos_iff_ne_zero.2 h0)
    obtain ⟨F', hF', oF'⟩ := ihd ζ hζ (hζ.trans hd)
    obtain ⟨X, hX, tX⟩ := ih c (exp_lt_of_decomp e hd)
    refine ⟨child F' X, WfF.root hF' hX, fun x => ?_⟩
    show Hier (op4 F') (ω ^ t4 X) x = Hier (op4 F) d x
    have e1 : op4 F' = Hier (op4 F) ζ := funext oF'
    rw [e1, tX, Hier_add (lt_op4 F) ζ _ x, ← e]

end blocks

/-! ### The steps of a level -/

theorem g_zero {o : Ordinal.{0}} (ho : o ≠ 0) {g : Ordinal.{0} → Ordinal.{0}}
    (hg : ∀ t, IsLeast (FPc o t) (g t)) : g 0 = veblen o 0 := by
  refine (hg 0).unique ⟨⟨veblen_pos, fun j hj => veblen_veblen_of_lt hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := (mem_range_veblen ho).2 hσ
  exact veblen_le_veblen_iff_right.2 zero_le

theorem lt_veblen_self_of_lt_gam {a : Ordinal.{0}} (h : a < Γ₀) : a < veblen a 0 := by
  refine lt_of_le_of_ne (veblen_zero_strictMono.le_apply) ?_
  intro heq
  obtain ⟨z, hz⟩ := mem_range_gamma.2 heq.symm
  have : (Γ₀ : Ordinal.{0}) ≤ a := by rw [← hz]; exact gamma_le_gamma.2 zero_le
  exact absurd h (not_lt.2 this)

/-- For a level that is not a limit, the count `i` with `1 + i = o`. -/
theorem pred_level {o : Ordinal.{0}} (ho : o ≠ 0) (hnl : ¬ IsSuccLimit o) :
    ∃ i : Ordinal.{0}, 1 + i = o ∧ i ≤ o ∧ ¬ IsSuccLimit i := by
  rcases lt_or_ge o ω with h | h
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact ho Nat.cast_zero)
    refine ⟨(m : Ordinal.{0}), ?_, ?_, ?_⟩
    · have : ((1 + m : ℕ) : Ordinal.{0}) = ((m + 1 : ℕ) : Ordinal.{0}) := by rw [Nat.add_comm]
      rwa [Nat.cast_add, Nat.cast_one] at this
    · exact Nat.cast_le.2 (Nat.le_succ m)
    · intro hl
      exact absurd (natCast_lt_omega0 m) (not_lt.2 (omega0_le_of_isSuccLimit hl))
  · exact ⟨o, one_add_of_omega0_le h, le_rfl, hnl⟩

/-! ### Surjectivity -/

/-- **Every ordinal below `Γ₀` is the value of a marker forest.** -/
theorem wf_surjective : ∀ α : Ordinal.{0}, α < Γ₀ → ∃ x : U4, Wf x ∧ t4 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have ih' : ∀ e, e < α → ∃ x : U4, Wf x ∧ t4 x = e := fun e he => ih e he (he.trans hα)
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Wf.nil, h0.symm ▸ rfl⟩
    have hpos : 0 < α := pos_iff_ne_zero.2 h0
    by_cases hfix : ω ^ α = α
    · -- an ε-number: Veblen normal form φ(o, γ) with o, γ < α
      obtain ⟨o, γ, hv, hγ, hoα'⟩ : ∃ o γ, veblen o γ = α ∧ γ < α ∧ o ≤ α :=
        ⟨invVeblen₁ α, invVeblen₂ α,
          by have := veblen_invVeblen₁_invVeblen₂ α; rwa [hfix] at this,
          by have := invVeblen₂_lt α; rwa [hfix] at this, invVeblen₁_le α⟩
      have ho0 : o ≠ 0 := by
        rintro rfl
        rw [veblen_zero_apply] at hv
        have h2 := (opow_lt_opow_iff_right one_lt_omega0).2 hγ
        rw [hv, hfix] at h2
        exact lt_irrefl _ h2
      have hoα : o < α := by
        refine lt_of_le_of_ne hoα' ?_
        rintro rfl
        have h1 : veblen o 0 ≤ veblen o γ := veblen_le_veblen_iff_right.2 zero_le
        rw [hv] at h1
        exact absurd (lt_veblen_self_of_lt_gam hα) (not_lt.2 h1)
      have hprin : IsPrincipal (· + ·) α := by
        rw [← hfix]; exact isPrincipal_add_omega0_opow α
      have h1α : (1 : Ordinal.{0}) < α := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        rwa [opow_zero, hfix] at this
      -- the step `g` of level `o`, and limit forests for all its hierarchies
      obtain ⟨g, hg, hfam⟩ : ∃ g : Ordinal.{0} → Ordinal.{0}, (∀ t, IsLeast (FPc o t) (g t)) ∧
          ∀ c, c < α → ∃ F' : U4, WfF F' ∧ ∀ x, op4 F' x = Hier g c x := by
        by_cases hlim : IsSuccLimit o
        · obtain ⟨F, hF, oF⟩ := marker_forest ih' o hoα
          refine ⟨DD o, fun t => ?_, fun c hc => ?_⟩
          · have h := (DD_main o).2 hlim t
            rwa [one_add_of_omega0_le (omega0_le_of_isSuccLimit hlim)] at h
          · obtain ⟨F', hF', oF'⟩ := roots_index ih' hF c hc
            exact ⟨F', hF', fun x => by rw [oF' x, oF]⟩
        · obtain ⟨i, hi1, hio, hinl⟩ := pred_level ho0 hlim
          obtain ⟨F, hF, oF⟩ := marker_forest ih' i (lt_of_le_of_lt hio hoα)
          refine ⟨fun t => Hier (DD i) 1 t, fun t => ?_, fun c hc => ?_⟩
          · have h := (DD_main i).1 hinl t
            rwa [hi1] at h
          · obtain ⟨F', hF', oF'⟩ := roots_index ih' hF (1 + c) (hprin h1α hc)
            exact ⟨F', hF', fun x => by
              rw [oF' x, oF]; exact (Hier_add (lt_DD i) 1 c x).symm⟩
      rcases eq_or_ne γ 0 with g0 | g0
      · subst g0
        obtain ⟨F', hF', oF'⟩ := hfam 0 hpos
        refine ⟨unit nil F', Wf.unit Wf.nil hF', ?_⟩
        show op4 F' 0 = α
        rw [oF' 0, Hier_zero, g_zero ho0 hg, hv]
      · obtain ⟨β, c, e, hβ⟩ := right_decomp γ (pos_iff_ne_zero.2 g0)
        have hx0 : veblen o β < α := by
          rw [← hv]; exact veblen_lt_veblen_iff_right.2 hβ
        obtain ⟨X, hX, tX⟩ := ih' _ hx0
        have hc : c < α := exp_lt_of_decomp e hγ
        obtain ⟨F', hF', oF'⟩ := hfam c hc
        refine ⟨unit X F', Wf.unit hX hF', ?_⟩
        show op4 F' (t4 X) = α
        rw [oF' (t4 X), tX, Hier_closed g (isNormal_veblen o) (g_veblen ho0 hg) c β, ← e, hv]
    · -- not an ε-number: split off the last term of the normal form
      obtain ⟨ζ, c, e, hζ⟩ := right_decomp α hpos
      have hc : c < α := by
        have h1 : ω ^ c ≤ α := by rw [e]; exact le_add_self
        have h2 : c ≤ α := (right_le_opow c one_lt_omega0).trans h1
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [h] at h1
          exact absurd (le_antisymm h1 (right_le_opow α one_lt_omega0)) hfix
      obtain ⟨i, hi, ti⟩ := ih' ζ hζ
      obtain ⟨k, hk, tk⟩ := ih' c hc
      refine ⟨child i k, Wf.child hi hk, ?_⟩
      show t4 i + ω ^ t4 k = α
      rw [ti, tk]; exact e.symm

theorem kids_surjective : ∀ κ : Ordinal.{0}, κ < Γ₀ → ∃ K : U4, Kids K ∧ t4 K = κ :=
  fun κ hκ => kids_of (α := Γ₀) (fun e he => wf_surjective e he) κ hκ

/-- **Every ordinal below `Γ₀` is the value of the term of a whole pattern.** -/
theorem top4_surjective : ∀ α : Ordinal.{0}, α < Γ₀ → ∃ x : U4, Top4 x ∧ t4 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨nil, Top4.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, tk⟩ := kids_surjective c (exp_lt_of_decomp e hα)
    refine ⟨child i k, Top4.child hi hk, ?_⟩
    show t4 i + ω ^ t4 k = α
    rw [ti, tk]; exact e.symm

/-- **The ranks of marker forests are exactly the ordinals below the Feferman–Schütte
ordinal `Γ₀`.** -/
theorem rank4_range (α : Ordinal.{0}) :
    (∃ x : U4, Top4 x ∧ HasRankU4 x α) ↔ α < Γ₀ :=
  ⟨fun ⟨_, h, hα⟩ => rank4_lt_gamma h.ok hα, fun h => by
    obtain ⟨x, hx, e⟩ := top4_surjective α h
    exact ⟨x, hx, e ▸ theorem_J4 hx.ok⟩⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.wf_surjective
#print axioms LogicUnity.TrackA.rank4_range
