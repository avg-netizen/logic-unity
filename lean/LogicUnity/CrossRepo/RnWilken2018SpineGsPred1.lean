import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import R1Calculator.Correctness

/-!
# RnWilken2018SpineGsPred1: `pred₁`, `gs`, `lh`, and Closed `≤₁`-Spine Decomposition

Formalizes the structural `≤₁`-spine theory from Wilken (2018),
*Tracking chains revisited* (arXiv:1611.04348v3, §5.3), in full generality for
any `Laws R` / `LeftClosed R` relation and instantiated to every presentation
`OriginalProblems.Patterns.presents A ad R` with `A 1` (pure and additive `R_n`, `R_ω`):

1. **Abstract `pred₁`, `ImmSucc1`, `gs`, and `relRoot` (`Laws R`):**
   * `IsGreatestPred1 R p β` (`pred₁(β) = p`) and `ImmSucc1 R α β` (`β` is an `α`-`≤₁`-minimal
     strict `≤₁`-successor of `α`), with `isGreatestPred1_iff_immSucc1`.
   * `IsGreatestImmSucc1 R α g` (`gs(α) = g`), the greatest immediate `≤₁`-successor of `α`.
   * `relRoot R α H := sInf {β | α < β ∧ β ≤ H ∧ R β H}`. Whenever `IsLh R α H` and `α < H`,
     `relRoot R α H` is the unique `gs(α)`, satisfies `pred₁(gs(α)) = α`, and preserves
     `lh(gs(α)) = lh(α) = H`.
   * `not_exists_immSucc1_of_isLh_self`: if `lh(α) = α`, then `α` has no immediate `≤₁`-successor.

2. **Closed `≤₁`-Spine `spine1 R α H` and Exact Interval-Trapping:**
   * `spine1 R α H := {β | α ≤ β ∧ β ≤ H ∧ R β H}` is closed on the left, pairwise `R`-comparable,
     and every `β ∈ spine1 R α H` has `lh(β) = H`.
   * `spine1_gs_is_succ`: for `β ∈ spine1 R α H` with `β < H`, `relRoot R β H` is the exact
     least element of `spine1 R α H` strictly greater than `β`.
   * `spine1_mem_or_trapped`: every `x ∈ [α, H]` either lies on `spine1 R α H` or is strictly
     trapped between some `β ∈ spine1 R α H` and `gs(β)` with `R β x`, `¬ R x (gs β)`,
     and `∀ H', IsLh R x H' → H' < gs β`.

3. **Instantiation to `presents A ad R` (`A 1` and `A 2`):**
   * `rowOne_pred_trichotomy`: every `α : Ord` is either `≤₁`-minimal, has a unique greatest
     proper `<₁`-predecessor `pred₁(α)`, or has cofinally many proper `<₁`-predecessors.
   * `not_rowTwo_of_isGreatestPred1` and `not_rowTwo_of_isGreatestImmSucc1`: unconditional forward
     direction of Wilken 2018 §5.3 — any ordinal with a greatest `<₁`-predecessor (in particular,
     every `gs(β)`) has NO proper `<₂`-successor.
   * `rowTwo_source_is_spine_limit`: every proper `<₂`-source `β ∈ spine1 (R 1) α H` with
     `α < β` is a strict limit point of `spine1 (R 1) α H`.

4. **Concrete `R1Calculator` checks below `ε₀` (`by decide`):**
   * Verified `endpoint` / `intervalCheck` values for `ω`, `ω + 1`, `ω²`, `ω² + 1`, `ω^ω`,
     `ω^ω + ω`, `ω^ω + ω + 1`, illustrating the `≤₁`-spine `ω^ω <₁ ω^ω + ω <₁ ω^ω + ω + 1`.
-/

namespace LogicUnity.CrossRepo.RnWilken2018SpineGsPred1

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnKappaIndex (Laws Min1 IsLh root)
open LogicUnity.CrossRepo.RnSerialCalibration (rows_le rows_refl)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking
  (rowTwo_source_cofinal_rowOne rowOne_closed_left)
open scoped Ordinal

/-! ### 1. Abstract `pred₁`, `ImmSucc1`, `gs`, and `relRoot` -/

section Abstract

variable {R : Ord → Ord → Prop}

/-- `p` is the greatest proper `R`-predecessor of `β` (Wilken's `pred₁(β) = p`). -/
def IsGreatestPred1 (R : Ord → Ord → Prop) (p β : Ord) : Prop :=
  p < β ∧ R p β ∧ ∀ γ < β, R γ β → γ ≤ p

/-- `β` is an immediate `R`-successor of `α` (i.e. `α`-`≤₁`-minimal with `α < β` and `R α β`). -/
def ImmSucc1 (R : Ord → Ord → Prop) (α β : Ord) : Prop :=
  α < β ∧ R α β ∧ ∀ γ, α < γ → γ < β → ¬ R γ β

/-- `g` is the greatest immediate `R`-successor of `α` (Wilken's `gs(α) = g`). -/
def IsGreatestImmSucc1 (R : Ord → Ord → Prop) (α g : Ord) : Prop :=
  IsGreatest {β | ImmSucc1 R α β} g

/-- Relative root of `H` strictly above `α`: the least `β ∈ (α, H]` with `R β H`. -/
noncomputable def relRoot (R : Ord → Ord → Prop) (α H : Ord) : Ord :=
  sInf {β | α < β ∧ β ≤ H ∧ R β H}

/-- `R` is closed under nonempty bounded suprema on the left. -/
def LeftClosed (R : Ord → Ord → Prop) : Prop :=
  ∀ {α : Ord} {S : Set Ord}, S.Nonempty → (∀ β ∈ S, β < α ∧ R β α) →
    sSup S < α → R (sSup S) α

/-- `α` is the greatest proper `R`-predecessor of `β` iff `β` is an immediate `R`-successor
of `α`. -/
theorem isGreatestPred1_iff_immSucc1 {α β : Ord} :
    IsGreatestPred1 R α β ↔ ImmSucc1 R α β := by
  constructor
  · rintro ⟨hαβ, hR, hmax⟩
    refine ⟨hαβ, hR, fun γ hαγ hγβ hγR => ?_⟩
    exact (hmax γ hγβ hγR).not_gt hαγ
  · rintro ⟨hαβ, hR, hmin⟩
    refine ⟨hαβ, hR, fun γ hγβ hγR => ?_⟩
    by_contra h
    exact hmin γ (lt_of_not_ge h) hγβ hγR

theorem IsGreatestPred1.unique {p p' β : Ord}
    (h : IsGreatestPred1 R p β) (h' : IsGreatestPred1 R p' β) : p = p' :=
  le_antisymm (h'.2.2 p h.1 h.2.1) (h.2.2 p' h'.1 h'.2.1)

theorem IsGreatestImmSucc1.unique {α g g' : Ord}
    (h : IsGreatestImmSucc1 R α g) (h' : IsGreatestImmSucc1 R α g') : g = g' :=
  IsGreatest.unique h h'

theorem IsGreatestPred1.not_min1 {p β : Ord} (h : IsGreatestPred1 R p β) : ¬ Min1 R β :=
  fun hmin => hmin p h.1 h.2.1

theorem min1_not_exists_greatestPred1 {β : Ord} (hmin : Min1 R β) :
    ¬ ∃ p, IsGreatestPred1 R p β :=
  fun ⟨_, hp⟩ => hp.not_min1 hmin

theorem relRoot_mem (L : Laws R) {α H : Ord} (_hlh : IsLh R α H) (hαH : α < H) :
    α < relRoot R α H ∧ relRoot R α H ≤ H ∧ R (relRoot R α H) H := by
  have hne : {β | α < β ∧ β ≤ H ∧ R β H}.Nonempty := ⟨H, hαH, le_rfl, L.refl H⟩
  exact csInf_mem hne

theorem relRoot_immSucc1 (L : Laws R) {α H : Ord} (hlh : IsLh R α H) (hαH : α < H) :
    ImmSucc1 R α (relRoot R α H) := by
  obtain ⟨hαg, hgH, hgR⟩ := relRoot_mem L hlh hαH
  refine ⟨hαg, L.between hlh.1 hαg.le hgH, fun γ hαγ hγg hγR => ?_⟩
  have hγmem : γ ∈ {β | α < β ∧ β ≤ H ∧ R β H} :=
    ⟨hαγ, hγg.le.trans hgH, L.trans hγR hgR⟩
  exact hγg.not_ge (csInf_le' hγmem)

/-- **Existence of `gs(α)` at `relRoot R α H`.**
Whenever `H = lh(α)` and `α < H`, `relRoot R α H` is the greatest immediate `R`-successor
of `α`. -/
theorem relRoot_isGreatestImmSucc1 (L : Laws R) {α H : Ord}
    (hlh : IsLh R α H) (hαH : α < H) :
    IsGreatestImmSucc1 R α (relRoot R α H) := by
  refine ⟨relRoot_immSucc1 L hlh hαH, fun β hβ => ?_⟩
  obtain ⟨hαg, hgH, hgR⟩ := relRoot_mem L hlh hαH
  have hβH : β ≤ H := hlh.2 hβ.2.1
  by_contra h
  have hgβ : relRoot R α H < β := lt_of_not_ge h
  exact hβ.2.2 (relRoot R α H) hαg hgβ (L.between hgR hgβ.le hβH)

theorem relRoot_isGreatestPred1 (L : Laws R) {α H : Ord}
    (hlh : IsLh R α H) (hαH : α < H) :
    IsGreatestPred1 R α (relRoot R α H) :=
  isGreatestPred1_iff_immSucc1.mpr (relRoot_immSucc1 L hlh hαH)

/-- **Reach preservation:** `lh(gs(α)) = lh(α)`. -/
theorem isLh_of_isGreatestImmSucc1 (L : Laws R) {α g H : Ord}
    (hlh : IsLh R α H) (hg : IsGreatestImmSucc1 R α g) :
    IsLh R g H := by
  have hαH : α < H := lt_of_lt_of_le hg.1.1 (hlh.2 hg.1.2.1)
  have heq : g = relRoot R α H :=
    IsGreatestImmSucc1.unique hg (relRoot_isGreatestImmSucc1 L hlh hαH)
  subst heq
  refine ⟨(relRoot_mem L hlh hαH).2.2, fun y hy => hlh.2 (L.trans hg.1.2.1 hy)⟩

/-- Whenever `lh(α) = H` and `α < H`, there exists a unique `gs(α)`, equal to `relRoot R α H`,
with `lh(gs(α)) = H`. -/
theorem existsUnique_gs_of_isLh (L : Laws R) {α H : Ord}
    (hlh : IsLh R α H) (hαH : α < H) :
    ∃! g, IsGreatestImmSucc1 R α g :=
  ⟨relRoot R α H, relRoot_isGreatestImmSucc1 L hlh hαH,
    fun _ hg => IsGreatestImmSucc1.unique hg (relRoot_isGreatestImmSucc1 L hlh hαH)⟩

/-- If `lh(α) = α`, then `α` has no immediate `R`-successor and no `gs(α)`. -/
theorem not_exists_immSucc1_of_isLh_self {α : Ord} (hlh : IsLh R α α) :
    ¬ ∃ β, ImmSucc1 R α β := by
  rintro ⟨β, hαβ, hR, _⟩
  exact hαβ.not_ge (hlh.2 hR)

theorem not_exists_gs_of_isLh_self {α : Ord} (hlh : IsLh R α α) :
    ¬ ∃ g, IsGreatestImmSucc1 R α g :=
  fun ⟨g, hg⟩ => not_exists_immSucc1_of_isLh_self hlh ⟨g, hg.1⟩

end Abstract

/-! ### 2. Closed `≤₁`-Spine `spine1 R α H` and Exact Interval-Trapping -/

section Spine

variable {R : Ord → Ord → Prop}

/-- The `≤₁`-spine from `α` up to `H`: all `β ∈ [α, H]` with `R β H`. -/
def spine1 (R : Ord → Ord → Prop) (α H : Ord) : Set Ord :=
  {β | α ≤ β ∧ β ≤ H ∧ R β H}

theorem spine1_self_mem {α H : Ord} (h : R α H) (L : Laws R) : α ∈ spine1 R α H :=
  ⟨le_rfl, L.le h, h⟩

theorem spine1_top_mem {α H : Ord} (hαH : α ≤ H) (L : Laws R) : H ∈ spine1 R α H :=
  ⟨hαH, le_rfl, L.refl H⟩

/-- Any two elements of `spine1 R α H` are `R`-comparable. -/
theorem spine1_row_of_le (L : Laws R) {α H β γ : Ord}
    (hβ : β ∈ spine1 R α H) (hγ : γ ∈ spine1 R α H) (hle : β ≤ γ) : R β γ :=
  L.between hβ.2.2 hle hγ.2.1

/-- Every element of `spine1 R α H` has the same `lh`, namely `H`. -/
theorem spine1_isLh (L : Laws R) {α H β : Ord}
    (hlh : IsLh R α H) (hβ : β ∈ spine1 R α H) : IsLh R β H :=
  ⟨hβ.2.2, fun _ hy => hlh.2 (L.trans (L.between hlh.1 hβ.1 hβ.2.1) hy)⟩

/-- `spine1 R α H` is closed under nonempty suprema whenever `R` is left-closed. -/
theorem spine1_sSup_mem (L : Laws R) (hC : LeftClosed R) {α H : Ord} {S : Set Ord}
    (hne : S.Nonempty) (hsub : S ⊆ spine1 R α H) : sSup S ∈ spine1 R α H := by
  have hb : BddAbove S := ⟨H, fun β hβ => (hsub hβ).2.1⟩
  have hleH : sSup S ≤ H := csSup_le hne (fun β hβ => (hsub hβ).2.1)
  obtain ⟨β₀, hβ₀⟩ := hne
  have hαle : α ≤ sSup S := (hsub hβ₀).1.trans (le_csSup hb hβ₀)
  refine ⟨hαle, hleH, ?_⟩
  rcases hleH.eq_or_lt with heq | hlt
  · rw [heq]; exact L.refl H
  · exact hC ⟨β₀, hβ₀⟩ (fun β hβ => ⟨(hsub hβ).2.1.eq_or_lt.elim
      (fun hβH => False.elim (hlt.not_ge (hβH ▸ le_csSup hb hβ))) id, (hsub hβ).2.2⟩) hlt

/-- For `β ∈ spine1 R α H` with `β < H`, `relRoot R β H` is the least element of
`spine1 R α H` strictly above `β`. -/
theorem spine1_gs_isLeast_gt (L : Laws R) {α H β : Ord}
    (hlh : IsLh R α H) (hβ : β ∈ spine1 R α H) (hβH : β < H) :
    IsLeast {γ ∈ spine1 R α H | β < γ} (relRoot R β H) := by
  have hlhβ : IsLh R β H := spine1_isLh L hlh hβ
  obtain ⟨hβg, hgH, hgR⟩ := relRoot_mem L hlhβ hβH
  refine ⟨⟨⟨hβ.1.trans hβg.le, hgH, hgR⟩, hβg⟩, fun γ hγ => ?_⟩
  exact csInf_le' ⟨hγ.2, hγ.1.2.1, hγ.1.2.2⟩

/-- Every `x` strictly between `β ∈ spine1 R α H` and `gs(β) = relRoot R β H` satisfies
`R β x`, `¬ R x (gs β)`, `¬ R x H`, and has every `lh(x)` strictly below `gs(β)`. -/
theorem spine1_trap_between (L : Laws R) {α H β x : Ord}
    (hlh : IsLh R α H) (hβ : β ∈ spine1 R α H) (hβH : β < H)
    (hβx : β < x) (hxg : x < relRoot R β H) :
    R β x ∧ ¬ R x (relRoot R β H) ∧ ¬ R x H ∧ ∀ H', IsLh R x H' → H' < relRoot R β H := by
  have hlhβ : IsLh R β H := spine1_isLh L hlh hβ
  obtain ⟨hβg, hgH, hgR⟩ := relRoot_mem L hlhβ hβH
  have hβxR : R β x := L.between hβ.2.2 hβx.le (hxg.le.trans hgH)
  have hnotg : ¬ R x (relRoot R β H) := fun h =>
    (relRoot_immSucc1 L hlhβ hβH).2.2 x hβx hxg h
  have hnotH : ¬ R x H := fun h =>
    hnotg (L.between h hxg.le hgH)
  refine ⟨hβxR, hnotg, hnotH, fun H' hH' => ?_⟩
  by_contra h
  have hgH' : relRoot R β H ≤ H' := le_of_not_gt h
  exact hnotg (L.between hH'.1 hxg.le hgH')

/-- **Spine Dichotomy:** Every `x ∈ [α, H]` either lies on `spine1 R α H` or is strictly
trapped between some `β ∈ spine1 R α H` (`β < H`) and `gs(β) = relRoot R β H`. -/
theorem spine1_mem_or_trapped (L : Laws R) (hC : LeftClosed R) {α H x : Ord}
    (hlh : IsLh R α H) (hαx : α ≤ x) (hxH : x ≤ H) :
    x ∈ spine1 R α H ∨
      ∃ β ∈ spine1 R α H, β < H ∧ β < x ∧ x < relRoot R β H ∧
        R β x ∧ ¬ R x (relRoot R β H) ∧ ¬ R x H ∧
        ∀ H', IsLh R x H' → H' < relRoot R β H := by
  let S : Set Ord := {β ∈ spine1 R α H | β ≤ x}
  have hαS : α ∈ S := ⟨spine1_self_mem hlh.1 L, hαx⟩
  let β : Ord := sSup S
  have hβ_spine : β ∈ spine1 R α H :=
    spine1_sSup_mem L hC ⟨α, hαS⟩ (fun γ hγ => hγ.1)
  have hβx : β ≤ x := csSup_le ⟨α, hαS⟩ (fun γ hγ => hγ.2)
  rcases hβx.eq_or_lt with heq | hlt
  · exact Or.inl (heq ▸ hβ_spine)
  · right
    have hβH : β < H := hlt.trans_le hxH
    have hxg : x < relRoot R β H := by
      by_contra h
      have hgx : relRoot R β H ≤ x := le_of_not_gt h
      have hgS : relRoot R β H ∈ S :=
        ⟨(spine1_gs_isLeast_gt L hlh hβ_spine hβH).1.1, hgx⟩
      have hgle : relRoot R β H ≤ β := le_csSup ⟨x, fun γ hγ => hγ.2⟩ hgS
      exact (relRoot_mem L (spine1_isLh L hlh hβ_spine) hβH).1.not_ge hgle
    exact ⟨β, hβ_spine, hβH, hlt, hxg, spine1_trap_between L hlh hβ_spine hβH hlt hxg⟩

/-- When `κ` is `≤₁`-minimal and `IsLh R κ H`, `spine1 R κ H` contains *every* ordinal
`γ ≤ H` reaching `H`. -/
theorem root_spine_eq {κ H : Ord} (hκ : Min1 R κ) (hlh : IsLh R κ H) (L : Laws R) :
    spine1 R κ H = {γ | γ ≤ H ∧ R γ H} := by
  ext γ
  simp only [spine1, Set.mem_setOf_eq]
  refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hγH, hγR⟩ => ⟨?_, hγH, hγR⟩⟩
  by_contra h
  have hγκ : γ < κ := lt_of_not_ge h
  exact hκ γ hγκ (L.between hγR hγκ.le (L.le hlh.1))

end Spine

/-! ### 3. Instantiation to General `presents A ad R` (`A 1` and `A 2`) -/

section Presents

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- Every `presents A ad R` with `A 1` satisfies the four `Laws` for row 1. -/
theorem laws_rowOne_of_presents (hR : presents A ad R) (h1 : A 1) : Laws (R 1) where
  refl a := (hR.2 1 one_pos h1 a a).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  le h := ((hR.2 1 one_pos h1 _ _).mp h).1
  trans h12 h23 := by
    have H1 := (hR.2 1 one_pos h1 _ _).mp h12
    have H2 := (hR.2 1 one_pos h1 _ _).mp h23
    exact (hR.2 1 one_pos h1 _ _).mpr ⟨H1.1.trans H2.1, fun blocks hlen n p hs v hv =>
      (H1.2 blocks hlen n p hs v hv).trans
        (H2.2 blocks hlen n p hs v (fun i hi => (hv i hi).trans_le H1.1))⟩
  between hac hab hbc := rowOne_between hR h1 hab hbc hac

/-- Every `presents A ad R` with `A 1` has left-closed row 1. -/
theorem leftClosed_rowOne_of_presents (hR : presents A ad R) (h1 : A 1) : LeftClosed (R 1) :=
  fun hne hmem hlt =>
    rowOne_closed_left hR h1 hne (fun β hβ => (hmem β hβ).1) (fun β hβ => (hmem β hβ).2) hlt

/-- **Row-1 Predecessor Trichotomy:** In any `presents A ad R` with `A 1`, every ordinal `α`
either is `≤₁`-minimal, has a unique greatest proper `<₁`-predecessor `pred₁(α)`, or has
cofinally many proper `<₁`-predecessors. -/
theorem rowOne_pred_trichotomy (hR : presents A ad R) (h1 : A 1) (α : Ord) :
    Min1 (R 1) α ∨ (∃! p, IsGreatestPred1 (R 1) p α) ∨
      ∀ u < α, ∃ β, u < β ∧ β < α ∧ R 1 β α := by
  let S : Set Ord := {β | β < α ∧ R 1 β α}
  by_cases hne : S.Nonempty
  · by_cases hlt : sSup S < α
    · right; left
      have hp_rel : R 1 (sSup S) α :=
        rowOne_closed_left hR h1 hne (fun β hβ => hβ.1) (fun β hβ => hβ.2) hlt
      have hp : IsGreatestPred1 (R 1) (sSup S) α :=
        ⟨hlt, hp_rel, fun γ hγα hγR => le_csSup ⟨α, fun β hβ => hβ.1.le⟩ ⟨hγα, hγR⟩⟩
      exact ⟨sSup S, hp, fun p' hp' => IsGreatestPred1.unique hp' hp⟩
    · right; right
      intro u hu
      have hsup_eq : sSup S = α := le_antisymm (csSup_le hne (fun β hβ => hβ.1.le)) (le_of_not_gt hlt)
      by_contra hno
      push Not at hno
      have hub : sSup S ≤ u := csSup_le hne (fun β hβ => le_of_not_gt fun huβ => hno β huβ hβ.1 hβ.2)
      exact hu.not_ge (hsup_eq ▸ hub)
  · left
    intro u hu hRu
    exact hne ⟨u, hu, hRu⟩

/-- **Unconditional forward direction of Wilken 2018 §5.3 (`pred₁` vs. `<₂`):**
In any `presents A ad R` with `A 1` and `A 2`, an ordinal with a greatest proper `<₁`-predecessor
has NO proper `<₂`-successor. -/
theorem not_rowTwo_of_isGreatestPred1 (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {p α β : Ord} (hp : IsGreatestPred1 (R 1) p α) (hαβ : α < β) : ¬ R 2 α β := by
  intro h2α
  obtain ⟨x, hpx, hxα, hx1⟩ := rowTwo_source_cofinal_rowOne hR h1 h2 hαβ h2α p hp.1
  exact hpx.not_ge (hp.2.2 x hxα hx1)

/-- Every greatest immediate `≤₁`-successor `gs(α)` has NO proper `<₂`-successor. -/
theorem not_rowTwo_of_isGreatestImmSucc1 (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α g β : Ord} (hg : IsGreatestImmSucc1 (R 1) α g) (hgβ : g < β) : ¬ R 2 g β :=
  not_rowTwo_of_isGreatestPred1 hR h1 h2 (isGreatestPred1_iff_immSucc1.mpr hg.1) hgβ

/-- Every proper `<₂`-source `β` strictly above `α` on `spine1 (R 1) α H` is a strict limit
point of `spine1 (R 1) α H`. -/
theorem rowTwo_source_is_spine_limit (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α H β y : Ord} (hβ : β ∈ spine1 (R 1) α H) (hαβ : α < β)
    (hβy : β < y) (h2β : R 2 β y) :
    ∀ u < β, ∃ γ ∈ spine1 (R 1) α H, u < γ ∧ γ < β := by
  intro u hu
  have hm : max u α < β := max_lt hu hαβ
  obtain ⟨γ, hmγ, hγβ, hγ1⟩ := rowTwo_source_cofinal_rowOne hR h1 h2 hβy h2β (max u α) hm
  have hαγ : α ≤ γ := (le_max_right u α).trans hmγ.le
  have huγ : u < γ := (le_max_left u α).trans_lt hmγ
  have hγH : γ ≤ H := hγβ.le.trans hβ.2.1
  have hγRH : R 1 γ H := (laws_rowOne_of_presents hR h1).trans hγ1 hβ.2.2
  exact ⟨γ, ⟨hαγ, hγH, hγRH⟩, huγ, hγβ⟩

/-- Instantiation of the spine dichotomy to any `presents A ad R` with `A 1`. -/
theorem rowOne_spine_dichotomy (hR : presents A ad R) (h1 : A 1) {α H x : Ord}
    (hlh : IsLh (R 1) α H) (hαx : α ≤ x) (hxH : x ≤ H) :
    x ∈ spine1 (R 1) α H ∨
      ∃ β ∈ spine1 (R 1) α H, β < H ∧ β < x ∧ x < relRoot (R 1) β H ∧
        R 1 β x ∧ ¬ R 1 x (relRoot (R 1) β H) ∧ ¬ R 1 x H ∧
        ∀ H', IsLh (R 1) x H' → H' < relRoot (R 1) β H :=
  spine1_mem_or_trapped (laws_rowOne_of_presents hR h1)
    (leftClosed_rowOne_of_presents hR h1) hlh hαx hxH

end Presents

/-! ### 4. Concrete `R1Calculator` Checks Below `ε₀` (`by decide`) -/

section SubEps0Checks

open R1Calculator

private def nOne : ONote := ONote.ofNat 1
private def nTwo : ONote := ONote.ofNat 2
private def nOmega : ONote := ONote.omega
private def nOmegaSucc : ONote := ONote.oadd nOne 1 nOne
private def nOmegaSq : ONote := ONote.oadd nTwo 1 0
private def nOmegaSqSucc : ONote := ONote.oadd nTwo 1 nOne
private def nOmegaSqPlusTwo : ONote := ONote.oadd nTwo 1 nTwo
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 0
private def nOmegaPowOmegaPlusOmega : ONote := ONote.oadd nOmega 1 nOmega
private def nOmegaPowOmegaPlusOmegaSucc : ONote := ONote.oadd nOmega 1 nOmegaSucc

/-- `endpoint ω = ω + 1` and `ω ≤₁ ω + 1` (so `gs(ω) = ω + 1 = lh(ω)`). -/
theorem r1calc_omega_gs :
    endpoint nOmega = nOmegaSucc ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaSucc, by decide⟩ = true := by decide

/-- `endpoint ω² = ω² + 2`, `ω² ≤₁ ω² + 2`, and `¬ (ω² + 1 ≤₁ ω² + 2)`
(so `gs(ω²) = ω² + 2` and `pred₁(ω² + 2) = ω²`). -/
theorem r1calc_omegaSq_gs :
    endpoint nOmegaSq = nOmegaSqPlusTwo ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqPlusTwo, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaSqSucc, by decide⟩ ⟨nOmegaSqPlusTwo, by decide⟩ = false := by decide

/-- `endpoint (ω^ω) = ω^ω + ω + 1`, with the exact `≤₁`-spine
`ω^ω <₁ ω^ω + ω <₁ ω^ω + ω + 1`. -/
theorem r1calc_omegaPowOmega_spine :
    endpoint nOmegaPowOmega = nOmegaPowOmegaPlusOmegaSucc ∧
      endpoint nOmegaPowOmegaPlusOmega = nOmegaPowOmegaPlusOmegaSucc ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmega, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmegaPlusOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaSucc, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaSucc, by decide⟩ = true := by
  decide

end SubEps0Checks

/-! ### Axiom checks -/

#print axioms isGreatestPred1_iff_immSucc1
#print axioms relRoot_isGreatestImmSucc1
#print axioms relRoot_isGreatestPred1
#print axioms isLh_of_isGreatestImmSucc1
#print axioms existsUnique_gs_of_isLh
#print axioms not_exists_immSucc1_of_isLh_self
#print axioms spine1_sSup_mem
#print axioms spine1_gs_isLeast_gt
#print axioms spine1_trap_between
#print axioms spine1_mem_or_trapped
#print axioms root_spine_eq
#print axioms rowOne_pred_trichotomy
#print axioms not_rowTwo_of_isGreatestPred1
#print axioms not_rowTwo_of_isGreatestImmSucc1
#print axioms rowTwo_source_is_spine_limit
#print axioms rowOne_spine_dichotomy
#print axioms r1calc_omega_gs
#print axioms r1calc_omegaSq_gs
#print axioms r1calc_omegaPowOmega_spine

end LogicUnity.CrossRepo.RnWilken2018SpineGsPred1
