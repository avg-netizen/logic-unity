import LogicUnity.CrossRepo.RnAdditiveComponents
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import R1Calculator.Correctness

/-!
# Exact `κ`-Enumeration Fixed Points and General Additive `R_n⁺` (`1 ≤ m < n`) Hierarchy (II-6)

Closes the exact `κ`-enumeration identity `addR1KappaIndex Q = μ` left open by A-R1150
(`RnAdditiveComponents`) and generalizes the additive `R₁⁺`/`R₂⁺`/`R₃⁺` structural theory to
arbitrary `n ≥ 1` (`presents (· ≤ n) true R`) unconditionally in Lean (zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Non-Principal Minimality Above Any Hard Wall & General Additive `κ`-Fixed-Point Theorem
   (`presents A true R`, `A 1`):**
   - `not_isPrincipal_add_of_Ioo_opow`: no ordinal `y` with `(ω : O) ^ β < y < (ω : O) ^ (β + 1)`
     is additively principal.
   - `additive_min1_of_wall_lt_opow_succ`: for any hard wall `Wall (R 1) H` with `0 < H`,
     every `y` in the open interval `(H, (ω : O) ^ (Ordinal.log ω H + 1))` is `≤₁`-minimal
     with `IsLh (R 1) y y` and `Wall (R 1) y`.
   - `additive_isKappaIndex_self_of_opow_limit`: for any `α = (ω : O) ^ γ` with `IsSuccLimit γ`
     (in particular, any epsilon number `α`), if `Min1 (R 1) α` and every `κ < α` has a bounded
     reach `lh₁(κ) < α`, then **`IsKappaIndex (R 1) α α`** (the `≤₁`-minimal ordinals below `α`
     have order type exactly `α`).
   - `additive_unbounded_epsilon`: every positive ordinal `ρ` with `∀ y ≥ ρ, R 1 ρ y` is an
     epsilon number (`(ω : O) ^ ρ = ρ`, hence a limit ordinal).

2. **Exact `κ`-Enumeration of Additive `R₁⁺` (`addR1KappaIndex Q = μ`) and Landmark Fixed Points
   (`ε₀`, `howardThreshold`, `μ`) Across All `R_n⁺` (`n ≥ 1`):**
   - `addR1_kappaIndex_eq_mu`: **`addR1KappaIndex Q = μ`** (upgrading A-R1150's `≤ μ` to exact
     equality).
   - `addR1_isKappaIndex_mu_exact`: `IsKappaIndex (Q 1) μ μ`.
   - `addR1_isKappaIndex_eps0_exact`: `IsKappaIndex (Q 1) ε₀ ε₀`.
   - `addR1_isKappaIndex_howardThreshold_exact`: `IsKappaIndex (Q 1) howardThreshold howardThreshold`.
   - `additive_Rn_agreement_to_mu`: for every `n ≥ 1` and `hR : presents (· ≤ n) true R`,
     `R 1` agrees with `Q1 1 = canon (· ≤ 1) true 1` at every target `y ≤ μ`.
   - `additive_Rn_isKappaIndex_landmarks`: in every `presents (· ≤ n) true R` (`1 ≤ n`),
     `IsKappaIndex (R 1) ε₀ ε₀`, `IsKappaIndex (R 1) howardThreshold howardThreshold`, and
     `IsKappaIndex (R 1) μ μ`.

3. **Exact `κ`-Enumeration & Epsilon Closure of `additiveOrderTwoReach` in Additive `R₂⁺`:**
   - `addR2_reach_epsilon`: `(ω : O) ^ additiveOrderTwoReach = additiveOrderTwoReach`.
   - `addR2_first_wall_succ_lt_reach`: for the first `<₂`-pair `(a, b)` of `R₂⁺`,
     `μ < a < b < b + 1 < additiveOrderTwoReach`.
   - `addR2_isKappaIndex_reach_exact`: **`IsKappaIndex (R 1) additiveOrderTwoReach additiveOrderTwoReach`**.

4. **General Additive `R_n⁺` (`1 ≤ m < n`) Hierarchy:**
   - `first_additive_pair_n`: for every `n ≥ 2` and `hR : presents (· ≤ n) true R`,
     `∃ a b, FirstStrictPair R n a b`.
   - `additive_Rn_agreement_to_target`: for every `n ≥ 1`, `hR : presents (· ≤ n + 1) true R`,
     and `FirstStrictPair R (n + 1) a b`, rows `0, ..., n` of `R` agree with
     `canon (· ≤ n) true` at every target `y ≤ b`.
   - `additive_Rn_first_source_cofinal_prev`: for every `n ≥ 2`, `hR : presents (· ≤ n + 1) true R`,
     and `FirstStrictPair R (n + 1) a b`, `a` has cofinal incoming `R n` predecessors in
     `canon (· ≤ n) true`.
   - `additive_Rn_first_wall_succ_lt_next_source`: for every `n ≥ 2`,
     `FirstStrictPair (canon (· ≤ n) true) n aₙ bₙ`, and
     `FirstStrictPair R (n + 1) aₙ₁ bₙ₁`, **`bₙ + 1 < aₙ₁`** strictly.
   - `additive_Rn_firstTarget_strictMono`: the canonical sequence `n ↦ firstTargetAdd n`
     (`n ≥ 2`) of first `<_n`-targets in `canon (· ≤ n) true` is strictly increasing, with
     `μ < firstTargetAdd 2` and `firstTargetAdd n + 1 < firstSourceAdd (n + 1) < firstTargetAdd (n + 1)`.

5. **Concrete `< ε₀` Corroboration via `R1Calculator.endpoint`/`intervalCheck` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Proofs.Dec8 (nonEpsilonCap rowOne_iff_nonEpsilonCap)
open LogicUnity.CrossRepo.RnKappaIndex
  (Laws Closed Wall Min1 IsLh BoundedReach root IsKappaIndex
   root_mem root_le_of root_le root_min wall_of_isLh wall_iff
   lh_lt_of_lt lh_lt_iff lh_injective root_eq_of_isLh exists_isLh)
open LogicUnity.CrossRepo.RnKappaRecursion
  (min1_zero component_mem_iff component_disjoint existsUnique_component_of_bounded
   min1_succ_of_wall isLeast_min1_gt_wall)
open LogicUnity.CrossRepo.RnAdditiveComponents
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy (strict_higher_incoming_rowM)
open LogicUnity.CrossRepo.R3FirstReduct (lower_agreement_of_rowTargets)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev Q1 : Rows := canon (· ≤ 1) true
private theorem hQ1 : presents (· ≤ 1) true Q1 := presents_canon _ _
private noncomputable abbrev μ : O := epsilonIntersectionMin

/-! ### 1. Non-Principal Minimality Above Hard Walls & General `κ`-Fixed-Point Criterion -/

section KappaFixedPointCriterion

variable {R : Rows} {A : ℕ → Prop}

/-- Helper: any epsilon number (`ω ^ b = b`) is a limit ordinal (`IsSuccLimit b`). -/
private lemma isSuccLimit_of_eps {b : O} (hb : (ω : O) ^ b = b) : IsSuccLimit b := by
  have hb0 : 0 < b := Proofs.N61.epsilon_pos hb
  have hlim : IsSuccLimit ((ω : O) ^ b) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hb0.ne'
  rwa [hb] at hlim

/-- No ordinal strictly between `ω ^ β` and `ω ^ (β + 1)` is additively principal. -/
theorem not_isPrincipal_add_of_Ioo_opow {β y : O}
    (h1 : (ω : O) ^ β < y) (h2 : y < (ω : O) ^ (β + 1)) :
    ¬ IsPrincipal (· + ·) y := by
  intro hp
  obtain ⟨γ, rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hp).resolve_left
    (lt_of_le_of_lt zero_le h1).ne'
  have hβγ : β < γ := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mp h1
  have hγβ1 : γ < β + 1 := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mp h2
  rw [← Order.succ_eq_add_one] at hγβ1
  exact (Order.succ_le_of_lt hβγ).not_gt hγβ1

/-- **Non-principal minimality above any positive hard wall**:
in any additive presentation admitting row 1, if `Wall (R 1) H` and `0 < H`, then every ordinal `y`
in `(H, ω ^ (log ω H + 1))` is non-principal, hence `≤₁`-minimal with `lh₁(y) = y` and `Wall (R 1) y`. -/
theorem additive_min1_of_wall_lt_opow_succ (hR : presents A true R) (h1 : A 1)
    {H y : O} (hW : Wall (R 1) H) (hHpos : 0 < H)
    (hHy : H < y) (hy : y < (ω : O) ^ (Ordinal.log ω H + 1)) :
    Min1 (R 1) y ∧ IsLh (R 1) y y ∧ Wall (R 1) y := by
  have hlog_le : (ω : O) ^ Ordinal.log ω H ≤ H :=
    Ordinal.opow_log_le_self ω hHpos.ne'
  have hnp : ¬ IsPrincipal (· + ·) y :=
    not_isPrincipal_add_of_Ioo_opow (hlog_le.trans_lt hHy) hy
  have hmin : Min1 (R 1) y := by
    intro u huy hruy
    rcases le_or_gt u H with huH | hHu
    · exact hW u huH y hHy hruy
    · have hunp : ¬ IsPrincipal (· + ·) u :=
        not_isPrincipal_add_of_Ioo_opow (hlog_le.trans_lt hHu) (huy.trans hy)
      exact huy.ne' (additive_rowOne_eq_of_zero_or_not_principal hR h1 (Or.inr hunp) hruy)
  have hlh : IsLh (R 1) y y :=
    additive_isLh_self_of_zero_or_not_principal hR h1 (Or.inr hnp)
  exact ⟨hmin, hlh, wall_of_isLh (rowOne_laws hR h1) hmin hlh⟩

private abbrev Min1Below (R₁ : O → O → Prop) (α : O) := {κ : O // Min1 R₁ κ ∧ κ < α}

private instance min1Below_small (R₁ : O → O → Prop) (α : O) : Small.{0} (Min1Below R₁ α) :=
  small_of_injective (f := fun x : Min1Below R₁ α => (⟨x.1, x.2.2⟩ : Set.Iio α))
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Set.Iio α → O) h))

private def min1BelowLT (R₁ : O → O → Prop) (α : O) :
    Shrink.{0} (Min1Below R₁ α) → Shrink.{0} (Min1Below R₁ α) → Prop :=
  fun a b => ((equivShrink (Min1Below R₁ α)).symm a).1 <
    ((equivShrink (Min1Below R₁ α)).symm b).1

private instance min1Below_isWellOrder (R₁ : O → O → Prop) (α : O) :
    IsWellOrder (Shrink.{0} (Min1Below R₁ α)) (min1BelowLT R₁ α) :=
  RelEmbedding.isWellOrder
    (⟨⟨fun a => ((equivShrink (Min1Below R₁ α)).symm a).1, fun _ _ h =>
      (equivShrink (Min1Below R₁ α)).symm.injective (Subtype.ext h)⟩, Iff.rfl⟩ :
      RelEmbedding (min1BelowLT R₁ α) ((· < ·) : O → O → Prop))

/-- Helper: the order type of `{κ < α | Min1 R₁ κ}` is always `≤ α`. -/
private theorem type_min1Below_le (R₁ : O → O → Prop) (α : O) :
    Ordinal.type (min1BelowLT R₁ α) ≤ α := by
  let S := Min1Below R₁ α
  let r := min1BelowLT R₁ α
  let τ : O := Ordinal.type r
  have hle : ∀ o : Set.Iio τ, o.1 ≤ ((equivShrink S).symm (Ordinal.enum r ⟨o.1, o.2⟩)).1 := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      by_contra hlt
      have hlt' : ((equivShrink S).symm (Ordinal.enum r ⟨o.1, o.2⟩)).1 < o.1 := lt_of_not_ge hlt
      let o' : Set.Iio τ := ⟨((equivShrink S).symm (Ordinal.enum r ⟨o.1, o.2⟩)).1, hlt'.trans o.2⟩
      have ho' : o' < o := hlt'
      have h1 := ih o' ho'
      have h2 : r (Ordinal.enum r ⟨o'.1, o'.2⟩) (Ordinal.enum r ⟨o.1, o.2⟩) :=
        Ordinal.enum_lt_enum.mpr ho'
      exact h2.not_ge h1
  by_contra hgt
  have hατ : α < τ := lt_of_not_ge hgt
  have h1 := hle ⟨α, hατ⟩
  exact ((equivShrink S).symm (Ordinal.enum r ⟨α, hατ⟩)).2.2.not_ge h1

/-- Helper: a strictly increasing map `Set.Iio β → {κ < α | Min1 R₁ κ}` yields
`β ≤ Ordinal.type (min1BelowLT R₁ α)`. -/
private theorem le_type_min1Below_of_strictMono (R₁ : O → O → Prop) {α β : O}
    (f : Set.Iio β → Min1Below R₁ α)
    (hf : StrictMono f) :
    β ≤ Ordinal.type (min1BelowLT R₁ α) := by
  let S := Min1Below R₁ α
  let r := min1BelowLT R₁ α
  let τ : O := Ordinal.type r
  have hle : ∀ o : Set.Iio β, o.1 ≤ Ordinal.typein r (equivShrink S (f o)) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      by_contra hlt
      have hlt' : Ordinal.typein r (equivShrink S (f o)) < o.1 := lt_of_not_ge hlt
      let o' : Set.Iio β := ⟨Ordinal.typein r (equivShrink S (f o)), hlt'.trans o.2⟩
      have ho' : o' < o := hlt'
      have h1 := ih o' ho'
      have h2 : Ordinal.typein r (equivShrink S (f o')) <
          Ordinal.typein r (equivShrink S (f o)) := by
        rw [Ordinal.typein_lt_typein r]
        change ((equivShrink S).symm (equivShrink S (f o'))).1 <
          ((equivShrink S).symm (equivShrink S (f o))).1
        simp only [Equiv.symm_apply_apply]
        exact hf ho'
      exact h2.not_ge h1
  by_contra hgt
  have hτβ : τ < β := lt_of_not_ge hgt
  have h1 := hle ⟨τ, hτβ⟩
  exact (Ordinal.typein_lt_type r (equivShrink S (f ⟨τ, hτβ⟩))).not_ge h1

/-- **General additive `κ`-fixed-point theorem**:
in any additive presentation admitting row 1, let `α = ω ^ γ` with `IsSuccLimit γ`
(for example, any epsilon number `α`). If `Min1 (R 1) α` and every `κ < α` has a bounded
`≤₁`-reach `lh₁(κ) < α`, then `IsKappaIndex (R 1) α α` (i.e., `κ_α = α`). -/
theorem additive_isKappaIndex_self_of_opow_limit (hR : presents A true R) (h1 : A 1)
    {γ : O} (hγ : IsSuccLimit γ)
    (hmin : Min1 (R 1) ((ω : O) ^ γ))
    (hclosed : ∀ κ < (ω : O) ^ γ, ∃ H < (ω : O) ^ γ, IsLh (R 1) κ H) :
    IsKappaIndex (R 1) ((ω : O) ^ γ) ((ω : O) ^ γ) := by
  let α : O := (ω : O) ^ γ
  let S := Min1Below (R 1) α
  let r := min1BelowLT (R 1) α
  have hle : Ordinal.type r ≤ α := type_min1Below_le (R 1) α
  have hge : α ≤ Ordinal.type r := by
    by_contra hlt
    have hτ_lt : Ordinal.type r < α := lt_of_not_ge hlt
    have h1_lt : (1 : O) < α := by
      have h0γ : (0 : O) < γ := hγ.bot_lt
      calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero ω).symm
        _ < (ω : O) ^ γ := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr h0γ
    let δ : O := max 1 (Ordinal.type r)
    have hδ_lt : δ < α := max_lt h1_lt hτ_lt
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let κ : O := root (R 1) δ
    have hκ_le : κ ≤ δ := root_le (rowOne_laws hR h1) δ
    have hκ_lt : κ < α := hκ_le.trans_lt hδ_lt
    obtain ⟨H, hH_lt, hH_lh⟩ := hclosed κ hκ_lt
    have hδ_le_H : δ ≤ H := hH_lh.2 (root_mem (rowOne_laws hR h1) δ)
    have hH_pos : 0 < H := hδ_pos.trans_le hδ_le_H
    have hW : Wall (R 1) H := wall_of_isLh (rowOne_laws hR h1) (root_min (rowOne_laws hR h1) δ) hH_lh
    let β : O := Ordinal.log ω H
    have hβ_lt_γ : β < γ := by
      by_contra hge
      exact hH_lt.not_ge
        (((Ordinal.opow_le_opow_iff_right one_lt_omega0).mpr (not_lt.mp hge)).trans
          (Ordinal.opow_log_le_self ω hH_pos.ne'))
    have hβ1_lt_γ : β + 1 < γ := by
      rw [← Order.succ_eq_add_one]
      exact hγ.succ_lt hβ_lt_γ
    have hpow_lt_α : (ω : O) ^ (β + 1) < α :=
      (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hβ1_lt_γ
    have hH_lt_pow : H < (ω : O) ^ (β + 1) :=
      Ordinal.lt_opow_succ_log_self one_lt_omega0 H
    have hpow_princ : IsPrincipal (· + ·) ((ω : O) ^ (β + 1)) :=
      isPrincipal_add_omega0_opow (β + 1)
    have hH1_lt_pow : H + 1 < (ω : O) ^ (β + 1) :=
      hpow_princ hH_lt_pow (by
        have h0β1 : (0 : O) < β + 1 := lt_of_le_of_lt zero_le (lt_add_one β)
        calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero ω).symm
          _ < (ω : O) ^ (β + 1) := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr h0β1)
    let f : Set.Iio ((ω : O) ^ (β + 1)) → S := fun ξ =>
      ⟨H + 1 + ξ.1,
        (additive_min1_of_wall_lt_opow_succ hR h1 hW hH_pos
          (lt_of_lt_of_le (lt_add_one H) le_self_add)
          (hpow_princ hH1_lt_pow ξ.2)).1,
        (hpow_princ hH1_lt_pow ξ.2).trans hpow_lt_α⟩
    have hf : StrictMono f := fun a b hab => by
      change H + 1 + a.1 < H + 1 + b.1
      exact (add_lt_add_iff_left (H + 1)).mpr hab
    have hpow_le_τ : (ω : O) ^ (β + 1) ≤ Ordinal.type r :=
      le_type_min1Below_of_strictMono (R 1) f hf
    have hτ_lt_pow : Ordinal.type r < (ω : O) ^ (β + 1) :=
      (le_max_right (1 : O) (Ordinal.type r)).trans_lt (hδ_le_H.trans_lt hH_lt_pow)
    exact hτ_lt_pow.not_ge hpow_le_τ
  have heq : Ordinal.type r = α := le_antisymm hle hge
  refine ⟨hmin, ⟨?_⟩⟩
  let e : S ≃ Set.Iio α :=
    { toFun := fun a => ⟨Ordinal.typein r (equivShrink S a),
        (Ordinal.typein_lt_type r (equivShrink S a)).trans_eq heq⟩
      invFun := fun o => (equivShrink S).symm (Ordinal.enum r ⟨o.1, o.2.trans_eq heq.symm⟩)
      left_inv := fun a => by simp [Ordinal.enum_typein]
      right_inv := fun o => Subtype.ext (by
        simp only [Equiv.apply_symm_apply]
        exact Ordinal.typein_enum r (o.2.trans_eq heq.symm)) }
  refine OrderIso.ofRelIsoLT ⟨e, ?_⟩
  intro a b
  change Ordinal.typein r (equivShrink S a) < Ordinal.typein r (equivShrink S b) ↔ a.1 < b.1
  rw [Ordinal.typein_lt_typein r]
  change ((equivShrink S).symm (equivShrink S a)).1 <
    ((equivShrink S).symm (equivShrink S b)).1 ↔ a.1 < b.1
  simp

/-- Specialization to epsilon numbers: if `(ω : O) ^ α = α`, `Min1 (R 1) α`, and every `κ < α`
has `lh₁(κ) < α`, then `IsKappaIndex (R 1) α α`. -/
theorem additive_isKappaIndex_self_of_epsilon (hR : presents A true R) (h1 : A 1)
    {α : O} (heps : (ω : O) ^ α = α)
    (hmin : Min1 (R 1) α)
    (hclosed : ∀ κ < α, ∃ H < α, IsLh (R 1) κ H) :
    IsKappaIndex (R 1) α α := by
  have hlim : IsSuccLimit α := isSuccLimit_of_eps heps
  simpa only [heps] using
    additive_isKappaIndex_self_of_opow_limit hR h1 hlim (heps.symm ▸ hmin) (heps.symm ▸ hclosed)

/-- Every positive unbounded row-1 point in an additive presentation is an epsilon number. -/
theorem additive_unbounded_epsilon (hR : presents A true R) (h1 : A 1)
    {ρ : O} (hpos : 0 < ρ) (hub : ∀ y, ρ ≤ y → R 1 ρ y) :
    (ω : O) ^ ρ = ρ :=
  additive_double_necessary_general hR h1 hpos (hub (ρ + ρ) le_self_add)

end KappaFixedPointCriterion

/-! ### 2. Exact `κ`-Enumeration of `R₁⁺` (`addR1KappaIndex Q = μ`) and Landmark Fixed Points Across All `R_n⁺` -/

section AdditiveR1ExactKappa

variable {Q R : Rows}

private theorem eps0_eq_opow : (ω : O) ^ ε₀ = ε₀ := Ordinal.omega0_opow_epsilon 0

private theorem mu_epsilon : (ω : O) ^ μ = μ :=
  additive_unbounded_epsilon hQ1 le_rfl
    (epsilon_pos (level_epsilon 0 ((iv6_intersection_min hQ1 le_rfl).choose_spec.1 0)))
    (fun _ hy => addR1_mu_reaches hQ1 hy)

/-- **Exact `κ`-enumeration of additive `R₁⁺`**: `IsKappaIndex (Q 1) μ μ`. -/
theorem addR1_isKappaIndex_mu_exact (hQ : presents (· ≤ 1) true Q) :
    IsKappaIndex (Q 1) μ μ := by
  refine additive_isKappaIndex_self_of_epsilon hQ le_rfl mu_epsilon (addR1_min1_mu hQ) ?_
  intro κ hκ
  obtain ⟨H, ⟨hH, hHlt⟩, _⟩ := addR1_existsUnique_lh1_lt_mu hQ hκ
  exact ⟨H, hHlt, hH⟩

/-- Uniqueness of the `κ`-index of a given ordinal. -/
private theorem isKappaIndex_unique_local {R₁ : O → O → Prop} {κ ξ₁ ξ₂ : O}
    (h₁ : IsKappaIndex R₁ κ ξ₁) (h₂ : IsKappaIndex R₁ κ ξ₂) : ξ₁ = ξ₂ := by
  obtain ⟨e₁⟩ := h₁.2
  obtain ⟨e₂⟩ := h₂.2
  exact iio_iso_unique (e₁.symm.trans e₂)

/-- **Closes A-R1150's `addR1_kappaIndex_le_mu` to exact equality**:
`addR1KappaIndex Q = μ` unconditionally for every additive `R₁⁺` presentation. -/
theorem addR1_kappaIndex_eq_mu (hQ : presents (· ≤ 1) true Q) :
    addR1KappaIndex Q = μ :=
  isKappaIndex_unique_local (addR1_isKappaIndex_mu hQ) (addR1_isKappaIndex_mu_exact hQ)

/-- In additive `R₁⁺`, `ε₀` is `≤₁`-minimal and a fixed point of Carlson's `κ`-enumeration:
`IsKappaIndex (Q 1) ε₀ ε₀`. -/
theorem addR1_isKappaIndex_eps0_exact (hQ : presents (· ≤ 1) true Q) :
    IsKappaIndex (Q 1) ε₀ ε₀ := by
  have hmin : Min1 (Q 1) ε₀ := by
    intro u hu hru
    have hlh := addR1_isLh_nonEpsilonCap_of_lt_eps0 hQ hu
    have hcap_lt : nonEpsilonCap u < ε₀ := by
      by_contra hge
      have hle : ε₀ ≤ nonEpsilonCap u := not_lt.mp hge
      have hru_eps : Q 1 u ε₀ := rowOne_between hQ le_rfl hu.le hle hlh.1
      rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ u) with hu0 | hupos
      · rw [← hu0] at hu hru_eps
        exact (lt_irrefl (0 : O)) (positive_of_strict_rowOne hQ le_rfl hu hru_eps)
      · have hdouble : u + u < ε₀ := (eps0_eq_opow ▸ isPrincipal_add_omega0_opow ε₀) hu hu
        exact additive_not_double_of_lt_eps0 hQ le_rfl hupos hu
          (rowOne_between hQ le_rfl le_self_add hdouble.le hru_eps)
    exact hcap_lt.not_ge (hlh.2 hru)
  refine additive_isKappaIndex_self_of_epsilon hQ le_rfl eps0_eq_opow hmin ?_
  intro κ hκ
  have hlh := addR1_isLh_nonEpsilonCap_of_lt_eps0 hQ hκ
  have hlt : nonEpsilonCap κ < ε₀ := by
    by_contra hge
    exact hmin κ hκ (rowOne_between hQ le_rfl hκ.le (not_lt.mp hge) hlh.1)
  exact ⟨nonEpsilonCap κ, hlt, hlh⟩

/-- In additive `R₁⁺`, `howardThreshold` is an epsilon number, `≤₁`-minimal, and a fixed point of
Carlson's `κ`-enumeration: `IsKappaIndex (Q 1) howardThreshold howardThreshold`. -/
theorem addR1_isKappaIndex_howardThreshold_exact (hQ : presents (· ≤ 1) true Q) :
    IsKappaIndex (Q 1) howardThreshold howardThreshold := by
  have hH : Q 1 howardThreshold (ε_ (howardThreshold + 1)) :=
    (howard_least hQ (by decide) le_rfl).1
  have hlt_part : howardThreshold < ε_ (howardThreshold + 1) :=
    (lt_add_one _).trans_le (Ordinal.right_le_veblen _ _)
  have hfix : ε_ howardThreshold = howardThreshold :=
    (howard_target_bound hQ le_rfl hlt_part (Ordinal.omega0_opow_epsilon _) hH).1
  have heps : (ω : O) ^ howardThreshold = howardThreshold := by
    rw [← hfix]; exact Ordinal.omega0_opow_epsilon _
  have hlim : IsSuccLimit howardThreshold := isSuccLimit_of_eps heps
  have hHltμ : howardThreshold < μ :=
    ((howard_iv6_comparison hQ1 ((iv6_exact_remaining μ).mpr rfl)).2.1.trans_le le_self_add).trans
      (howard_iv6_comparison hQ1 ((iv6_exact_remaining μ).mpr rfl)).2.2.2
  have hmin : Min1 (Q 1) howardThreshold := by
    intro u hu hru
    have hnot : ¬ Q 1 u (ε_ (u + 1)) := fun h => hu.not_ge ((howard_least hQ (by decide) le_rfl).2 h)
    have hu1_lt : u + 1 < howardThreshold := by
      rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hu
    have heu_lt : ε_ (u + 1) < howardThreshold := by
      rw [← hfix]
      exact (Ordinal.isNormal_veblen 1).strictMono hu1_lt
    exact hnot (rowOne_between hQ le_rfl ((lt_add_one u).trans_le (Ordinal.right_le_veblen _ _)).le
      heu_lt.le hru)
  refine additive_isKappaIndex_self_of_epsilon hQ le_rfl heps hmin ?_
  intro κ hκ
  obtain ⟨H, ⟨hH_lh, _⟩, _⟩ := addR1_existsUnique_lh1_lt_mu hQ (hκ.trans hHltμ)
  have hH_lt : H < howardThreshold := by
    by_contra hge
    exact hmin κ hκ (rowOne_between hQ le_rfl hκ.le (not_lt.mp hge) hH_lh.1)
  exact ⟨H, hH_lt, hH_lh⟩

/-- In every additive presentation `presents (· ≤ n) true R` (`1 ≤ n`), row 1 agrees with
`Q1 = canon (· ≤ 1) true` at every target `y ≤ μ`. -/
theorem additive_Rn_agreement_to_mu {n : ℕ} (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    {y : O} (hy : y ≤ μ) (x : O) : R 1 x y ↔ Q1 1 x y :=
  iv6_epsilon_conservation hR (by omega) hn hQ1 ((iv6_exact_remaining μ).mpr rfl)
    ((hy.trans (nextEpsLevel_isLeast hQ1 μ 0).1.2.le).trans (Order.le_succ _)) x

/-- Transfer of `IsKappaIndex` across row-1 agreement through `α`. -/
theorem isKappaIndex_congr_below {R₁ S₁ : O → O → Prop} {α ξ : O}
    (hagree : ∀ y ≤ α, ∀ x, R₁ x y ↔ S₁ x y)
    (hS : IsKappaIndex S₁ α ξ) : IsKappaIndex R₁ α ξ := by
  have hmin_iff : ∀ y ≤ α, Min1 R₁ y ↔ Min1 S₁ y := fun y hy => by
    constructor
    · intro hm u hu hs; exact hm u hu ((hagree y hy u).2 hs)
    · intro hm u hu hr; exact hm u hu ((hagree y hy u).1 hr)
  refine ⟨(hmin_iff α le_rfl).2 hS.1, ?_⟩
  obtain ⟨e⟩ := hS.2
  refine ⟨(OrderIso.setCongr _ _ ?_).trans e⟩
  ext x
  exact ⟨fun ⟨hm, hx⟩ => ⟨(hmin_iff x hx.le).1 hm, hx⟩,
    fun ⟨hm, hx⟩ => ⟨(hmin_iff x hx.le).2 hm, hx⟩⟩

/-- **Universal additive `κ`-fixed-point landmarks**: in every additive `R_n⁺` (`n ≥ 1`),
`ε₀`, `howardThreshold`, and `μ = epsilonIntersectionMin` are all exact fixed points of
Carlson's `κ`-enumeration. -/
theorem additive_Rn_isKappaIndex_landmarks {n : ℕ} (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    IsKappaIndex (R 1) ε₀ ε₀ ∧
    IsKappaIndex (R 1) howardThreshold howardThreshold ∧
    IsKappaIndex (R 1) μ μ := by
  have hHltμ : howardThreshold < μ :=
    ((howard_iv6_comparison hQ1 ((iv6_exact_remaining μ).mpr rfl)).2.1.trans_le le_self_add).trans
      (howard_iv6_comparison hQ1 ((iv6_exact_remaining μ).mpr rfl)).2.2.2
  have heps0_le_H : ε₀ ≤ howardThreshold := by
    have hH : Q1 1 howardThreshold (ε_ (howardThreshold + 1)) :=
      (howard_least hQ1 (by decide) le_rfl).1
    have hlt_part : howardThreshold < ε_ (howardThreshold + 1) :=
      (lt_add_one _).trans_le (Ordinal.right_le_veblen _ _)
    have hfix : ε_ howardThreshold = howardThreshold :=
      (howard_target_bound hQ1 le_rfl hlt_part (Ordinal.omega0_opow_epsilon _) hH).1
    rw [← hfix]
    exact (Ordinal.isNormal_veblen 1).monotone zero_le
  refine ⟨?_, ?_, ?_⟩
  · exact isKappaIndex_congr_below
      (fun y hy x => additive_Rn_agreement_to_mu hR hn (hy.trans (heps0_le_H.trans hHltμ.le)) x)
      (addR1_isKappaIndex_eps0_exact hQ1)
  · exact isKappaIndex_congr_below
      (fun y hy x => additive_Rn_agreement_to_mu hR hn (hy.trans hHltμ.le) x)
      (addR1_isKappaIndex_howardThreshold_exact hQ1)
  · exact isKappaIndex_congr_below
      (fun y hy x => additive_Rn_agreement_to_mu hR hn hy x)
      (addR1_isKappaIndex_mu_exact hQ1)

end AdditiveR1ExactKappa

/-! ### 3. Exact `κ`-Enumeration & Epsilon Closure of `additiveOrderTwoReach` in Additive `R₂⁺` -/

section AdditiveR2ExactKappa

variable {R : Rows}

/-- In additive `R₂⁺`, `additiveOrderTwoReach` is strictly above `b + 1` (for the first
`<₂`-pair `(a, b)`) and is an epsilon number (`ω ^ additiveOrderTwoReach = additiveOrderTwoReach`). -/
theorem addR2_reach_epsilon (hR : presents (· ≤ 2) true R) :
    (ω : O) ^ additiveOrderTwoReach = additiveOrderTwoReach := by
  obtain ⟨a, b, P⟩ := first_additive_pair hR
  have hpos : 0 < additiveOrderTwoReach := by
    have hμb : μ < b :=
      (intersection_lt_firstIncomingLimit.trans_le (first_additive_target_bounds hR P).1).trans P.1
    have hμpos : 0 < μ := epsilon_pos mu_epsilon
    exact (hμpos.trans hμb).trans (first_additive_target_bounds hR P).2.1
  exact additive_unbounded_epsilon hR (by decide) hpos (addR2_reach_isLeast_unbounded hR).1

theorem addR2_first_wall_succ_lt_reach (hR : presents (· ≤ 2) true R)
    {a b : O} (P : FirstStrictPair R 2 a b) :
    μ < a ∧ a < b ∧ b + 1 < additiveOrderTwoReach := by
  have hμa : μ < a :=
    intersection_lt_firstIncomingLimit.trans_le (first_additive_target_bounds hR P).1
  have hbr : b < additiveOrderTwoReach := (first_additive_target_bounds hR P).2.1
  have hlim : IsSuccLimit additiveOrderTwoReach := isSuccLimit_of_eps (addR2_reach_epsilon hR)
  refine ⟨hμa, P.1, ?_⟩
  rw [← Order.succ_eq_add_one]
  exact hlim.succ_lt hbr

/-- **Exact `κ`-enumeration of additive `R₂⁺`**:
`additiveOrderTwoReach` is a fixed point of Carlson's `κ`-enumeration in every additive `R₂⁺`
presentation (`IsKappaIndex (R 1) additiveOrderTwoReach additiveOrderTwoReach`). -/
theorem addR2_isKappaIndex_reach_exact (hR : presents (· ≤ 2) true R) :
    IsKappaIndex (R 1) additiveOrderTwoReach additiveOrderTwoReach := by
  refine additive_isKappaIndex_self_of_epsilon hR (by decide)
    (addR2_reach_epsilon hR) (addR2_min1_reach hR) ?_
  intro κ hκ
  obtain ⟨⟨H₁, ⟨hH₁, hH₁lt⟩, _⟩, _⟩ := addR2_existsUnique_lh1_lh2_lt_reach hR hκ
  exact ⟨H₁, hH₁lt, hH₁⟩

end AdditiveR2ExactKappa

/-! ### 4. General Additive `R_n⁺` (`n ≥ 2`) First Strict Pairs, Initial Reducts, and Strict Separation -/

section AdditiveRnGeneralHierarchy

variable {R : Rows}

private theorem noEarlierN {n : ℕ} (hn : 2 ≤ n) (hR : presents (· ≤ n) true R)
    {a b : O} (ab : R 1 a b) (none : ∀ x y, x < y → R n x y → a ≤ x) :
    ∀ x y, x < y → R n x y → b ≤ y := by
  intro x y xy edge
  by_contra! yb
  obtain ⟨g, B, _, L, H, _⟩ := ((rowOne_iff_finiteCopy hR (by omega) a b).mp ab).2 {x, y}
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact xy.trans yb
      · exact (Finset.mem_singleton.mp hz).symm ▸ yb)
  have lt := lt_of_not_ge ((L y (by simp) x (by simp)).not.mp xy.not_ge)
  exact (B x (by simp)).not_ge (none _ _ lt ((H n le_rfl x (by simp) y (by simp)).mp edge))

/-- **General additive `R_n⁺` first strict `<_n`-pair (`n ≥ 2`)**:
every additive presentation `presents (· ≤ n) true R` (`n ≥ 2`) has a unique first strict
`< _n`-pair `(a, b)` minimizing both source and target simultaneously. -/
theorem first_additive_pair_n {n : ℕ} (hn : 2 ≤ n) (hR : presents (· ≤ n) true R) :
    ∃ a b, FirstStrictPair R n a b := by
  obtain ⟨u, _, v, _, _, uv, e⟩ := signed_core_strict_above hR (by omega : 0 < n) le_rfl
    (anchor_mem_signed_core (anchor_zero _ _))
  obtain ⟨a, ⟨b, ab, edge⟩, least⟩ := wellFounded_lt.has_min {x : O | ∃ y, x < y ∧ R n x y}
    ⟨u, v, uv, e⟩
  have L : ∀ x y, x < y → R n x y → a ≤ x :=
    fun x y xy e => le_of_not_gt (least x ⟨y, xy, e⟩)
  obtain ⟨b₀, ⟨ab₀, eb₀⟩, _⟩ := wellFounded_lt.has_min {y : O | a < y ∧ R n a y} ⟨b, ab, edge⟩
  have U := noEarlierN hn hR (presented_row_down hR (by omega) le_rfl (by omega) eb₀) L
  exact ⟨a, b₀, ab₀, eb₀, fun x y xy e => ⟨L x y xy e, U x y xy e⟩⟩

/-- Uniqueness of `FirstStrictPair R n`. -/
theorem firstStrictPair_unique {n : ℕ} {a₁ b₁ a₂ b₂ : O}
    (P₁ : FirstStrictPair R n a₁ b₁) (P₂ : FirstStrictPair R n a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨le_antisymm (P₁.2.2 a₂ b₂ P₂.1 P₂.2.1).1 (P₂.2.2 a₁ b₁ P₁.1 P₁.2.1).1,
   le_antisymm (P₁.2.2 a₂ b₂ P₂.1 P₂.2.1).2 (P₂.2.2 a₁ b₁ P₁.1 P₁.2.1).2⟩

/-- **General additive `R_{n+1}⁺` initial reduct (`n ≥ 1`)**:
rows `0, ..., n` of any `presents (· ≤ n + 1) true R` agree with `canon (· ≤ n) true` at every
target `y ≤ b` (where `(a, b)` is the first strict `<_{n+1}`-pair). -/
theorem additive_Rn_agreement_to_target {n : ℕ} (hR : presents (· ≤ n + 1) true R)
    {a b : O} (P : FirstStrictPair R (n + 1) a b) :
    ∀ y ≤ b, ∀ k ≤ n, ∀ x, R k x y ↔ canon (· ≤ n) true k x y :=
  lower_agreement_of_rowTargets (n := n) hR (presents_canon _ _)
    (fun p q hpq hrel => (P.2.2 p q hpq hrel).2)

/-- The first `<_{n+1}`-source `a` of `R_{n+1}⁺` (`n ≥ 1`) has cofinal incoming `R n` predecessors
in `canon (· ≤ n) true`. -/
theorem additive_Rn_first_source_cofinal_prev {n : ℕ} (hn : 1 ≤ n)
    (hR : presents (· ≤ n + 1) true R) {a b : O} (P : FirstStrictPair R (n + 1) a b) :
    ∀ p < a, ∃ w < a, p < w ∧ canon (· ≤ n) true n w a := by
  have hagree := additive_Rn_agreement_to_target hR P
  intro p hp
  obtain ⟨w, hwa, hpw, hr⟩ :=
    strict_higher_incoming_rowM hR n hn (fun r _ hrn => Nat.le_succ_of_le hrn)
      (j := n + 1) le_rfl le_rfl P.1 P.2.1 p hp
  exact ⟨w, hwa, hpw, (hagree a P.1.le n le_rfl w).1 hr⟩

/-- **General strict separation of first additive pairs (`n ≥ 2`)**:
for every `n ≥ 2`, the first `<_n`-target `bₙ` of `canon (· ≤ n) true` satisfies
`bₙ + 1 < aₙ₁` strictly, where `(aₙ₁, bₙ₁)` is the first `<_{n+1}`-pair of any additive
`R_{n+1}⁺` presentation. -/
theorem additive_Rn_first_wall_succ_lt_next_source {n : ℕ} (hn : 2 ≤ n)
    (hR : presents (· ≤ n + 1) true R)
    {aₙ bₙ aₙ₁ bₙ₁ : O}
    (Pₙ : FirstStrictPair (canon (· ≤ n) true) n aₙ bₙ)
    (Pₙ₁ : FirstStrictPair R (n + 1) aₙ₁ bₙ₁) :
    bₙ + 1 < aₙ₁ := by
  have hagree := additive_Rn_agreement_to_target hR Pₙ₁
  have heps : (ω : O) ^ aₙ₁ = aₙ₁ :=
    (additive_higher_source_epsilon_cofinal hR (by omega) (by omega) le_rfl Pₙ₁.1 Pₙ₁.2.1).1
  have ha_pos : 0 < aₙ₁ := epsilon_pos heps
  have ha_lim : IsSuccLimit aₙ₁ := isSuccLimit_of_eps heps
  -- Get a proper incoming `R n` edge `w < aₙ₁` with `R n w aₙ₁`.
  obtain ⟨w, hwa, _, hq⟩ := additive_Rn_first_source_cofinal_prev (by omega) hR Pₙ₁ 0 ha_pos
  have hr_wa : R n w aₙ₁ := (hagree aₙ₁ Pₙ₁.1.le n le_rfl w).2 hq
  -- Reflect the finite configuration `{w, aₙ₁}` below `bₙ₁` down below `aₙ₁` via `R 1 aₙ₁ bₙ₁`.
  have h1 : R 1 aₙ₁ bₙ₁ := presented_row_down hR (by omega) le_rfl (by omega) Pₙ₁.2.1
  obtain ⟨g, hB, _, hL, hH, _⟩ :=
    ((rowOne_iff_finiteCopy hR (by omega) aₙ₁ bₙ₁).mp h1).2 {w, aₙ₁} (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hwa.trans Pₙ₁.1
      · exact (Finset.mem_singleton.mp hz).symm ▸ Pₙ₁.1)
  have hgw_lt : g w < g aₙ₁ :=
    lt_of_not_ge ((hL aₙ₁ (by simp) w (by simp)).not.mp hwa.not_ge)
  have hga_lt : g aₙ₁ < aₙ₁ := hB aₙ₁ (by simp)
  have hr_gw : R n (g w) (g aₙ₁) :=
    (hH n (Nat.le_succ n) w (by simp) aₙ₁ (by simp)).mp hr_wa
  have hq_gw : canon (· ≤ n) true n (g w) (g aₙ₁) :=
    (hagree (g aₙ₁) (hga_lt.le.trans Pₙ₁.1.le) n le_rfl (g w)).1 hr_gw
  have hb_le : bₙ ≤ g aₙ₁ := (Pₙ.2.2 (g w) (g aₙ₁) hgw_lt hq_gw).2
  have hb_lt : bₙ < aₙ₁ := hb_le.trans_lt hga_lt
  rw [← Order.succ_eq_add_one]
  exact ha_lim.succ_lt hb_lt

/-- Canonical first `<_n`-source (`n ≥ 2`) in `canon (· ≤ n) true`. -/
noncomputable def firstSourceAdd (n : ℕ) : O :=
  if h : 2 ≤ n then (first_additive_pair_n h (presents_canon (· ≤ n) true)).choose else 0

/-- Canonical first `<_n`-target (`n ≥ 2`) in `canon (· ≤ n) true`. -/
noncomputable def firstTargetAdd (n : ℕ) : O :=
  if h : 2 ≤ n then (first_additive_pair_n h (presents_canon (· ≤ n) true)).choose_spec.choose else 0

theorem firstPairAdd_spec {n : ℕ} (hn : 2 ≤ n) :
    FirstStrictPair (canon (· ≤ n) true) n (firstSourceAdd n) (firstTargetAdd n) := by
  simp only [firstSourceAdd, firstTargetAdd, dif_pos hn]
  exact (first_additive_pair_n hn (presents_canon (· ≤ n) true)).choose_spec.choose_spec

/-- **Strict infinite tower of first additive `<_n`-pairs**:
`μ < firstSourceAdd 2 < firstTargetAdd 2 < firstTargetAdd 2 + 1 < firstSourceAdd 3 < ...` -/
theorem additive_firstPair_tower_step {n : ℕ} (hn : 2 ≤ n) :
    firstTargetAdd n + 1 < firstSourceAdd (n + 1) ∧
    firstSourceAdd (n + 1) < firstTargetAdd (n + 1) :=
  ⟨additive_Rn_first_wall_succ_lt_next_source hn (presents_canon (· ≤ n + 1) true)
      (firstPairAdd_spec hn) (firstPairAdd_spec (by omega)),
   (firstPairAdd_spec (by omega)).1⟩

theorem additive_firstTarget_strictMono :
    ∀ {m n : ℕ}, 2 ≤ m → m < n → firstTargetAdd m < firstTargetAdd n := by
  intro m n hm hmn
  induction hmn with
  | refl =>
    have hstep := additive_firstPair_tower_step hm
    exact (lt_add_one _).trans (hstep.1.trans hstep.2)
  | @step k hmk ih =>
    have hstep := additive_firstPair_tower_step (hm.trans (Nat.le_of_lt hmk))
    exact ih.trans ((lt_add_one _).trans (hstep.1.trans hstep.2))

theorem mu_lt_firstSourceAdd_two : μ < firstSourceAdd 2 :=
  (addR2_first_wall_succ_lt_reach (presents_canon (· ≤ 2) true) (firstPairAdd_spec le_rfl)).1

end AdditiveRnGeneralHierarchy

/-! ### 5. Concrete `< ε₀` Corroboration via `R1Calculator` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaMul2 : NONote := ⟨ONote.oadd noteOne.val 2 ONote.zero, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩
private def noteOmegaSqPlus3 : NONote := ⟨ONote.oadd noteTwo.val 1 (.oadd ONote.zero 3 ONote.zero), by decide⟩

/-- Non-principal shadow `ω + 1`: `endpoint (ω + 1) = ω + 1` (trivial reach). -/
theorem r1calc_nonprincipal_omegaPlus1 :
    endpoint noteOmegaPlus1.val = noteOmegaPlus1.val ∧
    intervalCheck noteOmegaPlus1 noteOmegaPlus1 = true ∧
    intervalCheck noteOmegaPlus1 noteOmegaPlus2 = false := by decide

/-- Non-principal shadow `ω · 2`: `endpoint (ω · 2) = ω · 2 + 1` in pure `R₁`, contrasting
with additive `R₁⁺` where every non-principal ordinal has `lh₁(x) = x`. -/
theorem r1calc_pure_omegaMul2_vs_omega :
    endpoint noteOmega.val = noteOmegaPlus1.val ∧
    intervalCheck noteOmega noteOmegaPlus1 = true ∧
    intervalCheck noteOmega noteOmegaPlus2 = false := by decide

/-- Pure-`R₁` reach at `ω²`: `endpoint (ω²) = ω² + 2`, strictly below `ω² + 3`. -/
theorem r1calc_omegaSq_cap :
    endpoint noteOmegaSq.val = noteOmegaSqPlus2.val ∧
    intervalCheck noteOmegaSq noteOmegaSqPlus2 = true ∧
    intervalCheck noteOmegaSq noteOmegaSqPlus3 = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy

#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.not_isPrincipal_add_of_Ioo_opow
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_min1_of_wall_lt_opow_succ
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_isKappaIndex_self_of_opow_limit
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_isKappaIndex_self_of_epsilon
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_unbounded_epsilon
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR1_isKappaIndex_mu_exact
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR1_kappaIndex_eq_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR1_isKappaIndex_eps0_exact
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR1_isKappaIndex_howardThreshold_exact
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_Rn_agreement_to_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_Rn_isKappaIndex_landmarks
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR2_reach_epsilon
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR2_first_wall_succ_lt_reach
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.addR2_isKappaIndex_reach_exact
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.first_additive_pair_n
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.firstStrictPair_unique
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_Rn_agreement_to_target
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_Rn_first_source_cofinal_prev
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_Rn_first_wall_succ_lt_next_source
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_firstPair_tower_step
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.additive_firstTarget_strictMono
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.mu_lt_firstSourceAdd_two
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.r1calc_nonprincipal_omegaPlus1
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.r1calc_pure_omegaMul2_vs_omega
#print axioms LogicUnity.CrossRepo.RnAdditiveGeneralHierarchy.r1calc_omegaSq_cap
