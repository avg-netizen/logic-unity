import LogicUnity.CrossRepo.RelativeRowTwoLaws
import LogicUnity.CrossRepo.RelativeRowTwoMSL

/-! # The row-two skeleton of a long relative component, uniformly in `ρ`

Carlson, *Structural Properties of `R₂`, Part I* (arXiv:1603.02100), §8 (Lemmas 8.4–8.7,
Theorem 8.8), for the relative rows `rel1 ρ`, `rel2 ρ`.  The pure case is
`RnCarlsonRow2Recurrence`; the proofs below follow it, with the pure laws replaced by the
relative laws of `RelativeRowTwoLaws` and Dot's `DotWilkenHeightRelativeLaws`.

**Setting.**  `κ` is a relative `≤₁`-minimal point with `≤₁`-reach exactly `L`
(`IsLh (rel1 ρ) κ L`).  In Carlson's notation `κ = κ^ρ_α`, `L = max₁(κ^ρ_α)`, with `α` an epsilon
number above `ρ`.  The section uses three facts about this component, collected in
`RelBlockLaws`; in the paper all three come from the Recurrence Theorem for Small Intervals
(Theorem 8.1) and Lemma 8.3:

* `dvd2`, `dvd1` (claim in the proof of Lemma 8.6): `κ ∣ δ` is preserved upward along `≤₂` and
  downward along `≤₁`;
* `reach` (Lemma 8.3): a `≤₂`-minimal multiple of `κ` in `[κ, L]` has `≤₁`-reach `L`.

`dvd2_of_noAcross` and `dvd1_of_shift` derive the first two from the two parts of Theorem 8.1.

**Results [Lean].**  `relNuVal ρ κ L ξ` (`ξ ≤ relMuVal ρ κ L`) enumerates the `≤₂`-minimal multiples of
`κ` in `[κ, L]`; `relLh2 ρ x = max₂(x)`; `relBlockJ ρ κ L ξ = [ν_ξ, max₂(ν_ξ)]`.

* `relNuVal_zero` (`ν₀ = κ`), `relLh2_nuVal_zero` (`max₂(κ) = κ`), continuity
  (`relNuVal_isLimit_eq_iSup`);
* `relNuVal_succ_eq_lh2_add_kappa`: `ν_{ξ+1} = max₂(ν_ξ) + κ`;
* `relLh2_nuVal_succ_eq_self`: `max₂(ν_{ξ+1}) = ν_{ξ+1}`;
* `rel2_nuVal_iff_mem_blockJ_dvd`: `ν_ξ ≤₂ δ ↔ δ ∈ J_ξ ∧ κ ∣ δ`;
* `noRel2Across_lh2`: `[0, max₂(ν_ξ)] ≰₂ (max₂(ν_ξ), ∞)` (Lemma 8.6.12);
* `mem_comp_iff_exists_blockJBar`: the blocks `J̄_ξ` partition `[κ, L]`;
* with the relative Main Structural Lemma (`RelativeRowTwoMSL.na_shift`, proved):
  `shift_at_lh2`, `relNuVal_add_succ` (`ν_{ξ+1+η} = max₂(ν_ξ) + ν_η`), `relLh2_nuVal_add_succ`,
  and `relMuVal_addIndecomp` (Theorem 8.8: `μ` is additively indecomposable, given
  `κ + κ ≤ L`). -/

namespace LogicUnity.CrossRepo.RelativeRowTwoSkeleton

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl
  proper_rel1_dvd)
open RnKappaIndex (Min1 Wall IsLh)
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans
  relative_second_trans)
open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1)
open LogicUnity.CrossRepo.RelativeRowTwoLaws
open Order (IsSuccLimit)

/-! ### Arithmetic of multiples -/

theorem mul_le_of_lt_mul_succ {κ q q' : O} (h : κ * q < κ * (q' + 1)) : q ≤ q' := by
  by_contra hgt
  have hle : q' + 1 ≤ q := Order.add_one_le_of_lt (lt_of_not_ge hgt)
  exact h.not_ge (mul_le_mul_right hle κ)

theorem le_mul_of_dvd_lt_add {κ q x : O} (hd : κ ∣ x) (hlt : x < κ * q + κ) : x ≤ κ * q := by
  rcases hd with ⟨q', rfl⟩
  rw [← mul_add_one] at hlt
  exact mul_le_mul_right (mul_le_of_lt_mul_succ hlt) κ

theorem dvd_sSup {κ : O} (hκ : 0 < κ) {S : Set O} (hS : S.Nonempty) (hbdd : BddAbove S)
    (hd : ∀ x ∈ S, κ ∣ x) : κ ∣ sSup S := by
  set μ := sSup S
  let q := μ / κ
  let r := μ % κ
  have hdiv : κ * q + r = μ := Ordinal.div_add_mod μ κ
  have hr : r < κ := Ordinal.mod_lt μ hκ.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · refine ⟨q, ?_⟩
    rw [← hdiv, hr0, add_zero]
  · exfalso
    have hlt : κ * q < μ := by
      rw [← hdiv]
      exact lt_add_of_pos_right (κ * q) hr0
    have hex : ∃ x ∈ S, κ * q < x := by
      by_contra hno
      push Not at hno
      exact hlt.not_ge (csSup_le hS hno)
    obtain ⟨x, hxS, hqx⟩ := hex
    have hx_lt : x < κ * q + κ :=
      (le_csSup hbdd hxS).trans_lt
        (show μ < κ * q + κ by rw [← hdiv]; exact (add_lt_add_iff_left _).2 hr)
    exact hqx.not_ge (le_mul_of_dvd_lt_add (hd x hxS) hx_lt)

/-! ### The component and its laws -/

/-- Carlson's Theorem 8.1 (Recurrence Theorem for Small Intervals) for the relative rows at a
point `κ`: for every multiple `δ` of `κ`, (1) no `≤₂` edge goes from `[0, δ]` into
`(δ, δ + κ)`, and (2) translation by `δ` is an isomorphism of `[1, κ]` onto `[δ + 1, δ + κ]`. -/
structure RelSmallIntervals (ρ κ : O) : Prop where
  noAcross : ∀ δ, κ ∣ δ → ∀ u ≤ δ, ∀ y, δ < y → y < δ + κ → ¬ rel2 ρ u y
  shift : ∀ δ, κ ∣ δ → ∀ a b, 0 < a → a ≤ b → b ≤ κ →
    (rel1 ρ (δ + a) (δ + b) ↔ rel1 ρ a b) ∧ (rel2 ρ (δ + a) (δ + b) ↔ rel2 ρ a b)

/-- The relative component `[κ, L]` of a relative `≤₁`-minimal point `κ` with reach `L`, and
the three inputs Carlson's §8 takes from Theorem 8.1 and Lemma 8.3. -/
structure RelBlockLaws (ρ κ L : O) : Prop where
  pos : 0 < κ
  rdvd : ρ ∣ κ
  min1 : Min1 (rel1 ρ) κ
  lh : IsLh (rel1 ρ) κ L
  dvd2 : ∀ {δ δ' : O}, κ ∣ δ → rel2 ρ δ δ' → κ ∣ δ'
  dvd1 : ∀ {δ δ' : O}, κ ∣ δ → rel1 ρ δ' δ → κ ∣ δ'
  reach : ∀ {ν : O}, κ ≤ ν → ν ≤ L → κ ∣ ν → Min2 ρ ν → IsLh (rel1 ρ) ν L

/-- **Divisibility upward along `≤₂`, from Theorem 8.1(1).** -/
theorem dvd2_of_noAcross {ρ κ : O} (hκ : 0 < κ) (T : RelSmallIntervals ρ κ) {δ δ' : O}
    (hd : κ ∣ δ) (h2 : rel2 ρ δ δ') : κ ∣ δ' := by
  rcases hd with ⟨q, rfl⟩
  let q' := δ' / κ
  let r := δ' % κ
  have hdiv : κ * q' + r = δ' := Ordinal.div_add_mod δ' κ
  have hr : r < κ := Ordinal.mod_lt δ' hκ.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · exact ⟨q', by rw [← hdiv, hr0, add_zero]⟩
  · exfalso
    have hle : κ * q ≤ δ' := rel2_le h2
    have hqq' : q ≤ q' := by
      apply mul_le_of_lt_mul_succ
      calc κ * q ≤ δ' := hle
        _ = κ * q' + r := hdiv.symm
        _ < κ * q' + κ := (add_lt_add_iff_left _).2 hr
        _ = κ * (q' + 1) := by rw [mul_add_one]
    exact T.noAcross (κ * q') ⟨q', rfl⟩ (κ * q) (mul_le_mul_right hqq' κ) δ'
      (by rw [← hdiv]; exact lt_add_of_pos_right _ hr0)
      (by rw [← hdiv]; exact (add_lt_add_iff_left _).2 hr) h2

/-- **Divisibility downward along `≤₁`, from Theorem 8.1(2) and the minimality of `κ`.** -/
theorem dvd1_of_shift {ρ κ : O} (p : 0 < ρ) (hκ : 0 < κ) (m : Min1 (rel1 ρ) κ)
    (T : RelSmallIntervals ρ κ) {δ δ' : O} (hd : κ ∣ δ) (h1 : rel1 ρ δ' δ) : κ ∣ δ' := by
  rcases hd with ⟨q, rfl⟩
  let q' := δ' / κ
  let r := δ' % κ
  have hdiv : κ * q' + r = δ' := Ordinal.div_add_mod δ' κ
  have hr : r < κ := Ordinal.mod_lt δ' hκ.ne'
  rcases eq_zero_or_pos r with hr0 | hr0
  · exact ⟨q', by rw [← hdiv, hr0, add_zero]⟩
  · exfalso
    have hle : δ' ≤ κ * q := rel1_le h1
    have hnext : κ * q' + κ ≤ κ * q := by
      have hlt : κ * q' < κ * q := by
        calc κ * q' < κ * q' + r := lt_add_of_pos_right _ hr0
          _ = δ' := hdiv
          _ ≤ κ * q := hle
      have hq : q' < q := by
        by_contra hge
        exact hlt.not_ge (mul_le_mul_right (not_lt.1 hge) κ)
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt hq) κ
    have hbet : rel1 ρ (κ * q' + r) (κ * q' + κ) :=
      relative_first_between ((add_le_add_iff_left _).2 hr.le) hnext (hdiv ▸ h1)
    have hrκ : rel1 ρ r κ := (T.shift (κ * q') ⟨q', rfl⟩ r κ hr0 hr.le le_rfl).1.1 hbet
    exact m r hr hrκ

/-! ### The `ν`-set, `θ₂`, `μ`, `ν_ξ`, `J_ξ` -/

/-- The `≤₂`-minimal multiples of `κ` in the relative component `[κ, L]`. -/
def RelNuSet (ρ κ L : O) : Set O :=
  {ν : O | ν ∈ Set.Icc κ L ∧ κ ∣ ν ∧ Min2 ρ ν}

theorem nuSet_bddAbove (ρ κ L : O) : BddAbove (RelNuSet ρ κ L) :=
  ⟨L, fun _ hν => hν.1.2⟩

theorem kappa_mem_nuSet {ρ κ L : O} (B : RelBlockLaws ρ κ L) : κ ∈ RelNuSet ρ κ L :=
  ⟨⟨le_rfl, rel1_le B.lh.1⟩, dvd_refl _, min2_of_min1 B.min1⟩

theorem nuSet_nonempty {ρ κ L : O} (B : RelBlockLaws ρ κ L) : (RelNuSet ρ κ L).Nonempty :=
  ⟨κ, kappa_mem_nuSet B⟩

/-- `max₂` exists inside the component. -/
theorem isLh2_of_mem {ρ κ L x : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L) (hx : x ∈ Set.Icc κ L) :
    IsGreatest {y : O | rel2 ρ x y} (relLh2 ρ x) :=
  relLh2_isGreatest_of_rel1 (B := L) fun _ hy =>
    B.lh.2 (relative_first_trans p (relative_first_between hx.1 hx.2 B.lh.1) hy)

/-- **Lemma 8.4.** The `ν`-set is closed under nonempty suprema. -/
theorem nuSet_sSup_mem {ρ κ L : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    {S : Set O} (hS : S.Nonempty) (hsub : S ⊆ RelNuSet ρ κ L) :
    sSup S ∈ RelNuSet ρ κ L := by
  have hbdd : BddAbove S := (nuSet_bddAbove ρ κ L).mono hsub
  have ⟨x₀, hx₀⟩ := hS
  have hI : sSup S ∈ Set.Icc κ L :=
    ⟨(hsub hx₀).1.1.trans (le_csSup hbdd hx₀), csSup_le hS fun x hx => (hsub hx).1.2⟩
  have hdvd : κ ∣ sSup S := dvd_sSup B.pos hS hbdd fun x hx => (hsub hx).2.1
  have hmin : Min2 ρ (sSup S) := by
    intro δ hδ h2
    have hex : ∃ ν ∈ S, δ < ν := by
      by_contra hno
      push Not at hno
      exact hδ.not_ge (csSup_le hS hno)
    obtain ⟨ν, hνS, hδν⟩ := hex
    have hν := hsub hνS
    have hνlh : IsLh (rel1 ρ) ν L := B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2
    have hνsup : rel1 ρ ν (sSup S) := relative_first_between (le_csSup hbdd hνS) hI.2 hνlh.1
    exact hν.2.2 δ hδν (rel2_respects p hδν.le h2 hνsup)
  exact ⟨hI, hdvd, hmin⟩

theorem nuSet_max_mem {ρ κ L : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L) :
    sSup (RelNuSet ρ κ L) ∈ RelNuSet ρ κ L :=
  nuSet_sSup_mem p B (nuSet_nonempty B) Set.Subset.rfl

private theorem exists_lift_type_of_bddAbove {S : Set O} (hS : BddAbove S) :
    ∃ t : O, Ordinal.lift.{1, 0} t = Ordinal.type ((· < ·) : S → S → Prop) := by
  obtain ⟨B, hB⟩ := hS
  have hle : Ordinal.type ((· < ·) : S → S → Prop) ≤ Ordinal.lift.{1, 0} (B + 1) := by
    let f : ((· < ·) : S → S → Prop) ↪r ((· < ·) : Set.Iio (B + 1) → Set.Iio (B + 1) → Prop) :=
      { toFun := fun x => ⟨x.1, (hB x.2).trans_lt (lt_add_one B)⟩
        inj' := fun a b h => Subtype.ext (congrArg (fun z : Set.Iio (B + 1) => z.1) h)
        map_rel_iff' := Iff.rfl }
    calc Ordinal.type ((· < ·) : S → S → Prop)
        ≤ Ordinal.type ((· < ·) : Set.Iio (B + 1) → Set.Iio (B + 1) → Prop) :=
          Ordinal.type_le_iff'.2 ⟨f⟩
      _ = Ordinal.lift.{1, 0} (B + 1) := by
          simp [Ordinal.type_Iio_lt]
  exact Ordinal.mem_range_lift_of_le hle

private noncomputable def smallType (S : Set O) (hS : BddAbove S) : O :=
  Classical.choose (exists_lift_type_of_bddAbove hS)

private theorem lift_smallType (S : Set O) (hS : BddAbove S) :
    Ordinal.lift.{1, 0} (smallType S hS) = Ordinal.type ((· < ·) : S → S → Prop) :=
  Classical.choose_spec (exists_lift_type_of_bddAbove hS)

/-- `θ₂`: the order type of the `ν`-set. -/
noncomputable def relTheta2 (ρ κ L : O) : O :=
  smallType (RelNuSet ρ κ L) (nuSet_bddAbove ρ κ L)

/-- `μ`: the index of the largest element of the `ν`-set. -/
noncomputable def relMuVal (ρ κ L : O) : O :=
  smallType {ν : O | ν ∈ RelNuSet ρ κ L ∧ ν < sSup (RelNuSet ρ κ L)}
    ((nuSet_bddAbove ρ κ L).mono fun _ h => h.1)

private theorem lift_theta2 (ρ κ L : O) :
    Ordinal.lift.{1, 0} (relTheta2 ρ κ L) =
      Ordinal.type ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop) :=
  lift_smallType (RelNuSet ρ κ L) (nuSet_bddAbove ρ κ L)

private theorem lift_muVal (ρ κ L : O) :
    Ordinal.lift.{1, 0} (relMuVal ρ κ L) =
      Ordinal.type ((· < ·) : {ν : O | ν ∈ RelNuSet ρ κ L ∧ ν < sSup (RelNuSet ρ κ L)} →
        {ν : O | ν ∈ RelNuSet ρ κ L ∧ ν < sSup (RelNuSet ρ κ L)} → Prop) :=
  lift_smallType _ _

/-- `ν_ξ`: the increasing enumeration of the `ν`-set (`ξ ≤ μ`). -/
noncomputable def relNuVal (ρ κ L : O) (ξ : O) : O :=
  if h : ξ < relTheta2 ρ κ L then
    (Ordinal.enum ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop)
      ⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 h⟩).1
  else 0

/-- `J_ξ = [ν_ξ, max₂(ν_ξ)]`. -/
def relBlockJ (ρ κ L ξ : O) : Set O :=
  Set.Icc (relNuVal ρ κ L ξ) (relLh2 ρ (relNuVal ρ κ L ξ))

/-- `J̄_ξ`: `[ν_ξ, ν_{ξ+1})` for `ξ < μ`, and `[ν_μ, L]` for `ξ = μ`. -/
def relBlockJBar (ρ κ L ξ : O) : Set O :=
  if ξ < relMuVal ρ κ L then
    Set.Ico (relNuVal ρ κ L ξ) (relNuVal ρ κ L (ξ + 1))
  else
    Set.Icc (relNuVal ρ κ L ξ) L

section Skeleton

variable {ρ κ L : O}

theorem theta2_eq_muVal_add_one (p : 0 < ρ) (B : RelBlockLaws ρ κ L) :
    relTheta2 ρ κ L = relMuVal ρ κ L + 1 := by
  set M := sSup (RelNuSet ρ κ L)
  have hM : M ∈ RelNuSet ρ κ L := nuSet_max_mem p B
  have hle_M : ∀ x ∈ RelNuSet ρ κ L, x ≤ M := fun x hx => le_csSup (nuSet_bddAbove ρ κ L) hx
  let e : ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop) ≃r
      Sum.Lex ((· < ·) : {ν : O | ν ∈ RelNuSet ρ κ L ∧ ν < M} →
          {ν : O | ν ∈ RelNuSet ρ κ L ∧ ν < M} → Prop)
        (ULift.down.{1, 0} ⁻¹'o ((· < ·) : Fin 1 → Fin 1 → Prop)) :=
    { toFun := fun x =>
        if h : x.1 < M then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr (ULift.up.{1, 0} 0)
      invFun := fun s => match s with
        | Sum.inl y => ⟨y.1, y.2.1⟩
        | Sum.inr _ => ⟨M, hM⟩
      left_inv := fun x => by
        dsimp only
        split_ifs with h
        · rfl
        · exact Subtype.ext (le_antisymm (not_lt.1 h) (hle_M x.1 x.2))
      right_inv := fun s => by
        cases s with
        | inl y => dsimp only; rw [dif_pos y.2.2]
        | inr u =>
          rcases u with ⟨u⟩
          have hu : u = 0 := Subsingleton.elim u 0
          subst hu
          dsimp only; rw [dif_neg (lt_irrefl M)]
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk]
        split_ifs with ha hb hb
        · exact ⟨fun h => by cases h with | inl h => exact h, fun h => Sum.Lex.inl h⟩
        · have hbM : b.1 = M := le_antisymm (hle_M b.1 b.2) (not_lt.1 hb)
          exact ⟨fun _ => show a.1 < b.1 by rw [hbM]; exact ha, fun _ => Sum.Lex.sep _ _⟩
        · have haM : a.1 = M := le_antisymm (hle_M a.1 a.2) (not_lt.1 ha)
          exact ⟨fun h => (by cases h), fun h => absurd (show a.1 < b.1 from h)
            (by rw [haM]; exact not_lt.2 (hle_M b.1 b.2))⟩
        · have haM : a.1 = M := le_antisymm (hle_M a.1 a.2) (not_lt.1 ha)
          have hbM : b.1 = M := le_antisymm (hle_M b.1 b.2) (not_lt.1 hb)
          exact ⟨fun h => by cases h with | inr h => exact absurd h (lt_irrefl _),
            fun h => absurd (show a.1 < b.1 from h) (by rw [haM, hbM]; exact lt_irrefl _)⟩ }
  have htype := Ordinal.type_eq.2 ⟨e⟩
  rw [Ordinal.type_sum_lex, Ordinal.type_ulift, Ordinal.type_fin, Nat.cast_one,
    Ordinal.lift_one] at htype
  apply Ordinal.lift_inj.{1, 0}.1
  rw [lift_theta2, Ordinal.lift_add, Ordinal.lift_one, lift_muVal]
  simpa [M] using htype

theorem lt_theta2_iff_le_muVal (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O} :
    ξ < relTheta2 ρ κ L ↔ ξ ≤ relMuVal ρ κ L := by
  rw [theta2_eq_muVal_add_one p B, Order.lt_add_one_iff]

theorem nuVal_mem_nuSet (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) : relNuVal ρ κ L ξ ∈ RelNuSet ρ κ L := by
  have hξ' : ξ < relTheta2 ρ κ L := (lt_theta2_iff_le_muVal p B).2 hξ
  simp only [relNuVal, dif_pos hξ']
  exact (Ordinal.enum ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop)
    ⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 hξ'⟩).2

theorem nuVal_lt_nuVal_iff (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ η : O}
    (hξ : ξ ≤ relMuVal ρ κ L) (hη : η ≤ relMuVal ρ κ L) :
    relNuVal ρ κ L ξ < relNuVal ρ κ L η ↔ ξ < η := by
  have hξ' : ξ < relTheta2 ρ κ L := (lt_theta2_iff_le_muVal p B).2 hξ
  have hη' : η < relTheta2 ρ κ L := (lt_theta2_iff_le_muVal p B).2 hη
  simp only [relNuVal, dif_pos hξ', dif_pos hη']
  change (Ordinal.enum ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop)
      ⟨Ordinal.lift.{1, 0} ξ, _⟩) <
    (Ordinal.enum ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop)
      ⟨Ordinal.lift.{1, 0} η, _⟩) ↔ ξ < η
  rw [Ordinal.enum_lt_enum (r := ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop))]
  exact Ordinal.lift_lt

theorem nuVal_le_nuVal_iff (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ η : O}
    (hξ : ξ ≤ relMuVal ρ κ L) (hη : η ≤ relMuVal ρ κ L) :
    relNuVal ρ κ L ξ ≤ relNuVal ρ κ L η ↔ ξ ≤ η := by
  constructor
  · intro h; by_contra hgt
    exact h.not_gt ((nuVal_lt_nuVal_iff p B hη hξ).2 (lt_of_not_ge hgt))
  · intro h; rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact ((nuVal_lt_nuVal_iff p B hξ hη).2 hlt).le

theorem nuVal_surj (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ν : O}
    (hν : ν ∈ RelNuSet ρ κ L) : ∃ ξ ≤ relMuVal ρ κ L, relNuVal ρ κ L ξ = ν := by
  let ξ₁ : Ordinal.{1} :=
    Ordinal.typein ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop) ⟨ν, hν⟩
  have hξ₁_lt : ξ₁ < Ordinal.lift.{1, 0} (relTheta2 ρ κ L) := by
    rw [lift_theta2]
    exact Ordinal.typein_lt_type _ _
  obtain ⟨ξ, hξeq⟩ := Ordinal.mem_range_lift_of_le hξ₁_lt.le
  have hξ' : ξ < relTheta2 ρ κ L := Ordinal.lift_lt.1 (hξeq.symm ▸ hξ₁_lt)
  refine ⟨ξ, (lt_theta2_iff_le_muVal p B).1 hξ', ?_⟩
  simp only [relNuVal, dif_pos hξ']
  have hsub : (⟨Ordinal.lift.{1, 0} ξ, by rw [← lift_theta2]; exact Ordinal.lift_lt.2 hξ'⟩ :
      Set.Iio (Ordinal.type ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop))) =
      ⟨ξ₁, Ordinal.typein_lt_type _ _⟩ := Subtype.ext hξeq
  rw [hsub]
  exact congrArg Subtype.val
    (Ordinal.enum_typein ((· < ·) : RelNuSet ρ κ L → RelNuSet ρ κ L → Prop) ⟨ν, hν⟩)

theorem nuVal_muVal_eq_sSup (p : 0 < ρ) (B : RelBlockLaws ρ κ L) :
    relNuVal ρ κ L (relMuVal ρ κ L) = sSup (RelNuSet ρ κ L) := by
  have hM := nuSet_max_mem p B
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj p B hM
  apply le_antisymm
  · exact le_csSup (nuSet_bddAbove ρ κ L) (nuVal_mem_nuSet p B le_rfl)
  · rw [← hξeq]
    exact (nuVal_le_nuVal_iff p B hξ le_rfl).2 hξ

/-- **Lemma 8.6.2: continuity of `ξ ↦ ν_ξ`.** -/
theorem relNuVal_isLimit_eq_iSup (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hlim : IsSuccLimit ξ) (hξ : ξ ≤ relMuVal ρ κ L) :
    relNuVal ρ κ L ξ = ⨆ η : Set.Iio ξ, relNuVal ρ κ L η.1 := by
  let S : Set O := {x | ∃ η < ξ, x = relNuVal ρ κ L η}
  have hSne : S.Nonempty := ⟨relNuVal ρ κ L 0, 0, hlim.bot_lt, rfl⟩
  have hSsub : S ⊆ RelNuSet ρ κ L := by
    rintro _ ⟨η, hη, rfl⟩
    exact nuVal_mem_nuSet p B (hη.le.trans hξ)
  have hsup_mem : sSup S ∈ RelNuSet ρ κ L := nuSet_sSup_mem p B hSne hSsub
  have hsup_eq_iSup : sSup S = ⨆ η : Set.Iio ξ, relNuVal ρ κ L η.1 := by
    have hbdd : BddAbove (Set.range fun η : Set.Iio ξ => relNuVal ρ κ L η.1) :=
      ⟨L, by rintro _ ⟨η, rfl⟩; exact (nuVal_mem_nuSet p B (η.2.le.trans hξ)).1.2⟩
    apply le_antisymm
    · refine csSup_le hSne ?_
      rintro _ ⟨η, hη, rfl⟩
      exact le_ciSup hbdd ⟨η, hη⟩
    · haveI : Nonempty (Set.Iio ξ) := ⟨⟨0, hlim.bot_lt⟩⟩
      refine ciSup_le ?_
      rintro ⟨η, hη⟩
      exact le_csSup ((nuSet_bddAbove ρ κ L).mono hSsub) ⟨η, hη, rfl⟩
  rw [← hsup_eq_iSup]
  obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj p B hsup_mem
  have hle : sSup S ≤ relNuVal ρ κ L ξ := by
    refine csSup_le hSne ?_
    rintro _ ⟨η, hη, rfl⟩
    exact ((nuVal_lt_nuVal_iff p B (hη.le.trans hξ) hξ).2 hη).le
  have hζ_le_ξ : ζ ≤ ξ := (nuVal_le_nuVal_iff p B hζ hξ).1 (hζeq.symm ▸ hle)
  have hξ_le_ζ : ξ ≤ ζ := by
    by_contra hlt
    have hζlt : ζ < ξ := lt_of_not_ge hlt
    have hζ1 : ζ + 1 < ξ := hlim.succ_lt hζlt
    have hmem : relNuVal ρ κ L (ζ + 1) ∈ S := ⟨ζ + 1, hζ1, rfl⟩
    have h1 : relNuVal ρ κ L (ζ + 1) ≤ relNuVal ρ κ L ζ :=
      hζeq ▸ le_csSup ((nuSet_bddAbove ρ κ L).mono hSsub) hmem
    exact (lt_add_one ζ).not_ge ((nuVal_le_nuVal_iff p B (hζ1.le.trans hξ) hζ).1 h1)
  rw [← hζeq, le_antisymm hζ_le_ξ hξ_le_ζ]

/-- **Lemma 8.6.1: `ν₀ = κ`.** -/
theorem relNuVal_zero (p : 0 < ρ) (B : RelBlockLaws ρ κ L) : relNuVal ρ κ L 0 = κ := by
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj p B (kappa_mem_nuSet B)
  apply le_antisymm
  · calc relNuVal ρ κ L 0 ≤ relNuVal ρ κ L ξ := (nuVal_le_nuVal_iff p B bot_le hξ).2 bot_le
      _ = κ := hξeq
  · exact (nuVal_mem_nuSet p B bot_le).1.1

/-- **Lemma 8.6.1: `max₂(κ) = κ`.** -/
theorem relLh2_nuVal_zero (p : 0 < ρ) (B : RelBlockLaws ρ κ L) :
    relLh2 ρ (relNuVal ρ κ L 0) = κ := by
  rw [relNuVal_zero p B]
  have h1 := isLh2_of_mem p B ⟨le_rfl, rel1_le B.lh.1⟩
  have h2 : IsGreatest {y : O | rel2 ρ κ y} κ :=
    ⟨rel2_refl ρ κ, fun y hy => (rel2_eq_of_min1 p B.min1 hy).ge⟩
  exact h1.unique h2

/-- **Lemma 8.6: `ν_ξ ≤ max₂(ν_ξ) ≤ L` and `κ ∣ max₂(ν_ξ)`.** -/
theorem nuVal_le_lh2_le_L (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) :
    relNuVal ρ κ L ξ ≤ relLh2 ρ (relNuVal ρ κ L ξ) ∧
    relLh2 ρ (relNuVal ρ κ L ξ) ≤ L ∧ κ ∣ relLh2 ρ (relNuVal ρ κ L ξ) := by
  have hν := nuVal_mem_nuSet p B hξ
  have hlh2 := isLh2_of_mem p B hν.1
  have hlh1 := B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2
  exact ⟨rel2_le hlh2.1, hlh1.2 (rel2_le_rel1 hlh2.1), B.dvd2 hν.2.1 hlh2.1⟩

/-- **Lemma 8.6 (gap): for `ξ < μ`, `max₂(ν_ξ) < ν_{ξ+1}`.** -/
theorem lh2_lt_nuVal_succ (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ < relMuVal ρ κ L) :
    relLh2 ρ (relNuVal ρ κ L ξ) < relNuVal ρ κ L (ξ + 1) := by
  have hξ1 : ξ + 1 ≤ relMuVal ρ κ L := Order.add_one_le_of_lt hξ
  have hν := nuVal_mem_nuSet p B hξ.le
  have hν1 := nuVal_mem_nuSet p B hξ1
  have hlh2 := isLh2_of_mem p B hν.1
  have hlh1_next := B.reach hν1.1.1 hν1.1.2 hν1.2.1 hν1.2.2
  by_contra hge
  have hle : relNuVal ρ κ L (ξ + 1) ≤ relLh2 ρ (relNuVal ρ κ L ξ) := not_lt.1 hge
  have hlt : relNuVal ρ κ L ξ < relNuVal ρ κ L (ξ + 1) :=
    (nuVal_lt_nuVal_iff p B hξ.le hξ1).2 (lt_add_one ξ)
  have hr1 : rel1 ρ (relNuVal ρ κ L (ξ + 1)) (relLh2 ρ (relNuVal ρ κ L ξ)) :=
    relative_first_between hle (nuVal_le_lh2_le_L p B hξ.le).2.1 hlh1_next.1
  have hr2 : rel2 ρ (relNuVal ρ κ L ξ) (relNuVal ρ κ L (ξ + 1)) :=
    rel2_respects p hlt.le hlh2.1 hr1
  exact hν1.2.2 (relNuVal ρ κ L ξ) hlt hr2

private theorem lh2_add_kappa_mem_nuSet (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L)
    (hle_lh : relLh2 ρ (relNuVal ρ κ L ξ) + κ ≤ L) :
    relLh2 ρ (relNuVal ρ κ L ξ) + κ ∈ RelNuSet ρ κ L := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  have hκ0 : 0 < κ := B.pos
  have hν := nuVal_mem_nuSet p B hξ
  obtain ⟨hνM, _, hMdvd⟩ := nuVal_le_lh2_le_L p B hξ
  have hI : M + κ ∈ Set.Icc κ L := ⟨hν.1.1.trans (hνM.trans le_self_add), hle_lh⟩
  have hdvd : κ ∣ M + κ := by
    rcases hMdvd with ⟨q, hq⟩
    exact ⟨q + 1, by change relLh2 ρ (relNuVal ρ κ L ξ) + κ = κ * (q + 1); rw [hq, mul_add_one]⟩
  have hmin : Min2 ρ (M + κ) := by
    intro δ hδ h2
    have hδdvd : κ ∣ δ := B.dvd1 hdvd (rel2_le_rel1 h2)
    have hδleM : δ ≤ M := by
      rcases hMdvd with ⟨q, hq⟩
      have hδ' : δ < κ * q + κ := by simpa [M, hq] using hδ
      exact (le_mul_of_dvd_lt_add hδdvd hδ').trans_eq hq.symm
    let ν' := rel2Root ρ δ
    have hν'δ : rel2 ρ ν' δ := rel2Root_mem ρ δ
    have hν'top : rel2 ρ ν' (M + κ) := relative_second_trans p hν'δ h2
    have hν'min : Min2 ρ ν' := rel2Root_min2 p δ
    have hν'leδ : ν' ≤ δ := rel2Root_le_self ρ δ
    have hκ_le_ν' : κ ≤ ν' := by
      by_contra hlt
      have h1 : rel1 ρ ν' κ :=
        relative_first_between (not_le.1 hlt).le hI.1 (rel2_le_rel1 hν'top)
      exact B.min1 ν' (not_le.1 hlt) h1
    have hν'dvd : κ ∣ ν' := B.dvd1 hδdvd (rel2_le_rel1 hν'δ)
    have hν'mem : ν' ∈ RelNuSet ρ κ L :=
      ⟨⟨hκ_le_ν', hν'leδ.trans (hδleM.trans (le_self_add.trans hle_lh))⟩, hν'dvd, hν'min⟩
    obtain ⟨η, hη, hηeq⟩ := nuVal_surj p B hν'mem
    have hηleξ : η ≤ ξ := by
      by_contra hgt
      have hξlt : ξ < η := lt_of_not_ge hgt
      have hξ1 : ξ + 1 ≤ η := Order.add_one_le_of_lt hξlt
      have hltM := lh2_lt_nuVal_succ p B (hξlt.trans_le hη)
      have hle_ν' : relNuVal ρ κ L (ξ + 1) ≤ ν' :=
        hηeq ▸ (nuVal_le_nuVal_iff p B (hξ1.trans hη) hη).2 hξ1
      exact (hltM.trans_le hle_ν').not_ge (hν'leδ.trans hδleM)
    have hlh2_η : relLh2 ρ (relNuVal ρ κ L η) ≤ M := by
      rcases eq_or_lt_of_le hηleξ with rfl | hηlt
      · exact le_rfl
      · exact ((lh2_lt_nuVal_succ p B (hηlt.trans_le hξ)).le.trans
          ((nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hηlt |>.trans hξ) hξ).2
            (Order.add_one_le_of_lt hηlt))).trans hνM
    have hM_ge : M + κ ≤ relLh2 ρ (relNuVal ρ κ L η) :=
      (isLh2_of_mem p B (nuVal_mem_nuSet p B hη).1).2 (hηeq.symm ▸ hν'top)
    exact (lt_add_of_pos_right M hκ0).not_ge (hM_ge.trans hlh2_η)
  exact ⟨hI, hdvd, hmin⟩

/-- **Lemma 8.6.11: `ν_{ξ+1} = max₂(ν_ξ) + κ` for `ξ < μ`.** -/
theorem relNuVal_succ_eq_lh2_add_kappa (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ < relMuVal ρ κ L) :
    relNuVal ρ κ L (ξ + 1) = relLh2 ρ (relNuVal ρ κ L ξ) + κ := by
  have hκ0 : 0 < κ := B.pos
  have hξ1 : ξ + 1 ≤ relMuVal ρ κ L := Order.add_one_le_of_lt hξ
  have hν1 := nuVal_mem_nuSet p B hξ1
  obtain ⟨_, _, hMdvd⟩ := nuVal_le_lh2_le_L p B hξ.le
  have hlt := lh2_lt_nuVal_succ p B hξ
  have hle_next : relLh2 ρ (relNuVal ρ κ L ξ) + κ ≤ relNuVal ρ κ L (ξ + 1) := by
    rcases hMdvd with ⟨q₁, hq₁⟩
    rcases hν1.2.1 with ⟨q₂, hq₂⟩
    rw [hq₁, hq₂] at hlt ⊢
    have hqlt : q₁ < q₂ := by
      by_contra hge
      exact hlt.not_ge (mul_le_mul_right (not_lt.1 hge) κ)
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt hqlt) κ
  have hmem := lh2_add_kappa_mem_nuSet p B hξ.le (hle_next.trans hν1.1.2)
  obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj p B hmem
  have hξ_lt_ζ : ξ < ζ := by
    refine (nuVal_lt_nuVal_iff p B hξ.le hζ).1 ?_
    rw [hζeq]
    exact (nuVal_le_lh2_le_L p B hξ.le).1.trans_lt (lt_add_of_pos_right _ hκ0)
  have hζ_le_ξ1 : ζ ≤ ξ + 1 := (nuVal_le_nuVal_iff p B hζ hξ1).1 (hζeq.symm ▸ hle_next)
  have hζeq_ξ1 : ζ = ξ + 1 := le_antisymm hζ_le_ξ1 (Order.add_one_le_of_lt hξ_lt_ζ)
  rw [← hζeq, hζeq_ξ1]

/-- At the last block: `L < max₂(ν_μ) + κ`. -/
theorem L_lt_lh2_muVal_add_kappa (p : 0 < ρ) (B : RelBlockLaws ρ κ L) :
    L < relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ := by
  by_contra hge
  have hmem := lh2_add_kappa_mem_nuSet p B le_rfl (not_lt.1 hge)
  have hle_max : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ ≤
      relNuVal ρ κ L (relMuVal ρ κ L) := by
    conv_rhs => rw [nuVal_muVal_eq_sSup p B]
    exact le_csSup (nuSet_bddAbove ρ κ L) hmem
  have hνle := (nuVal_le_lh2_le_L p B le_rfl).1
  exact (lt_add_of_pos_right _ B.pos).not_ge (hle_max.trans hνle)

/-- **Lemma 8.6.11: `max₂(ν_{ξ+1}) = ν_{ξ+1}` for `ξ < μ`.** -/
theorem relLh2_nuVal_succ_eq_self (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ < relMuVal ρ κ L) :
    relLh2 ρ (relNuVal ρ κ L (ξ + 1)) = relNuVal ρ κ L (ξ + 1) := by
  have hξ1 : ξ + 1 ≤ relMuVal ρ κ L := Order.add_one_le_of_lt hξ
  have hν1 := nuVal_mem_nuSet p B hξ1
  have hlh2 := isLh2_of_mem p B hν1.1
  have hle : relNuVal ρ κ L (ξ + 1) ≤ relLh2 ρ (relNuVal ρ κ L (ξ + 1)) := rel2_le hlh2.1
  apply le_antisymm _ hle
  by_contra hgt
  have hlt : relNuVal ρ κ L (ξ + 1) < relLh2 ρ (relNuVal ρ κ L (ξ + 1)) := lt_of_not_ge hgt
  have hMlt := lh2_lt_nuVal_succ p B hξ
  obtain ⟨w, hMw, hw_lt, hr1w⟩ := rel2_strict_incoming p hlt hlh2.1 hMlt
  have hwdvd : κ ∣ w := B.dvd1 hν1.2.1 hr1w
  have hMdvd := (nuVal_le_lh2_le_L p B hξ.le).2.2
  rw [relNuVal_succ_eq_lh2_add_kappa p B hξ] at hw_lt
  rcases hMdvd with ⟨q, hq⟩
  rw [hq] at hw_lt hMw
  exact hMw.not_ge (le_mul_of_dvd_lt_add hwdvd hw_lt)

/-- **Lemma 8.6.9/10: `ν_ξ ≤₂ δ ↔ δ ∈ J_ξ ∧ κ ∣ δ`.** -/
theorem rel2_nuVal_iff_mem_blockJ_dvd (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ δ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) :
    rel2 ρ (relNuVal ρ κ L ξ) δ ↔ δ ∈ relBlockJ ρ κ L ξ ∧ κ ∣ δ := by
  have hν := nuVal_mem_nuSet p B hξ
  have hlh2 := isLh2_of_mem p B hν.1
  constructor
  · intro h2
    exact ⟨⟨rel2_le h2, hlh2.2 h2⟩, B.dvd2 hν.2.1 h2⟩
  · rintro ⟨⟨hνδ, hδM⟩, hδdvd⟩
    let ν' := rel2Root ρ δ
    have hν'δ : rel2 ρ ν' δ := rel2Root_mem ρ δ
    have hν'min : Min2 ρ ν' := rel2Root_min2 p δ
    have hν'leδ : ν' ≤ δ := rel2Root_le_self ρ δ
    have hκ_le_ν' : κ ≤ ν' := by
      by_contra hlt
      have h1 : rel1 ρ ν' κ :=
        relative_first_between (not_le.1 hlt).le (hν.1.1.trans hνδ) (rel2_le_rel1 hν'δ)
      exact B.min1 ν' (not_le.1 hlt) h1
    have hν'dvd : κ ∣ ν' := B.dvd1 hδdvd (rel2_le_rel1 hν'δ)
    have hν'mem : ν' ∈ RelNuSet ρ κ L :=
      ⟨⟨hκ_le_ν', hν'leδ.trans (hδM.trans (nuVal_le_lh2_le_L p B hξ).2.1)⟩, hν'dvd, hν'min⟩
    obtain ⟨η, hη, hηeq⟩ := nuVal_surj p B hν'mem
    have hη_eq_ξ : η = ξ := by
      rcases lt_trichotomy η ξ with hlt | rfl | hgt
      · exfalso
        have hMη := lh2_lt_nuVal_succ p B (hlt.trans_le hξ)
        have hle1 : relNuVal ρ κ L (η + 1) ≤ relNuVal ρ κ L ξ :=
          (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hlt |>.trans hξ) hξ).2
            (Order.add_one_le_of_lt hlt)
        have hδ_le := (isLh2_of_mem p B (nuVal_mem_nuSet p B hη).1).2 (hηeq.symm ▸ hν'δ)
        exact (hMη.trans_le (hle1.trans hνδ)).not_ge hδ_le
      · rfl
      · exfalso
        have hMξ := lh2_lt_nuVal_succ p B (hgt.trans_le hη)
        have hle1 : relNuVal ρ κ L (ξ + 1) ≤ ν' :=
          hηeq ▸ (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hgt |>.trans hη) hη).2
            (Order.add_one_le_of_lt hgt)
        exact (hMξ.trans_le (hle1.trans hν'leδ)).not_ge hδM
    rw [← hη_eq_ξ, hηeq]
    exact hν'δ

theorem blockJ_subset_blockJBar (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) : relBlockJ ρ κ L ξ ⊆ relBlockJBar ρ κ L ξ := by
  intro x hx
  unfold relBlockJBar
  split_ifs with hlt
  · exact ⟨hx.1, hx.2.trans_lt (lh2_lt_nuVal_succ p B hlt)⟩
  · exact ⟨hx.1, hx.2.trans (nuVal_le_lh2_le_L p B hξ).2.1⟩

theorem blockJBar_disjoint (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ η : O}
    (hξ : ξ ≤ relMuVal ρ κ L) (hη : η ≤ relMuVal ρ κ L) (hne : ξ ≠ η) :
    Disjoint (relBlockJBar ρ κ L ξ) (relBlockJBar ρ κ L η) := by
  rw [Set.disjoint_left]
  intro x hxξ hxη
  wlog hlt : ξ < η generalizing ξ η
  · exact this hη hξ hne.symm hxη hxξ (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have hξlt : ξ < relMuVal ρ κ L := hlt.trans_le hη
  unfold relBlockJBar at hxξ hxη
  rw [if_pos hξlt] at hxξ
  have hle_next : relNuVal ρ κ L (ξ + 1) ≤ relNuVal ρ κ L η :=
    (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hlt |>.trans hη) hη).2
      (Order.add_one_le_of_lt hlt)
  have hη_le_x : relNuVal ρ κ L η ≤ x := by
    split_ifs at hxη with hηlt <;> exact hxη.1
  exact hxξ.2.not_ge (hle_next.trans hη_le_x)

/-- **Lemma 8.6.7: the blocks `J̄_ξ` partition the component `[κ, L]`.** -/
theorem mem_comp_iff_exists_blockJBar (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {x : O} :
    x ∈ Set.Icc κ L ↔ ∃ ξ ≤ relMuVal ρ κ L, x ∈ relBlockJBar ρ κ L ξ := by
  constructor
  · intro hx
    let S : Set O := {ν ∈ RelNuSet ρ κ L | ν ≤ x}
    have hSne : S.Nonempty := ⟨κ, kappa_mem_nuSet B, hx.1⟩
    have hSsub : S ⊆ RelNuSet ρ κ L := fun _ h => h.1
    have hsup_mem : sSup S ∈ RelNuSet ρ κ L := nuSet_sSup_mem p B hSne hSsub
    have hsup_le : sSup S ≤ x := csSup_le hSne fun _ h => h.2
    obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj p B hsup_mem
    refine ⟨ξ, hξ, ?_⟩
    unfold relBlockJBar
    split_ifs with hξlt
    · refine ⟨hξeq.symm ▸ hsup_le, ?_⟩
      by_contra hge
      have hmem : relNuVal ρ κ L (ξ + 1) ∈ S :=
        ⟨nuVal_mem_nuSet p B (Order.add_one_le_of_lt hξlt), not_lt.1 hge⟩
      have hle := hξeq ▸ le_csSup ((nuSet_bddAbove ρ κ L).mono hSsub) hmem
      exact (lt_add_one ξ).not_ge
        ((nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hξlt) hξ).1 hle)
    · exact ⟨hξeq.symm ▸ hsup_le, hx.2⟩
  · rintro ⟨ξ, hξ, hx⟩
    have hν := nuVal_mem_nuSet p B hξ
    unfold relBlockJBar at hx
    split_ifs at hx with hξlt
    · exact ⟨hν.1.1.trans hx.1,
        hx.2.le.trans (nuVal_mem_nuSet p B (Order.add_one_le_of_lt hξlt)).1.2⟩
    · exact ⟨hν.1.1.trans hx.1, hx.2⟩

/-- **Lemma 8.6.12: `[0, max₂(ν_ξ)] ≰₂ (max₂(ν_ξ), ∞)`.** -/
theorem noRel2Across_lh2 (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) :
    ∀ u ≤ relLh2 ρ (relNuVal ρ κ L ξ), ∀ y, relLh2 ρ (relNuVal ρ κ L ξ) < y →
      ¬ rel2 ρ u y := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  obtain ⟨hνM, hML, hMdvd⟩ := nuVal_le_lh2_le_L p B hξ
  intro u huM y hMy h2
  have hr1_uM : rel1 ρ u M := relative_first_between huM hMy.le (rel2_le_rel1 h2)
  have hudvd : κ ∣ u := B.dvd1 hMdvd hr1_uM
  let ν' := rel2Root ρ u
  have hν'u : rel2 ρ ν' u := rel2Root_mem ρ u
  have hν'y : rel2 ρ ν' y := relative_second_trans p hν'u h2
  have hν'min : Min2 ρ ν' := rel2Root_min2 p u
  have hν'leu : ν' ≤ u := rel2Root_le_self ρ u
  have hκ_le_ν' : κ ≤ ν' := by
    by_contra hlt
    have h1 : rel1 ρ ν' κ :=
      relative_first_between (not_le.1 hlt).le
        ((nuVal_mem_nuSet p B hξ).1.1.trans (hνM.trans hMy.le)) (rel2_le_rel1 hν'y)
    exact B.min1 ν' (not_le.1 hlt) h1
  have hν'dvd : κ ∣ ν' := B.dvd1 hudvd (rel2_le_rel1 hν'u)
  have hν'mem : ν' ∈ RelNuSet ρ κ L :=
    ⟨⟨hκ_le_ν', hν'leu.trans (huM.trans hML)⟩, hν'dvd, hν'min⟩
  obtain ⟨η, hη, hηeq⟩ := nuVal_surj p B hν'mem
  have hηleξ : η ≤ ξ := by
    by_contra hgt
    have hξlt : ξ < η := lt_of_not_ge hgt
    have hξ1 : ξ + 1 ≤ η := Order.add_one_le_of_lt hξlt
    have hltM := lh2_lt_nuVal_succ p B (hξlt.trans_le hη)
    have hle_ν' : relNuVal ρ κ L (ξ + 1) ≤ ν' :=
      hηeq ▸ (nuVal_le_nuVal_iff p B (hξ1.trans hη) hη).2 hξ1
    exact (hltM.trans_le hle_ν').not_ge (hν'leu.trans huM)
  have hlh2_η : relLh2 ρ (relNuVal ρ κ L η) ≤ M := by
    rcases eq_or_lt_of_le hηleξ with rfl | hηlt
    · exact le_rfl
    · exact ((lh2_lt_nuVal_succ p B (hηlt.trans_le hξ)).le.trans
        ((nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hηlt |>.trans hξ) hξ).2
          (Order.add_one_le_of_lt hηlt))).trans hνM
  have hy_le : y ≤ relLh2 ρ (relNuVal ρ κ L η) :=
    (isLh2_of_mem p B (nuVal_mem_nuSet p B hη).1).2 (hηeq.symm ▸ hν'y)
  exact hMy.not_ge (hy_le.trans hlh2_η)

end Skeleton


/-! ### Lemma 8.7 and Theorem 8.8, from the relative Main Structural Lemma

`RelativeRowTwoMSL.na_shift` (Carlson §4, relative, divisible base) applies at `max₂(ν_ξ)`
by Lemma 8.6.12 (`noRel2Across_lh2`). -/

section Lemma87

variable {ρ κ L : O}

private theorem sub_lt_of_lt_add'' {M u γ : O} (h : M ≤ u) (hu : u < M + γ) : u - M < γ :=
  (add_lt_add_iff_left M).1 (by rw [Ordinal.add_sub_cancel_of_le h]; exact hu)

/-- **Lemma 8.7 (shift).** Translation by `max₂(ν_ξ)` is an isomorphism on positive offsets. -/
theorem shift_at_lh2 (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ ≤ relMuVal ρ κ L) :
    ∀ a b, 0 < a → a ≤ b →
      (rel1 ρ (relLh2 ρ (relNuVal ρ κ L ξ) + a) (relLh2 ρ (relNuVal ρ κ L ξ) + b) ↔
        rel1 ρ a b) ∧
      (rel2 ρ (relLh2 ρ (relNuVal ρ κ L ξ) + a) (relLh2 ρ (relNuVal ρ κ L ξ) + b) ↔
        rel2 ρ a b) := by
  intro a b a0 _
  have D : ρ ∣ relLh2 ρ (relNuVal ρ κ L ξ) := dvd_trans B.rdvd (nuVal_le_lh2_le_L p B hξ).2.2
  exact RelativeRowTwoMSL.na_shift p D (noRel2Across_lh2 p B hξ) b a a0

theorem lh2_add_L_eq_L (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ : O}
    (hξ : ξ < relMuVal ρ κ L) :
    relLh2 ρ (relNuVal ρ κ L ξ) + L = L := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  have hr1 : rel1 ρ (M + κ) (M + L) :=
    (shift_at_lh2 p B hξ.le κ L B.pos (rel1_le B.lh.1)).1.2 B.lh.1
  rw [← relNuVal_succ_eq_lh2_add_kappa p B hξ] at hr1
  have hν1 := nuVal_mem_nuSet p B (Order.add_one_le_of_lt hξ)
  have hle := (B.reach hν1.1.1 hν1.1.2 hν1.2.1 hν1.2.2).2 hr1
  exact le_antisymm hle le_add_self

private theorem lh2_add_mem_nuSet_iff (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    {ξ γ : O} (hξ : ξ < relMuVal ρ κ L) (hγ : γ ∈ Set.Icc κ L) :
    relLh2 ρ (relNuVal ρ κ L ξ) + γ ∈ RelNuSet ρ κ L ↔ γ ∈ RelNuSet ρ κ L := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  have hκ0 : 0 < κ := B.pos
  have hγ0 : 0 < γ := hκ0.trans_le hγ.1
  have hMdvd : κ ∣ M := (nuVal_le_lh2_le_L p B hξ.le).2.2
  have hMγI : M + γ ∈ Set.Icc κ L := by
    refine ⟨(nuVal_mem_nuSet p B hξ.le).1.1.trans
      ((nuVal_le_lh2_le_L p B hξ.le).1.trans le_self_add), ?_⟩
    calc M + γ ≤ M + L := (add_le_add_iff_left M).2 hγ.2
      _ = L := lh2_add_L_eq_L p B hξ
  have hdvd_iff : κ ∣ M + γ ↔ κ ∣ γ := by
    rcases hMdvd with ⟨q, hq⟩
    constructor
    · rintro ⟨q', hq'⟩
      have hqle : q ≤ q' := by
        by_contra hgt
        have hlt : κ * q' < κ * q := mul_lt_mul_of_pos_left (lt_of_not_ge hgt) hκ0
        exact hlt.not_ge (by rw [← hq, ← hq']; exact le_self_add)
      refine ⟨q' - q, ?_⟩
      have : κ * q + κ * (q' - q) = κ * q + γ := by
        rw [← mul_add, Ordinal.add_sub_cancel_of_le hqle, ← hq, hq']
      exact ((add_right_inj (κ * q)).1 this).symm
    · rintro ⟨q', hq'⟩
      exact ⟨q + q', by rw [mul_add, ← hq, ← hq']⟩
  have hmin_iff : Min2 ρ (M + γ) ↔ Min2 ρ γ := by
    constructor
    · intro hmin β hβ h2
      rcases eq_zero_or_pos β with rfl | hβ0
      · exact B.min1 0 hκ0 (relative_first_between bot_le hγ.1 (rel2_le_rel1 h2))
      · have h2' := (shift_at_lh2 p B hξ.le β γ hβ0 hβ.le).2.2 h2
        exact hmin (M + β) ((add_lt_add_iff_left M).2 hβ) h2'
    · intro hmin u hu h2
      rcases le_or_gt u M with huM | hMu
      · exact noRel2Across_lh2 p B hξ.le u huM (M + γ) (lt_add_of_pos_right M hγ0) h2
      · set β := u - M
        have hMβ : M + β = u := Ordinal.add_sub_cancel_of_le hMu.le
        have hβ0 : 0 < β := by
          by_contra h0
          have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          rw [h0', add_zero] at hMβ
          exact hMu.ne hMβ
        have hβγ : β < γ := sub_lt_of_lt_add'' hMu.le hu
        have h2' := (shift_at_lh2 p B hξ.le β γ hβ0 hβγ.le).2.1 (hMβ.symm ▸ h2)
        exact hmin β hβγ h2'
  constructor
  · rintro ⟨_, d, m⟩
    exact ⟨hγ, hdvd_iff.1 d, hmin_iff.1 m⟩
  · rintro ⟨_, d, m⟩
    exact ⟨hMγI, hdvd_iff.2 d, hmin_iff.2 m⟩

/-- **Lemma 8.7.2–3.** For `ξ < μ`: `(ξ + 1) + μ = μ`, and for `η ≤ μ`,
`ν_{ξ+1+η} = max₂(ν_ξ) + ν_η`. -/
theorem relNuVal_add_succ_and_muVal (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    {ξ : O} (hξ : ξ < relMuVal ρ κ L) :
    (ξ + 1) + relMuVal ρ κ L = relMuVal ρ κ L ∧
    ∀ η ≤ relMuVal ρ κ L,
      (ξ + 1) + η ≤ relMuVal ρ κ L ∧
      relNuVal ρ κ L ((ξ + 1) + η) = relLh2 ρ (relNuVal ρ κ L ξ) + relNuVal ρ κ L η := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  have hmain : ∀ η : O, η ≤ relMuVal ρ κ L →
      (ξ + 1) + η ≤ relMuVal ρ κ L ∧
      relNuVal ρ κ L ((ξ + 1) + η) = M + relNuVal ρ κ L η := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη
      have hνη := nuVal_mem_nuSet p B hη
      have hMνη : M + relNuVal ρ κ L η ∈ RelNuSet ρ κ L :=
        (lh2_add_mem_nuSet_iff p B hξ hνη.1).2 hνη
      obtain ⟨ζ, hζ, hζeq⟩ := nuVal_surj p B hMνη
      suffices hζ_eq : ζ = (ξ + 1) + η by
        rw [← hζ_eq]
        exact ⟨hζ, hζeq⟩
      have hle1 : (ξ + 1) + η ≤ ζ := by
        rcases eq_zero_or_pos η with rfl | hη0
        · rw [add_zero]
          have h0 : relNuVal ρ κ L (ξ + 1) = relNuVal ρ κ L ζ := by
            rw [hζeq, relNuVal_zero p B, relNuVal_succ_eq_lh2_add_kappa p B hξ]
          exact ((nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hξ) hζ).1 h0.le)
        · by_contra hgt
          have hζ_lt : ζ < (ξ + 1) + η := lt_of_not_ge hgt
          rcases lt_or_ge ζ (ξ + 1) with hlt | hge
          · have h1 : relNuVal ρ κ L ζ < relNuVal ρ κ L (ξ + 1) :=
              (nuVal_lt_nuVal_iff p B hζ (Order.add_one_le_of_lt hξ)).2 hlt
            rw [hζeq, relNuVal_succ_eq_lh2_add_kappa p B hξ] at h1
            exact h1.not_ge ((add_le_add_iff_left M).2 hνη.1.1)
          · set η' := ζ - (ξ + 1)
            have hη'eq : (ξ + 1) + η' = ζ := Ordinal.add_sub_cancel_of_le hge
            have hη'lt : η' < η := sub_lt_of_lt_add'' hge hζ_lt
            have h1 := (ih η' hη'lt (hη'lt.le.trans hη)).2
            rw [hη'eq, hζeq] at h1
            have h2 : relNuVal ρ κ L η = relNuVal ρ κ L η' := (add_right_inj M).1 h1
            exact ((nuVal_lt_nuVal_iff p B (hη'lt.le.trans hη) hη).2 hη'lt).ne h2.symm
      have hle2 : ζ ≤ (ξ + 1) + η := by
        by_contra hgt
        have hlt : (ξ + 1) + η < ζ := lt_of_not_ge hgt
        have h1_le : (ξ + 1) + η ≤ relMuVal ρ κ L := hlt.le.trans hζ
        have hν_next := nuVal_mem_nuSet p B h1_le
        have hMκ_le : M + κ ≤ relNuVal ρ κ L ((ξ + 1) + η) := by
          rw [← relNuVal_succ_eq_lh2_add_kappa p B hξ]
          exact (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt hξ) h1_le).2 le_self_add
        have hM_le : M ≤ relNuVal ρ κ L ((ξ + 1) + η) := le_self_add.trans hMκ_le
        set γ := relNuVal ρ κ L ((ξ + 1) + η) - M
        have hMγ : M + γ = relNuVal ρ κ L ((ξ + 1) + η) := Ordinal.add_sub_cancel_of_le hM_le
        have hκ_le_γ : κ ≤ γ := (add_le_add_iff_left M).1 (hMγ.symm ▸ hMκ_le)
        have hγ_lt : γ < relNuVal ρ κ L η := by
          apply (add_lt_add_iff_left M).1
          rw [hMγ, ← hζeq]
          exact (nuVal_lt_nuVal_iff p B h1_le hζ).2 hlt
        have hγI : γ ∈ Set.Icc κ L := ⟨hκ_le_γ, hγ_lt.le.trans hνη.1.2⟩
        have hγmem : γ ∈ RelNuSet ρ κ L :=
          (lh2_add_mem_nuSet_iff p B hξ hγI).1 (hMγ.symm ▸ hν_next)
        obtain ⟨η', hη', hη'eq⟩ := nuVal_surj p B hγmem
        have hη'lt : η' < η := (nuVal_lt_nuVal_iff p B hη' hη).1 (hη'eq.symm ▸ hγ_lt)
        have hIH := (ih η' hη'lt hη').2
        rw [hη'eq, hMγ] at hIH
        have hlt_eq : relNuVal ρ κ L ((ξ + 1) + η') < relNuVal ρ κ L ((ξ + 1) + η) :=
          (nuVal_lt_nuVal_iff p B (ih η' hη'lt hη').1 h1_le).2
            ((add_lt_add_iff_left (ξ + 1)).2 hη'lt)
        exact hlt_eq.ne hIH
      exact le_antisymm hle2 hle1
  refine ⟨le_antisymm (hmain (relMuVal ρ κ L) le_rfl).1 le_add_self, hmain⟩

/-- **Lemma 8.7.3: `ν_{ξ+1+η} = max₂(ν_ξ) + ν_η`.** -/
theorem relNuVal_add_succ (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ η : O}
    (hξ : ξ < relMuVal ρ κ L) (hη : η ≤ relMuVal ρ κ L) :
    relNuVal ρ κ L ((ξ + 1) + η) = relLh2 ρ (relNuVal ρ κ L ξ) + relNuVal ρ κ L η :=
  ((relNuVal_add_succ_and_muVal p B hξ).2 η hη).2

/-- **Lemma 8.7.4: `max₂(ν_{ξ+1+η}) = max₂(ν_ξ) + max₂(ν_η)`.** -/
theorem relLh2_nuVal_add_succ (p : 0 < ρ) (B : RelBlockLaws ρ κ L) {ξ η : O}
    (hξ : ξ < relMuVal ρ κ L) (hη : η ≤ relMuVal ρ κ L) :
    relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) =
      relLh2 ρ (relNuVal ρ κ L ξ) + relLh2 ρ (relNuVal ρ κ L η) := by
  set M := relLh2 ρ (relNuVal ρ κ L ξ)
  have hle_mu := ((relNuVal_add_succ_and_muVal p B hξ).2 η hη).1
  have hν_eq := relNuVal_add_succ p B hξ hη
  have hνη := nuVal_mem_nuSet p B hη
  have hν_sum := nuVal_mem_nuSet p B hle_mu
  have hνη0 : 0 < relNuVal ρ κ L η := B.pos.trans_le hνη.1.1
  have hlh2_η := isLh2_of_mem p B hνη.1
  have hlh2_sum := isLh2_of_mem p B hν_sum.1
  have h1 : rel2 ρ (M + relNuVal ρ κ L η) (M + relLh2 ρ (relNuVal ρ κ L η)) :=
    (shift_at_lh2 p B hξ.le _ _ hνη0 (rel2_le hlh2_η.1)).2.2 hlh2_η.1
  have hle1 : M + relLh2 ρ (relNuVal ρ κ L η) ≤ relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) :=
    hlh2_sum.2 (hν_eq.symm ▸ h1)
  have hle2 : relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) ≤ M + relLh2 ρ (relNuVal ρ κ L η) := by
    have hM_le : M ≤ relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) := by
      calc M ≤ M + relNuVal ρ κ L η := le_self_add
        _ = relNuVal ρ κ L ((ξ + 1) + η) := hν_eq.symm
        _ ≤ relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) := rel2_le hlh2_sum.1
    set d := relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) - M
    have hMd : M + d = relLh2 ρ (relNuVal ρ κ L ((ξ + 1) + η)) :=
      Ordinal.add_sub_cancel_of_le hM_le
    have hνη_le_d : relNuVal ρ κ L η ≤ d := by
      apply (add_le_add_iff_left M).1
      rw [hMd, ← hν_eq]
      exact rel2_le hlh2_sum.1
    have h2 : rel2 ρ (relNuVal ρ κ L η) d :=
      (shift_at_lh2 p B hξ.le _ _ hνη0 hνη_le_d).2.1
        (by rw [← hν_eq, hMd]; exact hlh2_sum.1)
    rw [← hMd]
    exact (add_le_add_iff_left M).2 (hlh2_η.2 h2)
  exact le_antisymm hle2 hle1

/-- **Theorem 8.8 (`μ > 0`).**  If `κ + κ ≤ L` (Carlson's Corollary 7.4 for an epsilon index
above `ρ`), then `ν₁ = κ + κ` and `μ > 0`. -/
theorem relMuVal_pos (p : 0 < ρ) (B : RelBlockLaws ρ κ L) (double : κ + κ ≤ L) :
    0 < relMuVal ρ κ L := by
  have z : (0 : O) ≤ relMuVal ρ κ L := bot_le
  have hmem : κ + κ ∈ RelNuSet ρ κ L := by
    have h0 := lh2_add_kappa_mem_nuSet p B z (by rwa [relLh2_nuVal_zero p B])
    rwa [relLh2_nuVal_zero p B] at h0
  obtain ⟨ξ, hξ, hξeq⟩ := nuVal_surj p B hmem
  have h0ξ : 0 < ξ := by
    refine (nuVal_lt_nuVal_iff p B z hξ).1 ?_
    rw [relNuVal_zero p B, hξeq]
    exact lt_add_of_pos_right κ B.pos
  exact h0ξ.trans_le hξ

/-- **Theorem 8.8.** `μ` is additively indecomposable: `0 < μ` and `γ + μ = μ` for `γ < μ`. -/
theorem relMuVal_addIndecomp (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (double : κ + κ ≤ L) :
    0 < relMuVal ρ κ L ∧ ∀ γ < relMuVal ρ κ L, γ + relMuVal ρ κ L = relMuVal ρ κ L := by
  refine ⟨relMuVal_pos p B double, fun γ hγ => ?_⟩
  have hsum := (relNuVal_add_succ_and_muVal p B hγ).1
  exact le_antisymm ((add_le_add_left le_self_add (relMuVal ρ κ L)).trans_eq hsum) le_add_self

end Lemma87

end LogicUnity.CrossRepo.RelativeRowTwoSkeleton

#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.dvd2_of_noAcross
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.dvd1_of_shift
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relNuVal_isLimit_eq_iSup
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relNuVal_zero
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relLh2_nuVal_zero
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relNuVal_succ_eq_lh2_add_kappa
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relLh2_nuVal_succ_eq_self
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.rel2_nuVal_iff_mem_blockJ_dvd
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.mem_comp_iff_exists_blockJBar
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.noRel2Across_lh2
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relNuVal_add_succ
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relLh2_nuVal_add_succ
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSkeleton.relMuVal_addIndecomp
