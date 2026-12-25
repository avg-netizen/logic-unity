import LogicUnity.CrossRepo.RnAdditiveComponents
import LogicUnity.CrossRepo.GlobalMove
import LogicUnity.CrossRepo.Wilken2021Cof
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import R1Calculator.Correctness

/-!
# Wilken (2007): `Σ₁`-Elementarity and Skolem Hull Operators

Formalizes unconditionally in Lean 4 Gunnar Wilken (2007),
*$\Sigma_1$-elementarity and Skolem hull operators*, Annals of Pure and Applied Logic
145 (2007), pp. 162–175 (§§3–5), bridging `Wilken2021` (`T_τ`, `ϑ_τ`, `loc`, `λ^τ_α`,
`π_{σ,τ}`, `oneInf`, `infOp`, `upsilon`) directly to
`OriginalProblems.Patterns.presents (· ≤ 1) true` (`R₁⁺`):

1. **Section 3 (Relativized `≤₁`-connectivity components):** `RelMin1`, `kappaRel`, `InDom`,
   `lh1`, `lambdaSem`, and Lemmas 3.3 & 3.4.
2. **Height `ht_τ` and Wilken (2007a) Lemmas 8.1 & 8.2:** `ht`, strict decrease
   `ht Ωα (lambdaOp Ω Ωα α) < ht Ω α`, base-change invariance `ht G (baseT Ω G α) = ht Ω α`,
   cofinal approximation (Lemma 8.1), and threshold `bar` (Lemma 8.2, via `Wilken2021Cof`).
3. **Section 4 (The recursion formula `lhτ`):** `cr`, `lhOp`, and Lemmas 4.2, 4.3, 4.4, 4.5.
4. **Section 5 (Main Theorem 5.3, Claims 5.4–5.6, and Corollaries 5.7, 5.9, 5.10):**
   - `kappaRel`, `lambdaSem = lambdaOp`, and `lh1 = lhOp` on `T_τ ∩ (τ, Ω₁)`.
   - Dynamic periodicity under `π_{σ,τ}` (Corollary 5.7).
   - `τ-≤₁`-localization (Corollary 5.9).
   - `infOp τ = min {α > τ | α <₁ ∞}` for every `τ ∈ E₁`,
     **`epsilonIntersectionMin = oneInf stdΩ = upsilon 1`** (NOT proved in this file; `≥` is
     `RoadPatMatAddOne.oneInf_le_mu`, `≤` is open here), and the complete classification
     **`unboundedRowOne R α ↔ ∃ ρ > 0, α = upsilon ρ`** (Corollary 5.10).
5. **Higher `R_n⁺` transfer below `1^∞` and `R1Calculator` checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnWilken2007SkolemHull

open Classical Ordinal Set
open Order (IsSuccLimit)
open Proofs.N27 Proofs.N61
open Proofs.Dec8 (nonEpsilonCap trailingPower rowOne_iff_nonEpsilonCap)
open LogicUnity.CrossRepo.RnKappaIndex
  (Laws Closed Wall Min1 IsLh BoundedReach root exists_isLh wall_of_isLh)
open LogicUnity.CrossRepo.RnAdditiveComponents
  (addR1_laws addR1_closed additive_rowOne_eq_of_zero_or_not_principal
   additive_isLh_self_of_zero_or_not_principal addR1_isLh_nonEpsilonCap)
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal

private abbrev Rows := OriginalProblems.Patterns.Rows
private abbrev presents := OriginalProblems.Patterns.presents

/-! ### 1. Wilken (2007) §3: Relativized `τ-≤₁`-Minimal Ordinals and Connectivity Components -/

section Section3

variable {R : Rows}

/-- `α` is `τ-≤₁`-minimal (Wilken 2007, Def. 3.2): `τ ≤ α` and every `β <₁ α` satisfies `β ≤ τ`. -/
def RelMin1 (R : Rows) (τ α : Ordinal.{0}) : Prop :=
  τ ≤ α ∧ ∀ β, R 1 β α → β ≠ α → β ≤ τ

/-- `lh1 R α` is the greatest `β` with `R 1 α β` when `BoundedReach (R 1) α`, and `α` otherwise. -/
noncomputable def lh1 (R : Rows) (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ H, IsLh (R 1) α H then Classical.choose h else α

theorem isLh_lh1 (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    IsLh (R 1) α (lh1 R α) := by
  have hex : ∃ H, IsLh (R 1) α H := exists_isLh (addR1_laws hR) (addR1_closed hR) hb
  simpa [lh1, hex] using Classical.choose_spec hex

theorem lh1_eq_of_isLh {α H : Ordinal.{0}} (hH : IsLh (R 1) α H) : lh1 R α = H := by
  have hex : ∃ H', IsLh (R 1) α H' := ⟨H, hH⟩
  have hspec : IsLh (R 1) α (Classical.choose hex) := Classical.choose_spec hex
  have hle1 : Classical.choose hex ≤ H := hH.2 hspec.1
  have hle2 : H ≤ Classical.choose hex := hspec.2 hH.1
  simp only [lh1, hex, dite_true]
  exact le_antisymm hle1 hle2

theorem le_lh1 (hR : presents (· ≤ 1) true R) (α : Ordinal.{0}) : α ≤ lh1 R α := by
  unfold lh1
  split_ifs with hex
  · exact (addR1_laws hR).le (Classical.choose_spec hex).1
  · exact le_rfl

theorem rowOne_lh1 (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    R 1 α (lh1 R α) :=
  (isLh_lh1 hR hb).1

theorem le_lh1_of_rowOne (hR : presents (· ≤ 1) true R) {α β : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) (h : R 1 α β) : β ≤ lh1 R α :=
  (isLh_lh1 hR hb).2 h

theorem rowOne_iff_le_lh1 (hR : presents (· ≤ 1) true R) {α β : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) : R 1 α β ↔ α ≤ β ∧ β ≤ lh1 R α := by
  constructor
  · intro h; exact ⟨(addR1_laws hR).le h, le_lh1_of_rowOne hR hb h⟩
  · rintro ⟨h1, h2⟩; exact (addR1_laws hR).between (rowOne_lh1 hR hb) h1 h2

theorem boundedReach_iff_not_unbounded (hR : presents (· ≤ 1) true R) (α : Ordinal.{0}) :
    BoundedReach (R 1) α ↔ ¬ unboundedRowOne R α := by
  constructor
  · rintro ⟨b, hab, hnb⟩ hu; exact hnb (hu b hab.le)
  · intro hnu
    change ¬ ∀ c, α ≤ c → R 1 α c at hnu
    push Not at hnu
    obtain ⟨b, hab, hnb⟩ := hnu
    rcases hab.eq_or_lt with rfl | hlt
    · exact (hnb ((addR1_laws hR).refl α)).elim
    · exact ⟨b, hlt, hnb⟩

theorem lh1_eq_self_of_not_limP (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}}
    (h : ¬ IsLimP α) : BoundedReach (R 1) α ∧ lh1 R α = α := by
  by_cases h0 : α = 0
  · subst h0
    have hIs := additive_isLh_self_of_zero_or_not_principal hR le_rfl (Or.inl rfl)
    refine ⟨⟨1, zero_lt_one, fun h1 => not_lt_of_ge (hIs.2 h1) zero_lt_one⟩, lh1_eq_of_isLh hIs⟩
  · by_cases hp : IsPrincipal (· + ·) α
    · obtain ⟨e, rfl⟩ := principal_eq_opow hp h0
      have hne : ω ^ (ω ^ e) ≠ ω ^ e := by
        intro heq
        have hlim : IsSuccLimit (ω ^ e) := isSuccLimit_of_eps heq
        exact h ⟨ω ^ e, heq.symm, hlim⟩
      have hIs := addR1_isLh_nonEpsilonCap hR hne
      have hcap : nonEpsilonCap (ω ^ e) = ω ^ e := by
        unfold nonEpsilonCap
        split_ifs with hex
        · have hchoose_pos : 0 < Classical.choose hex := (Classical.choose_spec hex).1
          have hchoose_eq : ω ^ e = ω ^ Classical.choose hex := (Classical.choose_spec hex).2
          have he_eq : e = Classical.choose hex :=
            (Ordinal.opow_right_inj one_lt_omega0).mp hchoose_eq
          have he_pos : 0 < e := by rw [he_eq]; exact hchoose_pos
          have htrail : trailingPower (Classical.choose hex) = 0 := by
            unfold trailingPower
            apply le_antisymm _ zero_le
            apply csSup_le ⟨0, by change ω ^ (0 : Ordinal.{0}) ∣ _; rw [opow_zero]; exact one_dvd _⟩
            intro v hv
            by_contra hv_pos
            have hv1 : (1 : Ordinal.{0}) ≤ v := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
              intro hv0; exact hv_pos (hv0 ▸ le_rfl)))
            have hω_dvd : ω ∣ e := by
              rw [he_eq]
              exact dvd_trans (by
                have h1 := opow_le_opow_right omega0_pos hv1
                rw [opow_one] at h1
                exact principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
                  (isPrincipal_add_omega0_opow v) (opow_pos v omega0_pos).ne' h1) hv
            obtain ⟨q, hq⟩ := hω_dvd
            have hq_pos : 0 < q := by
              by_contra hq0
              have : q = 0 := le_antisymm (not_lt.mp hq0) zero_le
              rw [this, mul_zero] at hq
              exact he_pos.ne' hq
            have he_lim : IsSuccLimit e := by
              rw [hq]; exact isSuccLimit_mul_left isSuccLimit_omega0 hq_pos
            exact h ⟨e, rfl, he_lim⟩
          rw [htrail, add_zero]
        · rfl
      rw [hcap] at hIs
      refine ⟨⟨ω ^ e + 1, lt_add_one _, fun h1 => not_lt_of_ge (hIs.2 h1) (lt_add_one _)⟩,
        lh1_eq_of_isLh hIs⟩
    · have hIs := additive_isLh_self_of_zero_or_not_principal hR le_rfl (Or.inr hp)
      refine ⟨⟨α + 1, lt_add_one α, fun h1 => not_lt_of_ge (hIs.2 h1) (lt_add_one α)⟩,
        lh1_eq_of_isLh hIs⟩

theorem lh1_lh1 (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    BoundedReach (R 1) (lh1 R α) ∧ lh1 R (lh1 R α) = lh1 R α := by
  have hIs : IsLh (R 1) (lh1 R α) (lh1 R α) := by
    refine ⟨(addR1_laws hR).refl _, fun {γ} hγ => ?_⟩
    exact le_lh1_of_rowOne hR hb ((addR1_laws hR).trans (rowOne_lh1 hR hb) hγ)
  exact ⟨⟨lh1 R α + 1, lt_add_one _, fun h1 => not_lt_of_ge (hIs.2 h1) (lt_add_one _)⟩,
    lh1_eq_of_isLh hIs⟩

theorem relMin1_self (hR : presents (· ≤ 1) true R) (τ : Ordinal.{0}) : RelMin1 R τ τ :=
  ⟨le_rfl, fun _ h _ => (addR1_laws hR).le h⟩

theorem relMin1_succ (hR : presents (· ≤ 1) true R) (τ : Ordinal.{0}) : RelMin1 R τ (τ + 1) :=
  ⟨le_of_lt (lt_add_one τ), fun _ h hne =>
    Order.lt_add_one_iff.mp (lt_of_le_of_ne ((addR1_laws hR).le h) hne)⟩

theorem relMin1_lh1_add_one (hR : presents (· ≤ 1) true R) {τ α : Ordinal.{0}}
    (hmin : RelMin1 R τ α) (hb : BoundedReach (R 1) α) :
    RelMin1 R τ (lh1 R α + 1) := by
  refine ⟨hmin.1.trans ((le_lh1 hR α).trans (le_of_lt (lt_add_one _))), fun β hβ hne => ?_⟩
  have hle : β ≤ lh1 R α := Order.lt_add_one_iff.mp (lt_of_le_of_ne ((addR1_laws hR).le hβ) hne)
  rcases lt_or_ge β α with hlt | hge
  · exact hmin.2 β ((addR1_laws hR).between hβ hlt.le
      ((le_lh1 hR α).trans (le_of_lt (lt_add_one _)))) hlt.ne
  · have hαβ : R 1 α β := (addR1_laws hR).between (rowOne_lh1 hR hb) hge hle
    have hα1 : R 1 α (lh1 R α + 1) := (addR1_laws hR).trans hαβ hβ
    exact absurd (le_lh1_of_rowOne hR hb hα1) (not_le_of_gt (lt_add_one _))

theorem not_relMin1_between (hR : presents (· ≤ 1) true R) {τ α γ : Ordinal.{0}}
    (hτ : τ < α) (hb : BoundedReach (R 1) α) (h1 : α < γ) (h2 : γ ≤ lh1 R α) :
    ¬ RelMin1 R τ γ := by
  intro hmin
  have hαγ : R 1 α γ := (addR1_laws hR).between (rowOne_lh1 hR hb) h1.le h2
  exact not_le_of_gt hτ (hmin.2 α hαγ h1.ne)

theorem relMin1_sSup (hR : presents (· ≤ 1) true R) {τ : Ordinal.{0}} {S : Set Ordinal.{0}}
    (hne : S.Nonempty) (hbdd : BddAbove S)
    (hS : ∀ x ∈ S, RelMin1 R τ x) : RelMin1 R τ (sSup S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨(hS x₀ hx₀).1.trans (le_csSup hbdd hx₀), fun β hβ hneβ => ?_⟩
  have hlt : β < sSup S := lt_of_le_of_ne ((addR1_laws hR).le hβ) hneβ
  obtain ⟨x, hxS, hβx⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hlt
  exact (hS x hxS).2 β ((addR1_laws hR).between hβ hβx.le (le_csSup hbdd hxS)) hβx.ne

/-- Relativized `τ-≤₁`-minimal enumeration `κ^τ` (Wilken 2007, Def. 3.2), extended to all of `Ord`
by default step `+1` beyond any unbounded point. Its true domain is `InDom R τ`. -/
noncomputable def kappaRel (R : Rows) (τ : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  fun ξ => Ordinal.limitRecOn ξ τ
    (fun η val => if η = 0 then τ + 1 else lh1 R val + 1)
    (fun ξ _ f => sSup ((fun η : Iio ξ => f η.1 η.2) '' Set.univ))

/-- True domain of `κ^τ`: all strictly smaller positive indices have bounded `≤₁`-reach. -/
def InDom (R : Rows) (τ ξ : Ordinal.{0}) : Prop :=
  ∀ η < ξ, η ≠ 0 → BoundedReach (R 1) (kappaRel R τ η)

theorem kappaRel_zero (R : Rows) (τ : Ordinal.{0}) : kappaRel R τ 0 = τ := by
  simp [kappaRel]

theorem kappaRel_succ (R : Rows) (τ η : Ordinal.{0}) :
    kappaRel R τ (η + 1) = if η = 0 then τ + 1 else lh1 R (kappaRel R τ η) + 1 := by
  simp [kappaRel]

theorem kappaRel_one (R : Rows) (τ : Ordinal.{0}) : kappaRel R τ 1 = τ + 1 := by
  simpa using kappaRel_succ R τ 0

theorem kappaRel_succ_of_pos (R : Rows) (τ : Ordinal.{0}) {η : Ordinal.{0}} (hη : η ≠ 0) :
    kappaRel R τ (η + 1) = lh1 R (kappaRel R τ η) + 1 := by
  rw [kappaRel_succ, if_neg hη]

theorem kappaRel_limit (R : Rows) (τ : Ordinal.{0}) {ξ : Ordinal.{0}} (hlim : IsSuccLimit ξ) :
    kappaRel R τ ξ = sSup ((kappaRel R τ) '' Iio ξ) := by
  have h := Ordinal.limitRecOn_limit ξ τ
    (fun η val => if η = 0 then τ + 1 else lh1 R val + 1)
    (fun ξ _ f => sSup ((fun η : Iio ξ => f η.1 η.2) '' Set.univ)) hlim
  change kappaRel R τ ξ = sSup ((fun η : Iio ξ => kappaRel R τ η.1) '' Set.univ) at h
  rw [h]
  congr 1
  ext y
  simp

theorem kappaRel_strictMono (hR : presents (· ≤ 1) true R) (τ : Ordinal.{0}) :
    StrictMono (kappaRel R τ) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => exact (not_lt_zero hαβ).elim
  | add_one η ih =>
    have hαle : α ≤ η := Order.lt_add_one_iff.mp hαβ
    rw [kappaRel_succ]
    by_cases hη0 : η = 0
    · subst hη0
      have hα0 : α = 0 := le_antisymm hαle zero_le
      subst hα0
      simp [kappaRel_zero]
    · rw [if_neg hη0]
      have hle : kappaRel R τ α ≤ kappaRel R τ η := by
        rcases hαle.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (ih hlt).le
      exact lt_of_le_of_lt (hle.trans (le_lh1 hR _)) (lt_add_one _)
  | limit ξ hlim ih =>
    rw [kappaRel_limit R τ hlim]
    have hα1 : α + 1 < ξ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hαβ
    have hstep : kappaRel R τ α < kappaRel R τ (α + 1) := ih (α + 1) hα1 (lt_add_one α)
    have hbdd : BddAbove ((kappaRel R τ) '' Iio ξ) := by
      haveI : Small.{0} (Iio ξ) := small_Iio ξ
      exact Ordinal.bddAbove_of_small
    exact lt_of_lt_of_le hstep (le_csSup hbdd ⟨α + 1, hα1, rfl⟩)

theorem kappaRel_isNormal (hR : presents (· ≤ 1) true R) (τ : Ordinal.{0}) :
    Order.IsNormal (kappaRel R τ) := by
  rw [Order.isNormal_iff]
  refine ⟨kappaRel_strictMono hR τ, fun ξ hlim γ hγ => ?_⟩
  rw [kappaRel_limit R τ hlim]
  apply csSup_le
  · exact ⟨kappaRel R τ 0, 0, pos_iff_ne_zero.mpr hlim.ne_bot, rfl⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact hγ η hη

theorem inDom_zero (R : Rows) (τ : Ordinal.{0}) : InDom R τ 0 :=
  fun _ h => (not_lt_zero h).elim

theorem inDom_one (R : Rows) (τ : Ordinal.{0}) : InDom R τ 1 := fun η h hne =>
  absurd (le_antisymm (Order.lt_add_one_iff.mp (by simpa using h : η < 0 + 1)) zero_le) hne

theorem inDom_mono {R : Rows} {τ ξ η : Ordinal.{0}} (h : InDom R τ ξ) (hle : η ≤ ξ) :
    InDom R τ η :=
  fun ζ hζ => h ζ (lt_of_lt_of_le hζ hle)

theorem inDom_succ_iff {R : Rows} {τ ξ : Ordinal.{0}} (hξ : ξ ≠ 0) :
    InDom R τ (ξ + 1) ↔ InDom R τ ξ ∧ BoundedReach (R 1) (kappaRel R τ ξ) := by
  constructor
  · intro h
    exact ⟨inDom_mono h (le_of_lt (lt_add_one ξ)), h ξ (lt_add_one ξ) hξ⟩
  · rintro ⟨h1, h2⟩ η hη hη0
    rcases (Order.lt_add_one_iff.mp hη).eq_or_lt with rfl | hlt
    · exact h2
    · exact h1 η hlt hη0

theorem relMin1_kappaRel (hR : presents (· ≤ 1) true R) {τ ξ : Ordinal.{0}}
    (hdom : InDom R τ ξ) : RelMin1 R τ (kappaRel R τ ξ) := by
  induction ξ using Ordinal.limitRecOn with
  | zero => rw [kappaRel_zero]; exact relMin1_self hR τ
  | add_one η ih =>
    by_cases hη0 : η = 0
    · subst hη0; rw [zero_add, kappaRel_one]; exact relMin1_succ hR τ
    · rw [kappaRel_succ_of_pos R τ hη0]
      have ⟨hdomη, hbη⟩ := (inDom_succ_iff hη0).mp hdom
      exact relMin1_lh1_add_one hR (ih hdomη) hbη
  | limit ξ hlim ih =>
    rw [kappaRel_limit R τ hlim]
    haveI : Small.{0} (Iio ξ) := small_Iio ξ
    have hbdd : BddAbove ((kappaRel R τ) '' Iio ξ) := Ordinal.bddAbove_of_small
    exact relMin1_sSup hR
      ⟨kappaRel R τ 0, 0, pos_iff_ne_zero.mpr hlim.ne_bot, rfl⟩
      hbdd
      (by rintro _ ⟨η, hη, rfl⟩; exact ih η hη (inDom_mono hdom (le_of_lt hη)))

theorem existsUnique_kappaRel_of_relMin1 (hR : presents (· ≤ 1) true R) {τ α : Ordinal.{0}}
    (hmin : RelMin1 R τ α) : ∃! ξ, InDom R τ ξ ∧ kappaRel R τ ξ = α := by
  have hnorm := kappaRel_isNormal hR τ
  have hle0 : kappaRel R τ 0 ≤ α := by rw [kappaRel_zero]; exact hmin.1
  have hex_gt : ∃ ξ, α < kappaRel R τ ξ :=
    ⟨α + 1, lt_of_lt_of_le (lt_add_one α) (hnorm.strictMono.id_le _)⟩
  let S := {ξ : Ordinal.{0} | kappaRel R τ ξ ≤ α}
  have hS_ne : S.Nonempty := ⟨0, hle0⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨ξ₀, hξ₀⟩ := hex_gt
    exact ⟨ξ₀, fun ξ hξ => hnorm.strictMono.le_iff_le.mp (hξ.trans hξ₀.le)⟩
  let ξ := sSup S
  have hξ_le : kappaRel R τ ξ ≤ α := by
    have hmem_le : ∀ x ∈ S, kappaRel R τ x ≤ α := fun _ hx => hx
    have hmain : ∀ z, z = sSup S → kappaRel R τ z ≤ α := by
      intro z hz
      induction z using Ordinal.limitRecOn with
      | zero => exact hle0
      | add_one η _ =>
        obtain ⟨ζ, hζS, hηζ⟩ := exists_lt_of_lt_csSup hS_ne (hz ▸ lt_add_one η)
        exact (hnorm.monotone (Order.add_one_le_of_lt hηζ)).trans (hmem_le ζ hζS)
      | limit l hlim _ =>
        rw [kappaRel_limit R τ hlim]
        apply csSup_le
          (⟨kappaRel R τ 0, 0, pos_iff_ne_zero.mpr hlim.ne_bot, rfl⟩ : ((kappaRel R τ) '' Iio l).Nonempty)
        rintro _ ⟨η, hη, rfl⟩
        obtain ⟨ζ, hζS, hηζ⟩ := exists_lt_of_lt_csSup hS_ne (hz ▸ hη)
        exact (hnorm.strictMono hηζ).le.trans (hmem_le ζ hζS)
    exact hmain ξ rfl
  have hdom : InDom R τ ξ := by
    intro η hη hη0
    by_contra hnb
    have hu : unboundedRowOne R (kappaRel R τ η) :=
      not_not.mp ((boundedReach_iff_not_unbounded hR _).not.mp hnb)
    have hτη : τ < kappaRel R τ η := by
      have h0 := hnorm.strictMono (pos_iff_ne_zero.mpr hη0)
      rwa [kappaRel_zero] at h0
    have hηα : kappaRel R τ η < α := lt_of_lt_of_le (hnorm.strictMono hη) hξ_le
    exact not_le_of_gt hτη (hmin.2 _ (hu α hηα.le) hηα.ne)
  have hξ_eq : kappaRel R τ ξ = α := by
    apply le_antisymm hξ_le
    by_contra hlt
    have hlt' : kappaRel R τ ξ < α := lt_of_not_ge hlt
    have hαlt : α < kappaRel R τ (ξ + 1) := by
      by_contra hge
      have hge' : kappaRel R τ (ξ + 1) ≤ α := le_of_not_gt hge
      exact not_lt_of_ge (le_csSup hS_bdd (show ξ + 1 ∈ S from hge')) (lt_add_one ξ)
    by_cases hξ0 : ξ = 0
    · rw [hξ0, kappaRel_zero] at hlt'
      rw [hξ0, zero_add, kappaRel_one] at hαlt
      exact not_le_of_gt hαlt (Order.add_one_le_of_lt hlt')
    · have hτξ : τ < kappaRel R τ ξ := by
        have h0 := hnorm.strictMono (pos_iff_ne_zero.mpr hξ0)
        rwa [kappaRel_zero] at h0
      by_cases hb : BoundedReach (R 1) (kappaRel R τ ξ)
      · rw [kappaRel_succ_of_pos R τ hξ0] at hαlt
        have hαle : α ≤ lh1 R (kappaRel R τ ξ) := Order.lt_add_one_iff.mp hαlt
        exact not_relMin1_between hR hτξ hb hlt' hαle hmin
      · have hu : unboundedRowOne R (kappaRel R τ ξ) :=
          not_not.mp ((boundedReach_iff_not_unbounded hR _).not.mp hb)
        exact not_le_of_gt hτξ (hmin.2 _ (hu α hlt'.le) hlt'.ne)
  refine ⟨ξ, ⟨hdom, hξ_eq⟩, ?_⟩
  rintro ξ' ⟨_, hξ'⟩
  exact hnorm.strictMono.injective (hξ'.trans hξ_eq.symm)

/-- Semantic connectivity length `λ_α` (Wilken 2007, §3): the unique ordinal `ζ` such that
`κ^α_{ζ + 1} = lh(α) + 1` when `BoundedReach (R 1) α`, and `0` otherwise. -/
noncomputable def lambdaSem (R : Rows) (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ ζ, InDom R α (ζ + 1) ∧ kappaRel R α (ζ + 1) = lh1 R α + 1
  then Classical.choose h else 0

theorem lambdaSem_spec (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    InDom R α (lambdaSem R α + 1) ∧ kappaRel R α (lambdaSem R α + 1) = lh1 R α + 1 := by
  have hmin : RelMin1 R α (lh1 R α + 1) := relMin1_lh1_add_one hR (relMin1_self hR α) hb
  obtain ⟨ξ, ⟨hdom, hξ⟩, _⟩ := existsUnique_kappaRel_of_relMin1 hR hmin
  have hsucc : ∃ ζ, ζ + 1 = ξ := by
    induction ξ using Ordinal.limitRecOn with
    | zero =>
      rw [kappaRel_zero] at hξ
      exact absurd (lt_of_le_of_lt (le_lh1 hR α) (lt_add_one _)) (by rw [← hξ]; exact lt_irrefl _)
    | add_one ζ _ => exact ⟨ζ, rfl⟩
    | limit l hlim _ =>
      have hnorm := kappaRel_isNormal hR α
      have hlim' : IsSuccLimit (kappaRel R α l) := hnorm.map_isSuccLimit hlim
      rw [hξ] at hlim'
      exact absurd (hlim'.succ_lt (lt_add_one (lh1 R α)))
        (by rw [Order.succ_eq_add_one]; exact lt_irrefl _)
  obtain ⟨ζ, hζ⟩ := hsucc
  have hex : ∃ ζ', InDom R α (ζ' + 1) ∧ kappaRel R α (ζ' + 1) = lh1 R α + 1 :=
    ⟨ζ, hζ ▸ hdom, hζ ▸ hξ⟩
  simpa [lambdaSem, hex] using Classical.choose_spec hex

theorem lambdaSem_eq_of_kappaRel (hR : presents (· ≤ 1) true R) {α ζ : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) (hκ : kappaRel R α (ζ + 1) = lh1 R α + 1) :
    lambdaSem R α = ζ := by
  have hspec := lambdaSem_spec hR hb
  have hinj := (kappaRel_strictMono hR α).injective (hspec.2.trans hκ.symm)
  exact Order.succ_eq_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hinj)

theorem lambdaSem_eq_zero_iff (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) : lambdaSem R α = 0 ↔ lh1 R α = α := by
  constructor
  · intro h0
    have h := (lambdaSem_spec hR hb).2
    rw [h0, zero_add, kappaRel_one] at h
    exact (Order.succ_eq_succ_iff.mp (by simpa [Order.succ_eq_add_one] using h)).symm
  · intro heq
    apply lambdaSem_eq_of_kappaRel hR hb
    rw [zero_add, kappaRel_one, heq]

theorem lh1_eq_lh1_kappaRel_lambdaSem (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) (hne : lambdaSem R α ≠ 0) :
    lh1 R α = lh1 R (kappaRel R α (lambdaSem R α)) := by
  have h := (lambdaSem_spec hR hb).2
  rw [kappaRel_succ_of_pos R α hne] at h
  exact (Order.succ_eq_succ_iff.mp (by simpa [Order.succ_eq_add_one] using h)).symm

end Section3

/-! ## Section 2: Height `ht`, Base-Change Invariance, Strict Decrease, and Cofinal Witnesses

We define the `T_τ`-height `ht Ω x` via `nest Ω (n + 1) 0` (= `thetaSup Ω (n + 1) 0`),
prove that `BT` preserves `nest` (hence `ht`) and `IT` shifts `nest Ω (n+1) (m+1)` to
`nest A n m` (hence `ht A (lambdaOp Ω A x) < ht Ω x` for every epsilon number `x ∈ T_τ ∩ (τ, τ^∞)`),
and establish both Wilken (2007a) Lemma 8.1 (cofinal approximation) and the `infOp`-step witness. -/

section HeightAndCofinal

variable {Ω G A B : ℕ → Ordinal.{0}}

theorem nest_lt_thetaLimSup (L : Ladder Ω) {n m : ℕ} (hmn : m ≤ n) :
    nest Ω n m < thetaLimSup Ω m := by
  have hle : nest Ω n m ≤ thetaSup Ω (n + 1) m := by
    rw [thetaSup_eq_nest L (by omega : m < n + 1)]
    rcases hmn.lt_or_eq with hlt | rfl
    · rw [← thetaSup_eq_nest L hlt, ← thetaSup_eq_nest L (by omega : m < n + 1)]
      exact thetaSup_mono L hlt (by omega)
    · rw [nest, if_neg (lt_irrefl m), thetaLim_zero L, ← thetaSup_eq_nest L (by omega : m < m + 1)]
      exact (Omega_lt_thetaSup_top L m).le
  have hlt : thetaSup Ω (n + 1) m < thetaSup Ω (n + 2) m := by
    have h1 := thetaSup_eq_nest L (by omega : m < n + 1)
    have h2 := thetaSup_eq_nest L (by omega : m < n + 2)
    -- `thetaSup Ω (n+1) m = bigTheta Ω (n+2) 1 m < thetaSup Ω (n+2) m`
    rw [h1, nest_eq L (by omega : m ≤ n + 1)]
    exact lt_thetaSup L (by omega : m < n + 2) 1
  refine (hle.trans_lt hlt).trans_le ?_
  have : thetaSup Ω (n + 2) m = thetaSup Ω ((n + 1 - m) + m + 1) m := by
    congr 1; omega
  rw [this]
  exact Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + m + 1) m) (n + 1 - m)

theorem nest_mono (L : Ladder Ω) {m n₁ n₂ : ℕ} (hm : m < n₁) (h : n₁ ≤ n₂) :
    nest Ω n₁ m ≤ nest Ω n₂ m := by
  rw [← thetaSup_eq_nest L hm, ← thetaSup_eq_nest L (hm.trans_le h)]
  exact thetaSup_mono L hm h

theorem zero_lt_thetaLimSup (L : Ladder Ω) (k : ℕ) : (0 : Ordinal.{0}) < thetaLimSup Ω k := by
  refine (L.pos k).trans_le ((Omega_lt_thetaSup_top L k).le.trans ?_)
  simpa [thetaLimSup] using Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + k + 1) k) 0

theorem nest_of_lt {n m : ℕ} (h : m < n) :
    nest Ω n m = thetaLim Ω m (nest Ω n (m + 1)) := by
  rw [nest, if_pos h]

theorem nest_of_ge {n m : ℕ} (h : n ≤ m) :
    nest Ω n m = thetaLim Ω m 0 := by
  rw [nest, if_neg (not_lt.mpr h)]

theorem BT_nest (L : Ladder Ω) (K : Ladder G) {n m : ℕ} (hmn : m ≤ n) :
    ∃ k, BT Ω G k (nest Ω n m) (nest G n m) := by
  suffices H : ∀ d m, m + d = n → ∃ k, BT Ω G k (nest Ω n m) (nest G n m) from
    H (n - m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hmd
    have hmeq : m = n := by omega
    subst hmeq
    rw [nest_of_ge le_rfl, nest_of_ge le_rfl]
    exact ⟨1, BT.theta (zero_lt_thetaLimSup L (m + 1)) (BT.zero L K)⟩
  | succ d ih =>
    intro m hmd
    rw [nest_of_lt (by omega : m < n), nest_of_lt (by omega : m < n)]
    obtain ⟨k, hk⟩ := ih (m + 1) (by omega)
    exact ⟨k + 1, BT.theta (nest_lt_thetaLimSup L (by omega : m + 1 ≤ n)) hk⟩

theorem IT_nest (L : Ladder Ω) (M : Ladder A) {n m : ℕ} (hmn : m ≤ n) :
    ∃ k, IT Ω A k (nest Ω (n + 1) (m + 1)) (nest A n m) := by
  suffices H : ∀ d m, m + d = n → ∃ k, IT Ω A k (nest Ω (n + 1) (m + 1)) (nest A n m) from
    H (n - m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hmd
    have hmeq : m = n := by omega
    subst hmeq
    rw [nest_of_ge le_rfl, nest_of_ge le_rfl]
    exact ⟨1, IT.theta (zero_lt_thetaLimSup L (m + 2)) (IT.zero M)⟩
  | succ d ih =>
    intro m hmd
    rw [nest_of_lt (by omega : m + 1 < n + 1), nest_of_lt (by omega : m < n)]
    obtain ⟨k, hk⟩ := ih (m + 1) (by omega)
    exact ⟨k + 1, IT.theta (nest_lt_thetaLimSup L (by omega : m + 2 ≤ n + 1)) hk⟩

theorem starLim_nest_eq_zero (L : Ladder Ω) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    starLim Ω 0 (nest Ω n m) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k, hk⟩ := IT_nest L L (n := n') (m := m') (by omega)
  have htr : TRestr Ω (Ω 0) (nest Ω (n' + 1) (m' + 1)) := IT.tsub L L (Omega_zero_lt_oneInf L) hk
  rcases starLim_mem L (TLim_mono L htr.1 1 (Nat.zero_le 1)) with h0 | hmem
  · exact h0
  · exact absurd htr.2 (not_lt_of_ge hmem.2.2.1)

/-- `T_τ`-height of `x < oneInf Ω`: the least `n : ℕ` with `x < nest Ω (n + 1) 0`. -/
noncomputable def ht (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ :=
  sInf {n : ℕ | x < nest Ω (n + 1) 0}

theorem exists_lt_nest_of_lt_oneInf (L : Ladder Ω) {x : Ordinal.{0}} (hx : x < oneInf Ω) :
    ∃ n : ℕ, x < nest Ω (n + 1) 0 := by
  rw [oneInf_eq_iSup_nest L] at hx
  exact Ordinal.lt_iSup_iff.1 hx

theorem lt_nest_ht_succ (L : Ladder Ω) {x : Ordinal.{0}} (hx : x < oneInf Ω) :
    x < nest Ω (ht Ω x + 1) 0 :=
  Nat.sInf_mem (exists_lt_nest_of_lt_oneInf L hx)

theorem ht_le_iff (L : Ladder Ω) {x : Ordinal.{0}} (hx : x < oneInf Ω) {n : ℕ} :
    ht Ω x ≤ n ↔ x < nest Ω (n + 1) 0 := by
  constructor
  · intro hle
    exact (lt_nest_ht_succ L hx).trans_le (nest_mono L (Nat.succ_pos _) (Nat.add_le_add_right hle 1))
  · intro hlt
    exact Nat.sInf_le hlt

theorem lt_oneInf_of_lt_nest (L : Ladder Ω) {x : Ordinal.{0}} {n : ℕ}
    (hx : x < nest Ω (n + 1) 0) : x < oneInf Ω := by
  rw [oneInf_eq_iSup_nest L]
  exact hx.trans_le (Ordinal.le_iSup (fun d : ℕ => nest Ω (d + 1) 0) n)

theorem ht_baseT (L : Ladder Ω) (K : Ladder G) {k : ℕ} {x y : Ordinal.{0}}
    (h : BT Ω G k x y) (hx : x < oneInf Ω) :
    y < oneInf G ∧ ht G y = ht Ω x := by
  have hset : {n : ℕ | y < nest G (n + 1) 0} = {n : ℕ | x < nest Ω (n + 1) 0} := by
    ext n
    obtain ⟨k', hk'⟩ := BT_nest L K (Nat.zero_le (n + 1))
    exact (BT.lt_iff L K h hk').symm
  obtain ⟨n, hn⟩ := exists_lt_nest_of_lt_oneInf L hx
  have hy : y < oneInf G := by
    refine lt_oneInf_of_lt_nest K (n := n) ?_
    change n ∈ {n : ℕ | y < nest G (n + 1) 0}
    rw [hset]; exact hn
  exact ⟨hy, by unfold ht; rw [hset]⟩

theorem isTheta0_lt_oneInf (L : Ladder Ω) {x : Ordinal.{0}} (h : IsTheta0 Ω x) :
    x < oneInf Ω :=
  (TLim_zero_iff_lt_oneInf L h.2.2.2).mp h.1

theorem collapse_cofRank (L : Ladder Ω) (M : Ladder A) {x : Ordinal.{0}}
    (e : A 0 = x) (h : IsTheta0 Ω x) :
    ∃ n, IT Ω A n (cofRank Ω x) (lambdaOp Ω A x) := by
  subst x
  have b := isTheta0_lt_oneInf L h
  have z := (zetaDeg_le_argE _).trans_lt (argE_lt_self L h)
  unfold lambdaOp cofRank
  split
  · obtain ⟨_, _, t⟩ := IT.total L M b h.2.2.1 (argD_mem_TRestr L h)
    rw [iotaT_eq L M b t]
    exact IT.add_dom L M b _ t (.par z)
  · rename_i d
    rw [not_ne_iff.mp d, zero_add]
    exact ⟨_, .par z⟩

theorem ht_pos_of_argD_ne_zero (L : Ladder Ω) {x : Ordinal.{0}}
    (h : IsTheta0 Ω x) (hd : argD Ω x ≠ 0) : 0 < ht Ω x := by
  by_contra h0
  have heq : ht Ω x = 0 := Nat.eq_zero_of_not_pos h0
  have hlt : x < nest Ω 1 0 := by
    have := lt_nest_ht_succ L (isTheta0_lt_oneInf L h)
    rwa [heq] at this
  have hnest1 : nest Ω 1 0 = thetaLim Ω 0 (Ω 1) := by
    rw [nest, if_pos (by decide : 0 < 1), nest, if_neg (lt_irrefl 1), thetaLim_zero L]
  rw [hnest1] at hlt
  have hΩ1 : Ω 1 ≤ arg0 Ω x := by
    have hdvd : Ω 1 ∣ argD Ω x := lvl_dvd 0 _
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      by_contra hq0
      have : q = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hq0)
      rw [this, mul_zero] at hq
      exact hd hq
    have h1 : Ω 1 ≤ argD Ω x := by
      rw [hq]
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr hqpos) (Ω 1)
    exact h1.trans (by rw [← argD_add_argE x]; exact le_self_add)
  have hle : thetaLim Ω 0 (Ω 1) ≤ x := by
    rw [← (IsTheta0.spec L h).2.2]
    rcases hΩ1.lt_or_eq with hlt1 | heq1
    · refine (thetaLim_lt_of_lt (m := 0) L ?_ (IsTheta0.spec L h).1 hlt1 ?_).le
      · rw [← thetaLim_zero L 1, ← nest_of_ge (Ω := Ω) (n := 1) (m := 1) le_rfl]
        exact nest_lt_thetaLimSup L (n := 1) (m := 1) le_rfl
      · have hs : starLim Ω 0 (Ω 1) = 0 := by
          rw [← thetaLim_zero L 1, ← nest_of_ge (Ω := Ω) (n := 1) (m := 1) le_rfl]
          exact starLim_nest_eq_zero L le_rfl le_rfl
        rw [hs]
        exact thetaLim_pos L 0 _
    · rw [heq1]
  exact not_lt_of_ge hle hlt

theorem ht_lambdaOp_lt (L : Ladder Ω) (M : Ladder A) {x : Ordinal.{0}}
    (e : A 0 = x) (h : IsTheta0 Ω x) (hd : argD Ω x ≠ 0) :
    lambdaOp Ω A x < oneInf A ∧ ht A (lambdaOp Ω A x) < ht Ω x := by
  have hpos := ht_pos_of_argD_ne_zero L h hd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hx : x < nest Ω (n + 2) 0 := by
    have := lt_nest_ht_succ L (isTheta0_lt_oneInf L h)
    rwa [hn] at this
  have hnest : nest Ω (n + 2) 0 = thetaLim Ω 0 (nest Ω (n + 2) 1) :=
    nest_of_lt (by omega : 0 < n + 2)
  rw [hnest, ← (IsTheta0.spec L h).2.2] at hx
  have hdom_nest : nest Ω (n + 2) 1 < thetaLimSup Ω 1 :=
    nest_lt_thetaLimSup L (by omega : 1 ≤ n + 2)
  have harg_lt : arg0 Ω x < nest Ω (n + 2) 1 := by
    by_contra hge
    have hle := not_lt.mp hge
    rcases hle.lt_or_eq with hlt | heq
    · have hst : starLim Ω 0 (nest Ω (n + 2) 1) < x := by
        rw [starLim_nest_eq_zero L le_rfl (by omega : 1 ≤ n + 2)]
        exact (L.pos 0).trans_le h.2.2.1
      rw [← (IsTheta0.spec L h).2.2] at hst
      exact not_lt_of_ge (thetaLim_lt_of_lt (m := 0) L hdom_nest (IsTheta0.spec L h).1 hlt hst).le hx
    · rw [heq] at hx; exact lt_irrefl _ hx
  have hargD_lt : argD Ω x < nest Ω (n + 2) 1 :=
    (by rw [← argD_add_argE x]; exact le_self_add : argD Ω x ≤ arg0 Ω x).trans_lt harg_lt
  have hzeta_lt : zetaDeg Ω x < nest Ω (n + 2) 1 := by
    have hz1 : zetaDeg Ω x < Ω 1 :=
      (zetaDeg_le_argE _).trans_lt (mod_lt _ (L.pos 1).ne')
    have hΩ1 : Ω 1 ≤ nest Ω (n + 2) 1 := by
      rw [nest, if_pos (by omega : 1 < n + 2)]
      exact Omega_le_thetaLim L 1 _
    exact hz1.trans_le hΩ1
  have hprinc : IsPrincipal (· + ·) (nest Ω (n + 2) 1) := by
    rw [nest, if_pos (by omega : 1 < n + 2)]
    exact thetaLim_principal L 1 _
  have hcof_lt : cofRank Ω x < nest Ω (n + 2) 1 := hprinc hargD_lt hzeta_lt
  obtain ⟨k1, hk1⟩ := collapse_cofRank L M e h
  obtain ⟨k2, hk2⟩ := IT_nest L M (n := n + 1) (m := 0) (Nat.zero_le _)
  have hlam_lt : lambdaOp Ω A x < nest A (n + 1) 0 :=
    (IT.lt_iff L M (e ▸ isTheta0_lt_oneInf L h) hk1 hk2).mp hcof_lt
  have hlam_inf : lambdaOp Ω A x < oneInf A := lt_oneInf_of_lt_nest M hlam_lt
  have hht_le : ht A (lambdaOp Ω A x) ≤ n := (ht_le_iff M hlam_inf).mpr hlam_lt
  exact ⟨hlam_inf, by omega⟩

theorem dvd_of_principal_of_le {a b : Ordinal.{0}} (hb : IsPrincipal (· + ·) b)
    (ha : 0 < a) (hab : a ≤ b) : a ∣ b := by
  rw [Ordinal.dvd_iff_mod_eq_zero]
  by_contra hne
  have hpos : 0 < b % a := pos_iff_ne_zero.mpr hne
  have hlt1 : b % a < b := (Ordinal.mod_lt b ha.ne').trans_le hab
  have hdiv := Ordinal.div_add_mod b a
  have hlt2 : a * (b / a) < b := by
    calc a * (b / a) < a * (b / a) + b % a := lt_add_of_pos_right _ hpos
      _ = b := hdiv
  exact not_lt_of_ge hdiv.ge (hb hlt2 hlt1)

/-- For every `n : ℕ` and `p < oneInf Ω`, there is an epsilon ordinal `α ∈ (p, oneInf Ω)`
with `IsTheta0 Ω α`, `argD Ω α ≠ 0`, and `nest A (n + 1) 0 ≤ lambdaOp Ω A α` for any ladder
`M : Ladder A` with `A 0 = α`. Used in the InfOp Step of Corollary 5.10. -/
theorem infOp_step_witness (L : Ladder Ω) (n : ℕ) {p : Ordinal.{0}} (hp : p < oneInf Ω) :
    ∃ α, p < α ∧ α < oneInf Ω ∧ IsTheta0 Ω α ∧ argD Ω α ≠ 0 ∧
      ∀ {A : ℕ → Ordinal.{0}}, Ladder A → A 0 = α →
        nest A (n + 1) 0 ≤ lambdaOp Ω A α := by
  have hp1_lt_inf : p + 1 < oneInf Ω := by
    obtain ⟨k, hk⟩ := exists_lt_nest_of_lt_oneInf L hp
    have hpr : IsPrincipal (· + ·) (nest Ω (k + 1) 0) := by
      rw [nest_of_lt (Nat.succ_pos k)]
      exact thetaLim_principal L 0 _
    have h1lt : (1 : Ordinal.{0}) < nest Ω (k + 1) 0 := by
      rw [nest_of_lt (Nat.succ_pos k)]
      have hge : Ω 0 ≤ thetaLim Ω 0 (nest Ω (k + 1) 1) := Omega_le_thetaLim L 0 _
      have hΩ1_le_nest : Ω 1 ≤ nest Ω (k + 1) 1 := by
        by_cases h1 : 1 < k + 1
        · rw [nest_of_lt h1]; exact Omega_le_thetaLim L 1 _
        · rw [nest_of_ge (by omega)]; exact Omega_le_thetaLim L 1 _
      have hne : Ω 0 ≠ thetaLim Ω 0 (nest Ω (k + 1) 1) := by
        have hst0 : starLim Ω 0 0 ≤ 0 :=
          starLim_le_self (m := 0) L (TLim.lowΩ (L.pos 1)) (L.pos 1)
        have := thetaLim_lt_of_lt (m := 0) L (zero_lt_thetaLimSup L 1)
          (nest_lt_thetaLimSup L (by omega : 1 ≤ k + 1))
          ((L.pos 1).trans_le hΩ1_le_nest)
          (hst0.trans_lt (thetaLim_pos L 0 _))
        rw [thetaLim_zero L] at this
        exact this.ne
      exact (Order.one_le_iff_pos.mpr (L.pos 0)).trans_lt (lt_of_le_of_ne hge hne)
    exact lt_oneInf_of_lt_nest L (hpr hk h1lt)
  have hp1 : p + 1 < Ω 1 := hp1_lt_inf.trans (oneInf_lt L)
  set Δ := nest Ω (n + 2) 1
  have hΔ_princ : IsPrincipal (· + ·) Δ := by
    show IsPrincipal (· + ·) (nest Ω (n + 2) 1)
    rw [nest_of_lt (by omega : 1 < n + 2)]
    exact thetaLim_principal L 1 _
  have hΩ1_le : Ω 1 ≤ Δ := by
    show Ω 1 ≤ nest Ω (n + 2) 1
    rw [nest_of_lt (by omega : 1 < n + 2)]
    exact Omega_le_thetaLim L 1 _
  have hΔ_dvd : Ω 1 ∣ Δ := dvd_of_principal_of_le hΔ_princ (L.pos 1) hΩ1_le
  have hΔ_dom : Δ < thetaLimSup Ω 1 := nest_lt_thetaLimSup L (by omega : 1 ≤ n + 2)
  have hΔ_T1 : TLim Ω 1 Δ := ((dom0_iff L).1 hΔ_dom).1
  have hΔ_lt2 : Δ < Ω 2 := ((dom0_iff L).1 hΔ_dom).2
  have hγ_lt2 : Δ + (p + 1) < Ω 2 := L.principal 2 hΔ_lt2 (hp1.trans (L.lt_succ 1))
  have hγ_dom : Δ + (p + 1) < thetaLimSup Ω 1 := dom_add L hΔ_T1 hp1 hγ_lt2
  set α := thetaLim Ω 0 (Δ + (p + 1))
  have hα_lt : α < Ω 1 := thetaLim_lt L hγ_dom
  have hα_T0 : TLim Ω 0 α := (TLim_zero_iff_lt_oneInf L hα_lt).mpr
    (by
      -- `thetaLim Ω 0 γ < oneInf Ω`
      obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 (by rwa [thetaLimSup_eq_iSup_nest L] at hγ_dom)
      -- `γ < nest Ω (d+2) 1` and `starLim Ω 0 γ ≤ p + 1 < nest Ω (k+1) 0`
      obtain ⟨k, hk⟩ := exists_lt_nest_of_lt_oneInf L hp1_lt_inf
      set N := max (d + 2) (k + 1)
      have hγ_ltN : Δ + (p + 1) < nest Ω (N + 1) 1 :=
        hd.trans_le (nest_mono L (by omega : 1 < d + 2) (by omega : d + 2 ≤ N + 1))
      have hst : starLim Ω 0 (Δ + (p + 1)) < nest Ω (N + 1) 0 := by
        have h1 := starLim_add_low L hΔ_T1 hp1
        rw [starLim_nest_eq_zero L le_rfl (by omega : 1 ≤ n + 2)] at h1
        have h2 : max (0 : Ordinal.{0}) (p + 1) = p + 1 := max_eq_right zero_le
        rw [h2] at h1
        exact h1.trans_lt (hk.trans_le (nest_mono L (Nat.succ_pos k) (by omega : k + 1 ≤ N + 1)))
      have hltN : α < nest Ω (N + 1) 0 := by
        rw [nest_of_lt (by omega : 0 < N + 1)]
        exact thetaLim_lt_of_lt (m := 0) L hγ_dom (nest_lt_thetaLimSup L (by omega : 1 ≤ N + 1))
          hγ_ltN (by rwa [← nest_of_lt (by omega : 0 < N + 1)])
      exact lt_oneInf_of_lt_nest L hltN)
  have hα_theta : IsTheta0 Ω α :=
    ⟨hα_T0, thetaLim_principal L 0 _, Omega_le_thetaLim L 0 _, hα_lt⟩
  have harg0 : arg0 Ω α = Δ + (p + 1) := by
    have hsp := IsTheta0.spec L hα_theta
    exact (thetaLim_inj L hsp.1 hγ_dom hsp.2.2).2
  have hargD : argD Ω α = Δ := by
    unfold argD
    rw [harg0, (lvl_split0 L hΔ_dvd hp1).1]
  have hp_lt_α : p < α :=
    (lt_add_one p).trans (lt_thetaLim_add L hΔ_dvd hp1 hγ_dom)
  refine ⟨α, hp_lt_α, isTheta0_lt_oneInf L hα_theta, hα_theta, ?_, ?_⟩
  · rw [hargD]; exact ne_of_gt ((L.pos 1).trans_le hΩ1_le)
  · intro A M hA0
    obtain ⟨k1, hk1⟩ := IT_nest L M (n := n + 1) (m := 0) (Nat.zero_le _)
    obtain ⟨k2, hk2⟩ := collapse_cofRank L M hA0 hα_theta
    have hle_cof : Δ ≤ cofRank Ω α := by
      unfold cofRank; rw [hargD]; exact le_self_add
    exact (IT.le_iff L M (hA0 ▸ isTheta0_lt_oneInf L hα_theta) hk1 hk2).mp hle_cof

theorem supBelow_eq_thetaLim (L : Ladder Ω) {Δ η : Ordinal.{0}}
    (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) (hd : Δ + η < thetaLimSup Ω 1)
    (hlim : IsSuccLimit η) (hns : ¬ IsSupPt Ω Δ η) :
    supBelow Ω Δ η = thetaLim Ω 0 (Δ + η) := by
  have hle : supBelow Ω Δ η ≤ thetaLim Ω 0 (Δ + η) := by
    unfold supBelow
    rw [csSup_le_iff' (supBelow_bdd L hΔ hη hd)]
    rintro _ ⟨σ, hσ, rfl⟩
    exact (thetaLim_add_lt L hΔ hσ hη hd).le
  refine le_antisymm hle ?_
  obtain ⟨d, hd_lt⟩ := Ordinal.lt_iSup_iff.1 (by rwa [thetaLimSup] at hd)
  set n := d + 2
  have hdn : Δ + η < thetaSup Ω n 1 := by
    simpa [n, add_comm, add_left_comm, add_assoc] using hd_lt
  have hθ_eq : thetaLim Ω 0 (Δ + η) = theta Ω n 0 (Δ + η) :=
    thetaLim_eq L (by omega : 0 + 1 < n) hdn
  rw [hθ_eq]
  apply theta_le_of_candidate (by omega : 0 < n)
  have hη_pos : 0 < η := hlim.pos
  have h0_mem : thetaLim Ω 0 (Δ + 0) ≤ supBelow Ω Δ η :=
    le_csSup (supBelow_bdd L hΔ hη hd) ⟨0, hη_pos, rfl⟩
  have hsup_lt1 : supBelow Ω Δ η < Ω 1 := hle.trans_lt (thetaLim_lt L hd)
  refine ⟨hsup_lt1, ?_, ?_⟩
  · intro x hx hx1
    have hlim_arg : IsSuccLimit (Δ + η) := by
      refine (Order.isSuccLimit_iff _).2 ⟨not_isMin_of_lt (lt_of_le_of_lt zero_le (lt_add_of_pos_right Δ hη_pos)), ?_⟩
      intro y hcov
      have hy : y < Δ + η := hcov.lt
      have hy' : y + 1 < Δ + η := by
        rcases lt_or_ge y Δ with hlt | hge
        · have h1lt : (1 : Ordinal.{0}) < η := by
            simpa [Order.succ_eq_add_one] using hlim.succ_lt hη_pos
          exact (add_le_add hlt.le le_rfl).trans_lt ((add_lt_add_iff_left Δ).2 h1lt)
        · have hsub : y - Δ < η := (add_lt_add_iff_left Δ).1 (by rwa [Ordinal.add_sub_cancel_of_le hge])
          have hsub1 : (y - Δ) + 1 < η := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hsub
          calc y + 1 = Δ + (y - Δ) + 1 := by rw [Ordinal.add_sub_cancel_of_le hge]
            _ = Δ + ((y - Δ) + 1) := add_assoc _ _ _
            _ < Δ + η := (add_lt_add_iff_left Δ).2 hsub1
      exact not_lt_of_ge (hcov.le_of_lt hy') (lt_add_one y)
    obtain ⟨α', hα', hx'⟩ := Hull.exists_lt_of_isSuccLimit_alpha hlim_arg hx
    have hσ1 : ∃ σ₁ < η, α' ≤ Δ + σ₁ := by
      rcases lt_or_ge α' Δ with hlt | hge
      · exact ⟨0, hη_pos, by rw [add_zero]; exact hlt.le⟩
      · refine ⟨α' - Δ, ?_, by rw [Ordinal.add_sub_cancel_of_le hge]⟩
        exact (add_lt_add_iff_left Δ).1 (by rwa [Ordinal.add_sub_cancel_of_le hge])
    obtain ⟨σ₁, hσ₁, hα'le⟩ := hσ1
    have hx1' : C Ω n 0 (Δ + σ₁) (supBelow Ω Δ η) x := Hull.mono hα'le le_rfl hx'
    have hlim_sup : IsSuccLimit (supBelow Ω Δ η) := by
      refine (Order.isSuccLimit_iff _).2 ⟨not_isMin_of_lt ((L.pos 0).trans_le ((Omega_le_thetaLim L 0 _).trans h0_mem)), ?_⟩
      intro y hcov
      have hy : y < supBelow Ω Δ η := hcov.lt
      rw [supBelow, lt_csSup_iff (supBelow_bdd L hΔ hη hd) ⟨_, ⟨0, hη_pos, rfl⟩⟩] at hy
      obtain ⟨_, ⟨σ, hσ, rfl⟩, hyσ⟩ := hy
      have hσ1' : σ + 1 < η := by
        simpa [Order.succ_eq_add_one] using hlim.succ_lt hσ
      have hlt_step : thetaLim Ω 0 (Δ + σ) < thetaLim Ω 0 (Δ + (σ + 1)) :=
        thetaLim_add_lt L hΔ (lt_add_one σ) (hσ1'.trans hη) (dom0_le L hΔ hη hd hσ1'.le)
      have h1lt : (1 : Ordinal.{0}) < thetaLim Ω 0 (Δ + (σ + 1)) :=
        (Order.one_le_iff_pos.mpr (L.pos 0)).trans_lt
          ((Omega_le_thetaLim L 0 _).trans_lt hlt_step)
      have hsucc_lt : y + 1 < thetaLim Ω 0 (Δ + (σ + 1)) :=
        (add_le_add hyσ.le le_rfl).trans_lt (thetaLim_principal L 0 _ hlt_step h1lt)
      have hle' : thetaLim Ω 0 (Δ + (σ + 1)) ≤ supBelow Ω Δ η :=
        le_csSup (supBelow_bdd L hΔ hη hd) ⟨σ + 1, hσ1', rfl⟩
      exact not_lt_of_ge (hcov.le_of_lt (hsucc_lt.trans_le hle')) (lt_add_one y)
    obtain ⟨β', hβ', hx''⟩ := Hull.exists_lt_of_isSuccLimit_beta hlim_sup hx1'
    rw [supBelow, lt_csSup_iff (supBelow_bdd L hΔ hη hd) ⟨_, ⟨0, hη_pos, rfl⟩⟩] at hβ'
    obtain ⟨_, ⟨σ₂, hσ₂, rfl⟩, hβ'lt⟩ := hβ'
    set σ := max σ₁ σ₂
    have hσ_lt : σ < η := max_lt hσ₁ hσ₂
    have hσ_eq : thetaLim Ω 0 (Δ + σ) = theta Ω n 0 (Δ + σ) :=
      thetaLim_eq L (by omega : 0 + 1 < n) (((add_lt_add_iff_left Δ).2 hσ_lt).trans hdn)
    have hθσ_lt : theta Ω n 0 (Δ + σ) < Ω 1 := by
      rw [← hσ_eq]; exact thetaLim_lt L (dom0_le L hΔ hη hd hσ_lt.le)
    have hβ_le : β' ≤ theta Ω n 0 (Δ + σ) := by
      rw [← hσ_eq]
      exact hβ'lt.le.trans (thetaLim_add_le L hΔ (le_max_right σ₁ σ₂) (hσ_lt.trans hη)
        (dom0_le L hΔ hη hd hσ_lt.le))
    have hx_in : C Ω n 0 (Δ + σ) (theta Ω n 0 (Δ + σ)) x :=
      Hull.mono ((add_le_add_iff_left Δ).2 (le_max_left σ₁ σ₂)) hβ_le hx''
    have hx_lt : x < theta Ω n 0 (Δ + σ) := (lt_theta_iff (by omega : 0 < n) hθσ_lt).2 ⟨hx_in, hx1⟩
    rw [← hσ_eq] at hx_lt
    exact hx_lt.trans_le (le_csSup (supBelow_bdd L hΔ hη hd) ⟨σ, hσ_lt, rfl⟩)
  · have hΔ_eq : thetaLim Ω 0 (Δ + 0) = theta Ω n 0 (Δ + 0) :=
      thetaLim_eq L (by omega : 0 + 1 < n) (((add_lt_add_iff_left Δ).2 hη_pos).trans hdn)
    have hθ0_lt : theta Ω n 0 (Δ + 0) < Ω 1 := by
      rw [← hΔ_eq]; exact thetaLim_lt L (dom0_le L hΔ hη hd zero_le)
    have hΔ_in : C Ω n 0 (Δ + η) (supBelow Ω Δ η) Δ := by
      have h0 : C Ω n 0 (Δ + 0) (theta Ω n 0 (Δ + 0)) (Δ + 0) :=
        self_mem (by omega : 0 < n) hθ0_lt
      rw [add_zero] at h0 hΔ_eq h0_mem
      exact Hull.mono le_self_add (hΔ_eq ▸ h0_mem) h0
    have hη_in : C Ω n 0 (Δ + η) (supBelow Ω Δ η) η :=
      Hull.lowβ ((lt_supBelow_iff L hΔ hη hd).2 hns)
    exact Hull.add hΔ_in hη_in

end HeightAndCofinal

end LogicUnity.CrossRepo.RnWilken2007SkolemHull

#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.rowOne_iff_le_lh1
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.kappaRel_isNormal
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.existsUnique_kappaRel_of_relMin1
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.lambdaSem_spec
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.lh1_eq_lh1_kappaRel_lambdaSem
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.BT_nest
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.IT_nest
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.ht_baseT
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.ht_lambdaOp_lt
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.infOp_step_witness
#print axioms LogicUnity.CrossRepo.RnWilken2007SkolemHull.supBelow_eq_thetaLim
