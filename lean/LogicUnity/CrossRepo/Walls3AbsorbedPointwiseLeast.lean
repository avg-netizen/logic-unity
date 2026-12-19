import LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection
import LogicUnity.CrossRepo.Walls3PointwiseLeastIso
import R1Calculator.Correctness

/-!
# Walls3AbsorbedPointwiseLeast: Absorbed Pointwise-Least Covering = Isomorphism Bridge &
# Unconditional `[0, δ * ω)` Reflection for `WALLS3`

Target: `ROADMAP.md` Queue `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Synthesizes `Walls3AbsorptionIsoReflection` (`A-R1609`) and `Walls3PointwiseLeastIso` (`A-R1609`)
to produce the sharpest localized pointwise-least covering-to-`HardWallConverseN` bridge:

1. **Absorbed Pointwise-Least Covering = Isomorphism Bridge (`1 ≤ n`, specialized to `n = 3`):**
   - `AbsorbedPointwiseLeastCovIsIsoOn rows n δ b`: every finite `Y ⊆ [δ * ω, b)` admits an
     isomorphic pointwise-least `R_n`-covering (dropping `[δ, δ * ω)` entirely).
   - `AbsorbedPointwiseLeastCovIsIsoAtLimitsN n`: at additively principal positive limits `δ` of
     canonical order-`n` values below `coreBoundN n`, `CoverReflects δ b` implies
     `AbsorbedPointwiseLeastCovIsIsoOn δ b`.
   - `absorbedIsoReflects_of_coverReflects_and_pointwiseLeast`: combines `CoverReflects` and
     `AbsorbedPointwiseLeastCovIsIsoOn` directly to yield `AbsorbedIsoReflects`.
   - `hardWallConverseN_of_absorbedPointwiseLeastCovIsIsoAtLimitsN` &
     `walls3_of_absorbedPointwiseLeastCovIsIsoAtLimits_three`: strictly weakens
     `Walls3PointwiseLeastIso.hardWallConverseN_of_pointwiseLeastCovIsIsoAtPrincipalLimitsN`.
   - `absorbedPointwiseLeastCovIsIsoAtLimitsN_two`: unconditional verification at `n = 2`.

2. **Unconditional `[0, δ * ω)` Reflection & Interval Structure at `IsLeastNonPosWall` (`1 ≤ n`):**
   - `isoReflectsBelow_of_subset_lt_sup_mul_omega`: every finite `Y ⊆ [0, δ * ω)` unconditionally
     satisfies `IsoReflectsBelow rows n δ Y`.
   - `leastNonPosWall_no_hardWall_in_absorbed_band`: `δ * ω < H₀`, no hard wall lies in `[δ, H₀)`,
     and every `x ∈ [δ, H₀]` satisfies `rows 1 δ x` (in particular every `x ∈ [δ, δ * ω]`).

3. **Universal `SignedTopMinimal` Absorbed Obstruction & Sharpened `R_3` `MinCardSignedMin` Anatomy:**
   - `signedTopMinimal_absorbed_obstruction`: for **every** `SignedTopMinimal` witness `Y` of `H₀`
     (not only `IsMinCardSignedMinOf`), its absorbed truncation `Y' := Y.filter (δ * ω ≤ ·)` lies
     in `[δ * ω, H₀]`, has cardinality `≥ 2`, satisfies `¬ HasIsoPointwiseLeastCov rows n Y'`,
     and forces every covering `f` of `Y'` into `Iio δ` to upgrade some `rows k`-edge (`1 ≤ k ≤ n`);
     any pointwise-least covering lands in `IsoCoreN rows n` below `δ` with top in `MaxIsoCoreN`.
   - `minCardSignedMin_three_absorbed_upgrade_anatomy`: sharpens
     `Walls3PointwiseLeastIso.minCardSignedMin_three_covering_upgrade_anatomy` with `δ * ω ≤ w 0`.

4. **`R1Calculator` `< ε₀` Verification (`by decide`).**

All results compile standalone against repo HEAD `f7c4c68` with zero `sorry`, zero `native_decide`,
and standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
open LogicUnity.CrossRepo.Walls3MinCardAnatomy (IsMinCardSignedMinOf)
open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal (IsIsoOnN)
open LogicUnity.CrossRepo.Walls3OpusCoveringReflection
open LogicUnity.CrossRepo.Walls3PointwiseLeastIso
open LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma le_mul_omega (δ : O) : δ ≤ δ * ω := by
  have h1 : (1 : O) ≤ ω := by simpa using (Ordinal.natCast_lt_omega0 1).le
  calc δ = δ * 1 := (mul_one δ).symm
    _ ≤ δ * ω := mul_le_mul_right h1 δ

/-! ### 1. Absorbed Pointwise-Least Covering = Isomorphism Bridge -/

section AbsorbedPointwiseLeast

variable {rows : Rows} {n : ℕ}

/-- Every finite `Y ⊆ [δ * ω, b)` admits a pointwise-least `R_n`-covering that is an
`R_n`-isomorphism on `Y`. Strictly weaker than `PointwiseLeastCovIsIsoOn rows n δ b` because
the entire band `[δ, δ * ω)` is omitted. -/
def AbsorbedPointwiseLeastCovIsIsoOn (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ Y : Finset O, (∀ y ∈ Y, δ * ω ≤ y ∧ y < b) → HasIsoPointwiseLeastCov rows n Y

/-- At every additively principal positive limit `δ < coreBoundN n` of canonical order-`n` values
and every `b ∈ [δ, coreBoundN n]`, `CoverReflects δ b` implies
`AbsorbedPointwiseLeastCovIsIsoOn δ b`. -/
def AbsorbedPointwiseLeastCovIsIsoAtLimitsN (n : ℕ) : Prop :=
  ∀ δ b : O,
    0 < δ →
    Ordinal.IsPrincipal (· + ·) δ →
    δ ≤ b →
    b ≤ coreBoundN n →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    CoverReflects (canon (· ≤ n) false) n δ b →
    AbsorbedPointwiseLeastCovIsIsoOn (canon (· ≤ n) false) n δ b

/-- Dropping `[δ, δ * ω)` is a genuine weakening of `PointwiseLeastCovIsIsoOn`. -/
theorem absorbedPointwiseLeastCovIsIsoOn_of_pointwiseLeastCovIsIsoOn {δ b : O}
    (hpl : PointwiseLeastCovIsIsoOn rows n δ b) :
    AbsorbedPointwiseLeastCovIsIsoOn rows n δ b :=
  fun Y hY => hpl Y (fun y hy => ⟨(le_mul_omega δ).trans (hY y hy).1, (hY y hy).2⟩)

/-- `CoverReflects` plus `AbsorbedPointwiseLeastCovIsIsoOn` directly implies `AbsorbedIsoReflects`. -/
theorem absorbedIsoReflects_of_coverReflects_and_pointwiseLeast {δ b : O}
    (hcr : CoverReflects rows n δ b)
    (hapl : AbsorbedPointwiseLeastCovIsIsoOn rows n δ b) :
    AbsorbedIsoReflects rows n δ b := by
  intro Y hY
  obtain ⟨f, hf_pl, hf_iso⟩ := hapl Y hY
  have hY_δ : ∀ y ∈ Y, δ ≤ y ∧ y < b :=
    fun y hy => ⟨(le_mul_omega δ).trans (hY y hy).1, (hY y hy).2⟩
  have hcov_ex : ∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < δ := by
    obtain ⟨g, hg_cov, _, hg_lt⟩ := hcr ∅ Y (by simp) hY_δ
    refine ⟨g, ⟨fun a ha b hb hab => hg_cov.1 a (Finset.mem_union_right ∅ ha) b (Finset.mem_union_right ∅ hb) hab,
      fun a ha b hb k hk1 hkn hr => hg_cov.2 a (Finset.mem_union_right ∅ ha) b (Finset.mem_union_right ∅ hb) k hk1 hkn hr⟩,
      fun y hy => hg_lt y hy⟩
  have hlt : ∀ y ∈ Y, f y < δ :=
    pointwiseLeastCov_lt_of_exists_covering_lt hf_pl hcov_ex
  exact ⟨f, hf_iso, hlt⟩

/-- **Localized absorbed pointwise-least sufficient condition for `HardWallConverseN n` (`1 ≤ n`).** -/
theorem hardWallConverseN_of_absorbedPointwiseLeastCovIsIsoAtLimitsN (hn : 1 ≤ n)
    (hapl : AbsorbedPointwiseLeastCovIsIsoAtLimitsN n) :
    HardWallConverseN n :=
  (hardWallConverseN_iff_absorbedIsoReflectsAtLimitsN hn).mpr
    (fun δ b hδ0 hprin hδb hb hcof hcr =>
      absorbedIsoReflects_of_coverReflects_and_pointwiseLeast hcr
        (hapl δ b hδ0 hprin hδb hb hcof hcr))

/-- **`WALLS3` specialization:**
`AbsorbedPointwiseLeastCovIsIsoAtLimitsN 3 → HardWallConverseN 3`. -/
theorem walls3_of_absorbedPointwiseLeastCovIsIsoAtLimits_three
    (hapl : AbsorbedPointwiseLeastCovIsIsoAtLimitsN 3) :
    HardWallConverseN 3 :=
  hardWallConverseN_of_absorbedPointwiseLeastCovIsIsoAtLimitsN (by decide) hapl

/-- Unconditional verification at `n = 2`. -/
theorem absorbedPointwiseLeastCovIsIsoAtLimitsN_two :
    AbsorbedPointwiseLeastCovIsIsoAtLimitsN 2 :=
  fun _ _ _ _ _ _ _ _ Y _ => hasIsoPointwiseLeastCov_two Y

end AbsorbedPointwiseLeast

/-! ### 2. Unconditional `[0, δ * ω)` Reflection & Interval Structure at `IsLeastNonPosWall` -/

section AbsorbedBand

variable {rows : Rows} {n : ℕ}

/-- **Unconditional `[0, δ * ω)` reflection:** at any `IsLeastNonPosWall rows n H₀` (`1 ≤ n`,
`δ := prevWallSup rows H₀`), every finite subset `Y ⊆ [0, δ * ω)` unconditionally admits an
`R_n`-isomorphism into `Set.Iio δ`. -/
theorem isoReflectsBelow_of_subset_lt_sup_mul_omega
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, y < prevWallSup rows H₀ * ω) :
    IsoReflectsBelow rows n (prevWallSup rows H₀) Y := by
  have hmul_lt : prevWallSup rows H₀ * ω < H₀ :=
    leastNonPosWall_sup_mul_omega_lt_of_absorption hR hn hmin
  have hY_le : ∀ y ∈ Y, y ≤ H₀ := fun y hy => ((hY y hy).trans hmul_lt).le
  rw [isoReflectsBelow_iff_filter_ge_sup_mul_omega hR hn hmin hY_le]
  have hempty : Y.filter (prevWallSup rows H₀ * ω ≤ ·) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy
    exact not_le_of_gt (hY y hy)
  rw [hempty]
  exact ⟨id, ⟨fun _ ha _ _ h => h, fun _ ha => by simp at ha⟩, fun _ ha => by simp at ha⟩

/-- At any `IsLeastNonPosWall rows n H₀` (`1 ≤ n`, `δ := prevWallSup rows H₀`):
`δ * ω < H₀`, no hard wall lies in `[δ, H₀)`, and every `x ∈ [δ, H₀]` satisfies `rows 1 δ x`
(in particular every `x ∈ [δ, δ * ω]`). -/
theorem leastNonPosWall_absorbed_band_facts
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) :
    let δ := prevWallSup rows H₀
    δ * ω < H₀ ∧
    (∀ x : O, δ ≤ x → x < H₀ → ¬ HardWall rows x) ∧
    (∀ x : O, δ ≤ x → x ≤ H₀ → rows 1 δ x) := by
  intro δ
  have hmul_lt : δ * ω < H₀ := leastNonPosWall_sup_mul_omega_lt_of_absorption hR hn hmin
  have hroot : rows 1 δ H₀ := by
    obtain ⟨δ', hδ'_pos, hδ'_le, hcof', _, hIsLh', _⟩ := leastNonPosWall_root_shape hR hn hmin
    have hδ_eq : δ = δ' := by
      apply le_antisymm
      · refine csSup_le ?_ ?_
        · obtain ⟨W, hW_pos, -, hWδ'⟩ := hcof' 0 hδ'_pos
          exact ⟨W, signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hW_pos),
            hWδ'.trans_le hδ'_le⟩
        · intro W ⟨hWW, hWH₀⟩
          by_contra hgt
          push Not at hgt
          exact hWW δ' hgt.le H₀ hWH₀ hIsLh'.1
      · exact le_of_forall_lt fun β hβ => by
          obtain ⟨W, hW_pos, hβW, hWδ'⟩ := hcof' β hβ
          exact hβW.trans_le (le_csSup ⟨H₀, fun _ h => h.2.le⟩
            ⟨signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hW_pos),
              hWδ'.trans_le hδ'_le⟩)
    exact hδ_eq ▸ hIsLh'.1
  refine ⟨hmul_lt, ?_, ?_⟩
  · intro x hx_ge hx_lt hhw
    exact leastNonPosWall_no_hardWall_between hR hn hmin hx_ge hx_lt hhw
  · intro x hx_ge hx_le
    exact Proofs.N61.rowOne_between hR hn hx_ge hx_le hroot

end AbsorbedBand

/-! ### 3. Universal `SignedTopMinimal` Absorbed Obstruction & Sharpened `R_3` Anatomy -/

section AbsorbedObstruction

variable {rows : Rows} {n : ℕ}

/-- **Universal `SignedTopMinimal` absorbed obstruction (`1 ≤ n`):**
at any `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), **every** `SignedTopMinimal`
witness `Y` of `H₀` (arbitrary cardinality, no `IsMinCardSignedMinOf` needed) truncates to
`Y' := Y.filter (δ * ω ≤ ·)` satisfying:
1. `H₀ ∈ Y'`, `∀ y ∈ Y', δ * ω ≤ y ∧ y ≤ H₀`, and `2 ≤ Y'.card`;
2. `¬ HasIsoPointwiseLeastCov rows n Y'`;
3. `Y'` admits an `R_n`-covering strictly below `δ`;
4. every `R_n`-covering `f` of `Y'` mapping `Y'` strictly below `δ` fails `IsIsoOnN rows n Y' f`
   and upgrades at least one `rows k`-edge (`1 ≤ k ≤ n`);
5. any pointwise-least covering `f` of `Y'` lands strictly below `δ` in `IsoCoreN rows n`, has
   `f H₀ ∈ MaxIsoCoreN rows n`, and upgrades at least one `rows k`-edge (`1 ≤ k ≤ n`). -/
theorem signedTopMinimal_absorbed_obstruction
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hSTM : SignedTopMinimal rows n Y H₀) :
    let δ := prevWallSup rows H₀
    let Y' := Y.filter (δ * ω ≤ ·)
    H₀ ∈ Y' ∧
    (∀ y ∈ Y', δ * ω ≤ y ∧ y ≤ H₀) ∧
    2 ≤ Y'.card ∧
    ¬ HasIsoPointwiseLeastCov rows n Y' ∧
    (∃ g : O → O, IsCoveringN rows n Y' g ∧ ∀ y ∈ Y', g y < δ) ∧
    (∀ f : O → O, IsCoveringN rows n Y' f → (∀ y ∈ Y', f y < δ) →
      ¬ IsIsoOnN rows n Y' f ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ UpgradesRowK rows k Y' f) ∧
    (∀ f : O → O, IsPointwiseLeastCov rows n Y' f →
      (∀ y ∈ Y', f y < δ) ∧
      (∀ y ∈ Y', f y ∈ IsoCoreN rows n) ∧
      f H₀ ∈ MaxIsoCoreN rows n ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ UpgradesRowK rows k Y' f) := by
  intro δ Y'
  have htrunc : SignedTopMinimal rows n Y' H₀ :=
    signedTopMinimal_filter_ge_sup_mul_omega hR hn hmin hSTM
  have hcard : 2 ≤ Y'.card :=
    signedTopMinimal_absorbed_card_ge_two hR hn hmin hSTM
  have hY'_in : ∀ y ∈ Y', δ * ω ≤ y ∧ y ≤ H₀ :=
    fun y hy => ⟨(Finset.mem_filter.mp hy).2, htrunc.2.1 y hy⟩
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt_H₀) hWW, hβW, hWδ⟩
  have hno_pos : ∀ W ∈ PosMinSet rows n, W < H₀ + 1 → W < δ := by
    intro W hWP hWlt
    have hWle : W ≤ H₀ := Order.le_of_lt_add_one hWlt
    have hWltH₀ : W < H₀ := lt_of_le_of_ne hWle (fun hEq => hmin.2.1 (hEq ▸ hWP))
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH₀
      (signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hWP))
  have hcr : CoverReflects rows n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
  have hY'_δ : ∀ y ∈ Y', δ ≤ y ∧ y < H₀ + 1 :=
    fun y hy => ⟨(le_mul_omega δ).trans (hY'_in y hy).1, Order.lt_add_one_iff.mpr (hY'_in y hy).2⟩
  have hcov_ex : ∃ g : O → O, IsCoveringN rows n Y' g ∧ ∀ y ∈ Y', g y < δ := by
    obtain ⟨g, hg_cov, _, hg_lt⟩ := hcr ∅ Y' (by simp) hY'_δ
    refine ⟨g, ⟨fun a ha b hb hab => hg_cov.1 a (Finset.mem_union_right ∅ ha) b (Finset.mem_union_right ∅ hb) hab,
      fun a ha b hb k hk1 hkn hr => hg_cov.2 a (Finset.mem_union_right ∅ ha) b (Finset.mem_union_right ∅ hb) k hk1 hkn hr⟩,
      fun y hy => hg_lt y hy⟩
  have hnot_iso_refl_H₀ : ¬ IsoReflectsBelow rows n H₀ Y' :=
    (signedTopMinimal_iff_not_isoReflectsBelow htrunc.1 htrunc.2.1).1 htrunc
  have hnot_iso_refl_δ : ¬ IsoReflectsBelow rows n δ Y' := fun h =>
    hnot_iso_refl_H₀ ((isoReflectsBelow_sup_iff_lt_top hR hn hmin htrunc.2.1).1 h)
  have hnot_has_iso_pl : ¬ HasIsoPointwiseLeastCov rows n Y' := by
    rintro ⟨f, hf_pl, hf_iso⟩
    exact hnot_iso_refl_δ ⟨f, hf_iso, pointwiseLeastCov_lt_of_exists_covering_lt hf_pl hcov_ex⟩
  have hcov_up : ∀ f : O → O, IsCoveringN rows n Y' f → (∀ y ∈ Y', f y < δ) →
      ¬ IsIsoOnN rows n Y' f ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ UpgradesRowK rows k Y' f := by
    intro f hf_cov hf_lt
    have hnot_iso : ¬ IsIsoOnN rows n Y' f := fun hiso => hnot_iso_refl_δ ⟨f, hiso, hf_lt⟩
    exact ⟨hnot_iso, (not_isIsoOnN_iff_exists_upgradesRowK hf_cov).mp hnot_iso⟩
  refine ⟨htrunc.1, hY'_in, hcard, hnot_has_iso_pl, hcov_ex, hcov_up, ?_⟩
  intro f hf_pl
  have hlt : ∀ y ∈ Y', f y < δ := pointwiseLeastCov_lt_of_exists_covering_lt hf_pl hcov_ex
  have hcore : ∀ y ∈ Y', f y ∈ IsoCoreN rows n := isPointwiseLeastCov_mem_isoCoreN hf_pl
  have hmax_eq : Y'.max' ⟨H₀, htrunc.1⟩ = H₀ :=
    le_antisymm (Finset.max'_le _ _ _ htrunc.2.1) (Finset.le_max' Y' H₀ htrunc.1)
  have htop_max : f H₀ ∈ MaxIsoCoreN rows n :=
    hmax_eq ▸ isPointwiseLeastCov_max_mem_maxIsoCoreN ⟨H₀, htrunc.1⟩ hf_pl
  exact ⟨hlt, hcore, htop_max, (hcov_up f hf_pl.1 hlt).2⟩

/-- **Sharpened `R_3` `MinCardSignedMin` covering-upgrade anatomy:**
combines `isMinCardSignedMinOf_sup_mul_omega_le_bottom` (`δ * ω ≤ w 0`) with
`minCardSignedMin_three_covering_upgrade_anatomy`. -/
theorem minCardSignedMin_three_absorbed_upgrade_anatomy {R : Rows}
    (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m : ℕ} {T : Fin (m + 1) → Fin (m + 1) → Bool × (Fin 3 → Bool)}
    (hMC : IsMinCardSignedMinOf R 3 m T H₀)
    {w : Fin (m + 1) → O} (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀) :
    let δ := prevWallSup R H₀
    let Y := Finset.univ.image w
    δ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ ∧
    (∀ y ∈ Y, δ * ω ≤ y ∧ y ≤ H₀) ∧
    ¬ HasIsoPointwiseLeastCov R 3 Y ∧
    (∃ g : O → O, IsCoveringN R 3 Y g ∧ ∀ y ∈ Y, g y < δ) ∧
    (∀ f : O → O, IsCoveringN R 3 Y f → (∀ y ∈ Y, f y < δ) →
      (UpgradesRowK R 1 Y f ∨ UpgradesRowK R 2 Y f ∨ UpgradesRowK R 3 Y f) ∧
      (∀ j : Fin (m + 1), ¬ (¬ R 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) ∧
        R 1 (f (w ⟨0, Nat.zero_lt_succ m⟩)) (f (w j)))) ∧
      (∀ β γ : O, H₀ = β + 1 → f H₀ = γ + 1 → ∀ i : Fin (m + 1), i.val < m →
        ¬ R 2 (f (w i)) (f H₀) ∧ ¬ R 3 (f (w i)) (f H₀))) := by
  intro δ Y
  have hw0 : δ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ :=
    isMinCardSignedMinOf_sup_mul_omega_le_bottom hR (by decide : 1 ≤ 3) hmin hMC
      hw_mono hw_real hw_last
  have hY_abs : ∀ y ∈ Y, δ * ω ≤ y ∧ y ≤ H₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact ⟨hw0.trans (hw_mono.monotone (Fin.zero_le i)),
      hw_last ▸ hw_mono.monotone (Fin.le_last i)⟩
  have hanat := minCardSignedMin_three_covering_upgrade_anatomy hR hmin hMC
    hw_mono hw_real hw_last
  exact ⟨hw0, hY_abs, hanat.2.1, hanat.2.2.1, hanat.2.2.2⟩

end AbsorbedObstruction

/-! ### 4. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaMul2 : NONote := ⟨ONote.oadd nOne.val 2 ONote.zero, by decide⟩
private def nOmegaMul2Plus1 : NONote := ⟨ONote.oadd nOne.val 2 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaSqPlus3 : NONote := ⟨ONote.oadd nTwo.val 1 nThree.val, by decide⟩
private def nOmegaSqMul2 : NONote := ⟨ONote.oadd nTwo.val 2 ONote.zero, by decide⟩
private def nOmegaSqMul2Plus2 : NONote := ⟨ONote.oadd nTwo.val 2 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩
private def nOmegaPowOmegaPlusOmega2 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaMul2.val, by decide⟩

/-- `< ε₀` corroboration via `R1Calculator` (`by decide`): checks exact `R_1`-endpoints at
`ω`, `ω * 2`, `ω²`, `ω² * 2`, and `ω^ω`, corroborating the band-translation landmarks. -/
theorem r1calc_absorbed_walls3_checks :
    endpoint nOmega.val = nOmegaPlus1.val ∧
    intervalCheck nOmega nOmegaPlus1 = true ∧
    intervalCheck nOmega nOmegaMul2 = false ∧
    endpoint nOmegaMul2.val = nOmegaMul2Plus1.val ∧
    intervalCheck nOmegaMul2 nOmegaMul2Plus1 = true ∧
    endpoint nOmegaSq.val = nOmegaSqPlus2.val ∧
    intervalCheck nOmegaSq nOmegaSqPlus2 = true ∧
    intervalCheck nOmegaSq nOmegaSqPlus3 = false ∧
    endpoint nOmegaSqMul2.val = nOmegaSqMul2Plus2.val ∧
    intervalCheck nOmegaSqMul2 nOmegaSqMul2Plus2 = true ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega1 = true ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega2 = false := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast

#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.absorbedPointwiseLeastCovIsIsoOn_of_pointwiseLeastCovIsIsoOn
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.absorbedIsoReflects_of_coverReflects_and_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.hardWallConverseN_of_absorbedPointwiseLeastCovIsIsoAtLimitsN
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.walls3_of_absorbedPointwiseLeastCovIsIsoAtLimits_three
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.absorbedPointwiseLeastCovIsIsoAtLimitsN_two
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.isoReflectsBelow_of_subset_lt_sup_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.leastNonPosWall_absorbed_band_facts
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.signedTopMinimal_absorbed_obstruction
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.minCardSignedMin_three_absorbed_upgrade_anatomy
#print axioms LogicUnity.CrossRepo.Walls3AbsorbedPointwiseLeast.r1calc_absorbed_walls3_checks
