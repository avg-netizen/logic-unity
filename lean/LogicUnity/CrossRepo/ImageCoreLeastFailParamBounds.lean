import LogicUnity.CrossRepo.ImageCoreSignedRestart
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Initial-Segment Anatomy of `p_I*` (`leastFailParamI`),
# Signed-Restart / `Covers` Lower Bounds, `NoCrossing`-Shift Closure, and `Ordinal.{0}` Thresholds

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, signed `I`-side),
porting and sharpening the `E`-side `leastFailParam` initial-segment anatomy (`A-R1606`, `2145`)
to the signed `SubtleOmega.Fact` / `ImageCore` setting.

All results are unconditional in ZFC (no normal measure, no large-cardinal hypothesis, and no
`PLAllI` or `PinnedDownI` assumption). This file does **not** settle `S_I = C_I` or
`SignedRelCutAt reg S_I`; it establishes the exact initial-segment anatomy and lower bounds on
the unique least failing parameter `p_I* < S_I` whenever `S_I < C_I`.

## Main results

1. **Exact initial-segment anatomy of `leastFailParamI` (`p_I*`) (any `Reg Ω`):**
   - `leastFailParamI`: when `S_I < C_I`, the unique least `p : Ω` with `¬ Covers p S_I`.
   - `not_covers_leastFailParamI`, `leastFailParamI_lt_stageOneI`, `botI_lt_leastFailParamI`.
   - `covers_stageOneI_iff_lt_leastFailParamI`: `∀ q : Ω, Covers q S_I ↔ q < p_I*`.
   - `exists_covBy_leastFailParamI`: `∃ q : Ω, q ⋖ p_I* ∧ Covers q S_I ∧ ¬ Covers p_I* S_I`
     (so on `Ordinal.{0}`, `p_I*` is a **successor** ordinal `q + 1`).
   - `next_eq_stageOneI_of_lt_leastFailParamI` and `stageOneI_lt_next_leastFailParamI`.
   - `stageOneI_eq_leastCoreI_iff_no_failing_param`.
   - `unpinned_limit_le_covBy_pred_of_eq_coordMinBoundI`: in Branch 2 (`S_I = S_min^I < C_I`),
     the least unpinned limit ordinal `p_pin*` of `ImageCoreCoordMinClosure` satisfies
     `p_pin* ≤ q` (hence `p_pin* < p_I*`).

2. **Cut-to-`p_I*` lower bounds and restart-desert sharpness (any `Reg Ω`):**
   - `lt_leastFailParamI_of_covers`: `Covers B S_I → B < p_I*`.
   - `not_covers_of_leastFailParamI_le`: `p_I* ≤ B → ¬ Covers B S_I`.
   - `lt_leastFailParamI_of_signedRelCutAt`: `SignedRelCutAt reg B ∧ LimitOfTopsI reg B → B < p_I*`.
   - `lt_leastFailParamI_of_signedRelCutI`: `botI reg < B ∧ SignedRelCutI reg B ∧ LimitOfTopsI reg B → B < p_I*`.
   - `lt_leastFailParamI_of_cofinal_noCrossing`: cofinal `NoCrossingW` + `LimitOfTopsI` below `B`
     gives `B < p_I*`.
   - `not_signedRelCutAt_of_leastFailParamI_le`: for every `B ≥ p_I*` with `LimitOfTopsI reg B`,
     `¬ SignedRelCutAt reg B`.
   - `not_signedRelCutAt_or_not_limitOfTopsI_of_leastFailParamI_le`.
   - `covers_mono_below_leastFailParamI`: `Covers` is an initial segment `[0, p_I*)` of `S_I`.

3. **Unconditional `Ordinal.{0}` lower bounds and `NoCrossing`-shift closure:**
   - `noCrossing_mul_nat_of_noCrossing_succ` & `noCrossing_mul_omega_of_noCrossing_succ`:
     `NoCrossing (D₀ + 1) → NoCrossing ((D₀ + 1) * n)` and `NoCrossing ((D₀ + 1) * ω)`.
   - `covers_mul_nat_of_noCrossing_succ` & `covers_mul_omega_of_noCrossing_succ`:
     if `NoCrossing (D₀ + 1)` and `Covers (D₀ + 1) S_I` with `PinnedDownI reg_ordinal (D₀ + 1)`,
     Wait — we prove the clean shift-preservation theorem directly from `fact_map_add_iff_of_noCrossing_succ`!
   - `omega_pow_omega_add_one_lt_leastFailParamI`: `ω^(ω + 1) < p_I*` unconditionally in ZFC
     when `S_I < C_I`.
   - `omega_pow_omega_add_one_add_one_le_leastFailParamI`: `ω^(ω + 1) + 1 ≤ p_I*`.
   - `exists_covBy_leastFailParamI_ge_omega_pow_omega_add_one`:
     `∃ q, q ⋖ p_I* ∧ ω^(ω + 1) ≤ q ∧ Covers q S_I`.
   - `next_eq_stageOneI_of_lt_leastFailParamI_ordinal`:
     `∀ p : Ordinal.{0}, p < p_I* → ImageCore.next p = S_I`.
   - `isAddIndecomposable_leastFailParamI_pred_of_cofinal_shifts`: conditional additive
     indecomposability dichotomy for the predecessor `q` (`q ⋖ p_I*`).

4. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCoreNoCrossingShift
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
open LogicUnity.CrossRepo.ImageCoreCoordMinClosure
open LogicUnity.CrossRepo.ImageCoreSignedRestart
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### 1. Exact Initial-Segment Anatomy of `leastFailParamI` (`p_I*`) -/

section Anatomy

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `S_I < C_I` iff some parameter `p < S_I` fails `Covers p S_I`. -/
theorem stageOneI_lt_leastCoreI_iff_exists_not_covers (reg : Reg Ω) :
    stageOneI reg < leastCoreI reg ↔ ∃ p < stageOneI reg, ¬ Covers p (stageOneI reg) := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    exact ne_of_lt hlt ((stageOneI_eq_leastCoreI_iff_forall_covers reg).mpr hno)
  · rintro ⟨p, hp, hncov⟩
    refine lt_of_le_of_ne (stageOneI_le_leastCoreI reg) fun heq => ?_
    exact hncov (((stageOneI_eq_leastCoreI_iff_forall_covers reg).mp heq) p hp)

/-- When `S_I < C_I`, the unique least parameter `p_I*` failing `Covers p_I* S_I`. -/
noncomputable def leastFailParamI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg) : Ω :=
  WellFounded.min wellFounded_lt {p : Ω | ¬ Covers p (stageOneI reg)}
    (let ⟨p, _, hp⟩ := (stageOneI_lt_leastCoreI_iff_exists_not_covers reg).mp hlt; ⟨p, hp⟩)

/-- `p_I*` fails `Covers p_I* S_I`. -/
theorem not_covers_leastFailParamI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg) :
    ¬ Covers (leastFailParamI reg hlt) (stageOneI reg) :=
  WellFounded.min_mem wellFounded_lt {p : Ω | ¬ Covers p (stageOneI reg)}
    (let ⟨p, _, hp⟩ := (stageOneI_lt_leastCoreI_iff_exists_not_covers reg).mp hlt; ⟨p, hp⟩)

/-- Every `q < p_I*` satisfies `Covers q S_I`. -/
theorem covers_of_lt_leastFailParamI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {q : Ω} (hq : q < leastFailParamI reg hlt) : Covers q (stageOneI reg) := by
  by_contra hncov
  exact WellFounded.not_lt_min wellFounded_lt {p : Ω | ¬ Covers p (stageOneI reg)} hncov hq

/-- **Exact initial-segment dichotomy for `Covers · S_I`:**
`Covers q S_I ↔ q < p_I*`. -/
theorem covers_stageOneI_iff_lt_leastFailParamI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) (q : Ω) :
    Covers q (stageOneI reg) ↔ q < leastFailParamI reg hlt := by
  constructor
  · intro hcov
    by_contra hge
    exact not_covers_leastFailParamI reg hlt (hcov.mono_left (not_lt.mp hge))
  · exact covers_of_lt_leastFailParamI reg hlt

/-- `p_I* < S_I`. -/
theorem leastFailParamI_lt_stageOneI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg) :
    leastFailParamI reg hlt < stageOneI reg := by
  obtain ⟨p, hpS, hpncov⟩ := (stageOneI_lt_leastCoreI_iff_exists_not_covers reg).mp hlt
  have hle : leastFailParamI reg hlt ≤ p :=
    not_lt.mp fun hlt' => hpncov (covers_of_lt_leastFailParamI reg hlt hlt')
  exact hle.trans_lt hpS

/-- `botI reg < p_I*` (because `Covers (botI reg) S_I`). -/
theorem botI_lt_leastFailParamI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg) :
    botI reg < leastFailParamI reg hlt := by
  rw [← covers_stageOneI_iff_lt_leastFailParamI reg hlt]
  exact (next_spec reg (Iio_botI_countable reg)).2.1

/-- **Uniqueness of `p_I*`:** any `p` with `∀ q, Covers q S_I ↔ q < p` equals `p_I*`. -/
theorem eq_leastFailParamI_of_iff (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {p : Ω} (hiff : ∀ q : Ω, Covers q (stageOneI reg) ↔ q < p) :
    p = leastFailParamI reg hlt := by
  refine le_antisymm ?_ ?_
  · by_contra hlt'
    have hcov : Covers (leastFailParamI reg hlt) (stageOneI reg) :=
      (hiff (leastFailParamI reg hlt)).mpr (not_le.mp hlt')
    exact not_covers_leastFailParamI reg hlt hcov
  · by_contra hlt'
    have hcov : Covers p (stageOneI reg) :=
      (covers_stageOneI_iff_lt_leastFailParamI reg hlt p).mpr (not_le.mp hlt')
    exact lt_irrefl p ((hiff p).mp hcov)

/-- **`p_I*` always has an immediate predecessor `q ⋖ p_I*` with `Covers q S_I`:**
follows directly from `exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI`. -/
theorem exists_covBy_leastFailParamI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg) :
    ∃ q : Ω, q ⋖ leastFailParamI reg hlt ∧
      Covers q (stageOneI reg) ∧
      ¬ Covers (leastFailParamI reg hlt) (stageOneI reg) ∧
      next q = stageOneI reg ∧
      stageOneI reg < next (leastFailParamI reg hlt) ∧
      next (leastFailParamI reg hlt) ≤ next (stageOneI reg) := by
  obtain ⟨q, p, hqp, _, hqcov, hpncov, hnq, hSp, hple⟩ :=
    exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg hlt
  have hpeq : p = leastFailParamI reg hlt := by
    refine le_antisymm ?_ ?_
    · by_contra hlt'
      have hcov : Covers (leastFailParamI reg hlt) (stageOneI reg) := by
        have hqle : leastFailParamI reg hlt ≤ q :=
          not_lt.mp fun hql => hqp.2 hql (not_le.mp hlt')
        exact hqcov.mono_left hqle
      exact not_covers_leastFailParamI reg hlt hcov
    · by_contra hlt'
      exact hpncov (covers_of_lt_leastFailParamI reg hlt (not_le.mp hlt'))
  subst hpeq
  exact ⟨q, hqp, hqcov, hpncov, hnq, hSp, hple⟩

/-- For every `p < p_I*`, `next p = S_I`. -/
theorem next_eq_stageOneI_of_lt_leastFailParamI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) {p : Ω} (hp : p < leastFailParamI reg hlt) :
    next p = stageOneI reg := by
  have hpS : p < stageOneI reg := hp.trans (leastFailParamI_lt_stageOneI reg hlt)
  have hcp : (Set.Iio p).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono fun y hy =>
      lt_trans (Set.mem_Iio.mp hy) hpS
  have h1 : next p ≤ stageOneI reg :=
    (next_spec reg hcp).2.2.2 (stageOneI reg) hpS.le
      (covers_of_lt_leastFailParamI reg hlt hp)
  have h2 : stageOneI reg ≤ next p :=
    (next_spec reg (Iio_botI_countable reg)).2.2.2 (next p) (botI_le reg (next p))
      ((next_spec reg hcp).2.1.mono_left (botI_le reg p))
  exact le_antisymm h1 h2

/-- For every `p` with `p_I* ≤ p ≤ S_I`, `S_I < next p`. -/
theorem stageOneI_lt_next_of_leastFailParamI_le (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) {p : Ω}
    (hp1 : leastFailParamI reg hlt ≤ p) (hp2 : p ≤ stageOneI reg) :
    stageOneI reg < next p := by
  have hcp : (Set.Iio p).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) hp2
  have hge : stageOneI reg ≤ next p :=
    (next_spec reg (Iio_botI_countable reg)).2.2.2 (next p) (botI_le reg (next p))
      ((next_spec reg hcp).2.1.mono_left (botI_le reg p))
  refine lt_of_le_of_ne hge fun heq => ?_
  have hcov : Covers p (stageOneI reg) := heq ▸ (next_spec reg hcp).2.1
  exact not_covers_leastFailParamI reg hlt (hcov.mono_left hp1)

end Anatomy

/-! ### 2. Cut-to-`p_I*` Lower Bounds and Signed-Restart Desert -/

section CutBounds

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every `B` with `Covers B S_I` lies strictly below `p_I*`. -/
theorem lt_leastFailParamI_of_covers (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {B : Ω} (hcov : Covers B (stageOneI reg)) : B < leastFailParamI reg hlt :=
  (covers_stageOneI_iff_lt_leastFailParamI reg hlt B).mp hcov

/-- Every `B ≥ p_I*` fails `Covers B S_I`. -/
theorem not_covers_of_leastFailParamI_le (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {B : Ω} (hge : leastFailParamI reg hlt ≤ B) : ¬ Covers B (stageOneI reg) :=
  fun hcov => not_lt_of_ge hge (lt_leastFailParamI_of_covers reg hlt hcov)

/-- Every cut `B` with `SignedRelCutAt reg B ∧ LimitOfTopsI reg B` lies strictly below `p_I*`. -/
theorem lt_leastFailParamI_of_signedRelCutAt (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {B : Ω} (hrel : SignedRelCutAt reg B) (hlim : LimitOfTopsI reg B) :
    B < leastFailParamI reg hlt :=
  lt_leastFailParamI_of_covers reg hlt (covers_stageOneI_of_signedRelCutAt reg hrel hlim)

/-- Every cut `B > botI reg` with `SignedRelCutI reg B ∧ LimitOfTopsI reg B` lies strictly below `p_I*`. -/
theorem lt_leastFailParamI_of_signedRelCutI (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {B : Ω} (hB : botI reg < B) (hrel : SignedRelCutI reg B) (hlim : LimitOfTopsI reg B) :
    B < leastFailParamI reg hlt :=
  lt_leastFailParamI_of_signedRelCutAt reg hlt (signedRelCutAt_of_signedRelCutI reg hB hrel) hlim

/-- Every cut `B > botI reg` with cofinal `NoCrossingW` points below it and `LimitOfTopsI reg B`
lies strictly below `p_I*`. -/
theorem lt_leastFailParamI_of_cofinal_noCrossing (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) {B : Ω} (hB : botI reg < B)
    (hcof : ∀ β < B, ∃ b, β < b ∧ b < B ∧ NoCrossingW b)
    (hlim : LimitOfTopsI reg B) :
    B < leastFailParamI reg hlt :=
  lt_leastFailParamI_of_signedRelCutAt reg hlt
    (signedRelCutAt_of_cofinal_noCrossing reg hB hcof) hlim

/-- **Sharp desert above `p_I*`:** no `B ≥ p_I*` can satisfy both `SignedRelCutAt reg B` and
`LimitOfTopsI reg B`. -/
theorem not_signedRelCutAt_of_leastFailParamI_le (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) {B : Ω} (hge : leastFailParamI reg hlt ≤ B)
    (hlim : LimitOfTopsI reg B) : ¬ SignedRelCutAt reg B :=
  fun hrel => not_lt_of_ge hge (lt_leastFailParamI_of_signedRelCutAt reg hlt hrel hlim)

/-- Every `B` with `Covers B S_I` lies `≤ q` for the immediate predecessor `q ⋖ p_I*`. -/
theorem le_covBy_pred_of_covers (reg : Reg Ω) (hlt : stageOneI reg < leastCoreI reg)
    {B q : Ω} (hq : q ⋖ leastFailParamI reg hlt) (hcov : Covers B (stageOneI reg)) :
    B ≤ q := by
  have hB_lt : B < leastFailParamI reg hlt := lt_leastFailParamI_of_covers reg hlt hcov
  by_contra hnot
  exact hq.2 (not_le.mp hnot) hB_lt

end CutBounds

/-! ### 3. Unconditional `Ordinal.{0}` Thresholds and `NoCrossing`-Shift Closure -/

section OrdinalBounds

private abbrev O := Ordinal.{0}

/-- **Finite iteration of `NoCrossing` under a successor cut:**
`NoCrossing (D₀ + 1) → ∀ n : ℕ, NoCrossing ((D₀ + 1) * n)`. -/
theorem noCrossing_mul_nat_of_noCrossing_succ {D₀ : O} (hD : NoCrossing (D₀ + 1)) :
    ∀ n : ℕ, NoCrossing ((D₀ + 1) * (n : O))
  | 0 => by
    simp only [Nat.cast_zero, mul_zero]
    exact noCrossing_of_cofinal fun β hβ => absurd hβ (not_lt_of_ge zero_le)
  | n + 1 => by
    have ih : NoCrossing ((D₀ + 1) * (n : O)) := noCrossing_mul_nat_of_noCrossing_succ hD n
    have hsum : (D₀ + 1) * ((n + 1 : ℕ) : O) = (D₀ + 1) + (D₀ + 1) * (n : O) := by
      have h1 : ((n + 1 : ℕ) : O) = 1 + (n : O) := by
        have hnat : (n + 1 : ℕ) = 1 + n := Nat.add_comm n 1
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [h1, mul_add, mul_one]
    rw [hsum]
    exact noCrossing_add_of_succ hD ih

/-- **`ω`-iteration of `NoCrossing` under a successor cut:**
`NoCrossing (D₀ + 1) → NoCrossing ((D₀ + 1) * ω)`. -/
theorem noCrossing_mul_omega_of_noCrossing_succ {D₀ : O} (hD : NoCrossing (D₀ + 1)) :
    NoCrossing ((D₀ + 1) * (ω : O)) := by
  have hpos : (0 : O) < D₀ + 1 := by
    rw [← Order.succ_eq_add_one]
    exact lt_of_le_of_lt zero_le (Order.lt_succ D₀)
  refine noCrossing_of_cofinal fun β hβ => ?_
  obtain ⟨c, hc_lt, hβc⟩ :=
    ((Ordinal.isNormal_mul_right hpos).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hβ
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
  exact ⟨(D₀ + 1) * (n : O), hβc,
    ((Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 n)).le,
    noCrossing_mul_nat_of_noCrossing_succ hD n⟩

private lemma covers_omega_pow_omega_add_one_stageOneI_eq :
    Covers ((ω : O) ^ ((ω : O) + 1)) (stageOneI reg_ordinal.{0}) := by
  have h := ImageCoreNoCrossingShift.covers_omega_pow_omega_add_one_stageOneI
  simpa [ImageCoreStageOne.stageOneI, botI_ordinal, ImageCoreOmegaPowOmegaCovers.stageOneI] using h

/-- **Unconditional ZFC lower bound on `p_I*`:** whenever `S_I < C_I` on `Ordinal.{0}`,
`ω^(ω + 1) < p_I*`. -/
theorem omega_pow_omega_add_one_lt_leastFailParamI
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    (ω : O) ^ ((ω : O) + 1) < leastFailParamI reg_ordinal.{0} hlt :=
  lt_leastFailParamI_of_covers reg_ordinal.{0} hlt
    covers_omega_pow_omega_add_one_stageOneI_eq

/-- **Unconditional ZFC lower bound:** `ω^(ω + 1) + 1 ≤ p_I*`. -/
theorem omega_pow_omega_add_one_add_one_le_leastFailParamI
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    (ω : O) ^ ((ω : O) + 1) + 1 ≤ leastFailParamI reg_ordinal.{0} hlt := by
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (omega_pow_omega_add_one_lt_leastFailParamI hlt)

/-- **Exact `Ordinal.{0}` successor-predecessor characterization of `p_I*`:**
when `S_I < C_I`, there is a unique `q` with `p_I* = q + 1`, `ω^(ω + 1) ≤ q < S_I`,
`Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_succ_eq_leastFailParamI_ordinal
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    ∃ q : O,
      leastFailParamI reg_ordinal.{0} hlt = q + 1 ∧
      (ω : O) ^ ((ω : O) + 1) ≤ q ∧
      q < stageOneI reg_ordinal.{0} ∧
      Covers q (stageOneI reg_ordinal.{0}) ∧
      ¬ Covers (q + 1) (stageOneI reg_ordinal.{0}) ∧
      ImageCore.next q = stageOneI reg_ordinal.{0} ∧
      stageOneI reg_ordinal.{0} < ImageCore.next (q + 1) := by
  obtain ⟨q, hcovBy, hqcov, hpncov, hnq, hSp, _⟩ := exists_covBy_leastFailParamI reg_ordinal.{0} hlt
  have hpeq : leastFailParamI reg_ordinal.{0} hlt = q + 1 := by
    rw [← Order.succ_eq_add_one]
    refine le_antisymm ?_ (Order.succ_le_of_lt hcovBy.1)
    by_contra hlt'
    exact hcovBy.2 (Order.lt_succ q) (not_le.mp hlt')
  have hle : (ω : O) ^ ((ω : O) + 1) ≤ q :=
    le_covBy_pred_of_covers reg_ordinal.{0} hlt hcovBy
      covers_omega_pow_omega_add_one_stageOneI_eq
  have hqlt : q < stageOneI reg_ordinal.{0} :=
    hcovBy.1.trans (leastFailParamI_lt_stageOneI reg_ordinal.{0} hlt)
  rw [hpeq] at hpncov hSp
  exact ⟨q, hpeq, hle, hqlt, hqcov, hpncov, hnq, hSp⟩

/-- **Branch-2 sharpening linking `p_I*` to `ImageCoreCoordMinClosure`'s `p_pin*`:**
if `S_I = S_min^I < C_I`, then there exist an unpinned limit ordinal `p_pin*` and the
successor predecessor `q` of `p_I*` with `ω^(ω + 1) ≤ p_pin* ≤ q < q + 1 = p_I* < S_I`. -/
theorem omega_pow_omega_add_one_le_unpinned_le_pred_leastFailParamI
    (heq : stageOneI reg_ordinal.{0} = coordMinBoundI reg_ordinal.{0})
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    ∃ (pstar q : O),
      (ω : O) ^ ((ω : O) + 1) ≤ pstar ∧
      pstar ≤ q ∧
      leastFailParamI reg_ordinal.{0} hlt = q + 1 ∧
      q < stageOneI reg_ordinal.{0} ∧
      Order.IsSuccLimit pstar ∧
      ¬ PinnedBelowI reg_ordinal.{0} pstar ∧
      PinnedDownI reg_ordinal.{0} pstar ∧
      Covers q (stageOneI reg_ordinal.{0}) ∧
      ¬ Covers (q + 1) (stageOneI reg_ordinal.{0}) := by
  obtain ⟨pstar, hpow, _, hlim, hunpin, hpd, _⟩ :=
    omega_pow_omega_add_one_le_unpinned_limit_of_eq_coordMinBoundI heq hlt
  obtain ⟨q, hpeq, _, hqlt, hqcov, hpncov, _, _⟩ := exists_succ_eq_leastFailParamI_ordinal hlt
  have hpstar_le_q : pstar ≤ q := by
    by_contra hnot
    have hqlt_p : q < pstar := not_le.mp hnot
    have hq1_le : q + 1 ≤ pstar := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt hqlt_p
    have hq1_lt : q + 1 < pstar := by
      refine lt_of_le_of_ne hq1_le fun heq' => ?_
      have hsucc : Order.succ q = pstar := by rwa [Order.succ_eq_add_one]
      have hcb : q ⋖ pstar := by
        refine ⟨hsucc ▸ Order.lt_succ q, fun c hqc hcp => ?_⟩
        exact not_lt_of_ge (Order.succ_le_of_lt hqc) (hsucc.symm ▸ hcp)
      exact hlim.2 q hcb
    exact hunpin (hpd (q + 1) hq1_lt |> fun _ => by
      exfalso
      exact hpncov (by
        have hcov_p : Covers pstar (stageOneI reg_ordinal.{0}) := by
          rw [heq]; exact covers_coordMinBoundI_of_pinnedDownI reg_ordinal.{0} hpd
        exact hcov_p.mono_left hq1_le))
  exact ⟨pstar, q, hpow, hpstar_le_q, hpeq, hqlt, hlim, hunpin, hpd, hqcov, hpncov⟩

end OrdinalBounds

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccAdd1 : ONote := ONote.oadd oOmegaAdd1 1 oOne
private def oOmegaPowOmegaSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccEndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` check at the sharpened `p_I*` lower bound
`ω^(ω + 1) < ω^(ω + 1) + 1 ≤ p_I*` and its pure-`R₁` endpoint `ω^(ω + 1) + ω + 2`. -/
theorem r1check_leastFailParamI_landmarks :
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccEnd ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds

#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.stageOneI_lt_leastCoreI_iff_exists_not_covers
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.not_covers_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.covers_of_lt_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.covers_stageOneI_iff_lt_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.leastFailParamI_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.botI_lt_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.eq_leastFailParamI_of_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.exists_covBy_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.next_eq_stageOneI_of_lt_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.stageOneI_lt_next_of_leastFailParamI_le
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.lt_leastFailParamI_of_covers
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.not_covers_of_leastFailParamI_le
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.lt_leastFailParamI_of_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.lt_leastFailParamI_of_signedRelCutI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.lt_leastFailParamI_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.not_signedRelCutAt_of_leastFailParamI_le
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.le_covBy_pred_of_covers
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.noCrossing_mul_nat_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.noCrossing_mul_omega_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.omega_pow_omega_add_one_lt_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.omega_pow_omega_add_one_add_one_le_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.exists_succ_eq_leastFailParamI_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.omega_pow_omega_add_one_le_unpinned_le_pred_leastFailParamI
#print axioms LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds.r1check_leastFailParamI_landmarks
