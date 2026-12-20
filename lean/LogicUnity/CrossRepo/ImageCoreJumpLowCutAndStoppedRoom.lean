import LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen
import LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot
import R1Calculator.Correctness

/-!
# Exact `StoppedRoom` characterization, `reachRoot`/`reachMax`/`minScreen` bridge, canonical `jumpLowCut`, arbitrary-`F` `HighLoss` low-band compression, and `signed_gap` trichotomy

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
extending `ImageCoreReachMaxAndMinimalScreen` and `ImageCoreStoppedComponentsAndJumpRoot`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Exact characterization of `StoppedRoom`:**
   - `posCoreI_of_stoppedRoom` & `leastPosCoreI_le_of_stoppedRoom`: every nonempty-below `d`
     satisfying `StoppedRoom d` is a positive core (`PosCoreI d`), hence `D ≤ d`.
   - `not_stoppedRoom_stageOneI_of_lt_D`: if `S < D`, then `¬ StoppedRoom S`.
   - `stoppedRoom_le_D_iff`: for `d ≤ D`, `StoppedRoom d ↔ ∀ p < d, posNext p < d`.
   - `stoppedRoom_D_iff_jumpThreshold_eq_D` & `stoppedRoom_D_iff_proper_limit`:
     `StoppedRoom D ↔ J = D ↔ ∀ n, positive reg n < D`.
   - `stoppedRoom_stageOneI_iff_of_le_D`: when `S ≤ D`, `StoppedRoom S ↔ S = D ∧ J = D`.

2. **Bridge between `reachRoot`, `reachMax`, and `minScreen` on `Iio D`:**
   - `mem_Icc_reachMax_iff_reachRoot_eq`: for `Stopped r < D` and `x < D`,
     `x ∈ [r, reachMax reg r] ↔ reachRoot reg x = r` (disjoint closed-interval partition of `Iio D`).
   - `reachRoot_reachMax` & `reachMax_le_reachMax_reachRoot`: `reachRoot reg (reachMax reg x) = reachRoot reg x`.
   - `minScreen_lt_iff_forall_lt_of_stopped`: for nonempty `F ⊆ Iio D` and `Stopped a ≤ D`,
     `minScreen reg F < a ↔ ∀ x ∈ F, x < a`.
   - `reachRoot_minScreen_mem`: `reachRoot reg (minScreen reg F) = reachRoot reg p` for some `p ∈ F`.

3. **Canonical `jumpLowCut reg`, single-component `[jumpLowCut reg, J)`, arbitrary-`F` `HighLoss` compression, and `signed_gap` trichotomy:**
   - `jumpLowCut reg ≤ J` is always `Stopped`, equals `J` iff `Stopped J` and `J` is a limit (or `botI reg`),
     equals `D` iff `J = D`, and places the entire half-open interval `[jumpLowCut reg, J)` inside the
     single `Reach`-component `[jumpLowCut reg, reachBound reg (jumpLowCut reg))`.
   - `not_escapeAt_lt_jumpLowCut` & `jumpLowCut_le_of_escapeAt`: unconditionally in ZFC,
     no `p < jumpLowCut reg` escapes (`ClosedHead D p ∧ ¬ EscapeAt D p`).
   - `highLoss_compress_lt_jumpLowCut` & `highLoss_singleton_of_lt_jumpLowCut`: unconditionally in ZFC,
     for EVERY `HighLoss D F G` (arbitrary `F ⊆ Iio D`), all parameters `< jumpLowCut reg` compress
     into a single point `b < D` (`HighLoss D (insert b (F.filter (jumpLowCut reg ≤ ·))) G`),
     collapsing to a singleton when `F ⊆ Iio (jumpLowCut reg)`.
   - `signed_gap_jumpLowCut_trichotomy`: any gap `D < C` falls into either
     (1) `¬ CofinalSignedCopy reg D` via singleton `HighLoss D {b} G`,
     (2) `CofinalSignedCopy reg D ∧ J < D` with a compressed `HighLoss D (insert b F') G` (`F' ⊆ [jumpLowCut reg, D)` nonempty), or
     (3) `J < D` with an escaping head `p ∈ [jumpLowCut reg, D)`.

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreHighLossCompression
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open ImageCoreStoppedComponentsAndJumpRoot

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t x y z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg

/-! ### 1. Exact characterization of `StoppedRoom` -/

section StoppedRoomCharacterization

/-- Every `d` with some element strictly below it that satisfies `StoppedRoom d` is a `PosCoreI`. -/
theorem posCoreI_of_stoppedRoom (hne : ∃ p, p < d) (hroom : StoppedRoom d) : PosCoreI d := by
  classical
  intro H
  let L := H.filter (· < d)
  by_cases hL : L.Nonempty
  · let p := L.max' hL
    have hp_lt : p < d := (Finset.mem_filter.mp (L.max'_mem hL)).2
    obtain ⟨a, b, hpa, _, hcov, hbd⟩ := hroom p hp_lt
    obtain ⟨f, hf, hflt⟩ := hcov H
    refine ⟨f, ⟨hf.1, fun x hx hxd => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans hbd⟩
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hxd⟩
    exact hf.2.1 x hx ((Finset.le_max' L x hxL).trans_lt hpa)
  · obtain ⟨p, hpd⟩ := hne
    obtain ⟨a, b, _, _, hcov, hbd⟩ := hroom p hpd
    obtain ⟨f, hf, hflt⟩ := hcov H
    refine ⟨f, ⟨hf.1, fun x hx hxd => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans hbd⟩
    exfalso
    exact hL ⟨x, Finset.mem_filter.mpr ⟨hx, hxd⟩⟩

include reg

theorem leastPosCoreI_le_of_stoppedRoom (hne : ∃ p, p < d) (hroom : StoppedRoom d) : D ≤ d :=
  leastPosCoreI_le reg (posCoreI_of_stoppedRoom hne hroom)

theorem not_stoppedRoom_of_lt_D (hbot : botI reg < d) (hdD : d < D) : ¬ StoppedRoom d :=
  fun hroom => hdD.not_ge (leastPosCoreI_le_of_stoppedRoom reg ⟨botI reg, hbot⟩ hroom)

theorem not_stoppedRoom_stageOneI_of_lt_D (hSD : S < D) : ¬ StoppedRoom S :=
  not_stoppedRoom_of_lt_D reg (botI_lt_stageOneI reg) hSD

/-- For every `d ≤ D`, `StoppedRoom d` is equivalent to `posNext`-closure below `d`. -/
theorem stoppedRoom_le_D_iff (hdD : d ≤ D) :
    StoppedRoom d ↔ ∀ p < d, posNext p < d := by
  constructor
  · intro hroom p hpd
    obtain ⟨a, b, hpa, _, hcov, hbd⟩ := hroom p hpd
    have hpD : p < D := hpd.trans_le hdD
    have cp : (Set.Iio p).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hpD)
    have hcovp : PosCovers p b := posCovers_mono_left hpa.le hcov
    exact ((posNext_spec reg cp).2.2.1 b hcovp).trans_lt hbd
  · intro hnext p hpd
    have hpD : p < D := hpd.trans_le hdD
    let r := reachRoot reg p
    have hrD : r < D := reachRoot_lt_D reg hpD
    have hrp : r ≤ p := reachRoot_le reg p
    let a := reachBound reg r
    have hpa : p < a := lt_reachBound_reachRoot reg hpD
    have hsa : Stopped a := stopped_reachBound_of_stopped reg hrD (stopped_reachRoot reg p)
    have ha_le_next_r : a ≤ posNext r := reachBound_le_posNext reg hrD
    have cr : (Set.Iio r).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hrD)
    have cp : (Set.Iio p).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hpD)
    have hnext_r_le_p : posNext r ≤ posNext p :=
      (posNext_spec reg cr).2.2.1 (posNext p) (posCovers_mono_left hrp (posNext_spec reg cp).2.1)
    have had : a < d := (ha_le_next_r.trans hnext_r_le_p).trans_lt (hnext p hpd)
    have haD : a < D := had.trans_le hdD
    have ca : (Set.Iio a).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans haD)
    exact ⟨a, posNext a, hpa, hsa, (posNext_spec reg ca).2.1, hnext a had⟩

/-- `StoppedRoom D` holds iff `jumpThreshold reg = D` (equivalently, the positive sequence is a
proper limit below `D`). -/
theorem stoppedRoom_D_iff_jumpThreshold_eq_D : StoppedRoom D ↔ J = D := by
  rw [stoppedRoom_le_D_iff reg le_rfl,
    forall_posNext_lt_D_iff_proper_limit reg,
    jumpThreshold_eq_D_iff_proper_limit reg]

theorem stoppedRoom_D_iff_proper_limit : StoppedRoom D ↔ ∀ n, positive reg n < D := by
  rw [stoppedRoom_D_iff_jumpThreshold_eq_D reg, jumpThreshold_eq_D_iff_proper_limit reg]

/-- When `S ≤ D`, `StoppedRoom S` holds iff `S = D` and `jumpThreshold reg = D`. -/
theorem stoppedRoom_stageOneI_iff_of_le_D (hSD : S ≤ D) :
    StoppedRoom S ↔ S = D ∧ J = D := by
  constructor
  · intro hroom
    have hDS : D ≤ S := leastPosCoreI_le_of_stoppedRoom reg ⟨botI reg, botI_lt_stageOneI reg⟩ hroom
    have heq : S = D := le_antisymm hSD hDS
    exact ⟨heq, (stoppedRoom_D_iff_jumpThreshold_eq_D reg).mp (heq ▸ hroom)⟩
  · rintro ⟨hSD', hJD⟩
    rw [hSD']
    exact (stoppedRoom_D_iff_jumpThreshold_eq_D reg).mpr hJD

theorem stageOneI_eq_leastCoreI_of_eq_D_and_jumpThreshold_eq_D
    (hSD : S = D) (hJD : J = D) : S = C :=
  collapse_of_stoppedRoom reg
    ((stoppedRoom_stageOneI_iff_of_le_D reg hSD.le).mpr ⟨hSD, hJD⟩)

end StoppedRoomCharacterization

/-! ### 2. Bridge between `reachRoot`, `reachMax`, and `minScreen` on `Iio D` -/

section ReachRootMaxScreenBridge

include reg

/-- Disjoint closed-interval component partition of `Iio D`:
for `Stopped r < D` and any `x`, `x ∈ [r, reachMax reg r]` iff `reachRoot reg x = r`. -/
theorem mem_Icc_reachMax_iff_reachRoot_eq (hs : Stopped r) (hrD : r < D) :
    (r ≤ x ∧ x ≤ reachMax reg r) ↔ reachRoot reg x = r := by
  constructor
  · rintro ⟨hrx, hxmax⟩
    have hxlt : x < reachBound reg r := hxmax.trans_lt (reachMax_lt_reachBound reg hrD)
    exact reachRoot_eq_of_mem_component reg hs hrD hrx hxlt
  · intro heq
    have hrx : r ≤ x := heq ▸ reachRoot_le reg x
    have hreach : Reach r x := heq ▸ reach_reachRoot reg x
    exact ⟨hrx, reach_le_reachMax reg hrD hreach⟩

/-- `reachMax` stays inside the same `Reach`-component (`reachRoot`). -/
theorem reachRoot_reachMax (hxD : x < D) :
    reachRoot reg (reachMax reg x) = reachRoot reg x :=
  reachRoot_eq_of_stopped_reach reg (stopped_reachRoot reg x)
    ((reach_reachRoot reg x).trans (reach_reachMax reg hxD))

theorem reachMax_le_reachMax_reachRoot (hxD : x < D) :
    reachMax reg x ≤ reachMax reg (reachRoot reg x) :=
  reach_le_reachMax reg (reachRoot_lt_D reg hxD)
    ((reach_reachRoot reg x).trans (reach_reachMax reg hxD))

/-- For any nonempty `F ⊆ Iio D` and any `Stopped a ≤ D`, `minScreen reg F < a` holds iff every
element of `F` lies strictly below `a`. -/
theorem minScreen_lt_iff_forall_lt_of_stopped (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D)
    (hs : Stopped a) (haD : a ≤ D) :
    minScreen reg F < a ↔ ∀ x ∈ F, x < a := by
  constructor
  · intro hlt x hx
    exact (le_reachMax reg (hF x hx)).trans_lt ((reachMax_le_minScreen reg hne hx).trans_lt hlt)
  · intro hFa
    obtain ⟨p, hpF, hpeq⟩ := exists_mem_reachMax_eq_minScreen reg hne
    rw [← hpeq]
    exact (stopped_iff_reachMax_lt reg haD).mp hs p (hFa p hpF)

/-- The `Reach`-root of `minScreen reg F` is the `Reach`-root of some element of `F`. -/
theorem reachRoot_minScreen_mem (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    ∃ p ∈ F, reachRoot reg (minScreen reg F) = reachRoot reg p := by
  obtain ⟨p, hpF, hpeq⟩ := exists_mem_reachMax_eq_minScreen reg hne
  exact ⟨p, hpF, hpeq ▸ reachRoot_reachMax reg (hF p hpF)⟩

end ReachRootMaxScreenBridge

/-! ### 3. Canonical `jumpLowCut reg`, single-component `[jumpLowCut reg, J)`, arbitrary-`F` `HighLoss` compression, and `signed_gap` trichotomy -/

section JumpLowCutAndHighLoss

include reg

/-- The canonical low-band cutoff `jumpLowCut reg ≤ jumpThreshold reg`:
- if `Stopped J` and `J` has no immediate predecessor (limit or `botI reg`), it is `J`;
- if `Stopped J` and `q ⋖ J`, it is `reachRoot reg q`;
- if `¬ Stopped J`, it is `reachRoot reg J`. -/
noncomputable def jumpLowCut : Ω :=
  open Classical in
  if Stopped J then
    if h : ∃ q, q ⋖ J then reachRoot reg (Classical.choose h) else J
  else reachRoot reg J

omit [WellFoundedLT Ω] reg in
private theorem covBy_unique {q₁ q₂ c : Ω} (h₁ : q₁ ⋖ c) (h₂ : q₂ ⋖ c) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact (h₁.2 hlt h₂.lt).elim
  · exact heq
  · exact (h₂.2 hgt h₁.lt).elim

omit [WellFoundedLT Ω] reg in
private theorem not_exists_covBy_iff_limit {c : Ω} :
    (¬ ∃ q, q ⋖ c) ↔ ∀ r < c, ∃ y, r < y ∧ y < c := by
  constructor
  · intro hne r hrc
    by_contra h
    push Not at h
    exact hne ⟨r, hrc, fun y hry hyc => (h y hry).not_gt hyc⟩
  · rintro hlim ⟨q, hqlt, hqcov⟩
    obtain ⟨y, hqy, hyc⟩ := hlim q hqlt
    exact hqcov hqy hyc

theorem jumpLowCut_eq_of_stopped_limit (hsJ : Stopped J)
    (hlimJ : ∀ r < J, ∃ y, r < y ∧ y < J) : jumpLowCut reg = J := by
  unfold jumpLowCut
  rw [if_pos hsJ, dif_neg (not_exists_covBy_iff_limit.mpr hlimJ)]

theorem jumpLowCut_eq_of_stopped_pred (hsJ : Stopped J) (hcov : q ⋖ J) :
    jumpLowCut reg = reachRoot reg q := by
  unfold jumpLowCut
  have hex : ∃ q', q' ⋖ J := ⟨q, hcov⟩
  rw [if_pos hsJ, dif_pos hex]
  congr 1
  exact covBy_unique (Classical.choose_spec hex) hcov

theorem jumpLowCut_eq_of_not_stopped (hns : ¬ Stopped J) :
    jumpLowCut reg = reachRoot reg J := by
  unfold jumpLowCut
  rw [if_neg hns]

theorem jumpLowCut_le_jumpThreshold : jumpLowCut reg ≤ J := by
  by_cases hsJ : Stopped J
  · by_cases hex : ∃ q, q ⋖ J
    · obtain ⟨q, hcov⟩ := hex
      rw [jumpLowCut_eq_of_stopped_pred reg hsJ hcov]
      exact (reachRoot_le reg q).trans hcov.lt.le
    · rw [jumpLowCut_eq_of_stopped_limit reg hsJ (not_exists_covBy_iff_limit.mp hex)]
  · rw [jumpLowCut_eq_of_not_stopped reg hsJ]
    exact reachRoot_le reg J

theorem jumpLowCut_le_D : jumpLowCut reg ≤ D :=
  (jumpLowCut_le_jumpThreshold reg).trans (jumpThreshold_le_D reg)

/-- `jumpLowCut reg` is ALWAYS `Stopped` unconditionally in ZFC. -/
theorem stopped_jumpLowCut : Stopped (jumpLowCut reg) := by
  by_cases hsJ : Stopped J
  · by_cases hex : ∃ q, q ⋖ J
    · obtain ⟨q, hcov⟩ := hex
      rw [jumpLowCut_eq_of_stopped_pred reg hsJ hcov]
      exact stopped_reachRoot reg q
    · rw [jumpLowCut_eq_of_stopped_limit reg hsJ (not_exists_covBy_iff_limit.mp hex)]
      exact hsJ
  · rw [jumpLowCut_eq_of_not_stopped reg hsJ]
    exact stopped_reachRoot reg J

theorem jumpLowCut_eq_jumpThreshold_iff :
    jumpLowCut reg = J ↔ Stopped J ∧ ∀ r < J, ∃ y, r < y ∧ y < J := by
  constructor
  · intro heq
    by_cases hsJ : Stopped J
    · refine ⟨hsJ, ?_⟩
      by_cases hex : ∃ q, q ⋖ J
      · obtain ⟨q, hcov⟩ := hex
        rw [jumpLowCut_eq_of_stopped_pred reg hsJ hcov] at heq
        exact (((reachRoot_le reg q).trans_lt hcov.lt).ne heq).elim
      · exact not_exists_covBy_iff_limit.mp hex
    · exfalso
      exact hsJ (heq ▸ stopped_jumpLowCut reg)
  · rintro ⟨hsJ, hlimJ⟩
    exact jumpLowCut_eq_of_stopped_limit reg hsJ hlimJ

theorem jumpLowCut_lt_jumpThreshold_iff :
    jumpLowCut reg < J ↔ ¬ Stopped J ∨ ∃ q, q ⋖ J := by
  rw [(jumpLowCut_le_jumpThreshold reg).lt_iff_ne, ne_eq,
    jumpLowCut_eq_jumpThreshold_iff reg, not_and_or,
    ← not_exists_covBy_iff_limit, not_not]

/-- `jumpLowCut reg = D` iff `jumpThreshold reg = D` (proper-limit branch). -/
theorem jumpLowCut_eq_D_iff : jumpLowCut reg = D ↔ J = D := by
  constructor
  · intro heq
    exact le_antisymm (jumpThreshold_le_D reg) (heq ▸ jumpLowCut_le_jumpThreshold reg)
  · intro hJD
    rw [← hJD]
    exact jumpLowCut_eq_of_stopped_limit reg
      (hJD ▸ (least_blocks reg).stopped reg)
      (fun r hr => hJD ▸ leastPosCoreI_isLimit reg (hJD ▸ hr))

/-- In the successor `Stopped J` case `q ⋖ J`, `jumpLowCut reg = reachRoot reg q`,
`reachBound reg (jumpLowCut reg) = J`, and `reachMax reg (jumpLowCut reg) = q`. -/
theorem reachMax_jumpLowCut_covBy_of_stopped_pred (hsJ : Stopped J) (hcov : q ⋖ J) :
    jumpLowCut reg = reachRoot reg q ∧
      reachBound reg (jumpLowCut reg) = J ∧
      reachMax reg (jumpLowCut reg) = q := by
  have hL : jumpLowCut reg = reachRoot reg q := jumpLowCut_eq_of_stopped_pred reg hsJ hcov
  have hqJ : q < J := hcov.lt
  have hqD : q < D := hqJ.trans_le (jumpThreshold_le_D reg)
  have hLD : jumpLowCut reg < D := hL ▸ reachRoot_lt_D reg hqD
  have hrb_le : reachBound reg (jumpLowCut reg) ≤ J :=
    reachBound_le_of_stopped_lt reg hLD hsJ (hL ▸ (reachRoot_le reg q).trans_lt hqJ)
  have hq_lt_rb : q < reachBound reg (jumpLowCut reg) := hL ▸ lt_reachBound_reachRoot reg hqD
  have hrb_eq : reachBound reg (jumpLowCut reg) = J :=
    hrb_le.eq_or_lt.resolve_right (fun hlt => hcov.2 hq_lt_rb hlt)
  have hmax_cov : reachMax reg (jumpLowCut reg) ⋖ J :=
    hrb_eq ▸ reachMax_covBy_reachBound reg hLD
  exact ⟨hL, hrb_eq, covBy_unique hmax_cov hcov⟩

/-- **Single-component localization of `[jumpLowCut reg, J)`:**
unconditionally in ZFC, every `x` with `jumpLowCut reg ≤ x < J` lies in the single
`Reach`-component `[jumpLowCut reg, reachBound reg (jumpLowCut reg))` and has
`reachRoot reg x = jumpLowCut reg`. -/
theorem reachRoot_eq_jumpLowCut_of_mem_Ico (hLx : jumpLowCut reg ≤ x) (hxJ : x < J) :
    reachRoot reg x = jumpLowCut reg ∧
      Reach (jumpLowCut reg) x ∧
      x < reachBound reg (jumpLowCut reg) := by
  have hLJ : jumpLowCut reg < J := hLx.trans_lt hxJ
  have hLD : jumpLowCut reg < D := hLJ.trans_le (jumpThreshold_le_D reg)
  have hx_lt_rb : x < reachBound reg (jumpLowCut reg) := by
    by_cases hsJ : Stopped J
    · rcases (jumpLowCut_lt_jumpThreshold_iff reg).mp hLJ with hns | ⟨q, hcov⟩
      · exact (hns hsJ).elim
      · rw [(reachMax_jumpLowCut_covBy_of_stopped_pred reg hsJ hcov).2.1]
        exact hxJ
    · have hL : jumpLowCut reg = reachRoot reg J := jumpLowCut_eq_of_not_stopped reg hsJ
      have hJD : J < D := (not_stopped_jumpThreshold_anatomy reg hsJ).1
      have hJ_lt_rb : J < reachBound reg (jumpLowCut reg) :=
        hL ▸ lt_reachBound_reachRoot reg hJD
      exact hxJ.trans hJ_lt_rb
  have hreach : Reach (jumpLowCut reg) x :=
    reach_of_lt_reachBound reg hLD hLx hx_lt_rb
  exact ⟨reachRoot_eq_of_stopped_reach reg (stopped_jumpLowCut reg) hreach, hreach, hx_lt_rb⟩

theorem reachBound_jumpLowCut_ge_jumpThreshold (hLJ : jumpLowCut reg < J) :
    J ≤ reachBound reg (jumpLowCut reg) ∧
      reachBound reg (jumpLowCut reg) ≤ posNext (jumpLowCut reg) ∧
      posNext (jumpLowCut reg) < D := by
  have hLD : jumpLowCut reg < D := hLJ.trans_le (jumpThreshold_le_D reg)
  have hJ_le : J ≤ reachBound reg (jumpLowCut reg) := by
    by_cases hsJ : Stopped J
    · rcases (jumpLowCut_lt_jumpThreshold_iff reg).mp hLJ with hns | ⟨q, hcov⟩
      · exact (hns hsJ).elim
      · exact (reachMax_jumpLowCut_covBy_of_stopped_pred reg hsJ hcov).2.1.ge
    · have hL : jumpLowCut reg = reachRoot reg J := jumpLowCut_eq_of_not_stopped reg hsJ
      have hJD : J < D := (not_stopped_jumpThreshold_anatomy reg hsJ).1
      exact (hL ▸ lt_reachBound_reachRoot reg hJD).le
  exact ⟨hJ_le, reachBound_le_posNext reg hLD, posNext_lt_D_of_lt_jumpThreshold reg hLJ⟩

/-- **Unconditional non-escape below `jumpLowCut reg`:**
every `p < jumpLowCut reg` satisfies `ClosedHead D p ∧ ¬ EscapeAt D p`. -/
theorem not_escapeAt_lt_jumpLowCut (hp : p < jumpLowCut reg) :
    ClosedHead D p ∧ ¬ EscapeAt D p := by
  by_cases hsJ : Stopped J
  · by_cases hex : ∃ q, q ⋖ J
    · obtain ⟨q, hcov⟩ := hex
      rw [jumpLowCut_eq_of_stopped_pred reg hsJ hcov] at hp
      exact not_escapeAt_of_lt_reachRoot_pred_jumpThreshold reg hcov hp
    · have hlimJ := not_exists_covBy_iff_limit.mp hex
      rw [jumpLowCut_eq_of_stopped_limit reg hsJ hlimJ] at hp
      have hne : ¬ EscapeAt D p := not_escapeAt_lt_jumpThreshold_of_stopped_limit reg hsJ hex hp
      have hpD : p < D := hp.trans_le (jumpThreshold_le_D reg)
      exact ⟨not_not.mp ((escape_iff (leastPosCoreI_posCoreI reg) hpD).not.mp hne), hne⟩
  · rw [jumpLowCut_eq_of_not_stopped reg hsJ] at hp
    exact not_escapeAt_of_lt_reachRoot_jumpThreshold_of_not_stopped reg hsJ hp

theorem jumpLowCut_le_of_escapeAt (hesc : EscapeAt D p) : jumpLowCut reg ≤ p :=
  not_lt.mp (fun hlt => (not_escapeAt_lt_jumpLowCut reg hlt).2 hesc)

/-- Every escaping head strictly below `J` lies in the single `Reach`-component of `jumpLowCut reg`. -/
theorem escapeAt_lt_jumpThreshold_reachRoot_eq_jumpLowCut (hpJ : p < J) (hesc : EscapeAt D p) :
    reachRoot reg p = jumpLowCut reg ∧ Reach (jumpLowCut reg) p := by
  have hLp : jumpLowCut reg ≤ p := jumpLowCut_le_of_escapeAt reg hesc
  have h := reachRoot_eq_jumpLowCut_of_mem_Ico reg hLp hpJ
  exact ⟨h.1, h.2.1⟩

/-- **Arbitrary-`F` `HighLoss` compression below a limit `Stopped J`:**
all parameters of `F` strictly below `J` compress into a single point `b < D`. -/
theorem highLoss_compress_below_limit_stopped_jumpThreshold
    (hsJ : Stopped J) (hlimJ : ∀ r < J, ∃ y, r < y ∧ y < J) (hloss : HighLoss D F G) :
    ∃ b < D, HighLoss D (insert b (F.filter (J ≤ ·))) G := by
  classical
  let Flow := F.filter (· < J)
  by_cases hne : Flow.Nonempty
  · let m := Flow.max' hne
    have hmJ : m < J := (Finset.mem_filter.mp (Flow.max'_mem hne)).2
    have hmD : m < D := hmJ.trans_le (jumpThreshold_le_D reg)
    let r := reachRoot reg m
    have hrJ : r < J := (reachRoot_le reg m).trans_lt hmJ
    have hrD : r < D := reachRoot_lt_D reg hmD
    let a := reachBound reg r
    have hsa : Stopped a := stopped_reachBound_of_stopped reg hrD (stopped_reachRoot reg m)
    have haJ : a < J := reachBound_lt_of_stopped_limit reg hrD hsJ hlimJ hrJ
    have hcomp := highLoss_compress_of_stopped reg hsa haJ hloss
    have hfeq : F.filter (a ≤ ·) = F.filter (J ≤ ·) := by
      ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hxF
      constructor
      · intro hax
        by_contra hlt
        have hxJ : x < J := not_le.mp hlt
        have hx_le_m : x ≤ m := Finset.le_max' Flow x (Finset.mem_filter.mpr ⟨hxF, hxJ⟩)
        exact hax.not_gt (hx_le_m.trans_lt (lt_reachBound_reachRoot reg hmD))
      · intro hJx
        exact haJ.le.trans hJx
    rw [hfeq] at hcomp
    exact ⟨posNext a, posNext_lt_D_of_lt_jumpThreshold reg haJ, hcomp⟩
  · have hfeq : F.filter (J ≤ ·) = F := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxF
      by_contra hlt
      exact hne ⟨x, Finset.mem_filter.mpr ⟨hxF, not_le.mp hlt⟩⟩
    have hbotD : botI reg < D := botI_lt_leastPosCoreI reg
    refine ⟨botI reg, hbotD, ?_⟩
    rw [hfeq]
    exact highLoss_mono_low reg (Finset.subset_insert _ _)
      (fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ hbotD) (hloss.1 x)) hloss

/-- **Arbitrary-`F` `HighLoss` compression below `reachRoot reg q` in the successor case `q ⋖ J`:**
all parameters of `F` strictly below `reachRoot reg q` compress into `posNext (reachRoot reg q) < D`. -/
theorem highLoss_compress_below_pred_jumpThreshold (hcov : q ⋖ J) (hloss : HighLoss D F G) :
    let r := reachRoot reg q
    posNext r < D ∧ HighLoss D (insert (posNext r) (F.filter (r ≤ ·))) G := by
  intro r
  have hrJ : r < J := (reachRoot_le reg q).trans_lt hcov.lt
  exact ⟨posNext_lt_D_of_lt_jumpThreshold reg hrJ,
    highLoss_compress_of_stopped reg (stopped_reachRoot reg q) hrJ hloss⟩

/-- **Unified arbitrary-`F` `HighLoss` compression below `jumpLowCut reg`:**
unconditionally in ZFC (all three `J`-cases combined), every `HighLoss D F G` compresses its
entire `< jumpLowCut reg` part into a single point `b < D`. -/
theorem highLoss_compress_lt_jumpLowCut (hloss : HighLoss D F G) :
    ∃ b < D, HighLoss D (insert b (F.filter (jumpLowCut reg ≤ ·))) G := by
  by_cases hsJ : Stopped J
  · by_cases hex : ∃ q, q ⋖ J
    · obtain ⟨q, hcov⟩ := hex
      rw [jumpLowCut_eq_of_stopped_pred reg hsJ hcov]
      obtain ⟨hnext, hcomp⟩ := highLoss_compress_below_pred_jumpThreshold reg hcov hloss
      exact ⟨posNext (reachRoot reg q), hnext, hcomp⟩
    · have hlimJ := not_exists_covBy_iff_limit.mp hex
      rw [jumpLowCut_eq_of_stopped_limit reg hsJ hlimJ]
      exact highLoss_compress_below_limit_stopped_jumpThreshold reg hsJ hlimJ hloss
  · rw [jumpLowCut_eq_of_not_stopped reg hsJ]
    have hanat := not_stopped_jumpThreshold_anatomy reg hsJ
    exact ⟨posNext (reachRoot reg J), hanat.2.2.2.2.1, hanat.2.2.2.2.2.2.2.2.1 F G hloss⟩

/-- **Unified singleton `HighLoss` collapse below `jumpLowCut reg`:**
if `F ⊆ Iio (jumpLowCut reg)`, then `HighLoss D F G` collapses to a singleton `HighLoss D {b} G`
(`b < D`), yielding `NoSignedCopyIn reg b D G` and `¬ CofinalSignedCopy reg D`. -/
theorem highLoss_singleton_of_lt_jumpLowCut
    (hF : ∀ x ∈ F, x < jumpLowCut reg) (hloss : HighLoss D F G) :
    ∃ b < D, HighLoss D {b} G ∧ NoSignedCopyIn reg b D G ∧ ¬ CofinalSignedCopy reg D := by
  obtain ⟨b, hbD, hcomp⟩ := highLoss_compress_lt_jumpLowCut reg hloss
  have hfilt : F.filter (jumpLowCut reg ≤ ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx => (hF x hx).not_ge)
  rw [hfilt] at hcomp
  change HighLoss D {b} G at hcomp
  have hno : NoSignedCopyIn reg b D G :=
    (highLoss_singleton_iff_noSignedCopyIn reg hbD hloss.2.1).mp hcomp
  refine ⟨b, hbD, hcomp, hno, fun hcof => ?_⟩
  obtain ⟨g, hcopy, hg⟩ := hcof G hloss.2.1 b hbD
  exact hno g hcopy hg

/-- Under `CofinalSignedCopy reg D`, every `HighLoss D F G` must contain a parameter `≥ jumpLowCut reg`. -/
theorem highLoss_exists_ge_jumpLowCut_of_cofinalSignedCopy
    (hcof : CofinalSignedCopy reg D) (hloss : HighLoss D F G) :
    ∃ p ∈ F, jumpLowCut reg ≤ p := by
  by_contra h
  push Not at h
  obtain ⟨_, _, _, _, hnc⟩ := highLoss_singleton_of_lt_jumpLowCut reg h hloss
  exact hnc hcof

/-- Under `CofinalSignedCopy reg D`, every nonempty `HighLoss D F G` has `jumpLowCut reg ≤ minScreen reg F`. -/
theorem highLoss_minScreen_ge_jumpLowCut_of_cofinalSignedCopy
    (hcof : CofinalSignedCopy reg D) (hne : F.Nonempty) (hloss : HighLoss D F G) :
    jumpLowCut reg ≤ minScreen reg F := by
  by_contra hlt
  have hF : ∀ x ∈ F, x < jumpLowCut reg :=
    (minScreen_lt_iff_forall_lt_of_stopped reg hne hloss.1 (stopped_jumpLowCut reg)
      (jumpLowCut_le_D reg)).mp (not_le.mp hlt)
  obtain ⟨p, hpF, hLp⟩ := highLoss_exists_ge_jumpLowCut_of_cofinalSignedCopy reg hcof hloss
  exact (hF p hpF).not_ge hLp

/-- **Unified `signed_gap` trichotomy at `jumpLowCut reg`:**
unconditionally in ZFC, any gap `D < C` falls into one of three sharply localized cases:
1. `¬ CofinalSignedCopy reg D`, witnessed by a singleton `HighLoss D {b} G` (`b < D`);
2. `CofinalSignedCopy reg D` and `J < D` (`∃ n, positive reg n = D`), witnessed by a compressed
   `HighLoss D (insert b F') G` with `b < D` and nonempty `F' ⊆ [jumpLowCut reg, D)`; or
3. `J < D` (`∃ n, positive reg n = D`) with an escaping head `p ∈ [jumpLowCut reg, D)`. -/
theorem signed_gap_jumpLowCut_trichotomy (hDC : D < C) :
    (∃ b < D, ∃ G, HighLoss D {b} G ∧ NoSignedCopyIn reg b D G ∧ ¬ CofinalSignedCopy reg D) ∨
    (CofinalSignedCopy reg D ∧ J < D ∧
      ∃ b < D, ∃ F' G, F'.Nonempty ∧ (∀ x ∈ F', jumpLowCut reg ≤ x ∧ x < D) ∧
        HighLoss D (insert b F') G) ∨
    (J < D ∧ ∃ p, jumpLowCut reg ≤ p ∧ p < D ∧ EscapeAt D p) := by
  rcases signed_gap reg hDC with ⟨F, G, hloss⟩ | ⟨hstab, p, hpD, hesc⟩
  · by_cases hcof : CofinalSignedCopy reg D
    · obtain ⟨b, hbD, hcomp⟩ := highLoss_compress_lt_jumpLowCut reg hloss
      obtain ⟨q, hqF, hLq⟩ := highLoss_exists_ge_jumpLowCut_of_cofinalSignedCopy reg hcof hloss
      let F' := F.filter (jumpLowCut reg ≤ ·)
      have hF'ne : F'.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqF, hLq⟩⟩
      have hF'mem : ∀ x ∈ F', jumpLowCut reg ≤ x ∧ x < D := fun x hx =>
        ⟨(Finset.mem_filter.mp hx).2, hloss.1 x (Finset.mem_filter.mp hx).1⟩
      have hLD : jumpLowCut reg < D := hLq.trans_lt (hloss.1 q hqF)
      have hJD : J < D :=
        (jumpThreshold_le_D reg).lt_of_ne (fun h => hLD.ne ((jumpLowCut_eq_D_iff reg).mpr h))
      exact .inr (.inl ⟨hcof, hJD, b, hbD, F', G, hF'ne, hF'mem, hcomp⟩)
    · have hnot : ¬ ∀ b < D, ∀ G, (∀ y ∈ G, D ≤ y) → ¬ HighLoss D {b} G := by
        rwa [← cofinalSignedCopy_iff_not_highLoss_singleton reg]
      push Not at hnot
      obtain ⟨b, hbD, G', hG', hsing⟩ := hnot
      have hno : NoSignedCopyIn reg b D G' :=
        (highLoss_singleton_iff_noSignedCopyIn reg hbD hG').mp hsing
      exact .inl ⟨b, hbD, G', hsing, hno, hcof⟩
  · exact .inr (.inr ⟨(jumpThreshold_lt_D_iff_stabilizes reg).mpr hstab,
      p, jumpLowCut_le_of_escapeAt reg hesc, hpD, hesc⟩)

end JumpLowCutAndHighLoss

/-! ### 4. `R1Calculator` `< ε₀` kernel verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 oThree

/-- Concrete pure-`R₁` `< ε₀` verification (`by decide`) of closed-interval component membership
`x ∈ [r, endpoint r]` and `endpoint` idempotence/nesting at `ω` (`[ω, ω+1]`) and `ω²`
(`[ω², ω²+2]`), checking `intervalCheck` inside and across component boundaries. -/
theorem r1calc_closed_component_partition :
    endpoint oZero = oZero ∧
    endpoint oOne = oOne ∧
    endpoint oOmega = oOmegaPlusOne ∧
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    endpoint oOmegaPlusTwo = oOmegaPlusTwo ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPlusOne, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    endpoint oOmegaSqPlusTwo = oOmegaSqPlusTwo ∧
    endpoint oOmegaSqPlusThree = oOmegaSqPlusThree ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom

#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.posCoreI_of_stoppedRoom
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.leastPosCoreI_le_of_stoppedRoom
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.not_stoppedRoom_of_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.not_stoppedRoom_stageOneI_of_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stoppedRoom_le_D_iff
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stoppedRoom_D_iff_jumpThreshold_eq_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stoppedRoom_D_iff_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stoppedRoom_stageOneI_iff_of_le_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stageOneI_eq_leastCoreI_of_eq_D_and_jumpThreshold_eq_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.mem_Icc_reachMax_iff_reachRoot_eq
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachRoot_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachMax_le_reachMax_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.minScreen_lt_iff_forall_lt_of_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachRoot_minScreen_mem
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_eq_of_stopped_limit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_eq_of_stopped_pred
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_eq_of_not_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_le_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_le_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.stopped_jumpLowCut
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_eq_jumpThreshold_iff
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_lt_jumpThreshold_iff
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_eq_D_iff
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachMax_jumpLowCut_covBy_of_stopped_pred
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachRoot_eq_jumpLowCut_of_mem_Ico
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.reachBound_jumpLowCut_ge_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.not_escapeAt_lt_jumpLowCut
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.jumpLowCut_le_of_escapeAt
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.escapeAt_lt_jumpThreshold_reachRoot_eq_jumpLowCut
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_compress_below_limit_stopped_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_compress_below_pred_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_compress_lt_jumpLowCut
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_singleton_of_lt_jumpLowCut
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_exists_ge_jumpLowCut_of_cofinalSignedCopy
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.highLoss_minScreen_ge_jumpLowCut_of_cofinalSignedCopy
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.signed_gap_jumpLowCut_trichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom.r1calc_closed_component_partition
