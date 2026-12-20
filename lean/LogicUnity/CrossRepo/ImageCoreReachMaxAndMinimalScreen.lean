import LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut
import R1Calculator.Correctness

/-!
# Exact greatest reach `reachMax`, laminar idempotence, canonical minimum screen `minScreen`, screen-closed `HighLoss`, and `Stopped (jumpThreshold)` escape barriers

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
after `ImageCoreJumpThresholdAndReachCut`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Exact greatest reach `reachMax reg p` (`H(p)`), successor structure of `reachBound`, and laminar idempotence:**
   - `exists_greatest_reach_covBy`: for every `p < D`, there exists `H < D` with
     `IsGreatest {z : Ω | Reach p z} H ∧ H ⋖ reachBound reg p`.
   - `reachMax reg p` is this unique greatest reachable point (`reachMax_isGreatest`,
     `reachMax_covBy_reachBound`, `reach_iff_mem_Icc_reachMax`). In particular, `reachBound reg p`
     is NEVER a limit ordinal.
   - `reachMax_laminar` & `reachBound_laminar`: if `p₁ < D` and `p₁ ≤ p₂ ≤ reachMax reg p₁`,
     then `reachMax reg p₂ ≤ reachMax reg p₁` and `reachBound reg p₂ ≤ reachBound reg p₁`.
   - `reachMax_relHardWall`: `reachMax reg p` is a relative hard wall for `Reach` above `p`.
   - `reachMax_idempotent` & `reachBound_reachMax`: `reachMax reg (reachMax reg p) = reachMax reg p`
     and `reachBound reg (reachMax reg p) = reachBound reg p`.
   - `stopped_iff_reachBound_le` & `stopped_iff_reachMax_lt`: for `a ≤ D`,
     `Stopped a ↔ ∀ p < a, reachBound reg p ≤ a` and `Stopped a ↔ ∀ p < a, reachMax reg p < a`.

2. **Canonical minimum screen `minScreen reg F` and unconditional screen-closed `HighLoss`:**
   - `screen_iff_forall_reachMax_le`: for `F ⊆ Iio D`, `Screen F b ↔ ∀ p ∈ F, reachMax reg p ≤ b`.
   - `minScreen reg F` (defined for nonempty `F ⊆ Iio D` as `(F.image (reachMax reg)).max' _`)
     satisfies `minScreen_lt_D`, `screen_minScreen`, `screen_iff_minScreen_le`,
     `reachMax_minScreen` (`reachMax reg (minScreen reg F) = minScreen reg F`), and
     `screen_insert_minScreen` (`Screen (insert (minScreen reg F) F) (minScreen reg F)`).
   - `not_highLoss_insert_minScreen_iff` & `highLoss_insert_minScreen_iff`: exact unconditional
     `HighLoss` characterization at `insert (minScreen reg F) F` for every nonempty `F ⊆ Iio D`.
   - `exists_highLoss_iff_exists_screenClosed`: `(∃ F G, HighLoss D F G)` is equivalent to
     existence of a nonempty screen-closed `F ⊆ Iio D` (`minScreen reg F ∈ F`) with `HighLoss D F G`.

3. **Sharpened `EscapeAt` obstructions via `reachMax` and `Stopped (jumpThreshold reg)`:**
   - `escapeAt_Icc_reachMax_infinite`: `p < D → EscapeAt D p → (Set.Icc p (reachMax reg p)).Infinite`.
   - `not_escapeAt_reachMax` & `closedHead_reachMax`: NO relative hard wall `reachMax reg p`
     (and hence NO `minScreen reg F`) can ever be an escaping head (`¬ EscapeAt D (reachMax reg p)`).
   - `escapeAt_stopped_jumpThreshold_covBy`: under `Stopped (jumpThreshold reg)`, any escaping head
     `p < jumpThreshold reg` forces `reachBound reg p = jumpThreshold reg` and
     `reachMax reg p ⋖ jumpThreshold reg`.
   - `not_escapeAt_lt_jumpThreshold_of_stopped_limit`: under `Stopped (jumpThreshold reg)` with
     `jumpThreshold reg` a limit, NO `p < jumpThreshold reg` can be an escaping head
     (strictly weakening `Blocks (jumpThreshold reg)` to `Stopped (jumpThreshold reg)`).
   - `escapeAt_lt_jumpThreshold_unique_reachMax`: under `Stopped (jumpThreshold reg)`, any two
     escaping heads below `jumpThreshold reg` have the exact same `reachMax`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** verifying `endpoint` idempotence and
   laminar nesting at concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreHighLossCompression
open ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg

/-! ### 1. Exact greatest reach `reachMax reg p`, successor structure of `reachBound`, and laminarity -/

section ReachMax

include reg

/-- `botI reg < D` in every `Reg Ω` well-order. -/
theorem botI_lt_leastPosCoreI : botI reg < D := by
  refine (botI_le reg D).lt_of_ne ?_
  intro heq
  obtain ⟨f, _, hflt⟩ := (heq ▸ leastPosCoreI_posCoreI reg) ({botI reg} : Finset Ω)
  exact (hflt (botI reg) (Finset.mem_singleton_self _)).not_ge (botI_le reg _)

/-- Every `p < D` has a greatest reachable point `H < D`, and `H ⋖ reachBound reg p`. -/
theorem exists_greatest_reach_covBy (hp : p < D) :
    ∃ H : Ω, IsGreatest {z : Ω | Reach p z} H ∧ H ⋖ reachBound reg p := by
  obtain ⟨H, hH_lt, hpH, hstop⟩ := stop_bound (lt_reachBound reg hp) (reachBound_mem reg hp).2
  have hreachH : Reach p H := reach_of_lt_reachBound reg hp hpH hH_lt
  refine ⟨H, ⟨hreachH, fun z hz => le_of_not_gt fun hHz => hstop z hHz hz⟩, hH_lt, ?_⟩
  intro c hHc hcR
  exact hstop c hHc (reach_of_lt_reachBound reg hp (hpH.trans hHc.le) hcR)

/-- The canonical greatest reachable point `reachMax reg p` (`H(p)`) for `p < D` (with fallback `p`
outside `Iio D`). -/
noncomputable def reachMax (p : Ω) : Ω :=
  open Classical in
  if hp : p < D then Classical.choose (exists_greatest_reach_covBy reg hp) else p

theorem reachMax_isGreatest (hp : p < D) :
    IsGreatest {z : Ω | Reach p z} (reachMax reg p) := by
  unfold reachMax
  rw [dif_pos hp]
  exact (Classical.choose_spec (exists_greatest_reach_covBy reg hp)).1

theorem reachMax_covBy_reachBound (hp : p < D) :
    reachMax reg p ⋖ reachBound reg p := by
  unfold reachMax
  rw [dif_pos hp]
  exact (Classical.choose_spec (exists_greatest_reach_covBy reg hp)).2

theorem reach_reachMax (hp : p < D) : Reach p (reachMax reg p) :=
  (reachMax_isGreatest reg hp).1

theorem le_reachMax (hp : p < D) : p ≤ reachMax reg p :=
  (reach_reachMax reg hp).1

theorem reachMax_lt_reachBound (hp : p < D) : reachMax reg p < reachBound reg p :=
  (reachMax_covBy_reachBound reg hp).lt

theorem reachMax_lt_D (hp : p < D) : reachMax reg p < D :=
  (reachMax_lt_reachBound reg hp).trans (reachBound_lt_D reg hp)

theorem reachMax_lt_posNext (hp : p < D) : reachMax reg p < posNext p :=
  (reachMax_lt_reachBound reg hp).trans_le (reachBound_le_posNext reg hp)

theorem reach_le_reachMax (hp : p < D) (hr : Reach p z) : z ≤ reachMax reg p :=
  (reachMax_isGreatest reg hp).2 hr

/-- Exact interval characterization of `Reach p`: `Reach p z ↔ p ≤ z ∧ z ≤ reachMax reg p`. -/
theorem reach_iff_mem_Icc_reachMax (hp : p < D) :
    Reach p z ↔ p ≤ z ∧ z ≤ reachMax reg p := by
  constructor
  · intro hr
    exact ⟨hr.1, reach_le_reachMax reg hp hr⟩
  · rintro ⟨hpz, hzH⟩
    exact (reach_reachMax reg hp).trim hpz hzH

/-- `reachBound reg p` is never a limit ordinal (it is always the immediate successor of `reachMax reg p`). -/
theorem not_limit_reachBound (hp : p < D) :
    ¬ (∀ r < reachBound reg p, ∃ y, r < y ∧ y < reachBound reg p) := by
  intro hlim
  obtain ⟨y, hy1, hy2⟩ := hlim (reachMax reg p) (reachMax_lt_reachBound reg hp)
  exact (reachMax_covBy_reachBound reg hp).2 hy1 hy2

/-- **Relative hard wall law for `reachMax`:** no `u ∈ [p, reachMax reg p]` can reach strictly
above `reachMax reg p`. -/
theorem reachMax_relHardWall (hp : p < D) (hpu : p ≤ u) (huH : u ≤ reachMax reg p)
    (hHc : reachMax reg p < c) : ¬ Reach u c := by
  intro huc
  have hpu_reach : Reach p u := (reach_iff_mem_Icc_reachMax reg hp).mpr ⟨hpu, huH⟩
  exact hHc.not_ge (reach_le_reachMax reg hp (hpu_reach.trans huc))

/-- **Laminar nesting of `reachMax`:** if `p₁ < D` and `p₁ ≤ p₂ ≤ reachMax reg p₁`, then
`reachMax reg p₂ ≤ reachMax reg p₁`. -/
theorem reachMax_laminar (hp₁ : p₁ < D) (hle : p₁ ≤ p₂) (hbound : p₂ ≤ reachMax reg p₁) :
    reachMax reg p₂ ≤ reachMax reg p₁ := by
  have hp₂ : p₂ < D := hbound.trans_lt (reachMax_lt_D reg hp₁)
  by_contra hgt
  exact reachMax_relHardWall reg hp₁ hle hbound (not_le.mp hgt) (reach_reachMax reg hp₂)

/-- **Laminar nesting of `reachBound`:** if `p₁ < D` and `p₁ ≤ p₂ < reachBound reg p₁`, then
`reachBound reg p₂ ≤ reachBound reg p₁`. -/
theorem reachBound_laminar (hp₁ : p₁ < D) (hle : p₁ ≤ p₂) (hbound : p₂ < reachBound reg p₁) :
    reachBound reg p₂ ≤ reachBound reg p₁ := by
  have hp₂ : p₂ < D := hbound.trans (reachBound_lt_D reg hp₁)
  refine reachBound_le_of_not_reach reg hp₂ hbound.le ?_
  intro hr
  exact (reachBound_mem reg hp₁).2 ((reach_of_lt_reachBound reg hp₁ hle hbound).trans hr)

/-- **Idempotence of `reachMax`:** `reachMax reg (reachMax reg p) = reachMax reg p` for all `p < D`. -/
theorem reachMax_idempotent (hp : p < D) :
    reachMax reg (reachMax reg p) = reachMax reg p :=
  le_antisymm
    (reachMax_laminar reg hp (le_reachMax reg hp) le_rfl)
    (le_reachMax reg (reachMax_lt_D reg hp))

/-- `reachBound reg (reachMax reg p) = reachBound reg p` for all `p < D`. -/
theorem reachBound_reachMax (hp : p < D) :
    reachBound reg (reachMax reg p) = reachBound reg p := by
  have hH : reachMax reg p < D := reachMax_lt_D reg hp
  have h1 : reachMax reg p ⋖ reachBound reg (reachMax reg p) := by
    simpa only [reachMax_idempotent reg hp] using reachMax_covBy_reachBound reg hH
  have h2 : reachMax reg p ⋖ reachBound reg p := reachMax_covBy_reachBound reg hp
  rcases lt_trichotomy (reachBound reg (reachMax reg p)) (reachBound reg p) with hlt | heq | hgt
  · exact (h2.2 h1.lt hlt).elim
  · exact heq
  · exact (h1.2 h2.lt hgt).elim

/-- Exact characterization of `Stopped a` (for `a ≤ D`) via `reachBound`. -/
theorem stopped_iff_reachBound_le (haD : a ≤ D) :
    Stopped a ↔ ∀ p < a, reachBound reg p ≤ a := by
  constructor
  · intro hs p hpa
    exact reachBound_le_of_not_reach reg (hpa.trans_le haD) hpa.le (hs p hpa)
  · intro hall p hpa
    exact not_reach_of_reachBound_le reg (hpa.trans_le haD) (hall p hpa)

/-- Exact characterization of `Stopped a` (for `a ≤ D`) via `reachMax`. -/
theorem stopped_iff_reachMax_lt (haD : a ≤ D) :
    Stopped a ↔ ∀ p < a, reachMax reg p < a := by
  constructor
  · intro hs p hpa
    have hpD : p < D := hpa.trans_le haD
    exact (reachMax_lt_reachBound reg hpD).trans_le
      ((stopped_iff_reachBound_le reg haD).mp hs p hpa)
  · intro hall p hpa hreach
    exact (hall p hpa).not_ge (reach_le_reachMax reg (hpa.trans_le haD) hreach)

end ReachMax

/-! ### 2. Canonical minimum screen `minScreen reg F` and screen-closed `HighLoss` -/

section MinScreen

include reg

/-- Exact characterization of `Screen F b` for `F ⊆ Iio D` via `reachMax`. -/
theorem screen_iff_forall_reachMax_le (hF : ∀ x ∈ F, x < D) :
    Screen F b ↔ ∀ p ∈ F, reachMax reg p ≤ b := by
  constructor
  · intro hscr p hpF
    exact le_of_not_gt fun hgt => (hscr p hpF).2 (reachMax reg p) hgt (reach_reachMax reg (hF p hpF))
  · intro hall p hpF
    refine ⟨(le_reachMax reg (hF p hpF)).trans (hall p hpF), fun c hbc hr => ?_⟩
    exact hbc.not_ge ((reach_le_reachMax reg (hF p hpF) hr).trans (hall p hpF))

/-- Canonical minimum screen `minScreen reg F` for a finite set `F` (when `F` is nonempty,
defined as the maximum of `reachMax reg p` over `p ∈ F`; fallback `botI reg` on `∅`). -/
noncomputable def minScreen (F : Finset Ω) : Ω :=
  open Classical in
  if hne : F.Nonempty then (F.image (reachMax reg)).max' (hne.image _) else botI reg

theorem reachMax_le_minScreen (hne : F.Nonempty) (hpF : p ∈ F) :
    reachMax reg p ≤ minScreen reg F := by
  classical
  unfold minScreen
  rw [dif_pos hne]
  exact Finset.le_max' (F.image (reachMax reg)) (reachMax reg p) (Finset.mem_image_of_mem _ hpF)

theorem exists_mem_reachMax_eq_minScreen (hne : F.Nonempty) :
    ∃ p ∈ F, reachMax reg p = minScreen reg F := by
  classical
  unfold minScreen
  rw [dif_pos hne]
  obtain ⟨p, hpF, heq⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image (reachMax reg)) (hne.image _))
  exact ⟨p, hpF, heq⟩

theorem minScreen_lt_D (hF : ∀ x ∈ F, x < D) : minScreen reg F < D := by
  by_cases hne : F.Nonempty
  · obtain ⟨p, hpF, heq⟩ := exists_mem_reachMax_eq_minScreen reg hne
    rw [← heq]
    exact reachMax_lt_D reg (hF p hpF)
  · unfold minScreen
    rw [dif_neg hne]
    exact botI_lt_leastPosCoreI reg

theorem screen_minScreen (hF : ∀ x ∈ F, x < D) : Screen F (minScreen reg F) := by
  rw [screen_iff_forall_reachMax_le reg hF]
  intro p hpF
  exact reachMax_le_minScreen reg ⟨p, hpF⟩ hpF

theorem screen_iff_minScreen_le (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    Screen F b ↔ minScreen reg F ≤ b := by
  rw [screen_iff_forall_reachMax_le reg hF]
  constructor
  · intro hall
    obtain ⟨p, hpF, heq⟩ := exists_mem_reachMax_eq_minScreen reg hne
    exact heq ▸ hall p hpF
  · intro hle p hpF
    exact (reachMax_le_minScreen reg hne hpF).trans hle

theorem reachMax_minScreen (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    reachMax reg (minScreen reg F) = minScreen reg F := by
  obtain ⟨p, hpF, heq⟩ := exists_mem_reachMax_eq_minScreen reg hne
  rw [← heq]
  exact reachMax_idempotent reg (hF p hpF)

theorem screen_insert_minScreen (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    Screen (insert (minScreen reg F) F) (minScreen reg F) := by
  have hL : ∀ x ∈ insert (minScreen reg F) F, x < D := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ minScreen_lt_D reg hF) (hF x)
  rw [screen_iff_forall_reachMax_le reg hL]
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpF
  · exact (reachMax_minScreen reg hne hF).le
  · exact reachMax_le_minScreen reg hne hpF

theorem minScreen_insert_minScreen (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    minScreen reg (insert (minScreen reg F) F) = minScreen reg F := by
  have hL : ∀ x ∈ insert (minScreen reg F) F, x < D := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ minScreen_lt_D reg hF) (hF x)
  have hne' : (insert (minScreen reg F) F).Nonempty := ⟨minScreen reg F, Finset.mem_insert_self _ _⟩
  refine le_antisymm ?_ ?_
  · exact (screen_iff_minScreen_le reg hne' hL).mp (screen_insert_minScreen reg hne hF)
  · have h1 := reachMax_le_minScreen reg hne' (Finset.mem_insert_self (minScreen reg F) F)
    rwa [reachMax_minScreen reg hne hF] at h1

/-- Monotonicity of `HighLoss D` in the low-parameter set `F`. -/
theorem highLoss_mono_low {F' : Finset Ω} (hsub : F ⊆ F') (hF' : ∀ x ∈ F', x < D)
    (hloss : HighLoss D F G) : HighLoss D F' G := by
  refine ⟨hF', hloss.2.1, fun f hpc hflt => ?_⟩
  have hsubU : F ∪ G ⊆ F' ∪ G := Finset.union_subset_union_left hsub
  exact hloss.2.2 f (ImageCorePosStageOne.posCopy_mono_subset hpc hsubU) (fun x hx => hflt x (hsubU hx))

/-- `HighLoss D F G` implies `HighLoss D (insert (minScreen reg F) F) G`. -/
theorem highLoss_insert_minScreen_of_highLoss (hloss : HighLoss D F G) :
    HighLoss D (insert (minScreen reg F) F) G :=
  highLoss_mono_low reg (Finset.subset_insert _ _)
    (fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ minScreen_lt_D reg hloss.1) (hloss.1 x))
    hloss

/-- **Unconditional exact `HighLoss` equivalence at `insert (minScreen reg F) F`:**
for every nonempty `F ⊆ Iio D` and `G ⊆ Ici D`, letting `b := minScreen reg F`,
`¬ HighLoss D (insert b F) G` holds iff `G` has a signed copy in `(b, D)` preserving
`TerminalType (insert b F) D` forward. -/
theorem not_highLoss_insert_minScreen_iff (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D)
    (hG : ∀ y ∈ G, D ≤ y) :
    let b := minScreen reg F
    ¬ HighLoss D (insert b F) G ↔
      ∃ g, Copy (botI reg) G g ∧
        ∀ y ∈ G, b < g y ∧ g y < D ∧
          ∀ xs l, TerminalType (insert b F) D xs l → TerminalType (insert b F) (g y) xs l :=
  not_highLoss_iff_posTerminal_copy_screen reg (screen_insert_minScreen reg hne hF)
    (minScreen_lt_D reg hF) (Finset.mem_insert_self _ _) hG

/-- Contrapositive exact characterization of `HighLoss D (insert (minScreen reg F) F) G`. -/
theorem highLoss_insert_minScreen_iff (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D)
    (hG : ∀ y ∈ G, D ≤ y) :
    let b := minScreen reg F
    HighLoss D (insert b F) G ↔
      ∀ g, Copy (botI reg) G g → (∀ y ∈ G, b < g y ∧ g y < D) →
        ∃ y ∈ G, ∃ xs l, TerminalType (insert b F) D xs l ∧ ¬ TerminalType (insert b F) (g y) xs l :=
  highLoss_iff_no_posTerminal_copy_screen reg (screen_insert_minScreen reg hne hF)
    (minScreen_lt_D reg hF) (Finset.mem_insert_self _ _) hG

/-- **Screen-closed reduction of `HighLoss`:** existence of ANY `HighLoss D F G` is equivalent
to existence of a nonempty screen-closed `F ⊆ Iio D` (`minScreen reg F ∈ F`) with `HighLoss D F G`. -/
theorem exists_highLoss_iff_exists_screenClosed :
    (∃ F G, HighLoss D F G) ↔
      ∃ F G, F.Nonempty ∧ (∀ x ∈ F, x < D) ∧ minScreen reg F ∈ F ∧ HighLoss D F G := by
  constructor
  · rintro ⟨F, G, hloss⟩
    let F1 := insert (botI reg) F
    have hne1 : F1.Nonempty := ⟨botI reg, Finset.mem_insert_self _ _⟩
    have hF1 : ∀ x ∈ F1, x < D := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ botI_lt_leastPosCoreI reg) (hloss.1 x)
    have hloss1 : HighLoss D F1 G := highLoss_mono_low reg (Finset.subset_insert _ _) hF1 hloss
    let F2 := insert (minScreen reg F1) F1
    refine ⟨F2, G, ⟨minScreen reg F1, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_insert.mp hx).elim (fun h => h ▸ minScreen_lt_D reg hF1) (hF1 x)
    · rw [minScreen_insert_minScreen reg hne1 hF1]
      exact Finset.mem_insert_self _ _
    · exact highLoss_insert_minScreen_of_highLoss reg hloss1
  · rintro ⟨F, G, _, _, _, hloss⟩
    exact ⟨F, G, hloss⟩

end MinScreen

/-! ### 3. Sharpened `EscapeAt` obstructions via `reachMax` and `Stopped (jumpThreshold reg)` -/

section EscapeObstructions

include reg

/-- Every escaping head `p < D` has an infinite canonical reach interval `[p, reachMax reg p]`. -/
theorem escapeAt_Icc_reachMax_infinite (hp : p < D) (hesc : EscapeAt D p) :
    (Set.Icc p (reachMax reg p)).Infinite := by
  classical
  obtain ⟨xs, l, us, hhead, hrec, hsuit, hreq, hesc'⟩ := hesc
  intro hfin
  obtain ⟨y, _, _, _, ys, hrep, z, hz_ys, hz_not⟩ :=
    hesc'.fresh hrec hsuit hreq hp hfin.toFinset
  have hreach : Reach p z := reply_reach hhead hsuit hrep hz_ys
  exact hz_not (hfin.mem_toFinset.mpr (Set.mem_Icc.mpr ⟨hreach.1, reach_le_reachMax reg hp hreach⟩))

/-- Every escaping head `p < D` strictly reaches beyond itself (`p < reachMax reg p`). -/
theorem lt_reachMax_of_escapeAt (hp : p < D) (hesc : EscapeAt D p) :
    p < reachMax reg p := by
  refine (le_reachMax reg hp).lt_of_ne ?_
  intro heq
  have hinf := escapeAt_Icc_reachMax_infinite reg hp hesc
  rw [← heq, Set.Icc_self] at hinf
  exact hinf (Set.finite_singleton p)

/-- **No relative hard wall `reachMax reg p` can be an escaping head (unconditional in ZFC).** -/
theorem not_escapeAt_reachMax (hp : p < D) : ¬ EscapeAt D (reachMax reg p) := by
  intro hesc
  have hlt := lt_reachMax_of_escapeAt reg (reachMax_lt_D reg hp) hesc
  rw [reachMax_idempotent reg hp] at hlt
  exact lt_irrefl _ hlt

/-- Every `reachMax reg p` (`p < D`) is a closed head (`ClosedHead D (reachMax reg p)`). -/
theorem closedHead_reachMax (hp : p < D) : ClosedHead D (reachMax reg p) := by
  have h := not_escapeAt_reachMax reg hp
  rw [escape_iff (leastPosCoreI_posCoreI reg) (reachMax_lt_D reg hp)] at h
  exact of_not_not h

/-- No canonical minimum screen `minScreen reg F` (for nonempty `F ⊆ Iio D`) can be an escaping head. -/
theorem not_escapeAt_minScreen (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    ¬ EscapeAt D (minScreen reg F) := by
  obtain ⟨p, hpF, heq⟩ := exists_mem_reachMax_eq_minScreen reg hne
  rw [← heq]
  exact not_escapeAt_reachMax reg (hF p hpF)

/-- Every canonical minimum screen `minScreen reg F` (for nonempty `F ⊆ Iio D`) is a closed head. -/
theorem closedHead_minScreen (hne : F.Nonempty) (hF : ∀ x ∈ F, x < D) :
    ClosedHead D (minScreen reg F) := by
  obtain ⟨p, hpF, heq⟩ := exists_mem_reachMax_eq_minScreen reg hne
  rw [← heq]
  exact closedHead_reachMax reg (hF p hpF)

/-- **Sharpened `Stopped (jumpThreshold reg)` escape barrier:**
if `Stopped (jumpThreshold reg)` holds and `p < jumpThreshold reg` is an escaping head, then
`reachBound reg p = jumpThreshold reg` and `reachMax reg p ⋖ jumpThreshold reg`. -/
theorem escapeAt_stopped_jumpThreshold_covBy (hstop : Stopped (jumpThreshold reg))
    (hpJ : p < jumpThreshold reg) (hesc : EscapeAt D p) :
    reachBound reg p = jumpThreshold reg ∧ reachMax reg p ⋖ jumpThreshold reg := by
  have hpD : p < D := hpJ.trans_le (jumpThreshold_le_D reg)
  have hJle : jumpThreshold reg ≤ reachBound reg p :=
    (escapeAt_reachBound_ge_jumpThreshold reg hpD hesc).1
  have hleJ : reachBound reg p ≤ jumpThreshold reg :=
    (stopped_iff_reachBound_le reg (jumpThreshold_le_D reg)).mp hstop p hpJ
  have heq : reachBound reg p = jumpThreshold reg := le_antisymm hleJ hJle
  exact ⟨heq, heq ▸ reachMax_covBy_reachBound reg hpD⟩

/-- **Limit `Stopped (jumpThreshold reg)` exclusion (strictly weakening `Blocks` to `Stopped`):**
if `Stopped (jumpThreshold reg)` holds and `jumpThreshold reg` is a limit (`¬ ∃ q, q ⋖ jumpThreshold reg`),
then NO `p < jumpThreshold reg` can be an escaping head. -/
theorem not_escapeAt_lt_jumpThreshold_of_stopped_limit (hstop : Stopped (jumpThreshold reg))
    (hlim : ¬ ∃ q : Ω, q ⋖ jumpThreshold reg) (hpJ : p < jumpThreshold reg) :
    ¬ EscapeAt D p := by
  intro hesc
  exact hlim ⟨reachMax reg p, (escapeAt_stopped_jumpThreshold_covBy reg hstop hpJ hesc).2⟩

/-- Under `Stopped (jumpThreshold reg)`, any two escaping heads strictly below `jumpThreshold reg`
share the exact same `reachMax` (the unique immediate predecessor of `jumpThreshold reg`). -/
theorem escapeAt_lt_jumpThreshold_unique_reachMax (hstop : Stopped (jumpThreshold reg))
    (hp₁ : p₁ < jumpThreshold reg) (hp₂ : p₂ < jumpThreshold reg)
    (he₁ : EscapeAt D p₁) (he₂ : EscapeAt D p₂) :
    reachMax reg p₁ = reachMax reg p₂ := by
  have hc₁ : reachMax reg p₁ ⋖ jumpThreshold reg :=
    (escapeAt_stopped_jumpThreshold_covBy reg hstop hp₁ he₁).2
  have hc₂ : reachMax reg p₂ ⋖ jumpThreshold reg :=
    (escapeAt_stopped_jumpThreshold_covBy reg hstop hp₂ he₂).2
  rcases lt_trichotomy (reachMax reg p₁) (reachMax reg p₂) with hlt | heq | hgt
  · exact (hc₁.2 hlt hc₂.lt).elim
  · exact heq
  · exact (hc₂.2 hgt hc₁.lt).elim

end EscapeObstructions

/-! ### 4. `R1Calculator` `< ε₀` kernel verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 oZero
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
`endpoint` (the pure-`R₁` analogue of `reachMax`) is idempotent (`endpoint (endpoint α) = endpoint α`)
and laminar (`ω² ≤ ω²+1 ≤ endpoint ω² → endpoint (ω²+1) ≤ endpoint ω²`) at concrete landmarks. -/
theorem r1calc_endpoint_idempotent_and_laminar :
    endpoint oZero = oZero ∧
    endpoint oOmega = oOmegaPlusOne ∧
    endpoint (endpoint oOmega) = endpoint oOmega ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint (endpoint oOmegaSq) = endpoint oOmegaSq ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall ∧
    endpoint (endpoint oOmegaPowOmega) = endpoint oOmegaPowOmega ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaWall, by decide⟩ = true := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen

#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.botI_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.exists_greatest_reach_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_isGreatest
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_covBy_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reach_iff_mem_Icc_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.not_limit_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_relHardWall
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_laminar
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachBound_laminar
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_idempotent
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachBound_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.stopped_iff_reachBound_le
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.stopped_iff_reachMax_lt
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.screen_iff_forall_reachMax_le
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.minScreen_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.screen_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.screen_iff_minScreen_le
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.reachMax_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.screen_insert_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.minScreen_insert_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.highLoss_mono_low
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.highLoss_insert_minScreen_of_highLoss
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.not_highLoss_insert_minScreen_iff
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.highLoss_insert_minScreen_iff
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.exists_highLoss_iff_exists_screenClosed
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.escapeAt_Icc_reachMax_infinite
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.lt_reachMax_of_escapeAt
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.not_escapeAt_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.closedHead_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.not_escapeAt_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.closedHead_minScreen
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.escapeAt_stopped_jumpThreshold_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.not_escapeAt_lt_jumpThreshold_of_stopped_limit
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.escapeAt_lt_jumpThreshold_unique_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen.r1calc_endpoint_idempotent_and_laminar
