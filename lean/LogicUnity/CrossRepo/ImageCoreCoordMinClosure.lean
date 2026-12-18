import LogicUnity.CrossRepo.ImageCoreStageOne
import LogicUnity.CrossRepo.ImageCoreNoCrossingShift
import LogicUnity.CrossRepo.JointPinsStageOne
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Coordinatewise-Minimal Bound `S_min^I`,
# `PinnedBelowI` Elimination, `PLAllI`-Free Core Reduction, and Universal
# `NoCrossing`-Shift Pinning Closure up to `ω^(ω + 1)`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side
`S_I ≤ S_min^I ≤ C_I`), unconditionally in ZFC (no normal measure or large-cardinal hypothesis).

## Main results

1. **Coordinatewise-minimal signed copies (`CoordMinimalI`) and intermediate bound `S_min^I`:**
   - `CoordMinimalI`, `exists_coordMinimalI_le`, `coordMinimalI_lt_coreI`,
     `leastTopTypeParam_exists_coordMinimalI`.
   - `coordMinSetI`, `coordMinBoundI` (`S_min^I`), `Iio_coordMinBoundI_eq`,
     `stageOneI_le_coordMinBoundI`, `coordMinBoundI_le_leastCoreI`,
     `stageOneI_eq_leastCoreI_iff_split` (`S_I = C_I ↔ S_I = S_min^I ∧ S_min^I = C_I`).
   - `PLAllI`, `stageOneI_eq_coordMinBoundI_of_plAllI`,
     `exists_incomparable_coordMinimalI_of_stageOneI_lt_coordMinBoundI`
     (`S_I < S_min^I` implies two coordinatewise-incomparable `CoordMinimalI` copies of a single
     finite set, refuting `PLAllI`).
   - `coordMinBoundI_not_covBy`, `coordMinBoundI_isSuccLimit_ordinal`,
     `coordMinBoundI_cof_eq_aleph0`, `coordMinBoundI_eq_leastCoreI_iff_coreI`,
     `coordMinBoundI_eq_leastCoreI_iff_next_eq`.

2. **Finite `Copy botI`-pinning (`PinnedBelowI`, `PinnedDownI`), per-set elimination,
   `PLAllI`-free core reduction, and the unconditional `S_I < C_I` dichotomy:**
   - `PinnedBelowI`, `PinnedDownI`, `pinnedBelowI_lt_stageOneI`,
     `pinnedBelowI_of_leastTopType`, `exists_pinnedBelowI_ge_of_lt_stageOneI`
     (`PinnedBelowI` is cofinal in `S_I`), `pinnedBelowI_botI`, `pinnedBelowI_of_covBy`,
     `pinnedBelowI_zero`, `pinnedBelowI_add_one`.
   - `coordMinimalI_lt_coordMinBoundI_of_pinned_params` &
     `covers_coordMinBoundI_of_pinned_params`: any finite set `F` whose `< a` parameters are
     all `PinnedBelowI` has every `CoordMinimalI a F` copy strictly below `S_min^I`.
   - `exists_unpinned_param_of_not_covers_coordMinBoundI`: any witness `F` to
     `¬ Covers S_min^I S_min^I` must contain an unpinned parameter `< S_min^I`.
   - `covers_coordMinBoundI_of_pinnedDownI`, `coreI_of_pinnedDownI_coordMinBoundI`,
     `stageOneI_eq_leastCoreI_of_pinnedDownI_coordMinBoundI`: **`PLAllI`-free core reduction**
     (`PinnedDownI S_min^I → S_I = S_min^I = C_I`).
   - `stageOneI_lt_leastCoreI_dichotomy`: unconditional `S_I < C_I` dichotomy — either
     `S_I < S_min^I` (with incomparable `CoordMinimalI` copies refuting `PLAllI`), or
     `S_I = S_min^I < C_I` with a least unpinned limit point `p* < S_I` satisfying
     `PinnedDownI p*` and `Covers p* S_I` (and `p* ≤ q` for the least failing successor
     threshold `q + 1` of `ImageCoreStageOne`).

3. **Universal `NoCrossing`-shift closure of `PinnedBelowI` and `PinnedDownI (ω^(ω + 1))`:**
   - `pinnedBelowI_add_of_noCrossing_succ`, `pinnedDownI_add_of_noCrossing_succ`,
     `pinnedDownI_mul_omega_of_noCrossing_succ`.
   - `pinnedDownI_omega`, `pinnedDownI_omega_pow_nat`, `pinnedDownI_omega_pow_omega`,
     `pinnedDownI_omega_pow_omega_add_one` (unconditional in ZFC).
   - `omega_pow_omega_add_one_le_unpinned_limit_of_eq_coordMinBoundI`: in Branch 2
     (`S_I = S_min^I < C_I`), the least unpinned limit ordinal satisfies
     `ω^(ω + 1) ≤ p* < S_I`.

4. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreCoordMinClosure

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ### 1. `CoordMinimalI` and the intermediate bound `S_min^I` -/

section CoordMinI
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A signed copy `h` of `F` fixing `< a` is **coordinatewise minimal** (`CoordMinimalI a F h`)
if no other `Copy a F h'` lies coordinatewise `≤ h` on `F` without agreeing with `h` on all of `F`. -/
def CoordMinimalI (a : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  Copy a F h ∧ ∀ h', Copy a F h' → (∀ p ∈ F, h' p ≤ h p) → ∀ p ∈ F, h' p = h p

/-- Every signed copy `h₀` of a finite set `F` admits a coordinatewise-minimal signed copy
`h ≤ h₀` on `F` (unconditional in ZFC, via `WellFoundedLT` on `Fin F.card → Ω`). -/
theorem exists_coordMinimalI_le {a : Ω} {F : Finset Ω} {h₀ : Ω → Ω} (hh₀ : Copy a F h₀) :
    ∃ h, CoordMinimalI a F h ∧ ∀ p ∈ F, h p ≤ h₀ p := by
  classical
  let e : Fin F.card ≃ {x // x ∈ F} := F.equivFin.symm
  let S : Set (Fin F.card → Ω) :=
    {u | ∃ h, Copy a F h ∧ (∀ p ∈ F, h p ≤ h₀ p) ∧ ∀ i : Fin F.card, h (e i).1 = u i}
  have hne : S.Nonempty := ⟨fun i => h₀ (e i).1, h₀, hh₀, fun _ _ => le_rfl, fun _ => rfl⟩
  obtain ⟨u, ⟨h, hh, hhle, hhu⟩, hmin⟩ :=
    (JointPinsStageOne.coordLt_wf (Ω := Ω) F.card).has_min S hne
  refine ⟨h, ⟨hh, fun h' hh' hle => ?_⟩, hhle⟩
  by_contra hne_eq
  push Not at hne_eq
  obtain ⟨p₀, hp₀, hneq⟩ := hne_eq
  let u' : Fin F.card → Ω := fun i => h' (e i).1
  have hu'_mem : u' ∈ S :=
    ⟨h', hh', fun p hp => (hle p hp).trans (hhle p hp), fun _ => rfl⟩
  have hu'_lt : JointPinsStageOne.CoordLt u' u := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [← hhu i]
      exact hle (e i).1 (e i).2
    · refine ⟨e.symm ⟨p₀, hp₀⟩, ?_⟩
      have h1 : u' (e.symm ⟨p₀, hp₀⟩) = h' p₀ := by simp [u']
      have h2 : u (e.symm ⟨p₀, hp₀⟩) = h p₀ := by rw [← hhu]; simp
      rw [h1, h2]
      exact lt_of_le_of_ne (hle p₀ hp₀) hneq
  exact hmin u' hu'_mem hu'_lt

/-- Helper: composing a `Copy c (F.image h) g` with `Copy a F h` when `a ≤ c` gives `Copy a F (g ∘ h)`. -/
lemma copy_comp_of_le {a c : Ω} {F : Finset Ω} {h g : Ω → Ω}
    (hac : a ≤ c) (hh : Copy a F h) (hg : Copy c (F.image h) g) :
    Copy a F (g ∘ h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hpq
    exact hg.1 (h p) (Finset.mem_image_of_mem h hp) (h q) (Finset.mem_image_of_mem h hq)
      (hh.1 p hp q hq hpq)
  · intro p hp hpa
    have hhp : h p = p := hh.2.1 p hp hpa
    simp only [Function.comp_apply, hhp]
    exact hg.2.1 p (by rw [← hhp]; exact Finset.mem_image_of_mem h hp) (hpa.trans_le hac)
  · intro ys m hys
    have hys' : ∀ y ∈ ys.map h, y ∈ F.image h := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem h (hys x hx)
    rw [hh.2.2 ys m hys, hg.2.2 (ys.map h) m hys', List.map_map]

/-- Every `CoordMinimalI a F` copy lies strictly below any `CoreI c` with `a ≤ c`. -/
theorem coordMinimalI_lt_coreI {a c : Ω} {F : Finset Ω} {h : Ω → Ω}
    (hac : a ≤ c) (hc : CoreI c) (hh : CoordMinimalI a F h) :
    ∀ p ∈ F, h p < c := by
  classical
  obtain ⟨g, hg, hglt⟩ := hc (F.image h)
  have hcomp : Copy a F (g ∘ h) := copy_comp_of_le hac hh.1 hg
  have hle : ∀ p ∈ F, (g ∘ h) p ≤ h p := by
    intro p hp
    by_cases hlt : h p < c
    · simp only [Function.comp_apply, hg.2.1 (h p) (Finset.mem_image_of_mem h hp) hlt, le_rfl]
    · exact ((hglt (h p) (Finset.mem_image_of_mem h hp)).trans_le (not_lt.mp hlt)).le
  have heq : ∀ p ∈ F, (g ∘ h) p = h p := hh.2 (g ∘ h) hcomp hle
  intro p hp
  rw [← heq p hp]
  exact hglt (h p) (Finset.mem_image_of_mem h hp)

/-- Every `LeastTopTypeParam a F t` is realized by a `CoordMinimalI a F` copy with top `t`. -/
theorem leastTopTypeParam_exists_coordMinimalI {a : Ω} {F : Finset Ω} {t : Ω}
    (ht : LeastTopTypeParam a F t) :
    ∃ h, CoordMinimalI a F h ∧ (∀ p ∈ F, h p ≤ t) ∧ ∃ p ∈ F, h p = t := by
  obtain ⟨h₀, hh₀, hh₀le⟩ := ht.1
  obtain ⟨h, hh, hle⟩ := exists_coordMinimalI_le hh₀
  have hle_t : ∀ p ∈ F, h p ≤ t := fun p hp => (hle p hp).trans (hh₀le p hp)
  obtain ⟨p, hp, htp⟩ := ht.2 h hh.1
  exact ⟨h, hh, hle_t, p, hp, le_antisymm (hle_t p hp) htp⟩

/-- The downward closure of all coordinates of all `CoordMinimalI (botI reg)` copies. -/
def coordMinSetI (reg : Reg Ω) : Set Ω :=
  {x : Ω | ∃ (F : Finset Ω) (h : Ω → Ω), CoordMinimalI (botI reg) F h ∧ ∃ p ∈ F, x ≤ h p}

theorem coordMinSetI_subset_Iio_leastCoreI (reg : Reg Ω) :
    coordMinSetI reg ⊆ Set.Iio (leastCoreI reg) := by
  intro x ⟨F, h, hh, p, hp, hxp⟩
  have hspec := leastCoreI_spec reg
  exact hxp.trans_lt (coordMinimalI_lt_coreI (botI_le reg _) hspec.2.2.1 hh p hp)

/-- The intermediate `I`-side bound `S_min^I`: the least strict upper bound of all
`CoordMinimalI (botI reg)` copies (`S_I ≤ S_min^I ≤ C_I`). -/
noncomputable def coordMinBoundI (reg : Reg Ω) : Ω :=
  WellFounded.min wellFounded_lt {b : Ω | ∀ x ∈ coordMinSetI reg, x < b}
    ⟨leastCoreI reg, fun _ hx => coordMinSetI_subset_Iio_leastCoreI reg hx⟩

theorem lt_coordMinBoundI_of_mem_coordMinSetI (reg : Reg Ω) {x : Ω}
    (hx : x ∈ coordMinSetI reg) : x < coordMinBoundI reg :=
  (WellFounded.min_mem wellFounded_lt {b : Ω | ∀ x ∈ coordMinSetI reg, x < b}
    ⟨leastCoreI reg, fun _ hy => coordMinSetI_subset_Iio_leastCoreI reg hy⟩) x hx

theorem coordMinBoundI_le_of_forall_lt (reg : Reg Ω) {b : Ω}
    (hb : ∀ x ∈ coordMinSetI reg, x < b) : coordMinBoundI reg ≤ b :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {b : Ω | ∀ x ∈ coordMinSetI reg, x < b} hb)

/-- Exact characterization of `Set.Iio S_min^I`: it equals `coordMinSetI reg`. -/
theorem Iio_coordMinBoundI_eq (reg : Reg Ω) :
    Set.Iio (coordMinBoundI reg) = coordMinSetI reg := by
  ext x
  constructor
  · intro hx
    have hnot : ¬ (∀ y ∈ coordMinSetI reg, y < x) := fun hall =>
      not_le_of_gt hx (coordMinBoundI_le_of_forall_lt reg hall)
    push Not at hnot
    obtain ⟨y, ⟨F, h, hh, p, hp, hyp⟩, hxy⟩ := hnot
    exact ⟨F, h, hh, p, hp, hxy.trans hyp⟩
  · exact lt_coordMinBoundI_of_mem_coordMinSetI reg

/-- `S_I ≤ S_min^I` unconditionally in ZFC. -/
theorem stageOneI_le_coordMinBoundI (reg : Reg Ω) :
    stageOneI reg ≤ coordMinBoundI reg := by
  by_contra hlt
  have hmem : coordMinBoundI reg < stageOneI reg := not_le.mp hlt
  rw [Iio_stageOneI_eq_leastTopType reg] at hmem
  obtain ⟨F, t, ht, hle⟩ := hmem
  obtain ⟨h, hh, -, p, hp, hpt⟩ := leastTopTypeParam_exists_coordMinimalI ht
  have hin : coordMinBoundI reg ∈ coordMinSetI reg := ⟨F, h, hh, p, hp, hpt ▸ hle⟩
  exact lt_irrefl _ (lt_coordMinBoundI_of_mem_coordMinSetI reg hin)

/-- `S_min^I ≤ C_I` unconditionally in ZFC. -/
theorem coordMinBoundI_le_leastCoreI (reg : Reg Ω) :
    coordMinBoundI reg ≤ leastCoreI reg :=
  coordMinBoundI_le_of_forall_lt reg (fun _ hx => coordMinSetI_subset_Iio_leastCoreI reg hx)

/-- **Two-factor split for `S_I = C_I`:** `S_I = C_I ↔ S_I = S_min^I ∧ S_min^I = C_I`. -/
theorem stageOneI_eq_leastCoreI_iff_split (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔
      stageOneI reg = coordMinBoundI reg ∧ coordMinBoundI reg = leastCoreI reg := by
  constructor
  · intro heq
    have h1 := stageOneI_le_coordMinBoundI reg
    have h2 := coordMinBoundI_le_leastCoreI reg
    exact ⟨le_antisymm h1 (heq ▸ h2), le_antisymm h2 (heq ▸ h1)⟩
  · rintro ⟨h1, h2⟩
    exact h1.trans h2

/-- Pointwise-least signed copy principle on `I`: every finite set `F` admits a `Copy botI`
that is coordinatewise `≤` every other `Copy botI` of `F`. -/
def PLAllI (reg : Reg Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, Copy (botI reg) F h ∧ ∀ h', Copy (botI reg) F h' → ∀ p ∈ F, h p ≤ h' p

/-- If `PLAllI` holds, then `S_I = S_min^I`. -/
theorem stageOneI_eq_coordMinBoundI_of_plAllI (reg : Reg Ω) (hpl : PLAllI reg) :
    stageOneI reg = coordMinBoundI reg := by
  refine le_antisymm (stageOneI_le_coordMinBoundI reg) (coordMinBoundI_le_of_forall_lt reg ?_)
  rintro x ⟨F, h, hh, p, hp, hxp⟩
  obtain ⟨hmin, hhmin, hle⟩ := hpl F
  have heq : ∀ q ∈ F, hmin q = h q := hh.2 hmin hhmin (hle h hh.1)
  have hcov : Covers (botI reg) (stageOneI reg) :=
    (next_spec reg (Iio_botI_countable reg)).2.1
  obtain ⟨h₀, hh₀, hh₀lt⟩ := hcov F
  have hp_lt : h p < stageOneI reg := by
    rw [← heq p hp]
    exact (hle h₀ hh₀ p hp).trans_lt (hh₀lt p hp)
  exact hxp.trans_lt hp_lt

/-- **Incomparable-`CoordMinimalI` separation for `S_I < S_min^I`:**
if `S_I < S_min^I`, some finite set `F` admits two coordinatewise-incomparable
`CoordMinimalI botI` copies `h₁, h₂` with `h₁` strictly below `S_I` and `h₂` reaching `≥ S_I`
(in particular `¬ PLAllI reg`). -/
theorem exists_incomparable_coordMinimalI_of_stageOneI_lt_coordMinBoundI (reg : Reg Ω)
    (hlt : stageOneI reg < coordMinBoundI reg) :
    ∃ (F : Finset Ω) (h₁ h₂ : Ω → Ω),
      CoordMinimalI (botI reg) F h₁ ∧
      CoordMinimalI (botI reg) F h₂ ∧
      (∀ p ∈ F, h₁ p < stageOneI reg) ∧
      (∃ p ∈ F, stageOneI reg ≤ h₂ p) ∧
      (∃ p ∈ F, h₁ p < h₂ p) ∧
      (∃ q ∈ F, h₂ q < h₁ q) ∧
      ¬ PLAllI reg := by
  have hmem : stageOneI reg ∈ coordMinSetI reg := by
    rw [← Iio_coordMinBoundI_eq reg]; exact hlt
  obtain ⟨F, h₂, hh₂, p₀, hp₀, hp₀ge⟩ := hmem
  have hcov : Covers (botI reg) (stageOneI reg) :=
    (next_spec reg (Iio_botI_countable reg)).2.1
  obtain ⟨h₀, hh₀, hh₀lt⟩ := hcov F
  obtain ⟨h₁, hh₁, h₁le₀⟩ := exists_coordMinimalI_le hh₀
  have h₁lt : ∀ p ∈ F, h₁ p < stageOneI reg := fun p hp => (h₁le₀ p hp).trans_lt (hh₀lt p hp)
  have hlt12 : h₁ p₀ < h₂ p₀ := (h₁lt p₀ hp₀).trans_le hp₀ge
  have hlt21 : ∃ q ∈ F, h₂ q < h₁ q := by
    by_contra hall
    push Not at hall
    have heq := hh₂.2 h₁ hh₁.1 hall p₀ hp₀
    exact (ne_of_lt hlt12) heq
  have hnotpl : ¬ PLAllI reg := fun hpl =>
    ne_of_lt hlt (stageOneI_eq_coordMinBoundI_of_plAllI reg hpl)
  exact ⟨F, h₁, h₂, hh₁, hh₂, h₁lt, ⟨p₀, hp₀, hp₀ge⟩, ⟨p₀, hp₀, hlt12⟩, hlt21, hnotpl⟩

/-- **`S_min^I` has no immediate predecessor** (in any `Reg` well-order, unconditionally in ZFC). -/
theorem coordMinBoundI_not_covBy (reg : Reg Ω) (a : Ω) :
    ¬ (a ⋖ coordMinBoundI reg) := by
  classical
  intro hcov
  have ha_mem : a ∈ coordMinSetI reg := by
    rw [← Iio_coordMinBoundI_eq reg]; exact hcov.1
  obtain ⟨F, h, hh, p₀, hp₀, hap₀⟩ := ha_mem
  have hp₀_lt : h p₀ < coordMinBoundI reg :=
    lt_coordMinBoundI_of_mem_coordMinSetI reg ⟨F, h, hh, p₀, hp₀, le_rfl⟩
  have hp₀_eq : h p₀ = a := le_antisymm (not_lt.mp fun hgt => hcov.2 hgt hp₀_lt) hap₀
  let G : Finset Ω := F.image h
  let G' : Finset Ω := insert (coordMinBoundI reg) G
  obtain ⟨g, hg, hgle⟩ := exists_coordMinimalI_le (copy_id (botI reg) G')
  have hgG : Copy (botI reg) G g :=
    copy_mono_subset hg.1 (Finset.subset_insert (coordMinBoundI reg) G)
  have hcomp : Copy (botI reg) F (g ∘ h) := copy_comp_of_le le_rfl hh.1 hgG
  have hcomp_le : ∀ p ∈ F, (g ∘ h) p ≤ h p := fun p hp =>
    hgle (h p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hp))
  have hcomp_eq : ∀ p ∈ F, (g ∘ h) p = h p := hh.2 (g ∘ h) hcomp hcomp_le
  have hga : g a = a := by
    rw [← hp₀_eq]
    exact hcomp_eq p₀ hp₀
  have ha_mem' : a ∈ G' :=
    Finset.mem_insert_of_mem (hp₀_eq ▸ Finset.mem_image_of_mem h hp₀)
  have hb_mem' : coordMinBoundI reg ∈ G' := Finset.mem_insert_self _ _
  have hlt1 : a < g (coordMinBoundI reg) := by
    rw [← hga]
    exact hg.1.1 a ha_mem' (coordMinBoundI reg) hb_mem' hcov.1
  have hlt2 : g (coordMinBoundI reg) < coordMinBoundI reg :=
    lt_coordMinBoundI_of_mem_coordMinSetI reg ⟨G', g, hg, coordMinBoundI reg, hb_mem', le_rfl⟩
  exact hcov.2 hlt1 hlt2

/-- On `Ordinal.{0}`, `S_min^I` is a limit ordinal (`Order.IsSuccLimit`). -/
theorem coordMinBoundI_isSuccLimit_ordinal :
    Order.IsSuccLimit (coordMinBoundI reg_ordinal.{0}) := by
  have hpos : (0 : Ordinal.{0}) < coordMinBoundI reg_ordinal.{0} :=
    (botI_ordinal ▸ botI_lt_stageOneI reg_ordinal.{0}).trans_le
      (stageOneI_le_coordMinBoundI reg_ordinal.{0})
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt hpos, fun a ha => ?_⟩
  exact coordMinBoundI_not_covBy reg_ordinal.{0} a ha

/-- On `Ordinal.{0}`, `S_min^I` is countable and has cofinality `ℵ₀`. -/
theorem coordMinBoundI_cof_eq_aleph0 :
    Ordinal.cof (coordMinBoundI reg_ordinal.{0}) = Cardinal.aleph0 := by
  set c : Ordinal.{0} := coordMinBoundI reg_ordinal.{0}
  have hc_lim : Order.IsSuccLimit c := coordMinBoundI_isSuccLimit_ordinal
  have hge : Cardinal.aleph0 ≤ c.cof := (Cardinal.isRegular_cof hc_lim).1
  have hc_cnt : (Set.Iio c).Countable :=
    (leastCoreI_spec reg_ordinal.{0}).2.2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) (coordMinBoundI_le_leastCoreI reg_ordinal.{0})
  have hcard : c.card ≤ Cardinal.aleph0 := by
    suffices ∀ x : Ordinal.{0}, (Set.Iio x).Countable → x.card ≤ Cardinal.aleph0 from this c hc_cnt
    intro x hx
    induction x using Ordinal.inductionOn with
    | type α r =>
      have hinj : Function.Injective
          (fun a : α => (⟨Ordinal.typein r a, Ordinal.typein_lt_type r a⟩ : Set.Iio (Ordinal.type r))) :=
        fun a b h => (Ordinal.typein_inj r).mp (congrArg Subtype.val h)
      haveI : Countable (Set.Iio (Ordinal.type r)) := hx.to_subtype
      haveI : Countable α := hinj.countable
      exact Cardinal.mk_le_aleph0
  exact le_antisymm ((Ordinal.cof_le_card c).trans hcard) hge

/-- Exact characterization of `S_min^I = C_I`: it holds iff `CoreI S_min^I`. -/
theorem coordMinBoundI_eq_leastCoreI_iff_coreI (reg : Reg Ω) :
    coordMinBoundI reg = leastCoreI reg ↔ CoreI (coordMinBoundI reg) := by
  constructor
  · intro heq
    rw [heq]
    exact (leastCoreI_spec reg).2.2.1
  · intro hcore
    exact le_antisymm (coordMinBoundI_le_leastCoreI reg)
      ((leastCoreI_spec reg).2.2.2.2 _ hcore)

/-- Exact characterization of `S_min^I = C_I` via `next`: `S_min^I = C_I ↔ next S_min^I = S_min^I`. -/
theorem coordMinBoundI_eq_leastCoreI_iff_next_eq (reg : Reg Ω) :
    coordMinBoundI reg = leastCoreI reg ↔ next (coordMinBoundI reg) = coordMinBoundI reg := by
  have hcnt : (Set.Iio (coordMinBoundI reg)).Countable :=
    (leastCoreI_spec reg).2.2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) (coordMinBoundI_le_leastCoreI reg)
  rw [coordMinBoundI_eq_leastCoreI_iff_coreI reg, coreI_iff_covers, next_eq_iff reg hcnt,
    coreI_iff_covers]

end CoordMinI

/-! ### 2. `PinnedBelowI`, `PinnedDownI`, per-set elimination, `PLAllI`-free core reduction, and dichotomy -/

section PinnedI
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is **finitely `Copy botI`-pinned** (`PinnedBelowI reg p`) if there is a finite set `P`
containing `p` such that every unparameterized signed copy `Copy botI P h` satisfies `p ≤ h p`. -/
def PinnedBelowI (reg : Reg Ω) (p : Ω) : Prop :=
  ∃ P : Finset Ω, p ∈ P ∧ ∀ h, Copy (botI reg) P h → p ≤ h p

/-- Every point strictly below `a` is finitely `Copy botI`-pinned. -/
def PinnedDownI (reg : Reg Ω) (a : Ω) : Prop :=
  ∀ p < a, PinnedBelowI reg p

/-- Every `PinnedBelowI` point lies strictly below `S_I`. -/
theorem pinnedBelowI_lt_stageOneI (reg : Reg Ω) {p : Ω} (hp : PinnedBelowI reg p) :
    p < stageOneI reg := by
  obtain ⟨P, hpP, hpin⟩ := hp
  have hcov : Covers (botI reg) (stageOneI reg) :=
    (next_spec reg (Iio_botI_countable reg)).2.1
  obtain ⟨h, hh, hhlt⟩ := hcov P
  exact (hpin h hh).trans_lt (hhlt p hpP)

/-- Every `LeastTopTypeParam (botI reg) F t` has `PinnedBelowI reg t`. -/
theorem pinnedBelowI_of_leastTopType (reg : Reg Ω) {F : Finset Ω} {t : Ω}
    (ht : LeastTopTypeParam (botI reg) F t) : PinnedBelowI reg t := by
  classical
  obtain ⟨h₀, hh₀, hh₀le⟩ := ht.1
  obtain ⟨p₀, hp₀, htp₀⟩ := ht.2 h₀ hh₀
  have hpt : h₀ p₀ = t := le_antisymm (hh₀le p₀ hp₀) htp₀
  refine ⟨F.image h₀, hpt ▸ Finset.mem_image_of_mem h₀ hp₀, fun g hg => ?_⟩
  have hcomp : Copy (botI reg) F (g ∘ h₀) := copy_comp_of_le le_rfl hh₀ hg
  obtain ⟨p, hp, htp⟩ := ht.2 (g ∘ h₀) hcomp
  have hle : h₀ p ≤ t := hh₀le p hp
  have hgle : g (h₀ p) ≤ g t := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hg.1 (h₀ p) (Finset.mem_image_of_mem h₀ hp) t
        (hpt ▸ Finset.mem_image_of_mem h₀ hp₀) hlt).le
    · rw [heq]
  exact htp.trans hgle

/-- **`PinnedBelowI` is cofinal in `S_I`:** every `x < S_I` is `≤` some `PinnedBelowI` point
`< S_I`. -/
theorem exists_pinnedBelowI_ge_of_lt_stageOneI (reg : Reg Ω) {x : Ω} (hx : x < stageOneI reg) :
    ∃ t, x ≤ t ∧ t < stageOneI reg ∧ PinnedBelowI reg t := by
  rw [Iio_stageOneI_eq_leastTopType reg] at hx
  obtain ⟨F, t, ht, hxt⟩ := hx
  have hpin : PinnedBelowI reg t := pinnedBelowI_of_leastTopType reg ht
  exact ⟨t, hxt, pinnedBelowI_lt_stageOneI reg hpin, hpin⟩

/-- The minimum element `botI reg` is trivially `PinnedBelowI`. -/
theorem pinnedBelowI_botI (reg : Reg Ω) : PinnedBelowI reg (botI reg) :=
  ⟨{botI reg}, Finset.mem_singleton_self _, fun _ _ => botI_le reg _⟩

/-- `PinnedBelowI` is closed under immediate successors (`CovBy`). -/
theorem pinnedBelowI_of_covBy (reg : Reg Ω) {p q : Ω}
    (hp : PinnedBelowI reg p) (hc : p ⋖ q) : PinnedBelowI reg q := by
  classical
  obtain ⟨P, hpP, hpin⟩ := hp
  refine ⟨insert q P, Finset.mem_insert_self q P, fun h hh => ?_⟩
  have hhP : Copy (botI reg) P h := copy_mono_subset hh (Finset.subset_insert q P)
  have hple : p ≤ h p := hpin h hhP
  have hlt : h p < h q :=
    hh.1 p (Finset.mem_insert_of_mem hpP) q (Finset.mem_insert_self q P) hc.1
  have hp_lt_hq : p < h q := hple.trans_lt hlt
  exact not_lt.mp fun hlt' => hc.2 hp_lt_hq hlt'

/-- On `Ordinal.{0}`, `0` is `PinnedBelowI`. -/
theorem pinnedBelowI_zero : PinnedBelowI reg_ordinal.{0} (0 : Ordinal.{0}) := by
  rw [← botI_ordinal]
  exact pinnedBelowI_botI reg_ordinal.{0}

/-- On `Ordinal.{0}`, `PinnedBelowI` is closed under `+ 1`. -/
theorem pinnedBelowI_add_one {p : Ordinal.{0}} (hp : PinnedBelowI reg_ordinal.{0} p) :
    PinnedBelowI reg_ordinal.{0} (p + 1) :=
  pinnedBelowI_of_covBy reg_ordinal.{0} hp (Order.covBy_succ p)

/-- **Per-set `PinnedBelowI` elimination for `CoordMinimalI`:**
for any parameter cut `a` and any finite set `F` whose parameters `< a` are all `PinnedBelowI`,
**every** `CoordMinimalI a F` copy lies strictly below `S_min^I`. -/
theorem coordMinimalI_lt_coordMinBoundI_of_pinned_params (reg : Reg Ω) {a : Ω} {F : Finset Ω}
    {h : Ω → Ω} (hpin : ∀ p ∈ F, p < a → PinnedBelowI reg p) (hh : CoordMinimalI a F h) :
    ∀ q ∈ F, h q < coordMinBoundI reg := by
  classical
  let F_pin : Finset Ω := F.filter (· < a)
  have hP : ∀ p : Ω, ∃ P : Finset Ω, p ∈ F_pin → p ∈ P ∧ ∀ g, Copy (botI reg) P g → p ≤ g p := by
    intro p
    by_cases hp : p ∈ F_pin
    · obtain ⟨hpF, hpa⟩ := Finset.mem_filter.mp hp
      obtain ⟨P, hmem, hle⟩ := hpin p hpF hpa
      exact ⟨P, fun _ => ⟨hmem, hle⟩⟩
    · exact ⟨∅, fun h' => absurd h' hp⟩
  choose P hPspec using hP
  let G : Finset Ω := F.image h ∪ F_pin.biUnion P
  obtain ⟨g, hg, hgle⟩ := exists_coordMinimalI_le (copy_id (botI reg) G)
  have hg_fix_pin : ∀ p ∈ F_pin, g p = p := by
    intro p hp
    have hPp_sub : P p ⊆ G :=
      (Finset.subset_biUnion_of_mem P hp).trans Finset.subset_union_right
    have hmem_p : p ∈ P p := (hPspec p hp).1
    have hge : p ≤ g p := (hPspec p hp).2 g (copy_mono_subset hg.1 hPp_sub)
    have hle : g p ≤ p := hgle p (hPp_sub hmem_p)
    exact le_antisymm hle hge
  have hcomp : Copy a F (g ∘ h) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq hpq
      exact hg.1.1 (h p) (Finset.mem_union_left _ (Finset.mem_image_of_mem h hp))
        (h q) (Finset.mem_union_left _ (Finset.mem_image_of_mem h hq))
        (hh.1.1 p hp q hq hpq)
    · intro p hp hpa
      have hhp : h p = p := hh.1.2.1 p hp hpa
      simp only [Function.comp_apply, hhp]
      exact hg_fix_pin p (Finset.mem_filter.mpr ⟨hp, hpa⟩)
    · intro ys m hys
      have hys' : ∀ y ∈ ys.map h, y ∈ G := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem h (hys x hx))
      rw [hh.1.2.2 ys m hys, hg.1.2.2 (ys.map h) m hys', List.map_map]
  have hcomp_le : ∀ q ∈ F, (g ∘ h) q ≤ h q := fun q hq =>
    hgle (h q) (Finset.mem_union_left _ (Finset.mem_image_of_mem h hq))
  have hcomp_eq : ∀ q ∈ F, (g ∘ h) q = h q := hh.2 (g ∘ h) hcomp hcomp_le
  intro q hq
  rw [← hcomp_eq q hq]
  exact lt_coordMinBoundI_of_mem_coordMinSetI reg
    ⟨G, g, hg, h q, Finset.mem_union_left _ (Finset.mem_image_of_mem h hq), le_rfl⟩

/-- **Per-set `PinnedBelowI` coverage:** any finite set `F` whose parameters `< a` are all
`PinnedBelowI` admits a `Copy a F` strictly below `S_min^I`. -/
theorem covers_coordMinBoundI_of_pinned_params (reg : Reg Ω) {a : Ω} {F : Finset Ω}
    (hpin : ∀ p ∈ F, p < a → PinnedBelowI reg p) :
    ∃ h, Copy a F h ∧ ∀ q ∈ F, h q < coordMinBoundI reg := by
  obtain ⟨h, hh, -⟩ := exists_coordMinimalI_le (copy_id a F)
  exact ⟨h, hh.1, coordMinimalI_lt_coordMinBoundI_of_pinned_params reg hpin hh⟩

/-- **Unpinned-parameter obstruction for `S_min^I < C_I`:** any finite witness `F` to
`¬ Covers S_min^I S_min^I` must contain at least one unpinned parameter `p < S_min^I`. -/
theorem exists_unpinned_param_of_not_covers_coordMinBoundI (reg : Reg Ω) {F : Finset Ω}
    (hfail : ¬ ∃ h, Copy (coordMinBoundI reg) F h ∧ ∀ q ∈ F, h q < coordMinBoundI reg) :
    ∃ p ∈ F, p < coordMinBoundI reg ∧ ¬ PinnedBelowI reg p := by
  by_contra hall
  push Not at hall
  exact hfail (covers_coordMinBoundI_of_pinned_params reg hall)

/-- **`PinnedDownI` implies `Covers · S_min^I`:** if every `p < a` is `PinnedBelowI`, then
`Covers a S_min^I`. -/
theorem covers_coordMinBoundI_of_pinnedDownI (reg : Reg Ω) {a : Ω} (hpin : PinnedDownI reg a) :
    Covers a (coordMinBoundI reg) :=
  fun _ => covers_coordMinBoundI_of_pinned_params reg (fun p _ hpa => hpin p hpa)

/-- If `PinnedDownI reg S_min^I`, then `CoreI S_min^I`. -/
theorem coreI_of_pinnedDownI_coordMinBoundI (reg : Reg Ω)
    (hpin : PinnedDownI reg (coordMinBoundI reg)) :
    CoreI (coordMinBoundI reg) :=
  (coreI_iff_covers (coordMinBoundI reg)).mpr (covers_coordMinBoundI_of_pinnedDownI reg hpin)

/-- **`PLAllI`-Free Core Reduction Theorem (`I`-side):**
if every `p < S_min^I` is `PinnedBelowI`, then `S_I = S_min^I = C_I` (with NO `PLAllI`
assumption!). -/
theorem stageOneI_eq_leastCoreI_of_pinnedDownI_coordMinBoundI (reg : Reg Ω)
    (hpin : PinnedDownI reg (coordMinBoundI reg)) :
    stageOneI reg = coordMinBoundI reg ∧ coordMinBoundI reg = leastCoreI reg := by
  have hle : coordMinBoundI reg ≤ stageOneI reg := by
    by_contra hlt
    exact lt_irrefl _ (pinnedBelowI_lt_stageOneI reg (hpin (stageOneI reg) (not_le.mp hlt)))
  have heq1 : stageOneI reg = coordMinBoundI reg :=
    le_antisymm (stageOneI_le_coordMinBoundI reg) hle
  have heq2 : coordMinBoundI reg = leastCoreI reg :=
    (coordMinBoundI_eq_leastCoreI_iff_coreI reg).mpr
      (coreI_of_pinnedDownI_coordMinBoundI reg hpin)
  exact ⟨heq1, heq2⟩

/-- **Unconditional `S_I < C_I` Dichotomy (ZFC, arbitrary `Reg` well-order):**
if `S_I < C_I`, then either:
1. (`S_I < S_min^I`) some finite set `F` admits two coordinatewise-incomparable
   `CoordMinimalI botI` copies `h₁, h₂` (refuting `PLAllI`), OR
2. (`S_I = S_min^I < C_I`) there exists a **least** unpinned point `p* < S_I` which has no
   immediate predecessor (`¬ (a ⋖ p*)`), satisfies `PinnedDownI p*` and `Covers p* S_I`,
   and lies `≤ q` for the least failing successor-threshold `q + 1` of `ImageCoreStageOne`. -/
theorem stageOneI_lt_leastCoreI_dichotomy (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    (stageOneI reg < coordMinBoundI reg ∧
      ∃ (F : Finset Ω) (h₁ h₂ : Ω → Ω),
        CoordMinimalI (botI reg) F h₁ ∧
        CoordMinimalI (botI reg) F h₂ ∧
        (∀ p ∈ F, h₁ p < stageOneI reg) ∧
        (∃ p ∈ F, stageOneI reg ≤ h₂ p) ∧
        (∃ p ∈ F, h₁ p < h₂ p) ∧
        (∃ q ∈ F, h₂ q < h₁ q) ∧
        ¬ PLAllI reg) ∨
    (stageOneI reg = coordMinBoundI reg ∧
      ∃ pstar : Ω,
        pstar < stageOneI reg ∧
        ¬ PinnedBelowI reg pstar ∧
        PinnedDownI reg pstar ∧
        (∀ a : Ω, ¬ (a ⋖ pstar)) ∧
        Covers pstar (stageOneI reg)) := by
  rcases lt_or_eq_of_le (stageOneI_le_coordMinBoundI reg) with hlt_min | heq_min
  · exact Or.inl ⟨hlt_min,
      exists_incomparable_coordMinimalI_of_stageOneI_lt_coordMinBoundI reg hlt_min⟩
  · right
    refine ⟨heq_min, ?_⟩
    have hnot_pd : ¬ PinnedDownI reg (coordMinBoundI reg) := fun hpd =>
      ne_of_lt hlt ((stageOneI_eq_leastCoreI_of_pinnedDownI_coordMinBoundI reg hpd).1.trans
        (stageOneI_eq_leastCoreI_of_pinnedDownI_coordMinBoundI reg hpd).2)
    unfold PinnedDownI at hnot_pd
    push Not at hnot_pd
    let U : Set Ω := {p : Ω | p < coordMinBoundI reg ∧ ¬ PinnedBelowI reg p}
    have hUne : U.Nonempty := hnot_pd
    let pstar : Ω := WellFounded.min wellFounded_lt U hUne
    have hpstar_mem : pstar ∈ U := WellFounded.min_mem wellFounded_lt U hUne
    have hpstar_lt : pstar < stageOneI reg := heq_min ▸ hpstar_mem.1
    have hpstar_unpin : ¬ PinnedBelowI reg pstar := hpstar_mem.2
    have hpstar_pd : PinnedDownI reg pstar := by
      intro x hx
      by_contra hunpin
      exact WellFounded.not_lt_min wellFounded_lt U ⟨hx.trans hpstar_mem.1, hunpin⟩ hx
    have hpstar_lim : ∀ a : Ω, ¬ (a ⋖ pstar) := by
      intro a hac
      exact hpstar_unpin (pinnedBelowI_of_covBy reg (hpstar_pd a hac.1) hac)
    have hpstar_cov : Covers pstar (stageOneI reg) := by
      rw [heq_min]
      exact covers_coordMinBoundI_of_pinnedDownI reg hpstar_pd
    exact ⟨pstar, hpstar_lt, hpstar_unpin, hpstar_pd, hpstar_lim, hpstar_cov⟩

/-- On `Ordinal.{0}`, if `S_I = S_min^I < C_I`, the least unpinned point `p* < S_I` is a
limit ordinal (`Order.IsSuccLimit p*`) and satisfies `p* ≤ q` for any failing successor
threshold `q` (`¬ Covers (q + 1) S_I`). -/
theorem unpinned_limit_le_failing_threshold_ordinal
    (heq : stageOneI reg_ordinal.{0} = coordMinBoundI reg_ordinal.{0})
    {pstar q : Ordinal.{0}}
    (hpstar_unpin : ¬ PinnedBelowI reg_ordinal.{0} pstar)
    (hpstar_pd : PinnedDownI reg_ordinal.{0} pstar)
    (hpstar_lim : ∀ a : Ordinal.{0}, ¬ (a ⋖ pstar))
    (hq_fail : ¬ Covers (q + 1) (stageOneI reg_ordinal.{0})) :
    Order.IsSuccLimit pstar ∧ pstar ≤ q := by
  have hpos : (0 : Ordinal.{0}) < pstar := by
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ pstar) with h0 | hpos
    · exact absurd (h0 ▸ pinnedBelowI_zero) hpstar_unpin
    · exact hpos
  have hlim : Order.IsSuccLimit pstar := by
    rw [Order.isSuccLimit_iff]
    exact ⟨not_isMin_of_lt hpos, fun a ha => hpstar_lim a ha⟩
  have hle : pstar ≤ q := by
    by_contra hlt
    have hq1_le : q + 1 ≤ pstar := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (not_le.mp hlt)
    have hpd_q1 : PinnedDownI reg_ordinal.{0} (q + 1) :=
      fun x hx => hpstar_pd x (hx.trans_le hq1_le)
    have hcov : Covers (q + 1) (stageOneI reg_ordinal.{0}) := by
      rw [heq]
      exact covers_coordMinBoundI_of_pinnedDownI reg_ordinal.{0} hpd_q1
    exact hq_fail hcov
  exact ⟨hlim, hle⟩

end PinnedI

/-! ### 3. Universal `NoCrossing`-shift closure of `PinnedBelowI` and `PinnedDownI (ω^(ω + 1))` -/

section NoCrossingPinning

open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega
open LogicUnity.CrossRepo.ImageCoreNoCrossingShift

private abbrev O := Ordinal.{0}

/-- Helper: on `Ordinal.{0}`, `PinnedBelowI reg_ordinal p` is equivalent to `Copy (0 : O)` pinning. -/
lemma pinnedBelowI_iff_copy_zero (p : O) :
    PinnedBelowI reg_ordinal p ↔
      ∃ P : Finset O, p ∈ P ∧ ∀ g : O → O, ImageCore.Copy (0 : O) P g → p ≤ g p := by
  simp only [PinnedBelowI, botI_ordinal]

/-- **Universal `NoCrossing`-Shift Closure of `PinnedBelowI`:**
if `NoCrossing (D₀ + 1)`, `PinnedBelowI D₀`, and `PinnedBelowI e`, then
`PinnedBelowI ((D₀ + 1) + e)`. -/
theorem pinnedBelowI_add_of_noCrossing_succ {D₀ e : O}
    (hD : NoCrossing (D₀ + 1))
    (hpinD : PinnedBelowI reg_ordinal D₀)
    (hpinE : PinnedBelowI reg_ordinal e) :
    PinnedBelowI reg_ordinal ((D₀ + 1) + e) := by
  classical
  rw [pinnedBelowI_iff_copy_zero] at hpinD hpinE ⊢
  obtain ⟨P_D, hD_mem, hD_pin⟩ := hpinD
  obtain ⟨P_E, hE_mem, hE_pin⟩ := hpinE
  have hpinD_above : ∀ (F : Finset O) (g : O → O), P_D ⊆ F →
      ImageCore.Copy (0 : O) F g → ∀ q ∈ F, D₀ + 1 ≤ q → D₀ + 1 ≤ g q := by
    intro F g hsub cg q hq hqge
    have hDle : D₀ ≤ g D₀ := hD_pin g (copy_mono_subset cg hsub)
    have hDltq : D₀ < q := (lt_add_of_pos_right D₀ zero_lt_one).trans_le hqge
    have hglt : g D₀ < g q := cg.1 D₀ (hsub hD_mem) q hq hDltq
    have hlt : D₀ < g q := hDle.trans_lt hglt
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hlt
  have hpinE_sub : ∀ (G : Finset O) (h : O → O), P_E ⊆ G →
      ImageCore.Copy (0 : O) G h → e ≤ h e := fun G h hsub ch =>
    hE_pin h (copy_mono_subset ch hsub)
  refine ⟨P_D ∪ P_E.image ((D₀ + 1) + ·),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hE_mem), fun g cg => ?_⟩
  exact pinningBlock_add_of_succ hD hpinD_above hpinE_sub hE_mem _ g Finset.Subset.rfl cg

/-- **Additive closure of `PinnedDownI` across a `NoCrossing` successor cut:**
if `NoCrossing (D₀ + 1)`, `PinnedDownI (D₀ + 1)`, and `PinnedDownI E`, then
`PinnedDownI ((D₀ + 1) + E)`. -/
theorem pinnedDownI_add_of_noCrossing_succ {D₀ E : O}
    (hD : NoCrossing (D₀ + 1))
    (hpinD : PinnedDownI reg_ordinal.{0} (D₀ + 1))
    (hpinE : PinnedDownI reg_ordinal.{0} E) :
    PinnedDownI reg_ordinal.{0} ((D₀ + 1) + E) := by
  intro x hx
  by_cases hlt : x < D₀ + 1
  · exact hpinD x hlt
  · have hge : D₀ + 1 ≤ x := not_lt.mp hlt
    have hsub : x = (D₀ + 1) + (x - (D₀ + 1)) := (Ordinal.add_sub_cancel_of_le hge).symm
    have hdiff_lt : x - (D₀ + 1) < E := by
      have h1 : (D₀ + 1) + (x - (D₀ + 1)) < (D₀ + 1) + E := hsub ▸ hx
      exact (add_lt_add_iff_left (D₀ + 1)).mp h1
    rw [hsub]
    exact pinnedBelowI_add_of_noCrossing_succ hD
      (hpinD D₀ (lt_add_of_pos_right D₀ zero_lt_one))
      (hpinE (x - (D₀ + 1)) hdiff_lt)

/-- Left-iterated addition `D + (D + ... + D)` (`k + 1` times). -/
private def iterAdd (D : O) : ℕ → O
  | 0 => D
  | k + 1 => D + iterAdd D k

private lemma pinnedDownI_iterAdd {D₀ : O}
    (hD : NoCrossing (D₀ + 1))
    (hpinD : PinnedDownI reg_ordinal.{0} (D₀ + 1)) :
    ∀ k : ℕ, PinnedDownI reg_ordinal.{0} (iterAdd (D₀ + 1) k)
  | 0 => hpinD
  | k + 1 => pinnedDownI_add_of_noCrossing_succ hD hpinD (pinnedDownI_iterAdd hD hpinD k)

private lemma mul_succ_le_iterAdd {a D : O} (haD : a ≤ D) :
    ∀ k : ℕ, a * ((k + 1 : ℕ) : O) ≤ iterAdd D k
  | 0 => by simpa [iterAdd] using haD
  | k + 1 => by
    have ih := mul_succ_le_iterAdd haD k
    have hmul : a * (((k + 1 + 1 : ℕ) : O)) = a + a * ((k + 1 : ℕ) : O) := by
      have hnat : ((k + 1 + 1 : ℕ) : O) = (1 : O) + ((k + 1 : ℕ) : O) := by
        norm_cast; omega
      rw [hnat, mul_add, mul_one]
    rw [hmul, iterAdd]
    exact add_le_add haD ih

/-- **`· * ω`-Multiplicative Closure of `PinnedDownI`:**
for any `a ≤ D₀ + 1` with `NoCrossing (D₀ + 1)` and `PinnedDownI (D₀ + 1)`, we have
`PinnedDownI (a * ω)` unconditionally in ZFC. -/
theorem pinnedDownI_mul_omega_of_noCrossing_succ {a D₀ : O}
    (haD : a ≤ D₀ + 1)
    (hD : NoCrossing (D₀ + 1))
    (hpinD : PinnedDownI reg_ordinal.{0} (D₀ + 1)) :
    PinnedDownI reg_ordinal.{0} (a * (ω : O)) := by
  intro x hx
  rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ a) with rfl | hapos
  · simp at hx
  · obtain ⟨b, hb_lt, hx_lt⟩ :=
      ((Ordinal.isNormal_mul_right hapos).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb_lt
    have hk : x < a * ((k + 1 : ℕ) : O) :=
      hx_lt.trans_le ((Ordinal.isNormal_mul_right hapos).monotone (Nat.cast_le.mpr (Nat.le_succ k)))
    exact pinnedDownI_iterAdd hD hpinD k x (hk.trans_le (mul_succ_le_iterAdd haD k))

/-- Helper: `PinnedBelowI` is closed under `+ (k : O)` for every `k : ℕ`. -/
lemma pinnedBelowI_add_nat {p : O} (hp : PinnedBelowI reg_ordinal p) :
    ∀ k : ℕ, PinnedBelowI reg_ordinal (p + (k : O))
  | 0 => by simpa using hp
  | k + 1 => by
    have h1 : p + ((k + 1 : ℕ) : O) = (p + (k : O)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h1]
    exact pinnedBelowI_add_one (pinnedBelowI_add_nat hp k)

/-- Every finite ordinal is `PinnedBelowI` (`PinnedDownI ω`). -/
theorem pinnedDownI_omega : PinnedDownI reg_ordinal (ω : O) := by
  intro x hx
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hx
  simpa using pinnedBelowI_add_nat pinnedBelowI_zero k

/-- For every `n ≥ 1`, `ω^n` is `PinnedBelowI` (witnessed by `omegaPowBlock n`). -/
theorem pinnedBelowI_omega_pow_nat {n : ℕ} (hn : 1 ≤ n) :
    PinnedBelowI reg_ordinal ((ω : O) ^ (n : O)) := by
  rw [pinnedBelowI_iff_copy_zero]
  have hmem : (ω : O) ^ (n : O) ∈ omegaPowBlock n := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  exact ⟨omegaPowBlock n, hmem, fun g cg => (omega_pow_le_copy_zero hn Finset.Subset.rfl cg).1⟩

/-- Every ordinal strictly below `ω^n` (`n ≥ 1`) is `PinnedBelowI` (`PinnedDownI (ω^n)`). -/
theorem pinnedDownI_omega_pow_nat :
    ∀ n : ℕ, 1 ≤ n → PinnedDownI reg_ordinal ((ω : O) ^ (n : O))
  | 0, hn => by omega
  | 1, _ => by simpa using pinnedDownI_omega
  | n + 2, _ => by
    have hn1 : 1 ≤ n + 1 := by omega
    have ih : PinnedDownI reg_ordinal ((ω : O) ^ ((n + 1 : ℕ) : O)) :=
      pinnedDownI_omega_pow_nat (n + 1) hn1
    let a : O := (ω : O) ^ ((n + 1 : ℕ) : O)
    let D₀ : O := a + ((2 * (n + 1) : ℕ) : O)
    have hD_eq : D₀ + 1 = a + ((2 * (n + 1) + 1 : ℕ) : O) := by
      simp only [D₀, Nat.cast_add, Nat.cast_one, add_assoc]
    have hnc : NoCrossing (D₀ + 1) := by
      rw [hD_eq]
      exact noCrossing_omega_pow_add hn1
    have hpd_D : PinnedDownI reg_ordinal (D₀ + 1) := by
      intro x hx
      by_cases hxa : x < a
      · exact ih x hxa
      · have hge : a ≤ x := not_lt.mp hxa
        have hsub : x = a + (x - a) := (Ordinal.add_sub_cancel_of_le hge).symm
        have hdiff_lt : x - a < ((2 * (n + 1) + 1 : ℕ) : O) := by
          have h1 : a + (x - a) < a + ((2 * (n + 1) + 1 : ℕ) : O) := by
            rw [← hsub, ← hD_eq]; exact hx
          exact (add_lt_add_iff_left a).mp h1
        have hdiff_lt_omega : x - a < (ω : O) :=
          hdiff_lt.trans (Ordinal.natCast_lt_omega0 _)
        obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hdiff_lt_omega
        rw [hsub, hj]
        exact pinnedBelowI_add_nat (pinnedBelowI_omega_pow_nat hn1) j
    have haD : a ≤ D₀ + 1 :=
      (le_self_add : a ≤ D₀).trans le_self_add
    have hmul := pinnedDownI_mul_omega_of_noCrossing_succ haD hnc hpd_D
    have hpow : a * (ω : O) = (ω : O) ^ ((n + 2 : ℕ) : O) := by
      simp only [a]
      rw [← Ordinal.opow_add_one]
      norm_cast
    rwa [hpow] at hmul

/-- **Unconditional ZFC `PinnedDownI` at `ω^ω`:** every ordinal `< ω^ω` is finitely
`Copy 0`-pinned. -/
theorem pinnedDownI_omega_pow_omega :
    PinnedDownI reg_ordinal.{0} ((ω : O) ^ (ω : O)) := by
  intro x hx
  obtain ⟨b, hb_lt, hx_lt⟩ :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb_lt
  have hx_lt' : x < (ω : O) ^ ((n + 1 : ℕ) : O) :=
    hx_lt.trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
      (Nat.cast_le.mpr (Nat.le_succ n)))
  exact pinnedDownI_omega_pow_nat (n + 1) (by omega) x hx_lt'

/-- **Unconditional ZFC `PinnedDownI` at `ω^(ω + 1)`:** every ordinal `< ω^(ω + 1)` is
finitely `Copy 0`-pinned. -/
theorem pinnedDownI_omega_pow_omega_add_one :
    PinnedDownI reg_ordinal.{0} ((ω : O) ^ ((ω : O) + 1)) := by
  let A : O := (ω : O) ^ (ω : O)
  let B : O := A + (ω : O)
  let D₀ : O := B + 3
  have hD_eq : D₀ + 1 = B + 4 := by
    simp only [D₀, add_assoc]
    norm_num
  have hnc : NoCrossing (D₀ + 1) := by
    rw [hD_eq]
    exact noCrossing_omega_pow_omega_add_omega_four
  have hpinA : PinnedBelowI reg_ordinal.{0} A := by
    rw [pinnedBelowI_iff_copy_zero]
    exact ⟨omegaPowOmegaBlock, by simp [omegaPowOmegaBlock, A],
      fun g cg => (omega_pow_omega_add_three_le_copy_zero Finset.Subset.rfl cg).1⟩
  have hpinB : PinnedBelowI reg_ordinal.{0} B := by
    rw [pinnedBelowI_iff_copy_zero]
    exact ⟨omegaPowOmegaBlock, by simp [omegaPowOmegaBlock, A, B],
      fun g cg => (omega_pow_omega_add_three_le_copy_zero Finset.Subset.rfl cg).2.1⟩
  have hpd_D : PinnedDownI reg_ordinal.{0} (D₀ + 1) := by
    intro x hx
    by_cases hxA : x < A
    · exact pinnedDownI_omega_pow_omega x hxA
    · by_cases hxB : x < B
      · have hge : A ≤ x := not_lt.mp hxA
        have hsub : x = A + (x - A) := (Ordinal.add_sub_cancel_of_le hge).symm
        have hdiff_lt : x - A < (ω : O) := by
          have h1 : A + (x - A) < A + (ω : O) := hsub ▸ hxB
          exact (add_lt_add_iff_left A).mp h1
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiff_lt
        rw [hsub, hk]
        exact pinnedBelowI_add_nat hpinA k
      · have hge : B ≤ x := not_lt.mp hxB
        have hsub : x = B + (x - B) := (Ordinal.add_sub_cancel_of_le hge).symm
        have hdiff_lt : x - B < (4 : O) := by
          have h1 : B + (x - B) < B + 4 := by
            rw [← hsub, ← hD_eq]; exact hx
          exact (add_lt_add_iff_left B).mp h1
        have hdiff_lt_omega : x - B < (ω : O) :=
          hdiff_lt.trans (by exact_mod_cast Ordinal.natCast_lt_omega0 4)
        obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hdiff_lt_omega
        rw [hsub, hj]
        exact pinnedBelowI_add_nat hpinB j
  have haD : A ≤ D₀ + 1 :=
    (le_self_add : A ≤ B).trans ((le_self_add : B ≤ D₀).trans le_self_add)
  have hmul := pinnedDownI_mul_omega_of_noCrossing_succ haD hnc hpd_D
  have hpow : A * (ω : O) = (ω : O) ^ ((ω : O) + 1) := by
    simp only [A]
    rw [Ordinal.opow_add_one]
  rwa [hpow] at hmul

/-- **Sharpened Branch-2 Lower Bound (unconditional in ZFC):**
if `S_I = S_min^I < C_I`, then the least unpinned limit ordinal `p* < S_I` satisfies
`ω^(ω + 1) ≤ p* < S_I`. -/
theorem omega_pow_omega_add_one_le_unpinned_limit_of_eq_coordMinBoundI
    (heq : stageOneI reg_ordinal.{0} = coordMinBoundI reg_ordinal.{0})
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    ∃ pstar : O,
      (ω : O) ^ ((ω : O) + 1) ≤ pstar ∧
      pstar < stageOneI reg_ordinal.{0} ∧
      Order.IsSuccLimit pstar ∧
      ¬ PinnedBelowI reg_ordinal.{0} pstar ∧
      PinnedDownI reg_ordinal.{0} pstar ∧
      Covers pstar (stageOneI reg_ordinal.{0}) := by
  rcases stageOneI_lt_leastCoreI_dichotomy reg_ordinal.{0} hlt with
    ⟨hstrict, -⟩ | ⟨-, pstar, hltS, hunpin, hpd, hlim_cov, hcov⟩
  · exact absurd heq (ne_of_lt hstrict)
  · have hle : (ω : O) ^ ((ω : O) + 1) ≤ pstar := by
      by_contra hlt_pow
      exact hunpin (pinnedDownI_omega_pow_omega_add_one pstar (not_le.mp hlt_pow))
    have hpos : (0 : O) < pstar :=
      (Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le hle
    have hlim : Order.IsSuccLimit pstar := by
      rw [Order.isSuccLimit_iff]
      exact ⟨not_isMin_of_lt hpos, fun a ha => hlim_cov a ha⟩
    exact ⟨pstar, hle, hltS, hlim, hunpin, hpd, hcov⟩

/-- Immediate `S_min^I` coverage corollary: `Covers (ω^(ω + 1)) S_min^I`. -/
theorem covers_omega_pow_omega_add_one_coordMinBoundI :
    Covers ((ω : O) ^ ((ω : O) + 1)) (coordMinBoundI reg_ordinal.{0}) :=
  covers_coordMinBoundI_of_pinnedDownI reg_ordinal.{0} pinnedDownI_omega_pow_omega_add_one

end NoCrossingPinning

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmega2 : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmega2Add2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmega2Add3 : ONote := ONote.oadd oTwo 1 oThree
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaAddOmegaAdd1 : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaAddOmegaAdd2 : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccAddOmegaAdd2 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccAddOmegaAdd3 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` checks at the three `PinnedDownI` landmarks
`ω²`, `ω^ω`, and `ω^(ω + 1)`:
- `endpoint (ω²) = ω² + 2` (`intervalCheck` true at `+2`, false at `+3`);
- `endpoint (ω^ω) = ω^ω + ω + 1` (`intervalCheck` true at `+ω+1`, false at `+ω+2`);
- `endpoint (ω^(ω+1)) = ω^(ω+1) + ω + 2` (`intervalCheck` true at `+ω+2`, false at `+ω+3`). -/
theorem r1check_pinnedDownI_landmarks :
    endpoint oOmega2 = oOmega2Add2 ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨oOmega2Add2, by decide⟩ = true ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨oOmega2Add3, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccAddOmegaAdd2 ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd3, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreCoordMinClosure

#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.exists_coordMinimalI_le
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinimalI_lt_coreI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.Iio_coordMinBoundI_eq
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.stageOneI_le_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_le_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.stageOneI_eq_leastCoreI_iff_split
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.stageOneI_eq_coordMinBoundI_of_plAllI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.exists_incomparable_coordMinimalI_of_stageOneI_lt_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_not_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_eq_leastCoreI_iff_coreI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinBoundI_eq_leastCoreI_iff_next_eq
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedBelowI_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedBelowI_of_leastTopType
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.exists_pinnedBelowI_ge_of_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedBelowI_of_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coordMinimalI_lt_coordMinBoundI_of_pinned_params
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.covers_coordMinBoundI_of_pinned_params
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.exists_unpinned_param_of_not_covers_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.covers_coordMinBoundI_of_pinnedDownI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.coreI_of_pinnedDownI_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.stageOneI_eq_leastCoreI_of_pinnedDownI_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.stageOneI_lt_leastCoreI_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.unpinned_limit_le_failing_threshold_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedBelowI_add_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_add_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_mul_omega_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_omega
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_omega_pow_nat
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.pinnedDownI_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.omega_pow_omega_add_one_le_unpinned_limit_of_eq_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.covers_omega_pow_omega_add_one_coordMinBoundI
#print axioms LogicUnity.CrossRepo.ImageCoreCoordMinClosure.r1check_pinnedDownI_landmarks
