import LogicUnity.CrossRepo.ImageCoreSignedCovBlockClosure
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): All-Hit Pure Top-Lift Signed Closure,
# Unbounded Finite `TopSpectrum` Pinning, Backward Finite-Gap Boundary Exclusion,
# and Sharp Residual Reduction

Advances `ROADMAP.md` Active Target #2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`Covers S_I S_I` and `PosCovers S_I^+ S_I^+`) unconditionally in ZFC (zero `sorry`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Main results

1. **Part 1 — Simultaneous Full-Spectrum Hull, Unbounded Pure Top-Lift Closure, and Non-Fact Exclusion:**
   - `exists_simultaneous_succClosed_full_spectrum_pinning`: extends any finite `F₀` to a single
     `SuccClosed q F'` simultaneously containing and pinning EVERY finite `TopSpectrumBelow a B`
     AND EVERY unbounded finite `TopSpectrum a` (`a ∈ F₀`, `a < q`).
   - `fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded`,
     `fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded`, and
     `fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded`:
     signed (`↔`) closure of pure top-lifts at **every hit count** `k ≥ 1` (including `k = 1`,
     e.g. 3-point `l = 1` facts `[a, u, c]`) with **no `ys.getLast < B` restriction** whenever
     `(TopSpectrum ys[0]).Finite`.
   - `not_fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrumBelow_ge`:
     when `(TopSpectrumBelow ys[0] B).Finite`, `B ≤ ys.getLast`, and `¬ InCovBlock q F ys.getLast`,
     `resetCovBlock q F f` can NEVER produce a `Fact` (`¬ Fact (ys.map g) l`).

2. **Part 2 — Backward Finite-Gap Boundary Exclusion for Few-Hit (`1 ≤ k ≤ l`) Escaping `dropLast` Lists:**
   - `iterSucc_add`: transitivity of `IterSucc` (`K₁ + K₂`).
   - `not_iterSucc_boundary_of_succClosed` and `not_iterSucc_mapped_boundary_of_transfinite_jump`:
     the last `InCovBlock q F` boundary gap `(ys[i₁], ys[i₁ + 1])` is infinite both in `ys` (on
     `SuccClosed q F`) and in `ys.map (resetCovBlock q F f)` (under any transfinite-jump `f`).
   - `exists_last_covBlock_boundary_index`: every escaping `dropLast` list meeting `InCovBlock q F`
     has a last boundary index `i₁` with `i₁ + 2 < ys.length`, `InCovBlock q F ys[i₁]`,
     `q < ys[i₁ + 1] ∉ InCovBlock q F`, and `∀ j ≤ i₁, ys[j] < q ∨ InCovBlock q F ys[j]`.
   - `not_fact_of_succClosed_backward_finite_gap`,
     `not_fact_map_resetCovBlock_of_transfinite_jump_backward_finite_gap`, and
     `fact_iff_map_resetCovBlock_of_backward_finite_gap`:
     for ANY stride `l ≥ 1` and ANY hit count `1 ≤ k ≤ l`, if ANY backward `m * l`-shift
     `(ys[i₁ - m * l], ys[i₁ - m * l + 1])` (`m ≥ 1`) of the boundary gap is a finite `IterSucc`
     gap, then BOTH `Fact ys l` and `Fact (ys.map (resetCovBlock q F f)) l` are `False` (zero
     `TopSpectrum` finiteness hypothesis).
   - `fact_iff_map_resetCovBlock_step_one_of_pred_iterSucc`: for `l = 1`, if `ys[i₁ - 1]` is any
     finite `covBy`-predecessor of `q` (in particular `ys[i₁ - 1] = r` where `r ⋖ q`), both sides
     are `False`.

3. **Part 3 — Sharp Residual Reduction (`IsSharpResidualBlockCrossing`) of `FinSuccAbove` `Covers` / `PosCovers`:**
   - `IsSharpResidualBlockCrossing q B F ys l`: strictly refines `IsResidualBlockCrossing`
     (`isResidualBlockCrossing_of_isSharpResidualBlockCrossing`) by discharging:
     (a) ALL pure top-lifts (regardless of hit count `k ≥ 1`) with finite `TopSpectrum ys[0]`, or
         finite `TopSpectrumBelow ys[0] B` and `ys.getLast < B`;
     (b) ALL escaping `dropLast` lists with `≥ l + 1` hits OR with any finite-gap backward
         `m * l`-predecessor of their boundary `(ys[i₁], ys[i₁ + 1])`.
   - `finSuccAbove_covers_of_sharp_residual_block_reset`,
     `finSuccAbove_posCovers_of_sharp_residual_block_reset`,
     `exists_sharp_residual_blockCrossing_obstruction_of_not_covers`,
     `exists_sharp_residual_blockCrossing_obstruction_of_not_posCovers`.

4. **Part 4 — `R1Calculator` `< ε₀` kernel verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreSharpResidualBoundary

open Classical
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreSlidingInterval
open LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning
open LogicUnity.CrossRepo.ImageCoreCovBlockReset
open LogicUnity.CrossRepo.ImageCoreFiniteGapContraction
open LogicUnity.CrossRepo.ImageCoreCBRankTopPinning
open LogicUnity.CrossRepo.ImageCoreAllStrideCovBlockAndSpectrumPinning
open LogicUnity.CrossRepo.ImageCoreSignedCovBlockClosure

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ## Part 1: Simultaneous Full-Spectrum Hull, Unbounded Pure Top-Lift Closure, and Non-Fact Exclusion -/

section FullSpectrumPureTopLift

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Simultaneous `SuccClosed` + Bounded & Unbounded Finite-Spectrum Pinning Hull:**
extends any finite `F₀` to a single finite `F' ⊇ F₀` that is `SuccClosed q F'`, contains and pins
every finite `TopSpectrumBelow a B`, AND contains and pins every unbounded finite `TopSpectrum a`
(for all `a ∈ F₀` with `a < q`). -/
theorem exists_simultaneous_succClosed_full_spectrum_pinning (q B : Ω) (F₀ : Finset Ω) :
    ∃ F' : Finset Ω,
      F₀ ⊆ F' ∧
      SuccClosed q F' ∧
      (∀ a ∈ F₀, a < q → (TopSpectrumBelow a B).Finite →
        ∀ c ∈ TopSpectrumBelow a B, c ∈ F') ∧
      (∀ a ∈ F₀, a < q → (TopSpectrumBelow a B).Finite →
        ∀ {f : Ω → Ω}, PosCopy q F' f → (∀ x ∈ F', f x < B) →
          ∀ c ∈ TopSpectrumBelow a B, f c = c) ∧
      (∀ a ∈ F₀, a < q → (TopSpectrum a).Finite →
        ∀ c ∈ TopSpectrum a, c ∈ F') ∧
      (∀ a ∈ F₀, a < q → (TopSpectrum a).Finite →
        ∀ {f : Ω → Ω}, PosCopy q F' f →
          ∀ c ∈ TopSpectrum a, f c = c) := by
  let A : Finset Ω := F₀.filter (fun a => a < q ∧ (TopSpectrum a).Finite)
  have hwit : ∀ a : A, ∃ W : Finset Ω,
      (∀ c ∈ TopSpectrum a.1, c ∈ W) ∧
      (∀ {F : Finset Ω}, W ⊆ F → ∀ {f : Ω → Ω}, PosCopy q F f →
        ∀ c ∈ TopSpectrum a.1, f c = c) := by
    intro a
    have haq : a.1 < q := (Finset.mem_filter.mp a.2).2.1
    have hfin : (TopSpectrum a.1).Finite := (Finset.mem_filter.mp a.2).2.2
    obtain ⟨W₀, hW₀⟩ := exists_witness_hull_pinning_finite_topSpectrum hfin
    refine ⟨W₀ ∪ hfin.toFinset, ?_, ?_⟩
    · intro c hc
      exact Finset.mem_union_right W₀ (hfin.mem_toFinset.mpr hc)
    · intro F hWF f cf c hc
      exact hW₀ haq (Finset.subset_union_left.trans hWF) cf c hc
  choose W hW_mem hW_fix using hwit
  let F₁ : Finset Ω := F₀ ∪ A.attach.biUnion W
  have hF₀F₁ : F₀ ⊆ F₁ := Finset.subset_union_left
  obtain ⟨F', hF₁F', hsc, hsubB, hfixB⟩ :=
    exists_simultaneous_succClosed_finset_pinning q B F₁
  refine ⟨F', hF₀F₁.trans hF₁F', hsc, ?_, ?_, ?_, ?_⟩
  · intro a haF₀ haq hfin c hc
    exact hsubB a (hF₀F₁ haF₀) haq hfin c hc
  · intro a haF₀ haq hfin f cf hbd c hc
    exact hfixB a (hF₀F₁ haF₀) haq hfin cf hbd c hc
  · intro a haF₀ haq hfin c hc
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨haF₀, haq, hfin⟩
    have hWF' : W ⟨a, haA⟩ ⊆ F' := fun u hu =>
      hF₁F' (Finset.mem_union_right F₀
        (Finset.mem_biUnion.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, hu⟩))
    exact hWF' (hW_mem ⟨a, haA⟩ c hc)
  · intro a haF₀ haq hfin f cf c hc
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨haF₀, haq, hfin⟩
    have hWF' : W ⟨a, haA⟩ ⊆ F' := fun u hu =>
      hF₁F' (Finset.mem_union_right F₀
        (Finset.mem_biUnion.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, hu⟩))
    exact hW_fix ⟨a, haA⟩ hWF' cf c hc

/-- Helper: on a pure top-lift (`∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y`),
`resetCovBlock q F f` fixes `ys.dropLast` verbatim. -/
private lemma map_resetCovBlock_dropLast_eq_self_local {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    {ys : List Ω}
    (hys : ∀ y ∈ ys, y ∈ F)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y) :
    ys.dropLast.map (resetCovBlock q F f) = ys.dropLast := by
  calc ys.dropLast.map (resetCovBlock q F f)
      = ys.dropLast.map id := List.map_congr_left fun y hy => by
          rcases hdl y hy with hlt | hin
          · exact resetCovBlock_eq_self_of_lt hfix_lt (hys y (List.mem_of_mem_dropLast hy)) hlt
          · exact resetCovBlock_of_in hin
    _ = ys.dropLast := List.map_id _

/-- **Forward pure top-lift implication (`→`) under unbounded finite `TopSpectrum ys[0]`:**
requires NO `ys.getLast < B` and NO `hcard` lower bound (applies at every hit count `k ≥ 1`). -/
theorem fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hspec_fix : ∀ c ∈ TopSpectrum (ys[0]'(by omega)), f c = c)
    (hf : Fct ys l) :
    Fct (ys.map (resetCovBlock q F f)) l := by
  let g : Ω → Ω := resetCovBlock q F f
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := ys.getLast hne
  have hdl_fix : ys.dropLast.map g = ys.dropLast :=
    map_resetCovBlock_dropLast_eq_self_local hys hfix_lt hdl
  have htop_spec : top ∈ TopSpectrum (ys[0]'(by omega)) :=
    ⟨ys, l, hf, hlen, List.getElem?_eq_getElem (by omega),
      List.getLast?_eq_getLast_of_ne_nil hne⟩
  have hgtop : g top = top := by
    by_cases hin : InCovBlock q F top
    · exact resetCovBlock_of_in hin
    · exact (resetCovBlock_of_not_in hin).trans (hspec_fix top htop_spec)
  have hmap_eq : ys.map g = ys := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    conv_rhs => rw [← List.dropLast_append_getLast hne]
    simp [List.map_append, hdl_fix, hgtop, top]
  rwa [hmap_eq]

/-- **Reverse pure top-lift implication (`←`) under unbounded finite `TopSpectrum ys[0]`:**
requires NO `ys.getLast < B`, NO `∀ x ∈ F, f x < B`, and NO `hcard` lower bound. -/
theorem fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hspec_sub : ∀ c ∈ TopSpectrum (ys[0]'(by omega)), c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrum (ys[0]'(by omega)), f c = c)
    (hf_map : Fct (ys.map (resetCovBlock q F f)) l) :
    Fct ys l := by
  let g : Ω → Ω := resetCovBlock q F f
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := ys.getLast hne
  have htop_mem : top ∈ ys := List.getLast_mem hne
  have htopF : top ∈ F := hys top htop_mem
  have hdl_fix : ys.dropLast.map g = ys.dropLast :=
    map_resetCovBlock_dropLast_eq_self_local hys hfix_lt hdl
  by_cases htop_in : InCovBlock q F top
  · have hgtop : g top = top := resetCovBlock_of_in htop_in
    have hmap_eq : ys.map g = ys := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      simp [List.map_append, hdl_fix, hgtop, top]
    rwa [hmap_eq] at hf_map
  · have hgtop : g top = f top := resetCovBlock_of_not_in htop_in
    have h0_mem : ys[0]'(by omega) ∈ ys := List.getElem_mem (by omega)
    have h0_eq : (ys.map g)[0]? = some (ys[0]'(by omega)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
      exact congrArg some (resetCovBlock_eq_self_of_lt hfix_lt (hys _ h0_mem) h0_lt)
    have hlast_eq : (ys.map g).getLast? = some (f top) := by
      rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, hgtop]
    have hftop_spec : f top ∈ TopSpectrum (ys[0]'(by omega)) :=
      ⟨ys.map g, l, hf_map, by simpa using hlen, h0_eq, hlast_eq⟩
    have hftopF : f top ∈ F := hspec_sub (f top) hftop_spec
    have hff : f (f top) = f top := hspec_fix (f top) hftop_spec
    have hft_eq : f top = top := by
      rcases lt_trichotomy (f top) top with hlt | heq | hgt
      · exact absurd hff (ne_of_lt (hmono (f top) hftopF top htopF hlt))
      · exact heq
      · exact absurd hff (ne_of_gt (hmono top htopF (f top) hftopF hgt))
    have hmap_eq : ys.map g = ys := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      simp [List.map_append, hdl_fix, hgtop, hft_eq, top]
    rwa [hmap_eq] at hf_map

/-- **Signed (`↔`) pure top-lift equivalence under unbounded finite `TopSpectrum ys[0]`:**
discharges EVERY pure top-lift starting at `ys[0]` regardless of hit count `k ≥ 1` and regardless
of whether `ys.getLast < B`. -/
theorem fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hspec_sub : ∀ c ∈ TopSpectrum (ys[0]'(by omega)), c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrum (ys[0]'(by omega)), f c = c) :
    Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l :=
  ⟨fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
      hlen hys hdl hfix_lt hspec_fix,
   fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
      hlen hys h0_lt hdl hmono hfix_lt hspec_sub hspec_fix⟩

/-- **Sharp Pure Top-Lift Non-Fact Exclusion above `B`:**
if `(TopSpectrumBelow ys[0] B).Finite`, `B ≤ ys.getLast`, `ys.getLast ∉ InCovBlock q F`, and
`f` maps `F` into `Iio B` while fixing `TopSpectrumBelow ys[0] B ⊆ F`, then
`¬ Fact (ys.map (resetCovBlock q F f)) l` unconditionally. (So `resetCovBlock` can never fabricate
a spurious fact above `B`; contrapositively, if `Fact ys l` holds then `resetCovBlock` must fail.) -/
theorem not_fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrumBelow_ge
    {q B : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (hB_le : B ≤ ys.getLast (by intro h; simp [h] at hlen))
    (htop_notin : ¬ InCovBlock q F (ys.getLast (by intro h; simp [h] at hlen)))
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hbd : ∀ x ∈ F, f x < B)
    (hspec_sub : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, f c = c) :
    ¬ Fct (ys.map (resetCovBlock q F f)) l := by
  intro hf_map
  let g : Ω → Ω := resetCovBlock q F f
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := ys.getLast hne
  have htopF : top ∈ F := hys top (List.getLast_mem hne)
  have hgtop : g top = f top := resetCovBlock_of_not_in htop_notin
  have h0_mem : ys[0]'(by omega) ∈ ys := List.getElem_mem (by omega)
  have h0_eq : (ys.map g)[0]? = some (ys[0]'(by omega)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
    exact congrArg some (resetCovBlock_eq_self_of_lt hfix_lt (hys _ h0_mem) h0_lt)
  have hlast_eq : (ys.map g).getLast? = some (f top) := by
    rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, hgtop]
  have hftop_spec : f top ∈ TopSpectrumBelow (ys[0]'(by omega)) B :=
    ⟨hbd top htopF, ⟨ys.map g, l, hf_map, by simpa using hlen, h0_eq, hlast_eq⟩⟩
  have hftopF : f top ∈ F := hspec_sub (f top) hftop_spec
  have hff : f (f top) = f top := hspec_fix (f top) hftop_spec
  have hft_eq : f top = top := by
    rcases lt_trichotomy (f top) top with hlt | heq | hgt
    · exact absurd hff (ne_of_lt (hmono (f top) hftopF top htopF hlt))
    · exact heq
    · exact absurd hff (ne_of_gt (hmono top htopF (f top) hftopF hgt))
  have hft_lt : top < B := by
    rw [← hft_eq]
    exact hbd top htopF
  exact not_lt_of_ge hB_le hft_lt

end FullSpectrumPureTopLift

/-! ## Part 2: Backward Finite-Gap Boundary Exclusion for Escaping `dropLast` Lists -/

section BackwardFiniteGapBoundary

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every element of `InCovBlock q F` satisfies `q ≤ u`. -/
private lemma inCovBlock_ge_q {q u : Ω} {F : Finset Ω} (hu : InCovBlock q F u) : q ≤ u := by
  induction hu with
  | base _ => exact le_rfl
  | step _ _ hcov ih => exact ih.trans hcov.lt.le

/-- Transitivity of `IterSucc`: `IterSucc K₁ a b → IterSucc K₂ b c → IterSucc (K₁ + K₂) a c`. -/
theorem iterSucc_add {K₁ : ℕ} :
    ∀ {K₂ : ℕ} {a b c : Ω}, IterSucc K₁ a b → IterSucc K₂ b c → IterSucc (K₁ + K₂) a c
  | 0, a, b, c, hab, hbc => by
    obtain rfl : b = c := hbc
    simpa using hab
  | K₂ + 1, a, b, c, hab, ⟨d, hbd, hdc⟩ =>
    ⟨d, iterSucc_add hab hbd, hdc⟩

/-- On `SuccClosed q F`, any boundary pair `(u, v)` with `u ∈ InCovBlock q F` and
`q < v ∉ InCovBlock q F` (`u, v ∈ F`) has an infinite gap (`¬ ∃ K, IterSucc K u v`). -/
theorem not_iterSucc_boundary_of_succClosed {q u v : Ω} {F : Finset Ω}
    (hsc : SuccClosed q F) (hvF : v ∈ F)
    (hu_in : InCovBlock q F u) (hnv : ¬ InCovBlock q F v) :
    ¬ ∃ K : ℕ, IterSucc K u v := by
  rintro ⟨K, hK⟩
  obtain ⟨K₀, hK₀⟩ := iterSucc_of_inCovBlock hu_in
  exact succClosed_not_iterSucc_of_not_inCovBlock hsc hvF hnv ⟨K₀ + K, iterSucc_add hK₀ hK⟩

/-- Under a transfinite-jump map `f` (`q ≤ f q`, `¬ ∃ K, IterSucc K q (f q)`), the mapped boundary
pair `(resetCovBlock q F f u, resetCovBlock q F f v)` ALSO has an infinite gap. -/
theorem not_iterSucc_mapped_boundary_of_transfinite_jump {q u v : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hqF : q ∈ F) (hvF : v ∈ F)
    (hu_in : InCovBlock q F u) (hqv : q < v) (hnv : ¬ InCovBlock q F v)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q)) :
    ¬ ∃ K : ℕ, IterSucc K (resetCovBlock q F f u) (resetCovBlock q F f v) := by
  rw [resetCovBlock_of_in hu_in, resetCovBlock_of_not_in hnv]
  rintro ⟨K, hK⟩
  obtain ⟨K₀, hK₀⟩ := iterSucc_of_inCovBlock hu_in
  have hfq_lt_fv : f q < f v := hmono q hqF v hvF hqv
  exact not_iterSucc_of_not_iterSucc_le hq_le hfq_lt_fv.le hjump ⟨K₀ + K, iterSucc_add hK₀ hK⟩

/-- Every strictly increasing escaping `dropLast` list `ys ⊆ F` meeting `InCovBlock q F` has a
last `InCovBlock` boundary index `i₁` (`i₁ + 2 < ys.length`) with `InCovBlock q F ys[i₁]`,
`q < ys[i₁ + 1] ∉ InCovBlock q F`, and `∀ j ≤ i₁, ys[j] < q ∨ InCovBlock q F ys[j]`. -/
theorem exists_last_covBlock_boundary_index {q : Ω} {F : Finset Ω} {ys : List Ω}
    (hpair : ys.Pairwise (· < ·))
    (hhit : ∃ u ∈ ys.dropLast, InCovBlock q F u)
    (hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y) :
    ∃ i₁ : ℕ, ∃ hi₁ : i₁ + 2 < ys.length,
      InCovBlock q F (ys[i₁]'(by omega)) ∧
      q < ys[i₁ + 1]'(by omega) ∧
      ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)) ∧
      ∀ j (hj : j ≤ i₁), ys[j]'(by omega) < q ∨ InCovBlock q F (ys[j]'(by omega)) := by
  let S : Finset ℕ := (Finset.range (ys.length - 1)).filter
    (fun j => ∃ hj : j < ys.length, InCovBlock q F (ys[j]'hj))
  have hSne : S.Nonempty := by
    obtain ⟨u, hu_dl, hu_in⟩ := hhit
    rcases List.mem_iff_getElem.mp hu_dl with ⟨j, hj, hju⟩
    rw [List.length_dropLast] at hj
    have hj_len : j < ys.length := by omega
    have hju' : ys[j]'hj_len = u := by
      rw [← List.getElem_dropLast (by rw [List.length_dropLast]; exact hj)]
      exact hju
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨hj_len, hju' ▸ hu_in⟩⟩⟩
  let i₁ : ℕ := S.max' hSne
  have hi₁_mem : i₁ ∈ S := Finset.max'_mem S hSne
  have hi₁_lt_dl : i₁ < ys.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁_mem).1
  obtain ⟨hi₁_len, hi₁_in⟩ := (Finset.mem_filter.mp hi₁_mem).2
  obtain ⟨y, hy_dl, hqy, hny⟩ := hout
  rcases List.mem_iff_getElem.mp hy_dl with ⟨k, hk, hky⟩
  rw [List.length_dropLast] at hk
  have hk_len : k < ys.length := by omega
  have hky' : ys[k]'hk_len = y := by
    rw [← List.getElem_dropLast (by rw [List.length_dropLast]; exact hk)]
    exact hky
  have hi₁_lt_k : i₁ < k := by
    by_contra hnot
    have hk_le_i₁ : k ≤ i₁ := not_lt.mp hnot
    have hy_le : y ≤ ys[i₁]'hi₁_len := by
      rw [← hky']
      rcases hk_le_i₁.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpair k i₁ hk_len hi₁_len hlt).le
    exact hny (inCovBlock_downward_closed hi₁_in hqy.le hy_le)
  have hi₁_bound : i₁ + 2 < ys.length := by omega
  have hi₁1_notin : ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)) := by
    intro hin
    have hmem : i₁ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hin⟩⟩
    exact absurd (Finset.le_max' S (i₁ + 1) hmem) (by omega)
  have hq_lt_i₁1 : q < ys[i₁ + 1]'(by omega) :=
    (inCovBlock_ge_q hi₁_in).trans_lt
      (List.pairwise_iff_getElem.mp hpair i₁ (i₁ + 1) (by omega) (by omega) (by omega))
  refine ⟨i₁, hi₁_bound, hi₁_in, hq_lt_i₁1, hi₁1_notin, fun j hj => ?_⟩
  by_cases hlt : ys[j]'(by omega) < q
  · exact Or.inl hlt
  · refine Or.inr (inCovBlock_downward_closed hi₁_in (not_lt.mp hlt) ?_)
    rcases hj.eq_or_lt with rfl | hjl
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpair j i₁ (by omega) (by omega) hjl).le

/-- **Forward Backward-Finite-Gap Boundary Exclusion (All Strides `l ≥ 1`, Any Hit Count `1 ≤ k ≤ l`):**
on `SuccClosed q F`, if `ys ⊆ F` has a boundary `(ys[i₁], ys[i₁ + 1])` (`InCovBlock q F ys[i₁]`,
`¬ InCovBlock q F ys[i₁ + 1]`, `i₁ + 2 < ys.length`) and ANY backward `m * l`-shift
`(ys[i₁ - m * l], ys[i₁ - m * l + 1])` (`m ≥ 1`, `m * l ≤ i₁`) is a finite `IterSucc` gap,
then `¬ Fact ys l`. -/
theorem not_fact_of_succClosed_backward_finite_gap {q : Ω} {F : Finset Ω} {ys : List Ω}
    {l i₁ m K : ℕ}
    (hsc : SuccClosed q F) (hys : ∀ y ∈ ys, y ∈ F)
    (hi₁ : i₁ + 2 < ys.length)
    (hi₁_in : InCovBlock q F (ys[i₁]'(by omega)))
    (hi₁1_notin : ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)))
    (hml : m * l ≤ i₁)
    (hgap : IterSucc (K + 1) (ys[i₁ - m * l]'(by omega)) (ys[i₁ - m * l + 1]'(by omega))) :
    ¬ Fct ys l := by
  intro hf
  have hshift := fact_iterSucc_iter_shift hf m (i := i₁ - m * l) (by omega) hgap
  obtain ⟨K', _, hK'⟩ := hshift
  have h1 : i₁ - m * l + m * l = i₁ := Nat.sub_add_cancel hml
  have h2 : i₁ - m * l + m * l + 1 = i₁ + 1 := by omega
  have hbd_gap : IterSucc (K' + 1) (ys[i₁]'(by omega)) (ys[i₁ + 1]'(by omega)) := by
    simpa only [h1, h2] using hK'
  exact not_iterSucc_boundary_of_succClosed hsc (hys _ (List.getElem_mem (by omega)))
    hi₁_in hi₁1_notin ⟨K' + 1, hbd_gap⟩

/-- **Reverse Backward-Finite-Gap Boundary Exclusion under a Transfinite-Jump Map `f`:**
for any strictly monotone `f` on `F ⊇ ys ∪ {q}` fixing `< q` with `q ≤ f q` and
`¬ ∃ K, IterSucc K q (f q)`, if `∀ j ≤ i₁, ys[j] < q ∨ InCovBlock q F ys[j]`, `m ≥ 1`, `l ≥ 1`,
`m * l ≤ i₁`, and `(ys[i₁ - m * l], ys[i₁ - m * l + 1])` is a finite `IterSucc` gap, then
`¬ Fact (ys.map (resetCovBlock q F f)) l`. -/
theorem not_fact_map_resetCovBlock_of_transfinite_jump_backward_finite_gap
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l i₁ m K : ℕ}
    (hqF : q ∈ F) (hys : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hi₁ : i₁ + 2 < ys.length)
    (hi₁_in : InCovBlock q F (ys[i₁]'(by omega)))
    (hq_lt_i₁1 : q < ys[i₁ + 1]'(by omega))
    (hi₁1_notin : ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)))
    (hle_i₁ : ∀ j (hj : j ≤ i₁), ys[j]'(by omega) < q ∨ InCovBlock q F (ys[j]'(by omega)))
    (hml : m * l ≤ i₁)
    (hgap : IterSucc (K + 1) (ys[i₁ - m * l]'(by omega)) (ys[i₁ - m * l + 1]'(by omega))) :
    ¬ Fct (ys.map (resetCovBlock q F f)) l := by
  intro hf_map
  let g : Ω → Ω := resetCovBlock q F f
  have hml_pos : 1 ≤ m * l := Nat.mul_pos hm hl
  have hg_fix : ∀ j (hj : j ≤ i₁), g (ys[j]'(by omega)) = ys[j]'(by omega) := by
    intro j hj
    rcases hle_i₁ j hj with hlt | hin
    · exact resetCovBlock_eq_self_of_lt hfix_lt (hys _ (List.getElem_mem (by omega))) hlt
    · exact resetCovBlock_of_in hin
  have hgap_map : IterSucc (K + 1)
      ((ys.map g)[i₁ - m * l]'(by simp; omega))
      ((ys.map g)[i₁ - m * l + 1]'(by simp; omega)) := by
    rw [List.getElem_map, List.getElem_map,
      hg_fix (i₁ - m * l) (by omega), hg_fix (i₁ - m * l + 1) (by omega)]
    exact hgap
  obtain ⟨K', _, hK'⟩ :=
    fact_iterSucc_iter_shift hf_map m (i := i₁ - m * l) (by simp; omega) hgap_map
  have h1 : i₁ - m * l + m * l = i₁ := Nat.sub_add_cancel hml
  have h2 : i₁ - m * l + m * l + 1 = i₁ + 1 := by omega
  have hbd_gap : IterSucc (K' + 1) (g (ys[i₁]'(by omega))) (g (ys[i₁ + 1]'(by omega))) := by
    have hK'' : IterSucc (K' + 1) ((ys.map g)[i₁]'(by simp; omega))
        ((ys.map g)[i₁ + 1]'(by simp; omega)) := by
      simpa only [h1, h2] using hK'
    simpa only [List.getElem_map] using hK''
  exact not_iterSucc_mapped_boundary_of_transfinite_jump hqF
    (hys _ (List.getElem_mem (by omega))) hi₁_in hq_lt_i₁1 hi₁1_notin hmono hq_le hjump
    ⟨K' + 1, hbd_gap⟩

/-- **Signed (`↔`) Backward-Finite-Gap Boundary Exclusion (All Strides `l ≥ 1`, Any Hit Count):**
both sides are `False` with zero `TopSpectrum` finiteness hypothesis. -/
theorem fact_iff_map_resetCovBlock_of_backward_finite_gap
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l i₁ m K : ℕ}
    (hqF : q ∈ F) (hsc : SuccClosed q F) (hys : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hi₁ : i₁ + 2 < ys.length)
    (hi₁_in : InCovBlock q F (ys[i₁]'(by omega)))
    (hq_lt_i₁1 : q < ys[i₁ + 1]'(by omega))
    (hi₁1_notin : ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)))
    (hle_i₁ : ∀ j (hj : j ≤ i₁), ys[j]'(by omega) < q ∨ InCovBlock q F (ys[j]'(by omega)))
    (hml : m * l ≤ i₁)
    (hgap : IterSucc (K + 1) (ys[i₁ - m * l]'(by omega)) (ys[i₁ - m * l + 1]'(by omega))) :
    Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l :=
  iff_of_false
    (not_fact_of_succClosed_backward_finite_gap hsc hys hi₁ hi₁_in hi₁1_notin hml hgap)
    (not_fact_map_resetCovBlock_of_transfinite_jump_backward_finite_gap
      hqF hys hmono hfix_lt hq_le hjump hl hm hi₁ hi₁_in hq_lt_i₁1 hi₁1_notin hle_i₁ hml hgap)

/-- **Step-1 (`l = 1`) Finite-Predecessor Specialization:**
if `ys` is a step-1 escaping list whose boundary index `i₁ ≥ 1` is immediately preceded by any
finite `covBy`-predecessor of `q` (`IterSucc (M + 1) ys[i₁ - 1] q`, e.g. `ys[i₁ - 1] = r` where
`r ⋖ q`), then BOTH `Fact ys 1` and `Fact (ys.map (resetCovBlock q F f)) 1` are `False`. -/
theorem fact_iff_map_resetCovBlock_step_one_of_pred_iterSucc
    {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {i₁ M : ℕ}
    (hqF : q ∈ F) (hsc : SuccClosed q F) (hys : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hi₁_pos : 1 ≤ i₁) (hi₁ : i₁ + 2 < ys.length)
    (hi₁_in : InCovBlock q F (ys[i₁]'(by omega)))
    (hq_lt_i₁1 : q < ys[i₁ + 1]'(by omega))
    (hi₁1_notin : ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)))
    (hle_i₁ : ∀ j (hj : j ≤ i₁), ys[j]'(by omega) < q ∨ InCovBlock q F (ys[j]'(by omega)))
    (hpred : IterSucc (M + 1) (ys[i₁ - 1]'(by omega)) q) :
    Fct ys 1 ↔ Fct (ys.map (resetCovBlock q F f)) 1 := by
  obtain ⟨K₀, hK₀⟩ := iterSucc_of_inCovBlock hi₁_in
  have hgap : IterSucc ((M + K₀) + 1) (ys[i₁ - 1 * 1]'(by omega))
      (ys[i₁ - 1 * 1 + 1]'(by omega)) := by
    have hidx : i₁ - 1 * 1 + 1 = i₁ := by omega
    have hsum : (M + 1) + K₀ = (M + K₀) + 1 := by omega
    simpa only [Nat.mul_one, hidx, hsum] using iterSucc_add hpred hK₀
  exact fact_iff_map_resetCovBlock_of_backward_finite_gap
    hqF hsc hys hmono hfix_lt hq_le hjump le_rfl le_rfl hi₁ hi₁_in hq_lt_i₁1 hi₁1_notin
    hle_i₁ (by omega) hgap

end BackwardFiniteGapBoundary

/-! ## Part 3: Sharp Residual Reduction (`IsSharpResidualBlockCrossing`) -/

section SharpResidualReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Sharp Residual Block-Crossing Predicate (`IsSharpResidualBlockCrossing q B F ys l`):**
strictly refines `IsResidualBlockCrossing` by checking pure top-lifts FIRST (discharging ALL
hit counts `k ≥ 1` whenever `TopSpectrum ys[0]` is finite, or `TopSpectrumBelow ys[0] B` is finite
with `ys.getLast < B`) and excluding escaping `dropLast` lists with any finite-gap backward
`m * l`-shift of their `InCovBlock` boundary `(ys[i₁], ys[i₁ + 1])`. -/
def IsSharpResidualBlockCrossing (q B : Ω) (F : Finset Ω) (ys : List Ω) (l : ℕ) : Prop :=
  IsBlockCrossingFactAt q F ys l ∧
  ys.Pairwise (· < ·) ∧ 0 < l ∧
  (∃ hpos : 0 < ys.length, ys[0]'hpos < q) ∧
  ( ( (∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y) ∧
      (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l ∧
      ∀ i₁ (hi₁ : i₁ + 2 < ys.length),
        InCovBlock q F (ys[i₁]'(by omega)) →
        ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)) →
        ∀ m ≥ 1, m * l ≤ i₁ →
          ¬ ∃ K : ℕ, IterSucc (K + 1) (ys[i₁ - m * l]'(by omega)) (ys[i₁ - m * l + 1]'(by omega)) ) ∨
    ( (∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y) ∧
      (∃ hpos : 0 < ys.length,
        ¬ (TopSpectrum (ys[0]'hpos)).Finite ∧
        (¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
          B ≤ ys.getLast (List.ne_nil_of_length_pos hpos))) ) )

/-- `IsSharpResidualBlockCrossing` strictly refines `IsResidualBlockCrossing`. -/
theorem isResidualBlockCrossing_of_isSharpResidualBlockCrossing {q B : Ω} {F : Finset Ω}
    {ys : List Ω} {l : ℕ}
    (h : IsSharpResidualBlockCrossing q B F ys l) :
    IsResidualBlockCrossing q B F ys l := by
  rcases h with ⟨hblk, hpair, hl, h0, hbranch⟩
  refine ⟨hblk, hpair, hl, h0, ?_⟩
  rcases hbranch with ⟨_, hfew, _⟩ | ⟨hdl, hpos, _, hneg⟩
  · exact Or.inl hfew
  · exact Or.inr ⟨hdl, hpos, hneg⟩

/-- Helper: in any strictly increasing `IsBlockCrossingFactAt q F ys l`, any `u ∈ ys` with
`InCovBlock q F u` must lie in `ys.dropLast` (since `ys.getLast` cannot be in `InCovBlock q F`). -/
private lemma mem_dropLast_of_inCovBlock_of_blockCrossing {q : Ω} {F : Finset Ω} {ys : List Ω}
    {l : ℕ} (hpair : ys.Pairwise (· < ·)) (hblk : IsBlockCrossingFactAt q F ys l) :
    ∃ u ∈ ys.dropLast, InCovBlock q F u := by
  rcases hblk with ⟨hlen, _, ⟨u, hu_mem, hu_in⟩, ⟨y₀, hy₀_mem, hy₀_notin, hq_lt_y₀⟩⟩
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  have hu_ne_last : u ≠ ys.getLast hne := by
    intro heq
    subst heq
    have hy₀_le : y₀ ≤ ys.getLast hne := by
      rcases List.mem_iff_getElem.mp hy₀_mem with ⟨j, hj, rfl⟩
      rw [List.getLast_eq_getElem hne]
      rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with hjeq | hjlt
      · simp [hjeq]
      · exact (List.pairwise_iff_getElem.mp hpair j (ys.length - 1) hj (by omega) hjlt).le
    exact hy₀_notin (inCovBlock_downward_closed hu_in hq_lt_y₀.le hy₀_le)
  have hu_dl : u ∈ ys.dropLast := by
    have hmem_app : u ∈ ys.dropLast ++ [ys.getLast hne] := by
      rwa [List.dropLast_append_getLast hne]
    rcases List.mem_append.mp hmem_app with h | h
    · exact h
    · exact (hu_ne_last (List.mem_singleton.mp h)).elim
  exact ⟨u, hu_dl, hu_in⟩

/-- Helper: if `r ⋖ q` and `Fct ys l` with `l + 2 ≤ ys.length` contains some `u ∈ InCovBlock q F`,
then `ys[0] < q`. -/
private lemma head_lt_q_of_nontrivial_mem_covBlock_local {r q : Ω} {F : Finset Ω} {ys : List Ω}
    {l : ℕ} (hrq : r ⋖ q) (hf : Fct ys l) (hlen : l + 2 ≤ ys.length)
    {u : Ω} (hu_mem : u ∈ ys) (hu_in : InCovBlock q F u) :
    ys[0]'(by omega) < q := by
  have hsh := fact_shape hf
  have h0_le_u : ys[0]'(by omega) ≤ u := by
    rcases List.mem_iff_getElem.mp hu_mem with ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsh.1 0 i (by omega) hi hpos).le
  by_contra hnot
  have hq_le_0 : q ≤ ys[0]'(by omega) := not_lt.mp hnot
  have h0_in : InCovBlock q F (ys[0]'(by omega)) :=
    inCovBlock_downward_closed hu_in hq_le_0 h0_le_u
  obtain ⟨p, hp0⟩ := inCovBlock_exists_covBy_pred hrq h0_in
  exact not_covBy_head_of_fact hf hlen p hp0

/-- Local helper: strictly monotone map on `F ⊇ ys` preserves `ReflectionCompletion.ShapedFacts.Shape`. -/
private lemma shape_map_of_strictMono_sharp {F : Finset Ω} {g : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y) (hys : ∀ y ∈ ys, y ∈ F) :
    ReflectionCompletion.ShapedFacts.Shape (ys.map g) l ↔
      ReflectionCompletion.ShapedFacts.Shape ys l := by
  have hpair : (ys.map g).Pairwise (· < ·) ↔ ys.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.trans (Iff.trans ?_ List.pairwise_iff_getElem.symm)
    constructor <;> intro h i j hi hj hij
    · have hlt := h i j hi hj hij
      rcases lt_trichotomy (ys[i]'hi) (ys[j]'hj) with h' | heq | hgt
      · exact h'
      · exact (lt_irrefl _ (heq ▸ hlt)).elim
      · exact (lt_asymm hlt (hmono _ (hys _ (List.getElem_mem hj)) _ (hys _ (List.getElem_mem hi)) hgt)).elim
    · exact hmono _ (hys _ (List.getElem_mem hi)) _ (hys _ (List.getElem_mem hj)) (h i j hi hj hij)
  simp only [ReflectionCompletion.ShapedFacts.Shape, List.length_map, hpair]

/-- **Sharp Signed Residual Reduction (`FinSuccAbove` `Covers`):**
reduces `∀ t, FinSuccAbove q t → Covers t B` (for `r ⋖ q`) to verifying signed `↔` preservation
of `resetCovBlock q F f` ONLY on `IsSharpResidualBlockCrossing q B F ys l`. -/
theorem finSuccAbove_covers_of_sharp_residual_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F → SuccClosed q F →
      ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
        (¬ ∃ K : ℕ, IterSucc K q (f q)) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsSharpResidualBlockCrossing q B F ys l →
          (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l)) :
    ∀ t, FinSuccAbove q t → Covers t B := by
  intro t ht F₀
  obtain ⟨C, m, hmC, hm_in, hmt, hcov_t⟩ := finSuccAbove_exists_chain ht
  let F₁ : Finset Ω := insert r (C ∪ F₀)
  have hrF₁ : r ∈ F₁ := Finset.mem_insert_self _ _
  have hCF₁ : C ⊆ F₁ := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left F₀ hx)
  have hF₀F₁ : F₀ ⊆ F₁ := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right C hx)
  have hqC : q ∈ C := hcov_t q le_rfl (finSuccAbove_lt ht)
  have hqF₁ : q ∈ F₁ := hCF₁ hqC
  obtain ⟨F, hF₁F, hsc, hspecB_sub, hspecB_fix, hspecU_sub, hspecU_fix⟩ :=
    exists_simultaneous_succClosed_full_spectrum_pinning q B F₁
  have hrF : r ∈ F := hF₁F hrF₁
  have hqF : q ∈ F := hF₁F hqF₁
  have hCF : C ⊆ F := hCF₁.trans hF₁F
  have hF₀F : F₀ ⊆ F := hF₀F₁.trans hF₁F
  obtain ⟨f, cf, hbd, hjump, hres⟩ := h F hrF hqF hsc
  have hfr : f r = r := cf.2.1 r hrF hrq.lt
  have hq_le_fq : q ≤ f q := by
    have hrfq : r < f q := hfr ▸ cf.1 r hrF q hqF hrq.lt
    by_contra hnot
    exact hrq.2 hrfq (not_le.mp hnot)
  have hpos_cf : PosCopy q F f :=
    ⟨cf.1, cf.2.1, fun ys l hys hf => (cf.2.2 ys l hys).mp hf⟩
  let g : Ω → Ω := resetCovBlock q F f
  have hmono_g : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y := by
    intro x hx y hy hxy
    dsimp only [g]
    by_cases hxb : InCovBlock q F x <;> by_cases hyb : InCovBlock q F y
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_in hyb]; exact hxy
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_not_in hyb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (cf.1 x hx y hy hxy)
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_in hyb]
      have hxq : x < q := lt_q_of_not_inCovBlock_of_lt hxb hyb hxy
      rw [cf.2.1 x hx hxq]; exact hxy
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_not_in hyb]
      exact cf.1 x hx y hy hxy
  have hlt_g : ∀ x ∈ F, g x < B := by
    intro x hx
    dsimp only [g]
    by_cases hxb : InCovBlock q F x
    · rw [resetCovBlock_of_in hxb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (hbd x hx)
    · rw [resetCovBlock_of_not_in hxb]
      exact hbd x hx
  have hm_in_F : InCovBlock q F m := inCovBlock_mono hCF hm_in
  refine ⟨g, ⟨?_, ?_, ?_⟩, fun x hx => hlt_g x (hF₀F hx)⟩
  · intro x hx y hy hxy
    exact hmono_g x (hF₀F hx) y (hF₀F hy) hxy
  · intro x hx hxt
    by_cases hxq : x < q
    · exact resetCovBlock_eq_self_of_lt cf.2.1 (hF₀F hx) hxq
    · have hqx : q ≤ x := not_lt.mp hxq
      have hxm : x ≤ m := by
        by_contra hnot
        exact hmt.2 (not_le.mp hnot) hxt
      exact resetCovBlock_of_in (inCovBlock_downward_closed hm_in_F hqx hxm)
  · intro ys l hys₀
    have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys₀ y hy)
    by_cases hlen : l + 2 ≤ ys.length
    · by_cases hblk : ∃ u ∈ ys, InCovBlock q F u
      · by_cases hall : ∀ y ∈ ys, y < q ∨ InCovBlock q F y
        · rw [map_resetCovBlock_eq_self_of_lt_or_in cf.2.1 hysF hall]
        · push Not at hall
          obtain ⟨y₀, hy₀_mem, hy₀_ge, hy₀_notin⟩ := hall
          have hq_lt_y₀ : q < y₀ := by
            rcases hy₀_ge.eq_or_lt with rfl | hltq
            · exact (hy₀_notin (InCovBlock.base hqF)).elim
            · exact hltq
          by_cases hshape : ys.Pairwise (· < ·) ∧ 0 < l
          · rcases hshape with ⟨hpair, hl_pos⟩
            have hpos : 0 < ys.length := by omega
            by_cases h0_lt : ys[0]'hpos < q
            · have hblk_cross : IsBlockCrossingFactAt q F ys l :=
                ⟨hlen, ⟨ys[0]'hpos, List.getElem_mem hpos, h0_lt⟩, hblk,
                  ⟨y₀, hy₀_mem, hy₀_notin, hq_lt_y₀⟩⟩
              -- Check pure top-lift FIRST (independent of hit count `card`!)
              by_cases hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y
              · -- Escaping `dropLast`
                by_cases hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card
                · exact fact_iff_map_resetCovBlock_of_dropLast_outside
                    hqF hsc hysF cf.1 hq_le_fq hjump hcard hout
                · have hfew : (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l :=
                    Nat.le_of_lt_succ (Nat.lt_of_not_ge hcard)
                  by_cases hback : ∃ i₁, ∃ hi₁ : i₁ + 2 < ys.length,
                      InCovBlock q F (ys[i₁]'(by omega)) ∧
                      ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)) ∧
                      ∃ m ≥ 1, m * l ≤ i₁ ∧
                        ∃ K : ℕ, IterSucc (K + 1) (ys[i₁ - m * l]'(by omega))
                          (ys[i₁ - m * l + 1]'(by omega))
                  · rcases hback with ⟨i₁, hi₁, hi₁_in, hi₁1_notin, m₀, hm₀, hml, K, hgap⟩
                    have hq_lt_i₁1 : q < ys[i₁ + 1]'(by omega) :=
                      (inCovBlock_ge_q hi₁_in).trans_lt
                        (List.pairwise_iff_getElem.mp hpair i₁ (i₁ + 1) (by omega) (by omega) (by omega))
                    have hle_i₁ : ∀ j (hj : j ≤ i₁),
                        ys[j]'(by omega) < q ∨ InCovBlock q F (ys[j]'(by omega)) := by
                      intro j hj
                      by_cases hlt : ys[j]'(by omega) < q
                      · exact Or.inl hlt
                      · refine Or.inr (inCovBlock_downward_closed hi₁_in (not_lt.mp hlt) ?_)
                        rcases hj.eq_or_lt with rfl | hjl
                        · exact le_rfl
                        · exact (List.pairwise_iff_getElem.mp hpair j i₁ (by omega) (by omega) hjl).le
                    exact fact_iff_map_resetCovBlock_of_backward_finite_gap
                      hqF hsc hysF cf.1 cf.2.1 hq_le_fq hjump hl_pos hm₀ hi₁ hi₁_in hq_lt_i₁1
                      hi₁1_notin hle_i₁ hml hgap
                  · push Not at hback
                    exact hres ys l hysF
                      ⟨hblk_cross, hpair, hl_pos, ⟨hpos, h0_lt⟩,
                        Or.inl ⟨hout, hfew, fun i₁ hi₁ hi₁_in hi₁1_notin m₀ hm₀ hml =>
                          not_exists.mpr (hback i₁ hi₁ hi₁_in hi₁1_notin m₀ hm₀ hml)⟩⟩
              · -- Pure top-lift (`ys.dropLast ⊆ Iio q ∪ InCovBlock q F`)
                push Not at hout
                have hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
                  intro y hy
                  rcases lt_trichotomy y q with hlt | rfl | hgt
                  · exact Or.inl hlt
                  · exact Or.inr (InCovBlock.base hqF)
                  · exact Or.inr (hout y hy hgt)
                have h0F₁ : ys[0]'hpos ∈ F₁ := hF₀F₁ (hys₀ _ (List.getElem_mem hpos))
                by_cases hfinU : (TopSpectrum (ys[0]'hpos)).Finite
                · exact fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
                    hlen hysF h0_lt hdl cf.1 cf.2.1
                    (hspecU_sub _ h0F₁ h0_lt hfinU)
                    (hspecU_fix _ h0F₁ h0_lt hfinU hpos_cf)
                · by_cases hfin_and_lt :
                      (TopSpectrumBelow (ys[0]'hpos) B).Finite ∧
                      ys.getLast (List.ne_nil_of_length_pos hpos) < B
                  · rcases hfin_and_lt with ⟨hfinB, htop_lt⟩
                    exact fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
                      hlen hysF h0_lt htop_lt hdl cf.1 cf.2.1 hbd
                      (hspecB_sub _ h0F₁ h0_lt hfinB)
                      (hspecB_fix _ h0F₁ h0_lt hfinB hpos_cf hbd)
                  · have hneg : ¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
                        B ≤ ys.getLast (List.ne_nil_of_length_pos hpos) := by
                      by_cases hfinB : (TopSpectrumBelow (ys[0]'hpos) B).Finite
                      · exact Or.inr (not_lt.mp (fun hlt => hfin_and_lt ⟨hfinB, hlt⟩))
                      · exact Or.inl hfinB
                    exact hres ys l hysF
                      ⟨hblk_cross, hpair, hl_pos, ⟨hpos, h0_lt⟩,
                        Or.inr ⟨hdl, ⟨hpos, hfinU, hneg⟩⟩⟩
            · -- `q ≤ ys[0]`: neither `ys` nor `ys.map g` can be a `Fact`
              obtain ⟨u, hu_mem, hu_in⟩ := hblk
              have hnf₁ : ¬ Fct ys l := fun hf =>
                h0_lt (head_lt_q_of_nontrivial_mem_covBlock_local hrq hf hlen hu_mem hu_in)
              have hnf₂ : ¬ Fct (ys.map g) l := by
                intro hfm
                have hgu_mem : u ∈ ys.map g := by
                  rw [← resetCovBlock_of_in hu_in]
                  exact List.mem_map_of_mem hu_mem
                have h0m := head_lt_q_of_nontrivial_mem_covBlock_local hrq hfm (by simpa using hlen)
                  hgu_mem hu_in
                have hg0_eq : (ys.map g)[0]'(by simpa using hpos) = g (ys[0]'hpos) := by simp
                rw [hg0_eq] at h0m
                have hq_le_g0 : q ≤ g (ys[0]'hpos) := by
                  dsimp only [g]
                  have hq_le_0 : q ≤ ys[0]'hpos := not_lt.mp h0_lt
                  by_cases h0_in : InCovBlock q F (ys[0]'hpos)
                  · rwa [resetCovBlock_of_in h0_in]
                  · rw [resetCovBlock_of_not_in h0_in]
                    rcases hq_le_0.eq_or_lt with heq | hlt
                    · exact heq ▸ hq_le_fq
                    · exact hq_le_fq.trans (cf.1 q hqF _ (hysF _ (List.getElem_mem hpos)) hlt).le
                exact not_lt_of_ge hq_le_g0 h0m
              exact iff_of_false hnf₁ hnf₂
          · -- `¬ (ys.Pairwise (· < ·) ∧ 0 < l)`: both sides fail `Shape`
            have hnf₁ : ¬ Fct ys l := fun hf =>
              hshape ⟨(fact_shape hf).1, (fact_shape hf).2.1⟩
            have hnf₂ : ¬ Fct (ys.map g) l := by
              intro hfm
              have hsh := (shape_map_of_strictMono_sharp hmono_g hysF).mp (fact_shape hfm)
              exact hshape ⟨hsh.1, hsh.2.1⟩
            exact iff_of_false hnf₁ hnf₂
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map g).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort, fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_sharp hmono_g hysF).symm

/-- **Sharp Positive Residual Reduction (`FinSuccAbove` `PosCovers`):**
positive analogue of `finSuccAbove_covers_of_sharp_residual_block_reset` (no transfinite-jump
hypothesis needed on `f`). -/
theorem finSuccAbove_posCovers_of_sharp_residual_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F → SuccClosed q F →
      ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsSharpResidualBlockCrossing q B F ys l →
          Fct ys l → Fct (ys.map (resetCovBlock q F f)) l) :
    ∀ t, FinSuccAbove q t → PosCovers t B := by
  intro t ht F₀
  obtain ⟨C, m, hmC, hm_in, hmt, hcov_t⟩ := finSuccAbove_exists_chain ht
  let F₁ : Finset Ω := insert r (C ∪ F₀)
  have hrF₁ : r ∈ F₁ := Finset.mem_insert_self _ _
  have hCF₁ : C ⊆ F₁ := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left F₀ hx)
  have hF₀F₁ : F₀ ⊆ F₁ := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right C hx)
  have hqC : q ∈ C := hcov_t q le_rfl (finSuccAbove_lt ht)
  have hqF₁ : q ∈ F₁ := hCF₁ hqC
  obtain ⟨F, hF₁F, hsc, _, hspecB_fix, _, hspecU_fix⟩ :=
    exists_simultaneous_succClosed_full_spectrum_pinning q B F₁
  have hrF : r ∈ F := hF₁F hrF₁
  have hqF : q ∈ F := hF₁F hqF₁
  have hCF : C ⊆ F := hCF₁.trans hF₁F
  have hF₀F : F₀ ⊆ F := hF₀F₁.trans hF₁F
  obtain ⟨f, cf, hbd, hres⟩ := h F hrF hqF hsc
  have hfr : f r = r := cf.2.1 r hrF hrq.lt
  let g : Ω → Ω := resetCovBlock q F f
  have hmono_g : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y := by
    intro x hx y hy hxy
    dsimp only [g]
    by_cases hxb : InCovBlock q F x <;> by_cases hyb : InCovBlock q F y
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_in hyb]; exact hxy
    · rw [resetCovBlock_of_in hxb, resetCovBlock_of_not_in hyb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (cf.1 x hx y hy hxy)
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_in hyb]
      have hxq : x < q := lt_q_of_not_inCovBlock_of_lt hxb hyb hxy
      rw [cf.2.1 x hx hxq]; exact hxy
    · rw [resetCovBlock_of_not_in hxb, resetCovBlock_of_not_in hyb]
      exact cf.1 x hx y hy hxy
  have hlt_g : ∀ x ∈ F, g x < B := by
    intro x hx
    dsimp only [g]
    by_cases hxb : InCovBlock q F x
    · rw [resetCovBlock_of_in hxb]
      exact (inCovBlock_le_map hrq hrF cf.1 hfr hxb).trans_lt (hbd x hx)
    · rw [resetCovBlock_of_not_in hxb]
      exact hbd x hx
  have hm_in_F : InCovBlock q F m := inCovBlock_mono hCF hm_in
  refine ⟨g, ⟨?_, ?_, ?_⟩, fun x hx => hlt_g x (hF₀F hx)⟩
  · intro x hx y hy hxy
    exact hmono_g x (hF₀F hx) y (hF₀F hy) hxy
  · intro x hx hxt
    by_cases hxq : x < q
    · exact resetCovBlock_eq_self_of_lt cf.2.1 (hF₀F hx) hxq
    · have hqx : q ≤ x := not_lt.mp hxq
      have hxm : x ≤ m := by
        by_contra hnot
        exact hmt.2 (not_le.mp hnot) hxt
      exact resetCovBlock_of_in (inCovBlock_downward_closed hm_in_F hqx hxm)
  · intro ys l hys₀ hfy
    have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys₀ y hy)
    by_cases hlen : l + 2 ≤ ys.length
    · by_cases hblk : ∃ u ∈ ys, InCovBlock q F u
      · by_cases hall : ∀ y ∈ ys, y < q ∨ InCovBlock q F y
        · rw [map_resetCovBlock_eq_self_of_lt_or_in cf.2.1 hysF hall]; exact hfy
        · push Not at hall
          obtain ⟨y₀, hy₀_mem, hy₀_ge, hy₀_notin⟩ := hall
          have hq_lt_y₀ : q < y₀ := by
            rcases hy₀_ge.eq_or_lt with rfl | hltq
            · exact (hy₀_notin (InCovBlock.base hqF)).elim
            · exact hltq
          have hsh := fact_shape hfy
          have hpos : 0 < ys.length := by omega
          obtain ⟨u, hu_mem, hu_in⟩ := hblk
          have h0_lt : ys[0]'hpos < q :=
            head_lt_q_of_nontrivial_mem_covBlock_local hrq hfy hlen hu_mem hu_in
          have hblk_cross : IsBlockCrossingFactAt q F ys l :=
            ⟨hlen, ⟨ys[0]'hpos, List.getElem_mem hpos, h0_lt⟩, ⟨u, hu_mem, hu_in⟩,
              ⟨y₀, hy₀_mem, hy₀_notin, hq_lt_y₀⟩⟩
          by_cases hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y
          · by_cases hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card
            · exact (not_fact_of_succClosed_dropLast_outside hsc hysF hcard hout hfy).elim
            · have hfew : (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l :=
                Nat.le_of_lt_succ (Nat.lt_of_not_ge hcard)
              by_cases hback : ∃ i₁, ∃ hi₁ : i₁ + 2 < ys.length,
                  InCovBlock q F (ys[i₁]'(by omega)) ∧
                  ¬ InCovBlock q F (ys[i₁ + 1]'(by omega)) ∧
                  ∃ m ≥ 1, m * l ≤ i₁ ∧
                    ∃ K : ℕ, IterSucc (K + 1) (ys[i₁ - m * l]'(by omega))
                      (ys[i₁ - m * l + 1]'(by omega))
              · rcases hback with ⟨i₁, hi₁, hi₁_in, hi₁1_notin, m₀, _, hml, K, hgap⟩
                exact (not_fact_of_succClosed_backward_finite_gap
                  hsc hysF hi₁ hi₁_in hi₁1_notin hml hgap hfy).elim
              · push Not at hback
                exact hres ys l hysF
                  ⟨hblk_cross, hsh.1, hsh.2.1, ⟨hpos, h0_lt⟩,
                    Or.inl ⟨hout, hfew, fun i₁ hi₁ hi₁_in hi₁1_notin m₀ hm₀ hml =>
                      not_exists.mpr (hback i₁ hi₁ hi₁_in hi₁1_notin m₀ hm₀ hml)⟩⟩ hfy
          · push Not at hout
            have hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
              intro y hy
              rcases lt_trichotomy y q with hlt | rfl | hgt
              · exact Or.inl hlt
              · exact Or.inr (InCovBlock.base hqF)
              · exact Or.inr (hout y hy hgt)
            have h0F₁ : ys[0]'hpos ∈ F₁ := hF₀F₁ (hys₀ _ (List.getElem_mem hpos))
            by_cases hfinU : (TopSpectrum (ys[0]'hpos)).Finite
            · exact fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
                hlen hysF hdl cf.2.1 (hspecU_fix _ h0F₁ h0_lt hfinU cf) hfy
            · by_cases hfin_and_lt :
                  (TopSpectrumBelow (ys[0]'hpos) B).Finite ∧
                  ys.getLast (List.ne_nil_of_length_pos hpos) < B
              · rcases hfin_and_lt with ⟨hfinB, htop_lt⟩
                exact fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
                  hlen hysF htop_lt hdl cf.2.1
                  (hspecB_fix _ h0F₁ h0_lt hfinB cf hbd) hfy
              · have hneg : ¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
                    B ≤ ys.getLast (List.ne_nil_of_length_pos hpos) := by
                  by_cases hfinB : (TopSpectrumBelow (ys[0]'hpos) B).Finite
                  · exact Or.inr (not_lt.mp (fun hlt => hfin_and_lt ⟨hfinB, hlt⟩))
                  · exact Or.inl hfinB
                exact hres ys l hysF
                  ⟨hblk_cross, hsh.1, hsh.2.1, ⟨hpos, h0_lt⟩,
                    Or.inr ⟨hdl, ⟨hpos, hfinU, hneg⟩⟩⟩ hfy
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF hfy
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map g).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_sharp hmono_g hysF).mpr (fact_shape hfy)

/-- **Contrapositive Sharp Signed Residual Obstruction Theorem:** -/
theorem exists_sharp_residual_blockCrossing_obstruction_of_not_covers {r q B : Ω} (hrq : r ⋖ q)
    (hfail : ¬ ∀ t, FinSuccAbove q t → Covers t B) :
    ∃ F : Finset Ω, r ∈ F ∧ q ∈ F ∧ SuccClosed q F ∧
      ∀ f, Copy q F f → (∀ x ∈ F, f x < B) → (¬ ∃ K : ℕ, IterSucc K q (f q)) →
        ∃ ys l, (∀ y ∈ ys, y ∈ F) ∧ IsSharpResidualBlockCrossing q B F ys l ∧
          ¬ (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l) := by
  by_contra hall
  push Not at hall
  refine hfail (finSuccAbove_covers_of_sharp_residual_block_reset hrq ?_)
  intro F hrF hqF hsc
  obtain ⟨f, cf, hbd, hjump, hres⟩ := hall F hrF hqF hsc
  exact ⟨f, cf, hbd, not_exists.mpr hjump, hres⟩

/-- **Contrapositive Sharp Positive Residual Obstruction Theorem:** -/
theorem exists_sharp_residual_blockCrossing_obstruction_of_not_posCovers {r q B : Ω} (hrq : r ⋖ q)
    (hfail : ¬ ∀ t, FinSuccAbove q t → PosCovers t B) :
    ∃ F : Finset Ω, r ∈ F ∧ q ∈ F ∧ SuccClosed q F ∧
      ∀ f, PosCopy q F f → (∀ x ∈ F, f x < B) →
        ∃ ys l, (∀ y ∈ ys, y ∈ F) ∧ IsSharpResidualBlockCrossing q B F ys l ∧
          Fct ys l ∧ ¬ Fct (ys.map (resetCovBlock q F f)) l := by
  by_contra hall
  push Not at hall
  exact hfail (finSuccAbove_posCovers_of_sharp_residual_block_reset hrq hall)

end SharpResidualReduction

/-! ## Part 4: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oFive : ONote := ONote.oadd ONote.zero 5 ONote.zero
private def oSix : ONote := ONote.oadd ONote.zero 6 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaPowFive : ONote := ONote.oadd oFive 1 ONote.zero
private def oOmegaPowFiveWall : ONote := ONote.oadd oFive 1 oFive
private def oOmegaPowFivePast : ONote := ONote.oadd oFive 1 oSix
private def oOmegaPowOmegaPlusTwo : ONote := ONote.oadd oOmegaPlusTwo 1 ONote.zero
private def oOmegaPowOmegaPlusTwoWall : ONote :=
  ONote.oadd oOmegaPlusTwo 1 (ONote.oadd oOne 1 oThree)
private def oOmegaPowOmegaPlusTwoPast : ONote :=
  ONote.oadd oOmegaPlusTwo 1 (ONote.oadd oOne 1 oFour)
private def oOmegaPowOmegaSq : ONote := ONote.oadd oOmegaSq 1 ONote.zero
private def oOmegaPowOmegaSqWall : ONote :=
  ONote.oadd oOmegaSq 1 (ONote.oadd oTwo 1 oTwo)
private def oOmegaPowOmegaSqPast : ONote :=
  ONote.oadd oOmegaSq 1 (ONote.oadd oTwo 1 oThree)

/-- `R1Calculator` kernel verification (`by decide`) of `< ε₀` landmarks:
`ω^5`, `ω^(ω + 2)`, and `ω^(ω^2)`. -/
theorem r1check_sharp_residual_landmarks :
    endpoint oOmegaPowFive = oOmegaPowFiveWall ∧
    intervalCheck ⟨oOmegaPowFive, by decide⟩ ⟨oOmegaPowFiveWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowFive, by decide⟩ ⟨oOmegaPowFivePast, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaPlusTwo = oOmegaPowOmegaPlusTwoWall ∧
    intervalCheck ⟨oOmegaPowOmegaPlusTwo, by decide⟩ ⟨oOmegaPowOmegaPlusTwoWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaPlusTwo, by decide⟩ ⟨oOmegaPowOmegaPlusTwoPast, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSq = oOmegaPowOmegaSqWall ∧
    intervalCheck ⟨oOmegaPowOmegaSq, by decide⟩ ⟨oOmegaPowOmegaSqWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSq, by decide⟩ ⟨oOmegaPowOmegaSqPast, by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms exists_simultaneous_succClosed_full_spectrum_pinning
#print axioms fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
#print axioms fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
#print axioms fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum_unbounded
#print axioms not_fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrumBelow_ge
#print axioms iterSucc_add
#print axioms not_iterSucc_boundary_of_succClosed
#print axioms not_iterSucc_mapped_boundary_of_transfinite_jump
#print axioms exists_last_covBlock_boundary_index
#print axioms not_fact_of_succClosed_backward_finite_gap
#print axioms not_fact_map_resetCovBlock_of_transfinite_jump_backward_finite_gap
#print axioms fact_iff_map_resetCovBlock_of_backward_finite_gap
#print axioms fact_iff_map_resetCovBlock_step_one_of_pred_iterSucc
#print axioms isResidualBlockCrossing_of_isSharpResidualBlockCrossing
#print axioms finSuccAbove_covers_of_sharp_residual_block_reset
#print axioms finSuccAbove_posCovers_of_sharp_residual_block_reset
#print axioms exists_sharp_residual_blockCrossing_obstruction_of_not_covers
#print axioms exists_sharp_residual_blockCrossing_obstruction_of_not_posCovers
#print axioms r1check_sharp_residual_landmarks

end LogicUnity.CrossRepo.ImageCoreSharpResidualBoundary
