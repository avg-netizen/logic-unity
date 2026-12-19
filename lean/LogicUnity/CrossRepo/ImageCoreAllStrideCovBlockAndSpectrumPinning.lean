import LogicUnity.CrossRepo.ImageCoreFiniteGapContraction
import LogicUnity.CrossRepo.ImageCoreCBRankTopPinning
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Universal Finite-Spectrum Top Pinning,
# Upper-Sliding Spectrum Cofinality, and All-Stride (`l ≥ 1`) `InCovBlock` Rigidity

Advances `ROADMAP.md` Active Target #2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`Covers S_I S_I` and `PosCovers S_I^+ S_I^+`) unconditionally in ZFC (zero `sorry`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Main results

1. **Part 1 — Universal Finite-Spectrum Top Pinning (no `CBRank` hypothesis):**
   - `strictMono_eq_id_of_finite_mapsTo`: any strictly monotone self-map on a finite subset of a
     linear order is the identity on that subset.
   - `TopSpectrumBelow a B` and `PrefixTopSpectrumBelow xs l B`.
   - `exists_witness_hull_pinning_finite_topSpectrumBelow`,
     `exists_witness_hull_pinning_finite_topSpectrum`, and
     `exists_witness_hull_pinning_finite_prefixTopSpectrumBelow`: finite witness hulls fixing
     every top in any finite spectrum under `PosCopy q F f` (at arbitrarily large `a`, without
     any `CBRank` hypothesis).
   - `posCovers_succ_of_finite_prefixTopSpectrumBelow`,
     `covers_succ_of_finite_prefixTopSpectrumBelow`,
     `posCovers_succ_of_finite_topSpectrumBelow`,
     `covers_succ_of_finite_topSpectrumBelow`: successor lifting when `q` belongs to a finite
     prefix or head top-spectrum.
   - `exists_stageOneI_threshold_infinite_spectra` and
     `exists_posStageOneI_threshold_infinite_spectra`: at any canonical failing threshold
     `q ⋖ p < S_I` (resp. `S_I^+`), every prefix or head top-spectrum containing `q` must be
     infinite.

2. **Part 2 — Upper-Sliding Interval Spectrum Cofinality & Signed Non-Fact Cofinality:**
   - `prefixTopSpectrum_cofinal_of_slideUpperPos`, `topSpectrum_cofinal_of_slideUpperPos`,
     `prefixTopSpectrumBelow_disjoint_interval_of_finite`,
     `topSpectrumBelow_disjoint_interval_of_finite`: under `SlideUpperPos q d`, any top in
     `[q, d)` makes its prefix/head top-spectrum cofinal in `d` (hence infinite), so every
     finite spectrum below `d` is disjoint from `[q, d)`.
   - `SlideUpperSigned`, `not_fact_top_cofinal_of_slideUpperSigned`: on the signed upper-sliding
     branch, any non-fact top in `[q, d)` also generates cofinally many non-facts below `d`.

3. **Part 3 — All-Stride (`l ≥ 1`) `InCovBlock` Residue Contraction & `l + 1`-Hit Rigidity:**
   - `fact_all_stride_residue_contraction`: if `ys[i], ys[i + c] ∈ InCovBlock q F` (`1 ≤ c`,
     `i + c < ys.length - 1`), then every residue class `r < c` contracts all shifted gaps
     `(ys[i + r + m * l], ys[i + r + m * l + 1])` into finite `IterSucc` gaps (excluding limits).
   - `fact_all_stride_dropLast_iterSucc_of_hits` & `fact_all_stride_dropLast_iterSucc_of_card_hits`:
     for ANY stride `l ≥ 1`, if `ys.dropLast` meets `InCovBlock q F` in at least `l + 1` points
     (equivalently `i + l ≤ j < ys.length - 1` with `ys[i], ys[j] ∈ InCovBlock q F`), then
     EVERY `y ∈ ys.dropLast` with `q ≤ y` satisfies `∃ K, IterSucc K q y`.
   - `exists_finset_covBlock_containing_all_stride_dropLast`: finite hull extension `F' ⊇ F ∪ ys`
     putting all of `ys.dropLast ∩ Ici q` into `InCovBlock q F'`, so `resetCovBlock q F' f`
     fixes `ys.dropLast` verbatim (generalizing `ImageCoreFiniteGapContraction` from `l = 1`
     to all strides `l ≥ 1`).

4. **Part 4 — Complete All-Stride `resetCovBlock` List Fixity:**
   - `exists_finset_resetCovBlock_fixes_all_stride_fact_of_finite_topSpectrum` and
     `exists_finset_resetCovBlock_fixes_all_stride_fact_of_cbRank`: combining Part 1 and Part 3,
     any nontrivial `Fact ys l` (`l ≥ 1`) with `ys[0] < q`, `≥ l + 1` hits in `InCovBlock q F`,
     and finite `TopSpectrumBelow ys[0] B` (in particular `CBRank n ys[0]`) is fixed verbatim
     (including `ys.getLast`) by `resetCovBlock q F' f` on a finite extension `F'`.

5. **Part 5 — `R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreAllStrideCovBlockAndSpectrumPinning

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

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ## Part 1: Universal Finite-Spectrum Top Pinning (No `CBRank` Hypothesis) -/

section UniversalFiniteSpectrumPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Tops below `B` of nontrivial `SubtleOmega.Fact`s starting at `a`. -/
def TopSpectrumBelow (a B : Ω) : Set Ω :=
  {c | c < B ∧ NontrivialFactAt a c}

/-- Tops below `B` of `SubtleOmega.Fact`s with fixed prefix `xs` at step `l`. -/
def PrefixTopSpectrumBelow (xs : List Ω) (l : ℕ) (B : Ω) : Set Ω :=
  {c | c < B ∧ Fct (xs ++ [c]) l}

/-- Any strictly monotone self-map on a finite subset `T` of a linear order is the identity on `T`. -/
theorem strictMono_eq_id_of_finset_mapsTo {T : Finset Ω} {f : Ω → Ω}
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y)
    (hmaps : ∀ x ∈ T, f x ∈ T) :
    ∀ x ∈ T, f x = x := by
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (ne_of_lt (hmono x hx y hy hlt))
    · rfl
    · exact absurd hxy (ne_of_gt (hmono y hy x hx hgt))
  have hsub : T.image f ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hmaps x hx
  have himg_eq : T.image f = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  by_contra hnot
  push Not at hnot
  let D : Finset Ω := T.filter (fun x => f x ≠ x)
  have hDne : D.Nonempty := by
    rcases hnot with ⟨x, hxT, hfx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hfx⟩⟩
  let x₀ : Ω := D.min' hDne
  have hx₀D : x₀ ∈ D := Finset.min'_mem D hDne
  have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀D).1
  have hfx₀_ne : f x₀ ≠ x₀ := (Finset.mem_filter.mp hx₀D).2
  have hmin : ∀ y ∈ T, y < x₀ → f y = y := by
    intro y hyT hyx
    by_contra hfy
    have hyD : y ∈ D := Finset.mem_filter.mpr ⟨hyT, hfy⟩
    exact not_lt_of_ge (Finset.min'_le D y hyD) hyx
  rcases lt_or_gt_of_ne hfx₀_ne with hlt | hgt
  · have hfx₀T : f x₀ ∈ T := hmaps x₀ hx₀T
    have hff : f (f x₀) = f x₀ := hmin (f x₀) hfx₀T hlt
    exact hfx₀_ne (hinj hfx₀T hx₀T hff)
  · have hx₀_img : x₀ ∈ T.image f := by rw [himg_eq]; exact hx₀T
    rcases Finset.mem_image.mp hx₀_img with ⟨y, hyT, hfy⟩
    rcases lt_trichotomy y x₀ with hyx | rfl | hxy
    · exact hyx.ne (by rw [← hmin y hyT hyx, hfy])
    · exact hgt.ne' hfy
    · exact lt_irrefl x₀ (hgt.trans (hfy ▸ hmono x₀ hx₀T y hyT hxy))

/-- **Universal Finite `TopSpectrumBelow` Witness Hull (No `CBRank` Needed):**
if `TopSpectrumBelow a B` is finite, there exists a finite witness hull `W : Finset Ω` such that
for EVERY `q > a`, EVERY `F ⊇ W`, and EVERY `PosCopy q F f` below `B`, `f` fixes every
`c ∈ TopSpectrumBelow a B`. -/
theorem exists_witness_hull_pinning_finite_topSpectrumBelow {a B : Ω}
    (hfin : (TopSpectrumBelow a B).Finite) :
    ∃ W : Finset Ω, ∀ {q : Ω}, a < q → ∀ {F : Finset Ω}, W ⊆ F →
      ∀ {f : Ω → Ω}, PosCopy q F f → (∀ x ∈ F, f x < B) →
        ∀ c ∈ TopSpectrumBelow a B, f c = c := by
  let T : Finset Ω := hfin.toFinset
  have hmemT : ∀ c, c ∈ T ↔ c ∈ TopSpectrumBelow a B := fun c => hfin.mem_toFinset
  have hwit : ∀ c : T, ∃ zs l, Fct zs l ∧ l + 2 ≤ zs.length ∧
      zs[0]? = some a ∧ zs.getLast? = some c.1 := fun c => ((hmemT c.1).mp c.2).2
  choose zs l hfact hlen h0 hlast using hwit
  let W : Finset Ω := T.attach.biUnion (fun c => (zs c).toFinset)
  refine ⟨W, fun {q} haq {F} hWF {f} cf hbd => ?_⟩
  have hTsubF : ∀ c ∈ T, c ∈ F := by
    intro c hcT
    have hc_mem : c ∈ zs ⟨c, hcT⟩ := List.mem_of_getLast? (hlast ⟨c, hcT⟩)
    exact hWF (Finset.mem_biUnion.mpr ⟨⟨c, hcT⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hc_mem⟩)
  have hmaps : ∀ c ∈ T, f c ∈ T := by
    intro c hcT
    have hzsF : ∀ y ∈ zs ⟨c, hcT⟩, y ∈ F := fun y hy =>
      hWF (Finset.mem_biUnion.mpr ⟨⟨c, hcT⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hy⟩)
    have hfmap : Fct ((zs ⟨c, hcT⟩).map f) (l ⟨c, hcT⟩) :=
      cf.2.2 (zs ⟨c, hcT⟩) (l ⟨c, hcT⟩) hzsF (hfact ⟨c, hcT⟩)
    have ha_mem : a ∈ zs ⟨c, hcT⟩ := by
      have h0' := h0 ⟨c, hcT⟩
      have hpos : 0 < (zs ⟨c, hcT⟩).length := by have := hlen ⟨c, hcT⟩; omega
      rw [List.getElem?_eq_getElem hpos] at h0'
      exact (Option.some.inj h0') ▸ List.getElem_mem hpos
    have hfa : f a = a := cf.2.1 a (hzsF a ha_mem) haq
    have h0_map : ((zs ⟨c, hcT⟩).map f)[0]? = some a := by
      rw [List.getElem?_map, h0 ⟨c, hcT⟩, Option.map_some, hfa]
    have hlast_map : ((zs ⟨c, hcT⟩).map f).getLast? = some (f c) := by
      rw [List.getLast?_map, hlast ⟨c, hcT⟩, Option.map_some]
    exact (hmemT (f c)).mpr ⟨hbd c (hTsubF c hcT),
      ⟨(zs ⟨c, hcT⟩).map f, l ⟨c, hcT⟩, hfmap, by simpa using hlen ⟨c, hcT⟩, h0_map, hlast_map⟩⟩
  have hmonoT : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y :=
    fun x hx y hy hxy => cf.1 x (hTsubF x hx) y (hTsubF y hy) hxy
  have hid := strictMono_eq_id_of_finset_mapsTo hmonoT hmaps
  intro c hc
  exact hid c ((hmemT c).mpr hc)

/-- **Unbounded Universal Finite `TopSpectrum` Witness Hull (No `CBRank`, No Upper Bound `B`):** -/
theorem exists_witness_hull_pinning_finite_topSpectrum {a : Ω}
    (hfin : (TopSpectrum a).Finite) :
    ∃ W : Finset Ω, ∀ {q : Ω}, a < q → ∀ {F : Finset Ω}, W ⊆ F →
      ∀ {f : Ω → Ω}, PosCopy q F f → ∀ c ∈ TopSpectrum a, f c = c := by
  let T : Finset Ω := hfin.toFinset
  have hmemT : ∀ c, c ∈ T ↔ c ∈ TopSpectrum a := fun c => hfin.mem_toFinset
  have hwit : ∀ c : T, ∃ zs l, Fct zs l ∧ l + 2 ≤ zs.length ∧
      zs[0]? = some a ∧ zs.getLast? = some c.1 := fun c => (hmemT c.1).mp c.2
  choose zs l hfact hlen h0 hlast using hwit
  let W : Finset Ω := T.attach.biUnion (fun c => (zs c).toFinset)
  refine ⟨W, fun {q} haq {F} hWF {f} cf => ?_⟩
  have hTsubF : ∀ c ∈ T, c ∈ F := by
    intro c hcT
    have hc_mem : c ∈ zs ⟨c, hcT⟩ := List.mem_of_getLast? (hlast ⟨c, hcT⟩)
    exact hWF (Finset.mem_biUnion.mpr ⟨⟨c, hcT⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hc_mem⟩)
  have hmaps : ∀ c ∈ T, f c ∈ T := by
    intro c hcT
    have hzsF : ∀ y ∈ zs ⟨c, hcT⟩, y ∈ F := fun y hy =>
      hWF (Finset.mem_biUnion.mpr ⟨⟨c, hcT⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hy⟩)
    have hfmap : Fct ((zs ⟨c, hcT⟩).map f) (l ⟨c, hcT⟩) :=
      cf.2.2 (zs ⟨c, hcT⟩) (l ⟨c, hcT⟩) hzsF (hfact ⟨c, hcT⟩)
    have ha_mem : a ∈ zs ⟨c, hcT⟩ := by
      have h0' := h0 ⟨c, hcT⟩
      have hpos : 0 < (zs ⟨c, hcT⟩).length := by have := hlen ⟨c, hcT⟩; omega
      rw [List.getElem?_eq_getElem hpos] at h0'
      exact (Option.some.inj h0') ▸ List.getElem_mem hpos
    have hfa : f a = a := cf.2.1 a (hzsF a ha_mem) haq
    have h0_map : ((zs ⟨c, hcT⟩).map f)[0]? = some a := by
      rw [List.getElem?_map, h0 ⟨c, hcT⟩, Option.map_some, hfa]
    have hlast_map : ((zs ⟨c, hcT⟩).map f).getLast? = some (f c) := by
      rw [List.getLast?_map, hlast ⟨c, hcT⟩, Option.map_some]
    exact (hmemT (f c)).mpr
      ⟨(zs ⟨c, hcT⟩).map f, l ⟨c, hcT⟩, hfmap, by simpa using hlen ⟨c, hcT⟩, h0_map, hlast_map⟩
  have hid := strictMono_eq_id_of_finset_mapsTo
    (fun x hx y hy hxy => cf.1 x (hTsubF x hx) y (hTsubF y hy) hxy) hmaps
  intro c hc
  exact hid c ((hmemT c).mpr hc)

/-- **Universal Finite `PrefixTopSpectrumBelow` Witness Hull:**
if `PrefixTopSpectrumBelow xs l B` is finite, there exists a finite hull `W : Finset Ω` such
that for EVERY `q` above `xs`, EVERY `F ⊇ W`, and EVERY `PosCopy q F f` below `B`, `f` fixes
every `c ∈ PrefixTopSpectrumBelow xs l B`. -/
theorem exists_witness_hull_pinning_finite_prefixTopSpectrumBelow {xs : List Ω} {l : ℕ} {B : Ω}
    (hfin : (PrefixTopSpectrumBelow xs l B).Finite) :
    ∃ W : Finset Ω, ∀ {q : Ω}, (∀ x ∈ xs, x < q) → ∀ {F : Finset Ω}, W ⊆ F →
      ∀ {f : Ω → Ω}, PosCopy q F f → (∀ x ∈ F, f x < B) →
        ∀ c ∈ PrefixTopSpectrumBelow xs l B, f c = c := by
  let T : Finset Ω := hfin.toFinset
  have hmemT : ∀ c, c ∈ T ↔ c ∈ PrefixTopSpectrumBelow xs l B := fun c => hfin.mem_toFinset
  let W : Finset Ω := xs.toFinset ∪ T
  refine ⟨W, fun {q} hxs {F} hWF {f} cf hbd => ?_⟩
  have hxsF : ∀ x ∈ xs, x ∈ F := fun x hx =>
    hWF (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have hTsubF : ∀ c ∈ T, c ∈ F := fun c hc => hWF (Finset.mem_union_right _ hc)
  have hmap_xs : xs.map f = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun x hx => cf.2.1 x (hxsF x hx) (hxs x hx)
  have hmaps : ∀ c ∈ T, f c ∈ T := by
    intro c hcT
    have hsub : ∀ y ∈ xs ++ [c], y ∈ F := by
      intro y hy
      rcases List.mem_append.mp hy with hx | hc
      · exact hxsF y hx
      · rw [List.mem_singleton.mp hc]; exact hTsubF c hcT
    have hfc : Fct (xs ++ [f c]) l := by
      have h := cf.2.2 (xs ++ [c]) l hsub ((hmemT c).mp hcT).2
      simpa [List.map_append, hmap_xs] using h
    exact (hmemT (f c)).mpr ⟨hbd c (hTsubF c hcT), hfc⟩
  have hid := strictMono_eq_id_of_finset_mapsTo
    (fun x hx y hy hxy => cf.1 x (hTsubF x hx) y (hTsubF y hy) hxy) hmaps
  intro c hc
  exact hid c ((hmemT c).mpr hc)

/-- **Positive Successor Lifting from Finite `PrefixTopSpectrumBelow`:** -/
theorem posCovers_succ_of_finite_prefixTopSpectrumBelow {B q p : Ω} {xs : List Ω} {l : ℕ}
    (hqp : q ⋖ p) (hcov : PosCovers q B)
    (hxs : ∀ x ∈ xs, x < q)
    (hq_mem : q ∈ PrefixTopSpectrumBelow xs l B)
    (hfin : (PrefixTopSpectrumBelow xs l B).Finite) :
    PosCovers p B := by
  obtain ⟨W, hW⟩ := exists_witness_hull_pinning_finite_prefixTopSpectrumBelow hfin
  refine posCovers_succ_of_finite_images hqp hcov ⟨W, (Set.finite_singleton q).subset ?_⟩
  rintro y ⟨f, cf, hbd, rfl⟩
  exact Set.mem_singleton_iff.mpr (hW hxs Finset.Subset.rfl cf hbd q hq_mem)

/-- **Signed Successor Lifting from Finite `PrefixTopSpectrumBelow`:** -/
theorem covers_succ_of_finite_prefixTopSpectrumBelow {B q p : Ω} {xs : List Ω} {l : ℕ}
    (hqp : q ⋖ p) (hcov : Covers q B)
    (hxs : ∀ x ∈ xs, x < q)
    (hq_mem : q ∈ PrefixTopSpectrumBelow xs l B)
    (hfin : (PrefixTopSpectrumBelow xs l B).Finite) :
    Covers p B := by
  obtain ⟨W, hW⟩ := exists_witness_hull_pinning_finite_prefixTopSpectrumBelow hfin
  refine covers_succ_of_finite_images hqp hcov ⟨W, (Set.finite_singleton q).subset ?_⟩
  rintro y ⟨f, cf, hbd, rfl⟩
  exact Set.mem_singleton_iff.mpr (hW hxs Finset.Subset.rfl (posCopy_of_copy cf) hbd q hq_mem)

/-- **Positive Successor Lifting from Finite `TopSpectrumBelow`:** -/
theorem posCovers_succ_of_finite_topSpectrumBelow {B q p a : Ω}
    (hqp : q ⋖ p) (hcov : PosCovers q B) (haq : a < q)
    (hq_mem : q ∈ TopSpectrumBelow a B)
    (hfin : (TopSpectrumBelow a B).Finite) :
    PosCovers p B := by
  obtain ⟨W, hW⟩ := exists_witness_hull_pinning_finite_topSpectrumBelow hfin
  refine posCovers_succ_of_finite_images hqp hcov ⟨W, (Set.finite_singleton q).subset ?_⟩
  rintro y ⟨f, cf, hbd, rfl⟩
  exact Set.mem_singleton_iff.mpr (hW haq Finset.Subset.rfl cf hbd q hq_mem)

/-- **Signed Successor Lifting from Finite `TopSpectrumBelow`:** -/
theorem covers_succ_of_finite_topSpectrumBelow {B q p a : Ω}
    (hqp : q ⋖ p) (hcov : Covers q B) (haq : a < q)
    (hq_mem : q ∈ TopSpectrumBelow a B)
    (hfin : (TopSpectrumBelow a B).Finite) :
    Covers p B := by
  obtain ⟨W, hW⟩ := exists_witness_hull_pinning_finite_topSpectrumBelow hfin
  refine covers_succ_of_finite_images hqp hcov ⟨W, (Set.finite_singleton q).subset ?_⟩
  rintro y ⟨f, cf, hbd, rfl⟩
  exact Set.mem_singleton_iff.mpr (hW haq Finset.Subset.rfl (posCopy_of_copy cf) hbd q hq_mem)

/-- **Canonical Signed Failing Threshold Infinite-Spectrum Theorem (`S_I < C_I`):**
at the least failing predecessor `q ⋖ p < S_I`, every `PrefixTopSpectrumBelow xs l S_I`
(with `xs ⊆ Iio q`) and every `TopSpectrumBelow a S_I` (with `a < q`) containing `q` must be
infinite. -/
theorem exists_stageOneI_threshold_infinite_spectra (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < stageOneI reg ∧
      Covers q (stageOneI reg) ∧ ¬ Covers p (stageOneI reg) ∧
      (∀ (xs : List Ω) (l : ℕ), (∀ x ∈ xs, x < q) → Fct (xs ++ [q]) l →
        (PrefixTopSpectrumBelow xs l (stageOneI reg)).Infinite) ∧
      (∀ a < q, NontrivialFactAt a q →
        (TopSpectrumBelow a (stageOneI reg)).Infinite) := by
  obtain ⟨q, p, _, hqp, hpS, hcov, hncov, -, -, -, -⟩ :=
    stageOneI_sliding_dichotomy reg hlt
  have hqS : q < stageOneI reg := hqp.lt.trans hpS
  refine ⟨q, p, hqp, hpS, hcov, hncov, ?_, ?_⟩
  · intro xs l hxs hfq hfin
    exact hncov (covers_succ_of_finite_prefixTopSpectrumBelow hqp hcov hxs ⟨hqS, hfq⟩ hfin)
  · intro a haq hna hfin
    exact hncov (covers_succ_of_finite_topSpectrumBelow hqp hcov haq ⟨hqS, hna⟩ hfin)

/-- **Canonical Positive Failing Threshold Infinite-Spectrum Theorem (`S_I^+ < C_I^+`):** -/
theorem exists_posStageOneI_threshold_infinite_spectra (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < posStageOneI reg ∧
      PosCovers q (posStageOneI reg) ∧ ¬ PosCovers p (posStageOneI reg) ∧
      (∀ (xs : List Ω) (l : ℕ), (∀ x ∈ xs, x < q) → Fct (xs ++ [q]) l →
        (PrefixTopSpectrumBelow xs l (posStageOneI reg)).Infinite) ∧
      (∀ a < q, NontrivialFactAt a q →
        (TopSpectrumBelow a (posStageOneI reg)).Infinite) := by
  obtain ⟨q, p, _, hqp, hpS, hcov, hncov, -, -, -, -⟩ :=
    posStageOneI_sliding_dichotomy reg hlt
  have hqS : q < posStageOneI reg := hqp.lt.trans hpS
  refine ⟨q, p, hqp, hpS, hcov, hncov, ?_, ?_⟩
  · intro xs l hxs hfq hfin
    exact hncov (posCovers_succ_of_finite_prefixTopSpectrumBelow hqp hcov hxs ⟨hqS, hfq⟩ hfin)
  · intro a haq hna hfin
    exact hncov (posCovers_succ_of_finite_topSpectrumBelow hqp hcov haq ⟨hqS, hna⟩ hfin)

end UniversalFiniteSpectrumPinning

/-! ## Part 2: Upper-Sliding Interval Spectrum Cofinality & Signed Non-Fact Cofinality -/

section UpperSlidingSpectrum

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Under `SlideUpperPos q d`, any `Fact (xs ++ [y]) l` with `xs ⊆ Iio q` and `y ∈ [q, d)`
generates cofinally many tops in `PrefixTopSpectrumBelow xs l d` below `d`. -/
theorem prefixTopSpectrum_cofinal_of_slideUpperPos {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hsu : SlideUpperPos q d) (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d) (hfy : Fct (xs ++ [y]) l) :
    ∀ t < d, ∃ u, t < u ∧ u < d ∧ u ∈ PrefixTopSpectrumBelow xs l d := by
  intro t htd
  let F : Finset Ω := insert q (insert y xs.toFinset)
  obtain ⟨g, cg, htg, hgd⟩ := hsu.2 F t htd
  have hqF : q ∈ F := Finset.mem_insert_self q _
  have hyF : y ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  have hxsF : ∀ x ∈ xs, x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
  have hmap_xs : xs.map g = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun x hx => cg.2.1 x (hxsF x hx) (hxs x hx)
  have hsub : ∀ z ∈ xs ++ [y], z ∈ F := by
    intro z hz
    rcases List.mem_append.mp hz with hx | hy
    · exact hxsF z hx
    · rw [List.mem_singleton.mp hy]; exact hyF
  have hfg : Fct (xs ++ [g y]) l := by
    have h := cg.2.2 (xs ++ [y]) l hsub hfy
    simpa [List.map_append, hmap_xs] using h
  have hgq_le : g q ≤ g y := by
    rcases hqy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (cg.1 q hqF y hyF hlt).le
  exact ⟨g y, htg.trans_le hgq_le, hgd y hyF hyd, ⟨hgd y hyF hyd, hfg⟩⟩

/-- Any subset of `Ω` whose intersection with `Iio d` is cofinal in `d` (with `∃ t₀ < d`) is
infinite. -/
theorem infinite_of_cofinal_in_Iio {d : Ω} {S : Set Ω}
    (ht₀ : ∃ t₀, t₀ < d)
    (hcof : ∀ t < d, ∃ u, t < u ∧ u < d ∧ u ∈ S) : S.Infinite := by
  intro hfin
  let T : Finset Ω := hfin.toFinset.filter (· < d)
  by_cases hne : T.Nonempty
  · let m : Ω := T.max' hne
    have hm_lt : m < d := (Finset.mem_filter.mp (Finset.max'_mem T hne)).2
    obtain ⟨u, hmu, hud, huS⟩ := hcof m hm_lt
    have huT : u ∈ T := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr huS, hud⟩
    exact not_lt_of_ge (Finset.le_max' T u huT) hmu
  · obtain ⟨t₀, ht₀d⟩ := ht₀
    obtain ⟨u, _, hud, huS⟩ := hcof t₀ ht₀d
    exact hne ⟨u, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr huS, hud⟩⟩

/-- **Disjointness of Finite `PrefixTopSpectrumBelow` from the Upper-Sliding Interval `[q, d)`:** -/
theorem prefixTopSpectrumBelow_disjoint_interval_of_finite {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hsu : SlideUpperPos q d) (hxs : ∀ x ∈ xs, x < q)
    (hfin : (PrefixTopSpectrumBelow xs l d).Finite)
    (hqy : q ≤ y) (hyd : y < d) : ¬ Fct (xs ++ [y]) l := by
  intro hfy
  exact infinite_of_cofinal_in_Iio ⟨q, hsu.1⟩
    (prefixTopSpectrum_cofinal_of_slideUpperPos hsu hxs hqy hyd hfy) hfin

/-- Under `SlideUpperPos q d`, any `NontrivialFactAt a y` with `a < q` and `y ∈ [q, d)`
generates cofinally many tops in `TopSpectrumBelow a d` below `d`. -/
theorem topSpectrum_cofinal_of_slideUpperPos {q d y a : Ω}
    (hsu : SlideUpperPos q d) (haq : a < q)
    (hqy : q ≤ y) (hyd : y < d) (hna : NontrivialFactAt a y) :
    ∀ t < d, ∃ u, t < u ∧ u < d ∧ u ∈ TopSpectrumBelow a d := by
  intro t htd
  obtain ⟨zs, l, hf, hlen, h0, hlast⟩ := hna
  let F : Finset Ω := insert q zs.toFinset
  obtain ⟨g, cg, htg, hgd⟩ := hsu.2 F t htd
  have hqF : q ∈ F := Finset.mem_insert_self q _
  have hzsF : ∀ z ∈ zs, z ∈ F := fun z hz =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have hy_mem : y ∈ zs := List.mem_of_getLast? hlast
  have hyF : y ∈ F := hzsF y hy_mem
  have ha_mem : a ∈ zs := by
    have hpos : 0 < zs.length := by omega
    rw [List.getElem?_eq_getElem hpos] at h0
    exact (Option.some.inj h0) ▸ List.getElem_mem hpos
  have hga : g a = a := cg.2.1 a (hzsF a ha_mem) haq
  have hfg : Fct (zs.map g) l := cg.2.2 zs l hzsF hf
  have h0_map : (zs.map g)[0]? = some a := by rw [List.getElem?_map, h0, Option.map_some, hga]
  have hlast_map : (zs.map g).getLast? = some (g y) := by
    rw [List.getLast?_map, hlast, Option.map_some]
  have hgq_le : g q ≤ g y := by
    rcases hqy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (cg.1 q hqF y hyF hlt).le
  exact ⟨g y, htg.trans_le hgq_le, hgd y hyF hyd,
    ⟨hgd y hyF hyd, ⟨zs.map g, l, hfg, by simpa using hlen, h0_map, hlast_map⟩⟩⟩

/-- **Disjointness of Finite `TopSpectrumBelow` from the Upper-Sliding Interval `[q, d)`:** -/
theorem topSpectrumBelow_disjoint_interval_of_finite {q d y a : Ω}
    (hsu : SlideUpperPos q d) (haq : a < q)
    (hfin : (TopSpectrumBelow a d).Finite)
    (hqy : q ≤ y) (hyd : y < d) : ¬ NontrivialFactAt a y := by
  intro hna
  exact infinite_of_cofinal_in_Iio ⟨q, hsu.1⟩
    (topSpectrum_cofinal_of_slideUpperPos hsu haq hqy hyd hna) hfin

/-- Signed upper-sliding hypothesis on `[q, d)`. -/
def SlideUpperSigned (q d : Ω) : Prop :=
  q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
    ∃ g, Copy q F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d

theorem slideUpperPos_of_signed {q d : Ω} (h : SlideUpperSigned q d) : SlideUpperPos q d :=
  ⟨h.1, fun F t ht =>
    let ⟨g, cg, h1, h2⟩ := h.2 F t ht
    ⟨g, posCopy_of_copy cg, h1, h2⟩⟩

/-- **Signed Non-Fact Cofinality on `[q, d)`:** under `SlideUpperSigned q d`, if `xs ⊆ Iio q`
and `¬ Fact (xs ++ [y]) l` for some `y ∈ [q, d)`, then `{u < d | ¬ Fact (xs ++ [u]) l}` is
cofinal in `d`. -/
theorem not_fact_top_cofinal_of_slideUpperSigned {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hsu : SlideUpperSigned q d) (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d) (hnfy : ¬ Fct (xs ++ [y]) l) :
    ∀ t < d, ∃ u, t < u ∧ u < d ∧ ¬ Fct (xs ++ [u]) l := by
  intro t htd
  let F : Finset Ω := insert q (insert y xs.toFinset)
  obtain ⟨g, cg, htg, hgd⟩ := hsu.2 F t htd
  have hqF : q ∈ F := Finset.mem_insert_self q _
  have hyF : y ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  have hxsF : ∀ x ∈ xs, x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
  have hmap_xs : xs.map g = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun x hx => cg.2.1 x (hxsF x hx) (hxs x hx)
  have hsub : ∀ z ∈ xs ++ [y], z ∈ F := by
    intro z hz
    rcases List.mem_append.mp hz with hx | hy
    · exact hxsF z hx
    · rw [List.mem_singleton.mp hy]; exact hyF
  have hnfg : ¬ Fct (xs ++ [g y]) l := by
    intro hfg
    apply hnfy
    rw [cg.2.2 (xs ++ [y]) l hsub]
    simpa [List.map_append, hmap_xs] using hfg
  have hgq_le : g q ≤ g y := by
    rcases hqy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (cg.1 q hqF y hyF hlt).le
  exact ⟨g y, htg.trans_le hgq_le, hgd y hyF hyd, hnfg⟩

end UpperSlidingSpectrum

/-! ## Part 3: All-Stride (`l ≥ 1`) `InCovBlock` Residue Contraction & `l + 1`-Hit Rigidity -/

section AllStrideCovBlockRigidity

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Helper: two ordered elements `u < v` in `InCovBlock q F` have a positive finite `IterSucc`
gap between them. -/
theorem iterSucc_pos_of_inCovBlock_lt {q u v : Ω} {F : Finset Ω}
    (hu : InCovBlock q F u) (hv : InCovBlock q F v) (huv : u < v) :
    ∃ k : ℕ, IterSucc (k + 1) u v := by
  obtain ⟨ku, hku⟩ := iterSucc_of_inCovBlock hu
  obtain ⟨kv, hkv⟩ := iterSucc_of_inCovBlock hv
  have hku_lt : ku < kv := by
    by_contra hnot
    exact not_lt_of_ge (iterSucc_mono (not_lt.mp hnot) hkv hku) huv
  have hkv_eq : kv = ku + (kv - ku) := (Nat.add_sub_cancel' hku_lt.le).symm
  have hkv' : IterSucc (ku + (kv - ku)) q v := hkv_eq ▸ hkv
  obtain ⟨u', hu', hrem⟩ := iterSucc_add.mp hkv'
  have heq : u' = u := iterSucc_unique_right hu' hku
  subst heq
  obtain ⟨k, hk⟩ : ∃ k, kv - ku = k + 1 := ⟨kv - ku - 1, by omega⟩
  exact ⟨k, hk ▸ hrem⟩

/-- **All-Stride (`l ≥ 1`) Residue-Class `InCovBlock` Contraction:**
if `Fact ys l` holds and `ys[i], ys[i + c] ∈ InCovBlock q F` with `1 ≤ c` and
`i + c < ys.length - 1`, then for EVERY residue offset `r < c` and EVERY shift `m : ℕ` with
`(i + r) + m * l + 2 < ys.length`, the shifted gap `(ys[i + r + m * l], ys[i + r + m * l + 1])`
has finite `IterSucc` length (and in particular `ys[i + r + m * l + 1]` is never a limit point). -/
theorem fact_all_stride_residue_contraction {q : Ω} {F : Finset Ω} {ys : List Ω} {l i c : ℕ}
    (hf : Fct ys l) (hc : 1 ≤ c) (hic : i + c < ys.length - 1)
    (hi_in : InCovBlock q F (ys[i]'(by omega)))
    (hic_in : InCovBlock q F (ys[i + c]'(by omega))) :
    ∀ (r : ℕ), r < c → ∀ (m : ℕ) (hidx : (i + r) + m * l + 2 < ys.length),
      ∃ k' : ℕ, IterSucc (k' + 1) (ys[(i + r) + m * l]'(by omega))
        (ys[(i + r) + m * l + 1]'(by omega)) := by
  have hpw : ys.Pairwise (· < ·) := (SubtleOmega.fact_shape hf).1
  intro r hr m hidx
  have hir_ge : q ≤ ys[i + r]'(by omega) :=
    (inCovBlock_ge hi_in).trans (by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpw i (i + r) (by omega) (by omega) (by omega)).le)
  have hir_le : ys[i + r]'(by omega) ≤ ys[i + c]'(by omega) :=
    (List.pairwise_iff_getElem.mp hpw (i + r) (i + c) (by omega) (by omega) (by omega)).le
  have hir_in : InCovBlock q F (ys[i + r]'(by omega)) :=
    inCovBlock_downward_closed hic_in hir_ge hir_le
  have hir1_ge : q ≤ ys[i + r + 1]'(by omega) :=
    hir_ge.trans (List.pairwise_iff_getElem.mp hpw (i + r) (i + r + 1)
      (by omega) (by omega) (by omega)).le
  have hir1_le : ys[i + r + 1]'(by omega) ≤ ys[i + c]'(by omega) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hlt | heq
    · exact (List.pairwise_iff_getElem.mp hpw (i + r + 1) (i + c)
        (by omega) (by omega) (by omega)).le
    · have hidx_eq : i + r + 1 = i + c := by omega
      simp [hidx_eq]
  have hir1_in : InCovBlock q F (ys[i + r + 1]'(by omega)) :=
    inCovBlock_downward_closed hic_in hir1_ge hir1_le
  have hlt_pair : ys[i + r]'(by omega) < ys[i + r + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw (i + r) (i + r + 1) (by omega) (by omega) (by omega)
  obtain ⟨k, hk⟩ := iterSucc_pos_of_inCovBlock_lt hir_in hir1_in hlt_pair
  obtain ⟨k', -, hk'⟩ := fact_iterSucc_iter_shift hf m hidx hk
  exact ⟨k', hk'⟩

/-- **All-Stride (`l ≥ 1`) `dropLast` Hull Rigidity (Index Form):**
if `Fact ys l` holds and `ys.dropLast` contains `ys[i], ys[j] ∈ InCovBlock q F` with
`i + l ≤ j` and `j < ys.length - 1`, then EVERY `y ∈ ys.dropLast` with `q ≤ y` is a finite
iterated `covBy`-successor of `q` (`∃ K, IterSucc K q y`). -/
theorem fact_all_stride_dropLast_iterSucc_of_hits {q : Ω} {F : Finset Ω} {ys : List Ω} {l i j : ℕ}
    (hf : Fct ys l) (hij : i + l ≤ j) (hj : j < ys.length - 1)
    (hi_in : InCovBlock q F (ys[i]'(by omega)))
    (hj_in : InCovBlock q F (ys[j]'(by omega))) :
    ∀ y ∈ ys.dropLast, q ≤ y → ∃ K : ℕ, IterSucc K q y := by
  have hsh := SubtleOmega.fact_shape hf
  have hpw : ys.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have hil_in : InCovBlock q F (ys[i + l]'(by omega)) := by
    have hge : q ≤ ys[i + l]'(by omega) :=
      (inCovBlock_ge hi_in).trans
        (List.pairwise_iff_getElem.mp hpw i (i + l) (by omega) (by omega) (by omega)).le
    have hle : ys[i + l]'(by omega) ≤ ys[j]'(by omega) := by
      rcases hij.eq_or_lt with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hpw (i + l) j (by omega) (by omega) hlt).le
    exact inCovBlock_downward_closed hj_in hge hle
  have hres := fact_all_stride_residue_contraction hf hlpos (by omega) hi_in hil_in
  have htail : ∀ d : ℕ, ∀ (hd : i + d < ys.length - 1),
      ∃ K : ℕ, IterSucc K q (ys[i + d]'(by omega)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using iterSucc_of_inCovBlock hi_in
    | succ d ih =>
      intro hd
      obtain ⟨K₀, hK₀⟩ := ih (by omega)
      let r : ℕ := d % l
      let m : ℕ := d / l
      have hr : r < l := Nat.mod_lt d hlpos
      have hdm : r + m * l = d := by
        have hdiv := Nat.div_add_mod d l
        have : m * l + r = d := by
          simpa [m, r, Nat.mul_comm] using hdiv
        omega
      have hidx_eq : (i + r) + m * l = i + d := by omega
      have hidx_lt : (i + r) + m * l + 2 < ys.length := by omega
      obtain ⟨k', hk'⟩ := hres r hr m hidx_lt
      have hk'_rw : IterSucc (k' + 1) (ys[i + d]'(by omega)) (ys[i + d + 1]'(by omega)) := by
        simpa [hidx_eq] using hk'
      exact ⟨K₀ + (k' + 1), iterSucc_add.mpr ⟨ys[i + d]'(by omega), hK₀, hk'_rw⟩⟩
  intro y hy hqy
  obtain ⟨t, ht, hy_eq⟩ := List.getElem_of_mem hy
  rw [List.getElem_dropLast ht] at hy_eq
  rw [List.length_dropLast] at ht
  subst hy_eq
  by_cases hti : i ≤ t
  · obtain ⟨K, hK⟩ := htail (t - i) (by omega)
    have hidx : i + (t - i) = t := by omega
    exact ⟨K, by simpa [hidx] using hK⟩
  · have ht_lt_i : t < i := Nat.lt_of_not_ge hti
    have ht_le_i : ys[t]'(by omega) ≤ ys[i]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw t i (by omega) (by omega) ht_lt_i).le
    exact iterSucc_of_inCovBlock (inCovBlock_downward_closed hi_in hqy ht_le_i)

/-- **All-Stride (`l ≥ 1`) `dropLast` Hull Rigidity (Cardinality Form):**
if `Fact ys l` holds and `ys.dropLast` contains at least `l + 1` elements of `InCovBlock q F`,
then EVERY `y ∈ ys.dropLast` with `q ≤ y` satisfies `∃ K, IterSucc K q y`. -/
theorem fact_all_stride_dropLast_iterSucc_of_card_hits {q : Ω} {F : Finset Ω} {ys : List Ω} {l : ℕ}
    (hf : Fct ys l)
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card) :
    ∀ y ∈ ys.dropLast, q ≤ y → ∃ K : ℕ, IterSucc K q y := by
  have hsh := SubtleOmega.fact_shape hf
  have hpw : ys.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  let S : Finset Ω := ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)
  have hSne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; omega)
  let u : Ω := S.min' hSne
  let v : Ω := S.max' hSne
  have huS : u ∈ S := Finset.min'_mem S hSne
  have hvS : v ∈ S := Finset.max'_mem S hSne
  have hu_mem : u ∈ ys.dropLast := List.mem_toFinset.mp (Finset.mem_filter.mp huS).1
  have hv_mem : v ∈ ys.dropLast := List.mem_toFinset.mp (Finset.mem_filter.mp hvS).1
  have hu_in : InCovBlock q F u := (Finset.mem_filter.mp huS).2
  have hv_in : InCovBlock q F v := (Finset.mem_filter.mp hvS).2
  obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_mem
  obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv_mem
  rw [List.getElem_dropLast hi] at hui
  rw [List.getElem_dropLast hj] at hvj
  rw [List.length_dropLast] at hi hj
  have hS_sub_range : S ⊆ (Finset.Icc i j).image (fun t =>
      if ht : t < ys.length then ys[t] else u) := by
    intro w hwS
    have hw_mem : w ∈ ys.dropLast := List.mem_toFinset.mp (Finset.mem_filter.mp hwS).1
    obtain ⟨t, ht, hwt⟩ := List.getElem_of_mem hw_mem
    rw [List.getElem_dropLast ht] at hwt
    rw [List.length_dropLast] at ht
    have hu_le_w : u ≤ w := Finset.min'_le S w hwS
    have hw_le_v : w ≤ v := Finset.le_max' S w hwS
    have hit : i ≤ t := by
      by_contra hnot
      have hti : t < i := Nat.lt_of_not_ge hnot
      have hlt := List.pairwise_iff_getElem.mp hpw t i (by omega) (by omega) hti
      exact not_lt_of_ge hu_le_w (by simpa [hui, hwt] using hlt)
    have htj : t ≤ j := by
      by_contra hnot
      have hjt : j < t := Nat.lt_of_not_ge hnot
      have hlt := List.pairwise_iff_getElem.mp hpw j t (by omega) (by omega) hjt
      exact not_lt_of_ge hw_le_v (by simpa [hvj, hwt] using hlt)
    refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨hit, htj⟩, ?_⟩
    have ht_len : t < ys.length := by omega
    simp [ht_len, hwt]
  have hcard_le : S.card ≤ j + 1 - i := by
    calc S.card ≤ ((Finset.Icc i j).image (fun t => if ht : t < ys.length then ys[t] else u)).card :=
            Finset.card_le_card hS_sub_range
      _ ≤ (Finset.Icc i j).card := Finset.card_image_le
      _ = j + 1 - i := Nat.card_Icc i j
  have hcard_S : l + 1 ≤ S.card := hcard
  have hij_le : i ≤ j := by
    by_contra hnot
    have hji : j < i := Nat.lt_of_not_ge hnot
    have hlt := List.pairwise_iff_getElem.mp hpw j i (by omega) (by omega) hji
    have huv : u ≤ v := Finset.min'_le S v hvS
    exact not_lt_of_ge huv (by simpa [hui, hvj] using hlt)
  have hij : i + l ≤ j := by omega
  exact fact_all_stride_dropLast_iterSucc_of_hits hf hij hj (hui ▸ hu_in) (hvj ▸ hv_in)

/-- **All-Stride (`l ≥ 1`) Finite Hull Extension & Complete `dropLast` Fixity under `resetCovBlock`:**
generalizes `ImageCoreFiniteGapContraction.exists_finset_covBlock_containing_step_one_dropLast`
from `l = 1` to EVERY stride `l ≥ 1`. -/
theorem exists_finset_covBlock_containing_all_stride_dropLast {q : Ω} {F : Finset Ω}
    {ys : List Ω} {l : ℕ}
    (hf : Fct ys l)
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card) :
    ∃ F' : Finset Ω, F ⊆ F' ∧ (∀ y ∈ ys, y ∈ F') ∧
      (∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F' y) ∧
      ∀ f : Ω → Ω, (∀ x ∈ F', x < q → f x = x) →
        ys.dropLast.map (resetCovBlock q F' f) = ys.dropLast := by
  have hall := fact_all_stride_dropLast_iterSucc_of_card_hits hf hcard
  have hS_ne : (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).Nonempty :=
    Finset.card_pos.mp (by have := (SubtleOmega.fact_shape hf).2.1; omega)
  have hdl_ne : ys.dropLast ≠ [] := by
    intro h
    rcases hS_ne with ⟨w, hw⟩
    simp [h] at hw
  let top_dl : Ω := ys.dropLast.getLast hdl_ne
  have htop_mem : top_dl ∈ ys.dropLast := List.getLast_mem hdl_ne
  have htop_ge : q ≤ top_dl := by
    rcases hS_ne with ⟨w, hw⟩
    have hw_mem : w ∈ ys.dropLast := List.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    have hw_ge : q ≤ w := inCovBlock_ge (Finset.mem_filter.mp hw).2
    have hpw_dl : ys.dropLast.Pairwise (· < ·) := (SubtleOmega.fact_shape hf).1.sublist (List.dropLast_sublist ys)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw_mem
    have htop_eq : top_dl = ys.dropLast[ys.dropLast.length - 1]'(by
      have := List.length_pos_of_ne_nil hdl_ne; omega) := List.getLast_eq_getElem hdl_ne
    rw [htop_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | heq
    · exact hw_ge.trans (List.pairwise_iff_getElem.mp hpw_dl t (ys.dropLast.length - 1)
        ht (by omega) hlt).le
    · simpa [heq] using hw_ge
  obtain ⟨K, hK⟩ := hall top_dl htop_mem htop_ge
  obtain ⟨C, hC⟩ := exists_finset_inCovBlock_of_iterSucc hK
  let F' : Finset Ω := F ∪ ys.toFinset ∪ C
  have hFF' : F ⊆ F' := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hysF' : ∀ y ∈ ys, y ∈ F' := fun y hy =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))
  have hCF' : C ⊆ F' := fun x hx => Finset.mem_union_right _ hx
  have htop_in : InCovBlock q F' top_dl := hC F' hCF' K le_rfl top_dl hK
  have hcov_dl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F' y := by
    intro y hy
    rcases lt_or_ge y q with hlt | hge
    · exact Or.inl hlt
    · right
      have hpw_dl : ys.dropLast.Pairwise (· < ·) := (SubtleOmega.fact_shape hf).1.sublist (List.dropLast_sublist ys)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
      have htop_eq : top_dl = ys.dropLast[ys.dropLast.length - 1]'(by
        have := List.length_pos_of_ne_nil hdl_ne; omega) := List.getLast_eq_getElem hdl_ne
      have hy_le_top : ys.dropLast[t] ≤ top_dl := by
        rw [htop_eq]
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | heq
        · exact (List.pairwise_iff_getElem.mp hpw_dl t (ys.dropLast.length - 1)
            ht (by omega) hlt).le
        · simp [heq]
      exact inCovBlock_downward_closed htop_in hge hy_le_top
  refine ⟨F', hFF', hysF', hcov_dl, fun f hfix => ?_⟩
  conv_rhs => rw [← List.map_id ys.dropLast]
  refine List.map_congr_left fun y hy => ?_
  rcases hcov_dl y hy with hlt | hin
  · exact resetCovBlock_eq_self_of_lt hfix (hysF' y (List.mem_of_mem_dropLast hy)) hlt
  · exact resetCovBlock_of_in hin

end AllStrideCovBlockRigidity

/-! ## Part 4: Complete All-Stride `resetCovBlock` List Fixity (Combining Parts 1 & 3) -/

section AllStrideFullListFixity

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Complete All-Stride `resetCovBlock` List Fixity for Finite `TopSpectrumBelow` Heads:**
for ANY nontrivial `Fact ys l` (`l ≥ 1`, `l + 2 ≤ ys.length`) whose head `ys[0] < q`, whose
top `ys.getLast < B`, whose `TopSpectrumBelow ys[0] B` is finite (NO `CBRank` needed), and
whose `ys.dropLast` meets `InCovBlock q F` in at least `l + 1` points, there exists a finite
extension `F' ⊇ F ∪ ys` such that EVERY `PosCopy q F' f` below `B` satisfies
`ys.map (resetCovBlock q F' f) = ys` (fixing both `ys.dropLast` and `ys.getLast` verbatim). -/
theorem exists_finset_resetCovBlock_fixes_all_stride_fact_of_finite_topSpectrum
    {q B : Ω} {F : Finset Ω} {ys : List Ω} {l : ℕ}
    (hf : Fct ys l) (hlen : l + 2 ≤ ys.length)
    (h0_lt : ys[0]'(by omega) < q)
    (htop_lt : ys.getLast (by intro h; simp [h] at hlen) < B)
    (hfin : (TopSpectrumBelow (ys[0]'(by omega)) B).Finite)
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card) :
    ∃ F' : Finset Ω, F ⊆ F' ∧ (∀ y ∈ ys, y ∈ F') ∧
      ∀ f : Ω → Ω, PosCopy q F' f → (∀ x ∈ F', f x < B) →
        ys.map (resetCovBlock q F' f) = ys := by
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨F₁, hFF₁, hysF₁, hcov_dl₁, -⟩ :=
    exists_finset_covBlock_containing_all_stride_dropLast hf hcard
  obtain ⟨W, hW⟩ := exists_witness_hull_pinning_finite_topSpectrumBelow hfin
  let F' : Finset Ω := F₁ ∪ W
  have hF₁F' : F₁ ⊆ F' := Finset.subset_union_left
  have hWF' : W ⊆ F' := Finset.subset_union_right
  have hFF' : F ⊆ F' := hFF₁.trans hF₁F'
  have hysF' : ∀ y ∈ ys, y ∈ F' := fun y hy => hF₁F' (hysF₁ y hy)
  have inCovBlock_mono : ∀ {x}, InCovBlock q F₁ x → InCovBlock q F' x := by
    intro x hx
    induction hx with
    | base hq => exact InCovBlock.base (hF₁F' hq)
    | step _ hy hcov ih => exact InCovBlock.step ih (hF₁F' hy) hcov
  refine ⟨F', hFF', hysF', fun f cf hbd => ?_⟩
  have hdl_fix : ys.dropLast.map (resetCovBlock q F' f) = ys.dropLast := by
    conv_rhs => rw [← List.map_id ys.dropLast]
    refine List.map_congr_left fun y hy => ?_
    rcases hcov_dl₁ y hy with hlt | hin
    · exact resetCovBlock_eq_self_of_lt cf.2.1 (hysF' y (List.mem_of_mem_dropLast hy)) hlt
    · exact resetCovBlock_of_in (inCovBlock_mono hin)
  let top : Ω := ys.getLast hne
  have htop_mem_spec : top ∈ TopSpectrumBelow (ys[0]'(by omega)) B := by
    refine ⟨htop_lt, ⟨ys, l, hf, hlen, ?_, List.getLast?_eq_some_getLast hne⟩⟩
    exact List.getElem?_eq_getElem (by omega)
  have hftop : f top = top := hW h0_lt hWF' cf hbd top htop_mem_spec
  have hrtop : resetCovBlock q F' f top = top := by
    by_cases hin : InCovBlock q F' top
    · exact resetCovBlock_of_in hin
    · rw [resetCovBlock_of_not_in hin, hftop]
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  simp [List.map_append, hdl_fix, hrtop, top]

/-- **CBRank Specialization (All Strides `l ≥ 1`, No `r ⋖ q ∈ ys` Required):**
generalizes `ImageCoreCBRankTopPinning.map_resetBlock_eq_self_of_step_one_covBy_of_cbRank`
from `l = 1` + `r ⋖ q ∈ ys` to ALL strides `l ≥ 1` and ANY `l + 1` hits in `InCovBlock q F`. -/
theorem exists_finset_resetCovBlock_fixes_all_stride_fact_of_cbRank
    {q B : Ω} {F : Finset Ω} {ys : List Ω} {l n : ℕ}
    (hf : Fct ys l) (hlen : l + 2 ≤ ys.length)
    (h0_lt : ys[0]'(by omega) < q)
    (htop_lt : ys.getLast (by intro h; simp [h] at hlen) < B)
    (hcb : CBRank n (ys[0]'(by omega)))
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card) :
    ∃ F' : Finset Ω, F ⊆ F' ∧ (∀ y ∈ ys, y ∈ F') ∧
      ∀ f : Ω → Ω, PosCopy q F' f → (∀ x ∈ F', f x < B) →
        ys.map (resetCovBlock q F' f) = ys := by
  obtain ⟨S, hS, -⟩ := exists_finset_topSpectrum_of_cbRank hcb
  have hfin : (TopSpectrumBelow (ys[0]'(by omega)) B).Finite :=
    S.finite_toSet.subset (fun c hc => (hS c).mpr hc.2)
  exact exists_finset_resetCovBlock_fixes_all_stride_fact_of_finite_topSpectrum
    hf hlen h0_lt htop_lt hfin hcard

end AllStrideFullListFixity

/-! ## Part 5: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaCube : ONote := ONote.oadd oThree 1 ONote.zero
private def oOmegaCubePlus3 : ONote := ONote.oadd oThree 1 oThree
private def oOmegaCubePlus4 : ONote := ONote.oadd oThree 1 oFour
private def oOmegaPowOmegaPlusOmega : ONote := ONote.oadd oOmega 1 oOmega
private def oOmegaPowOmegaPlusOmegaPlus1 : ONote := ONote.oadd oOmega 1 (ONote.oadd oOne 1 oOne)
private def oOmegaPowOmegaPlusOmegaPlus2 : ONote := ONote.oadd oOmega 1 (ONote.oadd oOne 1 oTwo)
private def oOmegaMulTwo : ONote := ONote.oadd oOne 2 ONote.zero
private def oOmegaPowOmegaMulTwo : ONote := ONote.oadd oOmegaMulTwo 1 ONote.zero
private def oOmegaPowOmegaMulTwoWall : ONote :=
  ONote.oadd oOmegaMulTwo 1 (ONote.oadd oOne 2 oOne)
private def oOmegaPowOmegaMulTwoPast : ONote :=
  ONote.oadd oOmegaMulTwo 1 (ONote.oadd oOne 2 oTwo)

/-- `R1Calculator` kernel verification (`by decide`) of `< ε₀` landmarks (`ω^3`, `ω^ω + ω`,
`ω^(ω·2)`). -/
theorem r1check_all_stride_landmarks :
    endpoint oOmegaCube = oOmegaCubePlus3 ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlus3, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlus4, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaPlusOmega = oOmegaPowOmegaPlusOmegaPlus1 ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOmega, by decide⟩ ⟨oOmegaPowOmegaPlusOmegaPlus1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOmega, by decide⟩ ⟨oOmegaPowOmegaPlusOmegaPlus2, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaMulTwo = oOmegaPowOmegaMulTwoWall ∧
    intervalCheck ⟨oOmegaPowOmegaMulTwo, by decide⟩ ⟨oOmegaPowOmegaMulTwoWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaMulTwo, by decide⟩ ⟨oOmegaPowOmegaMulTwoPast, by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms strictMono_eq_id_of_finset_mapsTo
#print axioms exists_witness_hull_pinning_finite_topSpectrumBelow
#print axioms exists_witness_hull_pinning_finite_topSpectrum
#print axioms exists_witness_hull_pinning_finite_prefixTopSpectrumBelow
#print axioms posCovers_succ_of_finite_prefixTopSpectrumBelow
#print axioms covers_succ_of_finite_prefixTopSpectrumBelow
#print axioms posCovers_succ_of_finite_topSpectrumBelow
#print axioms covers_succ_of_finite_topSpectrumBelow
#print axioms exists_stageOneI_threshold_infinite_spectra
#print axioms exists_posStageOneI_threshold_infinite_spectra
#print axioms prefixTopSpectrum_cofinal_of_slideUpperPos
#print axioms infinite_of_cofinal_in_Iio
#print axioms prefixTopSpectrumBelow_disjoint_interval_of_finite
#print axioms topSpectrum_cofinal_of_slideUpperPos
#print axioms topSpectrumBelow_disjoint_interval_of_finite
#print axioms slideUpperPos_of_signed
#print axioms not_fact_top_cofinal_of_slideUpperSigned
#print axioms iterSucc_pos_of_inCovBlock_lt
#print axioms fact_all_stride_residue_contraction
#print axioms fact_all_stride_dropLast_iterSucc_of_hits
#print axioms fact_all_stride_dropLast_iterSucc_of_card_hits
#print axioms exists_finset_covBlock_containing_all_stride_dropLast
#print axioms exists_finset_resetCovBlock_fixes_all_stride_fact_of_finite_topSpectrum
#print axioms exists_finset_resetCovBlock_fixes_all_stride_fact_of_cbRank
#print axioms r1check_all_stride_landmarks

end LogicUnity.CrossRepo.ImageCoreAllStrideCovBlockAndSpectrumPinning
