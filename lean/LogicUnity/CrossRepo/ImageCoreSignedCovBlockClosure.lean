import LogicUnity.CrossRepo.ImageCoreAllStrideCovBlockAndSpectrumPinning
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Finite Successor Closure (`SuccClosed`),
# Transfinite-Jump `resetCovBlock` Signed Equivalence, and Sharp Residual Reduction

Advances `ROADMAP.md` Active Target #2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`Covers S_I S_I` and `PosCovers S_I^+ S_I^+`) unconditionally in ZFC (zero `sorry`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Main results

1. **Part 1 — Finite Successor Closure (`SuccClosed`) & All-Stride `dropLast` Exclusion:**
   - `SuccClosed q F`: `∀ x ∈ F, (∃ K, IterSucc K q x) ↔ InCovBlock q F x`.
   - `exists_succClosed_finset`: every finite `F` containing `q` extends to a finite `F' ⊇ F`
     satisfying `SuccClosed q F'`.
   - `not_fact_of_succClosed_dropLast_outside`: on any `SuccClosed q F`, no `ys ⊆ F` with
     `≥ l + 1` hits of `ys.dropLast` in `InCovBlock q F` and some `y ∈ ys.dropLast` outside
     `Iio q ∪ InCovBlock q F` can satisfy `Fact ys l`.
   - `not_fact_map_resetCovBlock_of_transfinite_jump`: for any strictly monotone `f` on `F`
     with `q ≤ f q` and `¬ ∃ K, IterSucc K q (f q)` (a transfinite-jump map), no such `ys`
     can satisfy `Fact (ys.map (resetCovBlock q F f)) l` either.
   - `fact_iff_map_resetCovBlock_of_dropLast_outside`: unconditional signed equivalence (`↔`,
     both sides `False`) for all such lists — with zero `TopSpectrum` finiteness hypothesis.

2. **Part 2 — Transfinite-Jump Copy Existence under `SlideUpperPos` / `SlideUpperSigned`:**
   - `HasTransfinitePointBelow q d`: `∃ w < d, q ≤ w ∧ ¬ ∃ K, IterSucc K q w`.
   - `hasTransfinitePointBelow_ordinal_of_add_omega_lt`: on `Ordinal.{u}`, `q + ω < d` implies
     `HasTransfinitePointBelow q d`.
   - `exists_transfinite_jump_posCopy_of_slideUpperPos` and
     `exists_transfinite_jump_copy_of_slideUpperSigned`.

3. **Part 3 — Simultaneous `SuccClosed` + Finite-Spectrum Hull & Signed (`↔`) `resetCovBlock`:**
   - `exists_simultaneous_succClosed_finset_pinning`: one finite extension `F' ⊇ F₀` that is
     simultaneously `SuccClosed q F'` and pins every `TopSpectrumBelow a B` that is finite
     (for all `a ∈ F₀` with `a < q`), keeping `TopSpectrumBelow a B ⊆ F'`.
   - `fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum`: both directions (`↔`)
     for pure top-lifts with finite `TopSpectrumBelow ys[0] B` (the reverse direction `←`
     uses injectivity on `F'` and does not even require `ys.getLast < B`).
   - `fact_iff_map_resetCovBlock_of_all_stride_finite_topSpectrum` and
     `fact_iff_map_resetCovBlock_of_all_stride_cbRank`: simultaneous signed (`↔`) equivalence
     for all `≥ l + 1`-hit lists with finite `TopSpectrumBelow` (in particular `CBRank`).

4. **Part 4 — Sharp Residual Block-Crossing Reduction of `FinSuccAbove` `Covers` / `PosCovers`:**
   - `IsResidualBlockCrossing q B F ys l`: isolates the exact two remaining obstructions
     (few-hit `≤ l` block-crossing lists, or pure top-lifts with infinite `TopSpectrumBelow`
     or `B ≤ ys.getLast`).
   - `finSuccAbove_covers_of_residual_block_reset` and
     `finSuccAbove_posCovers_of_residual_block_reset`: unconditional ZFC reductions of
     `Covers t B` and `PosCovers t B` for all `FinSuccAbove q t` to `IsResidualBlockCrossing`.
   - `exists_residual_blockCrossing_obstruction_of_not_covers`: contrapositive obstruction
     statement under `SlideUpperSigned q d` + `HasTransfinitePointBelow q d`.

5. **Part 5 — `R1Calculator` `< ε₀` kernel verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreSignedCovBlockClosure

open Classical
open Ordinal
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

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ## Part 1: Finite Successor Closure (`SuccClosed`) & All-Stride `dropLast` Exclusion -/

section SuccClosedSection

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Downward closure of `IterSucc` on intervals `[q, b]`: if `IterSucc K q b` and `q ≤ a ≤ b`,
then `IterSucc m q a` for some `m ≤ K`. -/
theorem exists_iterSucc_of_le_of_iterSucc :
    ∀ {K : ℕ} {q a b : Ω}, IterSucc K q b → q ≤ a → a ≤ b →
      ∃ m ≤ K, IterSucc m q a
  | 0, q, a, b, hqb, hqa, hab => by
    obtain rfl : q = b := hqb
    exact ⟨0, le_rfl, le_antisymm hqa hab⟩
  | K + 1, q, a, b, ⟨c, hqc, hcb⟩, hqa, hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨K + 1, le_rfl, ⟨c, hqc, hcb⟩⟩
    · have hac : a ≤ c := by
        by_contra hnot
        exact hcb.2 (not_le.mp hnot) hlt
      obtain ⟨m, hmK, hma⟩ := exists_iterSucc_of_le_of_iterSucc hqc hqa hac
      exact ⟨m, Nat.le_succ_of_le hmK, hma⟩

/-- Upward persistence of `¬ ∃ K, IterSucc K q ·`: if `q ≤ a ≤ b` and `a` is not a finite
iterated `covBy`-successor of `q`, then neither is `b`. -/
theorem not_iterSucc_of_not_iterSucc_le {q a b : Ω}
    (hqa : q ≤ a) (hab : a ≤ b) (hna : ¬ ∃ K : ℕ, IterSucc K q a) :
    ¬ ∃ K : ℕ, IterSucc K q b := by
  rintro ⟨K, hKb⟩
  obtain ⟨m, _, hma⟩ := exists_iterSucc_of_le_of_iterSucc hKb hqa hab
  exact hna ⟨m, hma⟩

/-- Exact finite chain witness for `IterSucc K q x`: returns a `Finset Ω` `C` whose elements are
precisely the finite chain `{u | ∃ m ≤ K, IterSucc m q u}`, placing all of them into
`InCovBlock q F` for any `F ⊇ C`. -/
private lemma exists_finset_exact_iterSucc_chain :
    ∀ {K : ℕ} {q x : Ω}, IterSucc K q x →
      ∃ C : Finset Ω,
        (∀ u ∈ C, ∃ m ≤ K, IterSucc m q u) ∧
        (∀ F : Finset Ω, C ⊆ F → ∀ m ≤ K, ∀ u, IterSucc m q u → InCovBlock q F u)
  | 0, q, x, hx => by
    obtain rfl : q = x := hx
    refine ⟨{q}, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact ⟨0, le_rfl, rfl⟩
    · intro F hCF m hm u hu
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      obtain rfl : q = u := hu
      exact InCovBlock.base (hCF (Finset.mem_singleton_self q))
  | K + 1, q, x, ⟨c, hc, hcx⟩ => by
    obtain ⟨C₀, hC₀_mem, hC₀_in⟩ := exists_finset_exact_iterSucc_chain hc
    refine ⟨insert x C₀, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu₀
      · exact ⟨K + 1, le_rfl, ⟨c, hc, hcx⟩⟩
      · obtain ⟨m, hmK, hmu⟩ := hC₀_mem u hu₀
        exact ⟨m, Nat.le_succ_of_le hmK, hmu⟩
    · intro F hCF m hm u hu
      have hC₀F : C₀ ⊆ F := fun z hz => hCF (Finset.mem_insert_of_mem hz)
      rcases Nat.le_succ_iff.mp hm with hle | rfl
      · exact hC₀_in F hC₀F m hle u hu
      · have hux : u = x := iterSucc_unique_right hu ⟨c, hc, hcx⟩
        subst hux
        exact InCovBlock.step (hC₀_in F hC₀F K le_rfl c hc) (hCF (Finset.mem_insert_self u C₀)) hcx

/-- A finite set `F` is **successor-closed at `q`** (`SuccClosed q F`) when `InCovBlock q F`
captures EVERY element of `F` that is a finite iterated `covBy`-successor of `q`. -/
def SuccClosed (q : Ω) (F : Finset Ω) : Prop :=
  ∀ x ∈ F, (∃ K : ℕ, IterSucc K q x) ↔ InCovBlock q F x

theorem succClosed_not_iterSucc_of_not_inCovBlock {q : Ω} {F : Finset Ω}
    (hsc : SuccClosed q F) {y : Ω} (hyF : y ∈ F) (hny : ¬ InCovBlock q F y) :
    ¬ ∃ K : ℕ, IterSucc K q y :=
  fun h => hny ((hsc y hyF).mp h)

/-- **Finite Successor Closure Theorem:** every finite `F : Finset Ω` extends
to a finite `F' ⊇ F` satisfying `SuccClosed q F'`. -/
theorem exists_succClosed_finset (q : Ω) (F : Finset Ω) :
    ∃ F' : Finset Ω, F ⊆ F' ∧ SuccClosed q F' := by
  let S : Finset Ω := F.filter (fun x => ∃ K : ℕ, IterSucc K q x)
  have hchain : ∀ x : S, ∃ K : ℕ, ∃ C : Finset Ω,
      IterSucc K q x.1 ∧
      (∀ u ∈ C, ∃ m ≤ K, IterSucc m q u) ∧
      (∀ G : Finset Ω, C ⊆ G → ∀ m ≤ K, ∀ u, IterSucc m q u → InCovBlock q G u) := by
    intro x
    obtain ⟨K, hK⟩ := (Finset.mem_filter.mp x.2).2
    obtain ⟨C, hC₁, hC₂⟩ := exists_finset_exact_iterSucc_chain hK
    exact ⟨K, C, hK, hC₁, hC₂⟩
  choose K C hK hC_mem hC_in using hchain
  let F' : Finset Ω := F ∪ S.attach.biUnion C
  have hFF' : F ⊆ F' := Finset.subset_union_left
  refine ⟨F', hFF', ?_⟩
  intro x hxF'
  constructor
  · intro hx_iter
    rcases Finset.mem_union.mp hxF' with hxF | hxU
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxF, hx_iter⟩
      have hCsub : C ⟨x, hxS⟩ ⊆ F' := fun u hu =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨x, hxS⟩, Finset.mem_attach _ _, hu⟩)
      exact hC_in ⟨x, hxS⟩ F' hCsub (K ⟨x, hxS⟩) le_rfl x (hK ⟨x, hxS⟩)
    · rcases Finset.mem_biUnion.mp hxU with ⟨s, _, hxCs⟩
      obtain ⟨m, hmK, hmx⟩ := hC_mem s x hxCs
      have hCsub : C s ⊆ F' := fun u hu =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_attach _ _, hu⟩)
      exact hC_in s F' hCsub m hmK x hmx
  · exact iterSucc_of_inCovBlock

/-- **Forward all-stride `dropLast` exclusion on `SuccClosed q F`:**
if `SuccClosed q F`, `ys ⊆ F`, `ys.dropLast` meets `InCovBlock q F` in at least `l + 1` points,
and `ys.dropLast` contains any `y > q` outside `InCovBlock q F`, then `¬ Fact ys l`. -/
theorem not_fact_of_succClosed_dropLast_outside {q : Ω} {F : Finset Ω} {ys : List Ω} {l : ℕ}
    (hsc : SuccClosed q F) (hys : ∀ y ∈ ys, y ∈ F)
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card)
    (hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y) :
    ¬ Fct ys l := by
  intro hf
  obtain ⟨y, hy_dl, hqy, hny⟩ := hout
  have hall := fact_all_stride_dropLast_iterSucc_of_card_hits hf hcard
  exact succClosed_not_iterSucc_of_not_inCovBlock hsc
    (hys y (List.mem_of_mem_dropLast hy_dl)) hny (hall y hy_dl hqy.le)

/-- **Reverse all-stride `dropLast` exclusion under a transfinite-jump map `f`:**
if `f` is strictly monotone on `F ⊇ ys ∪ {q}` with `q ≤ f q` and `¬ ∃ K, IterSucc K q (f q)`,
`ys.dropLast` meets `InCovBlock q F` in at least `l + 1` points, and `ys.dropLast` contains any
`y > q` outside `InCovBlock q F`, then `¬ Fact (ys.map (resetCovBlock q F f)) l`. -/
theorem not_fact_map_resetCovBlock_of_transfinite_jump {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    {ys : List Ω} {l : ℕ}
    (hqF : q ∈ F) (hys : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card)
    (hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y) :
    ¬ Fct (ys.map (resetCovBlock q F f)) l := by
  intro hf_map
  let g : Ω → Ω := resetCovBlock q F f
  have hsub_hits : ys.dropLast.toFinset.filter (fun y => InCovBlock q F y) ⊆
      (ys.map g).dropLast.toFinset.filter (fun y => InCovBlock q F y) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_dl, hu_in⟩
    refine Finset.mem_filter.mpr ⟨?_, hu_in⟩
    rw [List.mem_toFinset, ← List.map_dropLast]
    refine List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu_dl, resetCovBlock_of_in hu_in⟩
  have hcard_map : l + 1 ≤ ((ys.map g).dropLast.toFinset.filter (fun y => InCovBlock q F y)).card :=
    hcard.trans (Finset.card_le_card hsub_hits)
  have hall := fact_all_stride_dropLast_iterSucc_of_card_hits hf_map hcard_map
  obtain ⟨y, hy_dl, hqy, hny⟩ := hout
  have hyF : y ∈ F := hys y (List.mem_of_mem_dropLast hy_dl)
  have hgy_eq : g y = f y := resetCovBlock_of_not_in hny
  have hfq_lt_fy : f q < f y := hmono q hqF y hyF hqy
  have hq_le_gy : q ≤ g y := hgy_eq ▸ hq_le.trans hfq_lt_fy.le
  have hgy_dl : g y ∈ (ys.map g).dropLast := by
    rw [← List.map_dropLast]
    exact List.mem_map_of_mem hy_dl
  have hgy_iter := hall (g y) hgy_dl hq_le_gy
  exact not_iterSucc_of_not_iterSucc_le hq_le hfq_lt_fy.le hjump (hgy_eq ▸ hgy_iter)

/-- **Unconditional Signed Equivalence for All-Stride Escaping `dropLast` Lists:**
on any `SuccClosed q F` with a transfinite-jump map `f`, every `ys ⊆ F` with `≥ l + 1` hits in
`InCovBlock q F` and some `y ∈ ys.dropLast` outside `Iio q ∪ InCovBlock q F` satisfies
`Fact ys l ↔ Fact (ys.map (resetCovBlock q F f)) l` (both sides are `False`, with zero
`TopSpectrum` finiteness hypothesis). -/
theorem fact_iff_map_resetCovBlock_of_dropLast_outside {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    {ys : List Ω} {l : ℕ}
    (hqF : q ∈ F) (hsc : SuccClosed q F) (hys : ∀ y ∈ ys, y ∈ F)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card)
    (hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y) :
    Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l :=
  iff_of_false
    (not_fact_of_succClosed_dropLast_outside hsc hys hcard hout)
    (not_fact_map_resetCovBlock_of_transfinite_jump hqF hys hmono hq_le hjump hcard hout)

end SuccClosedSection

/-! ## Part 2: Transfinite-Jump Copy Existence under `SlideUpperPos` / `SlideUpperSigned` -/

section TransfiniteJumpCopies

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- There is a point `w ∈ [q, d)` that is not a finite iterated `covBy`-successor of `q`. -/
def HasTransfinitePointBelow (q d : Ω) : Prop :=
  ∃ w < d, q ≤ w ∧ ¬ ∃ K : ℕ, IterSucc K q w

/-- Helper on `Ordinal.{u}`: `IterSucc K q x → x = q + K`. -/
private lemma ordinal_eq_add_of_iterSucc :
    ∀ {K : ℕ} {q x : Ordinal.{u}}, IterSucc K q x → x = q + (K : Ordinal.{u})
  | 0, q, x, h => by
    obtain rfl : q = x := h
    simp
  | K + 1, q, x, ⟨c, hqc, hcx⟩ => by
    have hc := ordinal_eq_add_of_iterSucc hqc
    have hx : x = c + 1 := by
      rw [← Order.succ_eq_add_one]
      exact le_antisymm
        (by
          by_contra hnot
          exact hcx.2 (Order.lt_succ c) (not_le.mp hnot))
        (Order.succ_le_of_lt hcx.lt)
    rw [hx, hc, Nat.cast_add, Nat.cast_one, add_assoc]

/-- On `Ordinal.{u}`, `q + ω < d` gives `HasTransfinitePointBelow q d`. -/
theorem hasTransfinitePointBelow_ordinal_of_add_omega_lt {q d : Ordinal.{u}}
    (h : q + ω < d) : HasTransfinitePointBelow q d := by
  refine ⟨q + ω, h, le_self_add, ?_⟩
  rintro ⟨K, hK⟩
  have heq := ordinal_eq_add_of_iterSucc hK
  have hlt : q + (K : Ordinal.{u}) < q + ω :=
    (add_lt_add_iff_left q).mpr (Ordinal.natCast_lt_omega0 K)
  exact lt_irrefl _ (heq ▸ hlt)

/-- Under `SlideUpperPos q d` and `HasTransfinitePointBelow q d`, every finite `F` admits a
transfinite-jump `PosCopy q F f` below `d` (`q < f q`, `¬ ∃ K, IterSucc K q (f q)`). -/
theorem exists_transfinite_jump_posCopy_of_slideUpperPos {q d : Ω}
    (hsu : SlideUpperPos q d) (ht : HasTransfinitePointBelow q d) (F : Finset Ω) :
    ∃ f, PosCopy q F f ∧ (∀ x ∈ F, x < d → f x < d) ∧
      q < f q ∧ ¬ ∃ K : ℕ, IterSucc K q (f q) := by
  obtain ⟨w, hwd, hqw, hnw⟩ := ht
  obtain ⟨f, cf, hwf, hfd⟩ := hsu.2 F w hwd
  exact ⟨f, cf, hfd, hqw.trans_lt hwf,
    not_iterSucc_of_not_iterSucc_le hqw hwf.le hnw⟩

/-- Under `SlideUpperSigned q d` and `HasTransfinitePointBelow q d`, every finite `F` admits a
transfinite-jump signed `Copy q F f` below `d` (`q < f q`, `¬ ∃ K, IterSucc K q (f q)`). -/
theorem exists_transfinite_jump_copy_of_slideUpperSigned {q d : Ω}
    (hsu : SlideUpperSigned q d) (ht : HasTransfinitePointBelow q d) (F : Finset Ω) :
    ∃ f, Copy q F f ∧ (∀ x ∈ F, x < d → f x < d) ∧
      q < f q ∧ ¬ ∃ K : ℕ, IterSucc K q (f q) := by
  obtain ⟨w, hwd, hqw, hnw⟩ := ht
  obtain ⟨f, cf, hwf, hfd⟩ := hsu.2 F w hwd
  exact ⟨f, cf, hfd, hqw.trans_lt hwf,
    not_iterSucc_of_not_iterSucc_le hqw hwf.le hnw⟩

end TransfiniteJumpCopies


/-! ## Part 3: Simultaneous `SuccClosed` + Finite-Spectrum Hull & Signed (`↔`) `resetCovBlock` -/

section SimultaneousHullAndSignedPureTopLift

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Simultaneous `SuccClosed` + Finite-Spectrum Pinning Hull:**
every finite `F₀` containing `q` extends to a single finite `F' ⊇ F₀` that is simultaneously:
1. `SuccClosed q F'`,
2. contains `TopSpectrumBelow a B` for every `a ∈ F₀` with `a < q` and `(TopSpectrumBelow a B).Finite`,
3. pins every such `TopSpectrumBelow a B` pointwise under every `PosCopy q F' f` below `B`. -/
theorem exists_simultaneous_succClosed_finset_pinning (q B : Ω) (F₀ : Finset Ω) :
    ∃ F' : Finset Ω,
      F₀ ⊆ F' ∧
      SuccClosed q F' ∧
      (∀ a ∈ F₀, a < q → (TopSpectrumBelow a B).Finite →
        ∀ c ∈ TopSpectrumBelow a B, c ∈ F') ∧
      (∀ a ∈ F₀, a < q → (TopSpectrumBelow a B).Finite →
        ∀ {f : Ω → Ω}, PosCopy q F' f → (∀ x ∈ F', f x < B) →
          ∀ c ∈ TopSpectrumBelow a B, f c = c) := by
  let A : Finset Ω := F₀.filter (fun a => a < q ∧ (TopSpectrumBelow a B).Finite)
  have hwit : ∀ a : A, ∃ W : Finset Ω,
      (∀ c ∈ TopSpectrumBelow a.1 B, c ∈ W) ∧
      (∀ {F : Finset Ω}, W ⊆ F → ∀ {f : Ω → Ω}, PosCopy q F f → (∀ x ∈ F, f x < B) →
        ∀ c ∈ TopSpectrumBelow a.1 B, f c = c) := by
    intro a
    have haq : a.1 < q := (Finset.mem_filter.mp a.2).2.1
    have hfin : (TopSpectrumBelow a.1 B).Finite := (Finset.mem_filter.mp a.2).2.2
    obtain ⟨W₀, hW₀⟩ := exists_witness_hull_pinning_finite_topSpectrumBelow hfin
    refine ⟨W₀ ∪ hfin.toFinset, ?_, ?_⟩
    · intro c hc
      exact Finset.mem_union_right W₀ (hfin.mem_toFinset.mpr hc)
    · intro F hWF f cf hbd c hc
      exact hW₀ haq (Finset.subset_union_left.trans hWF) cf hbd c hc
  choose W hW_mem hW_fix using hwit
  let F₁ : Finset Ω := F₀ ∪ A.attach.biUnion W
  have hF₀F₁ : F₀ ⊆ F₁ := Finset.subset_union_left
  obtain ⟨F', hF₁F', hsc⟩ := exists_succClosed_finset q F₁
  refine ⟨F', hF₀F₁.trans hF₁F', hsc, ?_, ?_⟩
  · intro a haF₀ haq hfin c hc
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨haF₀, haq, hfin⟩
    have hWF' : W ⟨a, haA⟩ ⊆ F' := fun u hu =>
      hF₁F' (Finset.mem_union_right F₀
        (Finset.mem_biUnion.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, hu⟩))
    exact hWF' (hW_mem ⟨a, haA⟩ c hc)
  · intro a haF₀ haq hfin f cf hbd c hc
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨haF₀, haq, hfin⟩
    have hWF' : W ⟨a, haA⟩ ⊆ F' := fun u hu =>
      hF₁F' (Finset.mem_union_right F₀
        (Finset.mem_biUnion.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, hu⟩))
    exact hW_fix ⟨a, haA⟩ hWF' cf hbd c hc

/-- Helper: on a pure top-lift (`∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y`), `resetCovBlock q F f`
fixes `ys.dropLast` verbatim. -/
private lemma map_resetCovBlock_dropLast_eq_self {q : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω}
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

/-- **Reverse pure top-lift implication (`←`) under finite `TopSpectrumBelow ys[0] B`:**
does NOT require `ys.getLast < B`! Because `f (ys.getLast) < B`, any `Fact (ys.map g) l` puts
`f (ys.getLast)` into `TopSpectrumBelow ys[0] B ⊆ F`, where `f` is the identity, and injectivity
of `f` on `F` forces `f (ys.getLast) = ys.getLast`, hence `ys.map g = ys`. -/
theorem fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
    {q B : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hbd : ∀ x ∈ F, f x < B)
    (hspec_sub : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, f c = c)
    (hf_map : Fct (ys.map (resetCovBlock q F f)) l) :
    Fct ys l := by
  let g : Ω → Ω := resetCovBlock q F f
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := ys.getLast hne
  have htop_mem : top ∈ ys := List.getLast_mem hne
  have htopF : top ∈ F := hys top htop_mem
  have hdl_fix : ys.dropLast.map g = ys.dropLast :=
    map_resetCovBlock_dropLast_eq_self hys hfix_lt hdl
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
    have hftop_spec : f top ∈ TopSpectrumBelow (ys[0]'(by omega)) B :=
      ⟨hbd top htopF, ⟨ys.map g, l, hf_map, by simpa using hlen, h0_eq, hlast_eq⟩⟩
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

/-- **Forward pure top-lift implication (`→`) under finite `TopSpectrumBelow ys[0] B` and
`ys.getLast < B`:** `ys.map (resetCovBlock q F f) = ys`, hence `Fact (ys.map g) l`. -/
theorem fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
    {q B : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (htop_lt : ys.getLast (by intro h; simp [h] at hlen) < B)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hspec_fix : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, f c = c)
    (hf : Fct ys l) :
    Fct (ys.map (resetCovBlock q F f)) l := by
  let g : Ω → Ω := resetCovBlock q F f
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := ys.getLast hne
  have hdl_fix : ys.dropLast.map g = ys.dropLast :=
    map_resetCovBlock_dropLast_eq_self hys hfix_lt hdl
  have htop_spec : top ∈ TopSpectrumBelow (ys[0]'(by omega)) B :=
    ⟨htop_lt, ⟨ys, l, hf, hlen, List.getElem?_eq_getElem (by omega),
      List.getLast?_eq_getLast_of_ne_nil hne⟩⟩
  have hgtop : g top = top := by
    by_cases hin : InCovBlock q F top
    · exact resetCovBlock_of_in hin
    · exact (resetCovBlock_of_not_in hin).trans (hspec_fix top htop_spec)
  have hmap_eq : ys.map g = ys := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    conv_rhs => rw [← List.dropLast_append_getLast hne]
    simp [List.map_append, hdl_fix, hgtop, top]
  rwa [hmap_eq]

/-- **Signed (`↔`) pure top-lift equivalence under finite `TopSpectrumBelow ys[0] B` and
`ys.getLast < B`.** -/
theorem fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
    {q B : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (htop_lt : ys.getLast (by intro h; simp [h] at hlen) < B)
    (hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hbd : ∀ x ∈ F, f x < B)
    (hspec_sub : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, f c = c) :
    Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l :=
  ⟨fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
      hlen hys htop_lt hdl hfix_lt hspec_fix,
   fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
      hlen hys h0_lt hdl hmono hfix_lt hbd hspec_sub hspec_fix⟩

/-- **Signed (`↔`) all-stride (`l ≥ 1`, `≥ l + 1` hits) `resetCovBlock` equivalence under
`SuccClosed q F`, a transfinite-jump map `f`, and finite `TopSpectrumBelow ys[0] B`:**
combines Part 1 (both sides `False` when `ys.dropLast` escapes `Iio q ∪ InCovBlock q F`) and
Part 3 (pure top-lift `↔` when `ys.dropLast ⊆ Iio q ∪ InCovBlock q F`). -/
theorem fact_iff_map_resetCovBlock_of_all_stride_finite_topSpectrum
    {q B : Ω} {F : Finset Ω} {f : Ω → Ω} {ys : List Ω} {l : ℕ}
    (hqF : q ∈ F) (hsc : SuccClosed q F)
    (hlen : l + 2 ≤ ys.length)
    (hys : ∀ y ∈ ys, y ∈ F)
    (h0_lt : ys[0]'(by omega) < q)
    (htop_lt : ys.getLast (by intro h; simp [h] at hlen) < B)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix_lt : ∀ x ∈ F, x < q → f x = x)
    (hq_le : q ≤ f q) (hjump : ¬ ∃ K : ℕ, IterSucc K q (f q))
    (hbd : ∀ x ∈ F, f x < B)
    (hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card)
    (hspec_sub : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, c ∈ F)
    (hspec_fix : ∀ c ∈ TopSpectrumBelow (ys[0]'(by omega)) B, f c = c) :
    Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l := by
  by_cases hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y
  · exact fact_iff_map_resetCovBlock_of_dropLast_outside
      hqF hsc hys hmono hq_le hjump hcard hout
  · push Not at hout
    have hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
      intro y hy
      rcases lt_trichotomy y q with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (InCovBlock.base hqF)
      · exact Or.inr (hout y hy hgt)
    exact fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
      hlen hys h0_lt htop_lt hdl hmono hfix_lt hbd hspec_sub hspec_fix

/-- **CBRank Specialization (Signed `↔`, All Strides `l ≥ 1`, Single Simultaneous Hull):**
every finite `F₀ ∋ q` extends to a single finite `F' ⊇ F₀` (`SuccClosed q F'`) on which EVERY
transfinite-jump `PosCopy q F' f` below `B` (not even needing `Copy`) satisfies the signed
equivalence `Fact ys l ↔ Fact (ys.map (resetCovBlock q F' f)) l` for ALL lists `ys ⊆ F₀` with
`l + 2 ≤ ys.length`, `ys[0] < q`, `ys.getLast < B`, `CBRank n ys[0]`, and `≥ l + 1` hits in
`InCovBlock q F'`. -/
theorem exists_finset_fact_iff_map_resetCovBlock_of_all_stride_cbRank
    (q B : Ω) (F₀ : Finset Ω) (hqF₀ : q ∈ F₀) :
    ∃ F' : Finset Ω, F₀ ⊆ F' ∧ SuccClosed q F' ∧
      ∀ {f : Ω → Ω}, PosCopy q F' f → (∀ x ∈ F', f x < B) →
        q ≤ f q → (¬ ∃ K : ℕ, IterSucc K q (f q)) →
        ∀ {ys : List Ω} {l n : ℕ} (hlen : l + 2 ≤ ys.length),
          (∀ y ∈ ys, y ∈ F₀) →
          ys[0]'(by omega) < q →
          ys.getLast (by intro h; simp [h] at hlen) < B →
          CBRank n (ys[0]'(by omega)) →
          l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F' y)).card →
          (Fct ys l ↔ Fct (ys.map (resetCovBlock q F' f)) l) := by
  obtain ⟨F', hF₀F', hsc, hspec_sub, hspec_fix⟩ :=
    exists_simultaneous_succClosed_finset_pinning q B F₀
  refine ⟨F', hF₀F', hsc, fun {f} cf hbd hq_le hjump {ys} {l} {n} hlen hys h0_lt htop_lt hcb hcard => ?_⟩
  obtain ⟨S, hS, -⟩ := exists_finset_topSpectrum_of_cbRank hcb
  have hfin : (TopSpectrumBelow (ys[0]'(by omega)) B).Finite :=
    S.finite_toSet.subset (fun c hc => (hS c).mpr hc.2)
  have h0F₀ : ys[0]'(by omega) ∈ F₀ := hys _ (List.getElem_mem (by omega))
  exact fact_iff_map_resetCovBlock_of_all_stride_finite_topSpectrum
    (hF₀F' hqF₀) hsc hlen (fun y hy => hF₀F' (hys y hy)) h0_lt htop_lt
    cf.1 cf.2.1 hq_le hjump hbd hcard
    (hspec_sub _ h0F₀ h0_lt hfin)
    (hspec_fix _ h0F₀ h0_lt hfin cf hbd)

end SimultaneousHullAndSignedPureTopLift

/-! ## Part 4: Sharp Residual Block-Crossing Reduction of `FinSuccAbove` `Covers` / `PosCovers` -/

section ResidualBlockCrossingReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Sharp Residual Block-Crossing Predicate (`IsResidualBlockCrossing q B F ys l`):**
isolates the exact two remaining obstructions for `resetCovBlock q F f` on `SuccClosed q F`
under a transfinite-jump map `f`:
1. **Few-hit block-crossing:** `ys.dropLast` meets `InCovBlock q F` in at most `l` points; OR
2. **Pure top-lift outside finite-spectrum-below-`B`:** `ys.dropLast ⊆ Iio q ∪ InCovBlock q F`
   and either `(TopSpectrumBelow ys[0] B).Finite` fails or `B ≤ ys.getLast`. -/
def IsResidualBlockCrossing (q B : Ω) (F : Finset Ω) (ys : List Ω) (l : ℕ) : Prop :=
  IsBlockCrossingFactAt q F ys l ∧
  ys.Pairwise (· < ·) ∧ 0 < l ∧
  (∃ hpos : 0 < ys.length, ys[0]'hpos < q) ∧
  ( (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l ∨
    ( (∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y) ∧
      (∃ hpos : 0 < ys.length,
        ¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
        B ≤ ys.getLast (List.ne_nil_of_length_pos hpos)) ) )

/-- Helper: if `r ⋖ q` and `Fct ys l` with `l + 2 ≤ ys.length` contains some `u ∈ InCovBlock q F`,
then `ys[0] < q`. -/
private lemma head_lt_q_of_nontrivial_mem_covBlock {r q : Ω} {F : Finset Ω} {ys : List Ω} {l : ℕ}
    (hrq : r ⋖ q) (hf : Fct ys l) (hlen : l + 2 ≤ ys.length)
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
private lemma shape_map_of_strictMono_local {F : Finset Ω} {g : Ω → Ω} {ys : List Ω} {l : ℕ}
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
of `resetCovBlock q F f` ONLY on `IsResidualBlockCrossing q B F ys l` (for `SuccClosed q F`
and transfinite-jump `Copy q F f` below `B`). All `≥ l + 1`-hit escaping-`dropLast` lists and
all `≥ l + 1`-hit pure top-lifts with finite `TopSpectrumBelow ys[0] B` and `ys.getLast < B`
are discharged automatically. -/
theorem finSuccAbove_covers_of_residual_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F → SuccClosed q F →
      ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
        (¬ ∃ K : ℕ, IterSucc K q (f q)) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsResidualBlockCrossing q B F ys l →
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
  obtain ⟨F, hF₁F, hsc, hspec_sub, hspec_fix⟩ :=
    exists_simultaneous_succClosed_finset_pinning q B F₁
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
              by_cases hfew : (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l
              · exact hres ys l hysF
                  ⟨hblk_cross, hpair, hl_pos, ⟨hpos, h0_lt⟩, Or.inl hfew⟩
              · have hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card :=
                  Nat.lt_of_not_ge hfew
                by_cases hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y
                · exact fact_iff_map_resetCovBlock_of_dropLast_outside
                    hqF hsc hysF cf.1 hq_le_fq hjump hcard hout
                · push Not at hout
                  have hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
                    intro y hy
                    rcases lt_trichotomy y q with hlt | rfl | hgt
                    · exact Or.inl hlt
                    · exact Or.inr (InCovBlock.base hqF)
                    · exact Or.inr (hout y hy hgt)
                  by_cases hfin_and_lt :
                      (TopSpectrumBelow (ys[0]'hpos) B).Finite ∧
                      ys.getLast (List.ne_nil_of_length_pos hpos) < B
                  · rcases hfin_and_lt with ⟨hfin, htop_lt⟩
                    have h0F₁ : ys[0]'hpos ∈ F₁ := hF₀F₁ (hys₀ _ (List.getElem_mem hpos))
                    exact fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
                      hlen hysF h0_lt htop_lt hdl cf.1 cf.2.1 hbd
                      (hspec_sub _ h0F₁ h0_lt hfin)
                      (hspec_fix _ h0F₁ h0_lt hfin hpos_cf hbd)
                  · have hneg : ¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
                        B ≤ ys.getLast (List.ne_nil_of_length_pos hpos) := by
                      by_cases hfin : (TopSpectrumBelow (ys[0]'hpos) B).Finite
                      · exact Or.inr (not_lt.mp (fun hlt => hfin_and_lt ⟨hfin, hlt⟩))
                      · exact Or.inl hfin
                    exact hres ys l hysF
                      ⟨hblk_cross, hpair, hl_pos, ⟨hpos, h0_lt⟩,
                        Or.inr ⟨hdl, ⟨hpos, hneg⟩⟩⟩
            · -- `q ≤ ys[0]`: neither `ys` nor `ys.map g` can be a `Fact`
              obtain ⟨u, hu_mem, hu_in⟩ := hblk
              have hnf₁ : ¬ Fct ys l := fun hf =>
                h0_lt (head_lt_q_of_nontrivial_mem_covBlock hrq hf hlen hu_mem hu_in)
              have hnf₂ : ¬ Fct (ys.map g) l := by
                intro hfm
                have hgu_mem : u ∈ ys.map g := by
                  rw [← resetCovBlock_of_in hu_in]
                  exact List.mem_map_of_mem hu_mem
                have h0m := head_lt_q_of_nontrivial_mem_covBlock hrq hfm (by simpa using hlen)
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
              have hsh := (shape_map_of_strictMono_local hmono_g hysF).mp (fact_shape hfm)
              exact hshape ⟨hsh.1, hsh.2.1⟩
            exact iff_of_false hnf₁ hnf₂
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map g).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort, fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_local hmono_g hysF).symm

/-- **Sharp Positive Residual Reduction (`FinSuccAbove` `PosCovers`):**
positive analogue of `finSuccAbove_covers_of_residual_block_reset` (note: for the forward
direction, `¬ ∃ K, IterSucc K q (f q)` is not even needed! Only `SuccClosed q F` is needed to
discharge all `≥ l + 1`-hit escaping-`dropLast` lists via `not_fact_of_succClosed_dropLast_outside`). -/
theorem finSuccAbove_posCovers_of_residual_block_reset {r q B : Ω} (hrq : r ⋖ q)
    (h : ∀ F : Finset Ω, r ∈ F → q ∈ F → SuccClosed q F →
      ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsResidualBlockCrossing q B F ys l →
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
  obtain ⟨F, hF₁F, hsc, _, hspec_fix⟩ :=
    exists_simultaneous_succClosed_finset_pinning q B F₁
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
            head_lt_q_of_nontrivial_mem_covBlock hrq hfy hlen hu_mem hu_in
          have hblk_cross : IsBlockCrossingFactAt q F ys l :=
            ⟨hlen, ⟨ys[0]'hpos, List.getElem_mem hpos, h0_lt⟩, ⟨u, hu_mem, hu_in⟩,
              ⟨y₀, hy₀_mem, hy₀_notin, hq_lt_y₀⟩⟩
          by_cases hfew : (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card ≤ l
          · exact hres ys l hysF
              ⟨hblk_cross, hsh.1, hsh.2.1, ⟨hpos, h0_lt⟩, Or.inl hfew⟩ hfy
          · have hcard : l + 1 ≤ (ys.dropLast.toFinset.filter (fun y => InCovBlock q F y)).card :=
              Nat.lt_of_not_ge hfew
            by_cases hout : ∃ y ∈ ys.dropLast, q < y ∧ ¬ InCovBlock q F y
            · exact (not_fact_of_succClosed_dropLast_outside hsc hysF hcard hout hfy).elim
            · push Not at hout
              have hdl : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F y := by
                intro y hy
                rcases lt_trichotomy y q with hlt | rfl | hgt
                · exact Or.inl hlt
                · exact Or.inr (InCovBlock.base hqF)
                · exact Or.inr (hout y hy hgt)
              by_cases hfin_and_lt :
                  (TopSpectrumBelow (ys[0]'hpos) B).Finite ∧
                  ys.getLast (List.ne_nil_of_length_pos hpos) < B
              · rcases hfin_and_lt with ⟨hfin, htop_lt⟩
                have h0F₁ : ys[0]'hpos ∈ F₁ := hF₀F₁ (hys₀ _ (List.getElem_mem hpos))
                exact fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
                  hlen hysF htop_lt hdl cf.2.1
                  (hspec_fix _ h0F₁ h0_lt hfin cf hbd) hfy
              · have hneg : ¬ (TopSpectrumBelow (ys[0]'hpos) B).Finite ∨
                    B ≤ ys.getLast (List.ne_nil_of_length_pos hpos) := by
                  by_cases hfin : (TopSpectrumBelow (ys[0]'hpos) B).Finite
                  · exact Or.inr (not_lt.mp (fun hlt => hfin_and_lt ⟨hfin, hlt⟩))
                  · exact Or.inl hfin
                exact hres ys l hysF
                  ⟨hblk_cross, hsh.1, hsh.2.1, ⟨hpos, h0_lt⟩,
                    Or.inr ⟨hdl, ⟨hpos, hneg⟩⟩⟩ hfy
      · push Not at hblk
        rw [map_resetCovBlock_eq_map_of_disjoint hblk]
        exact cf.2.2 ys l hysF hfy
    · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
      have hshort_map : (ys.map g).length < l + 2 := by simpa using hshort
      rw [fact_iff_shape_of_len_lt hshort_map]
      exact (shape_map_of_strictMono_local hmono_g hysF).mpr (fact_shape hfy)

/-- **Contrapositive Signed Residual Obstruction Theorem:**
if `r ⋖ q` and `Covers t B` fails for some `FinSuccAbove q t`, then there exists a `SuccClosed q F`
containing `{r, q}` such that EVERY transfinite-jump `Copy q F f` below `B` fails `↔` on some
`IsResidualBlockCrossing q B F ys l` with `ys ⊆ F`. -/
theorem exists_residual_blockCrossing_obstruction_of_not_covers {r q B : Ω} (hrq : r ⋖ q)
    (hfail : ¬ ∀ t, FinSuccAbove q t → Covers t B) :
    ∃ F : Finset Ω, r ∈ F ∧ q ∈ F ∧ SuccClosed q F ∧
      ∀ f, Copy q F f → (∀ x ∈ F, f x < B) → (¬ ∃ K : ℕ, IterSucc K q (f q)) →
        ∃ ys l, (∀ y ∈ ys, y ∈ F) ∧ IsResidualBlockCrossing q B F ys l ∧
          ¬ (Fct ys l ↔ Fct (ys.map (resetCovBlock q F f)) l) := by
  by_contra hall
  push Not at hall
  refine hfail (finSuccAbove_covers_of_residual_block_reset hrq ?_)
  intro F hrF hqF hsc
  obtain ⟨f, cf, hbd, hjump, hres⟩ := hall F hrF hqF hsc
  exact ⟨f, cf, hbd, not_exists.mpr hjump, hres⟩

/-- **Contrapositive Positive Residual Obstruction Theorem:**
if `r ⋖ q` and `PosCovers t B` fails for some `FinSuccAbove q t`, then there exists a `SuccClosed q F`
containing `{r, q}` such that EVERY `PosCopy q F f` below `B` fails `→` on some
`IsResidualBlockCrossing q B F ys l` with `ys ⊆ F`. -/
theorem exists_residual_blockCrossing_obstruction_of_not_posCovers {r q B : Ω} (hrq : r ⋖ q)
    (hfail : ¬ ∀ t, FinSuccAbove q t → PosCovers t B) :
    ∃ F : Finset Ω, r ∈ F ∧ q ∈ F ∧ SuccClosed q F ∧
      ∀ f, PosCopy q F f → (∀ x ∈ F, f x < B) →
        ∃ ys l, (∀ y ∈ ys, y ∈ F) ∧ IsResidualBlockCrossing q B F ys l ∧
          Fct ys l ∧ ¬ Fct (ys.map (resetCovBlock q F f)) l := by
  by_contra hall
  push Not at hall
  exact hfail (finSuccAbove_posCovers_of_residual_block_reset hrq hall)

end ResidualBlockCrossingReduction

/-! ## Part 5: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oFive : ONote := ONote.oadd ONote.zero 5 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaMulThree : ONote := ONote.oadd oOne 3 ONote.zero
private def oOmegaPowFour : ONote := ONote.oadd oFour 1 ONote.zero
private def oOmegaPowFourPlus4 : ONote := ONote.oadd oFour 1 oFour
private def oOmegaPowFourPlus5 : ONote := ONote.oadd oFour 1 oFive
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmegaPlusOne 1 ONote.zero
private def oOmegaPowOmegaPlusOneWall : ONote :=
  ONote.oadd oOmegaPlusOne 1 (ONote.oadd oOne 1 oTwo)
private def oOmegaPowOmegaPlusOnePast : ONote :=
  ONote.oadd oOmegaPlusOne 1 (ONote.oadd oOne 1 oThree)
private def oOmegaPowOmegaMulThree : ONote := ONote.oadd oOmegaMulThree 1 ONote.zero
private def oOmegaPowOmegaMulThreeWall : ONote :=
  ONote.oadd oOmegaMulThree 1 (ONote.oadd oOne 3 oOne)
private def oOmegaPowOmegaMulThreePast : ONote :=
  ONote.oadd oOmegaMulThree 1 (ONote.oadd oOne 3 oTwo)

/-- `R1Calculator` kernel verification (`by decide`) of `< ε₀` landmarks:
`ω^4`, `ω^(ω + 1)`, and `ω^(ω·3)`. -/
theorem r1check_signed_covblock_landmarks :
    endpoint oOmegaPowFour = oOmegaPowFourPlus4 ∧
    intervalCheck ⟨oOmegaPowFour, by decide⟩ ⟨oOmegaPowFourPlus4, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowFour, by decide⟩ ⟨oOmegaPowFourPlus5, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaPlusOne = oOmegaPowOmegaPlusOneWall ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaPlusOneWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaPlusOnePast, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaMulThree = oOmegaPowOmegaMulThreeWall ∧
    intervalCheck ⟨oOmegaPowOmegaMulThree, by decide⟩ ⟨oOmegaPowOmegaMulThreeWall, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaMulThree, by decide⟩ ⟨oOmegaPowOmegaMulThreePast, by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms exists_iterSucc_of_le_of_iterSucc
#print axioms not_iterSucc_of_not_iterSucc_le
#print axioms succClosed_not_iterSucc_of_not_inCovBlock
#print axioms exists_succClosed_finset
#print axioms not_fact_of_succClosed_dropLast_outside
#print axioms not_fact_map_resetCovBlock_of_transfinite_jump
#print axioms fact_iff_map_resetCovBlock_of_dropLast_outside
#print axioms hasTransfinitePointBelow_ordinal_of_add_omega_lt
#print axioms exists_transfinite_jump_posCopy_of_slideUpperPos
#print axioms exists_transfinite_jump_copy_of_slideUpperSigned
#print axioms exists_simultaneous_succClosed_finset_pinning
#print axioms fact_of_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
#print axioms fact_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
#print axioms fact_iff_map_resetCovBlock_of_pure_topLift_finite_topSpectrum
#print axioms fact_iff_map_resetCovBlock_of_all_stride_finite_topSpectrum
#print axioms exists_finset_fact_iff_map_resetCovBlock_of_all_stride_cbRank
#print axioms finSuccAbove_covers_of_residual_block_reset
#print axioms finSuccAbove_posCovers_of_residual_block_reset
#print axioms exists_residual_blockCrossing_obstruction_of_not_covers
#print axioms exists_residual_blockCrossing_obstruction_of_not_posCovers
#print axioms r1check_signed_covblock_landmarks

end LogicUnity.CrossRepo.ImageCoreSignedCovBlockClosure
