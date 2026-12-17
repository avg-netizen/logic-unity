import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnPatternWQODichotomy
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RnUnmarkedCore313
import R1Calculator

/-!
# Wilken (2018) Pure Patterns of Order 2 (Corollaries 4.8–4.11): Descriptive Patterns, Isominimal Tightness, Core Characterization, and Concrete Independence Reduction for `RF₂` Covering-WQO

Formalizes unconditionally in Lean 4 against `OriginalProblems.Patterns.presents (· ≤ 2) false`
and `RnCarlson313` / `RnKappaRecursion` / `RnPatternWQODichotomy` / `RnSmallVeblenOrdinal` the
core-and-independence theorems of Gunnar Wilken (2018), *Pure patterns of order 2*
(Ann. Pure Appl. Logic, arXiv:1608.08421v5, Corollaries 4.8–4.11):

1. **Covering Monotonicity of Isominimal Realizations (`CodeCovers` & `PointedCodeCovers`):**
   - `isominimal_coord_le_of_cover`: every order-2 covering `g : Fin (size c) → Fin (size d)`
     between valid codes satisfies `coord c i ≤ coord d (g i)` pointwise.
   - `value_le_of_codeCovers`, `valueIs_le_of_codeCovers`, `valueIndex_le_of_codeCovers`:
     `CodeCovers c d` implies `value c ≤ value d` and `valueIndex (value c) ≤ valueIndex (value d)`.
   - `markedCoord_le_of_pointedCovers`: `PointedCodeCovers p q` implies `markedCoord p ≤ markedCoord q`.

2. **Isominimal Tightness & Boundary Closure (Wilken 2018, Corollary 4.8):**
   - `isominimal_top_isHardWall`: `value c` is a hard wall (`CarlsonHardWall` and `HardWall rows`).
   - `isominimal_top_no_strict_exit`: no coordinate of an isominimal realization has a strict
     `R1` or `R2` connection extending past its maximum `value c`.
   - `isominimal_top_isLh_root`: in every pure-`R₂` presentation, `value c = lh(root(value c))`.

3. **Descriptive Patterns, Least-Cardinality Normal Forms, and `Core(R₂)` (Wilken 2018, Corollaries 4.9–4.10):**
   - `exists_descriptivePattern_iff_lt_coreBound` (Corollary 4.10): `α < coreBound` iff `α`
     occurs in the isominimal realization of some valid order-2 pattern (`RF₂`).
   - `minMarkedPattern` & `minMarkedPattern_min_card` (Corollary 4.9): every `α < coreBound`
     has a descriptive marked pattern of least possible cardinality.
   - `kappaPattern` & `kappaPattern_min_card`: every `ξ < canonicalAnswer 2` has a least-cardinality
     valid order-2 pattern attaining `value = lhVal ξ` and `valueIndex = ξ`.

4. **Concrete Independence / Well-Ordering Principle Reduction (Wilken 2018, Corollary 4.11):**
   - `not_codeCovers_kappaPattern_of_lt` & `not_codeCovers_kappaPattern_opow`:
     for `α < β < canonicalAnswer 2`, `¬ CodeCovers (kappaPattern β) (kappaPattern α)`
     (and for `ω ^ α < ω ^ β < canonicalAnswer 2`, `¬ CodeCovers (kappaPattern (ω ^ β)) (kappaPattern (ω ^ α))`).
   - `bad_seq_of_descending_lt_canonicalAnswer`: any strictly descending sequence below
     `canonicalAnswer 2` produces an infinite bad sequence of valid order-2 patterns under `CodeCovers`.
   - `no_descending_canonicalAnswer_of_codeCovers_wqo`, `no_descending_svo_of_codeCovers_wqo`,
     and `no_descending_coreBound_of_codeCovers_wqo_of_eq`: direct implicational WQO-to-well-foundedness
     reductions (not bypassing WQO via `Ordinal`'s built-in well-foundedness).
   - `bad_seq_pointed_of_descending_lt_coreBound` & `no_descending_coreBound_of_pointedCovers_wqo`:
     unconditional full-`coreBound` reduction for pointed coverings `PointedCodeCovers`
     (without requiring `unmarkedOrderType = coreBound`).

5. **Sharp `< ε₀` Counterexample & `R1Calculator` Corroboration (`by decide`):**
   - Explicit 2-element code `pairCode` (`{0 <₁ 1}`) with exact isominimal realization `{ω, ω + 1}`
     (`pairCode_coord_zero`, `pairCode_coord_one`), proving `minDescriptiveCard ω = 2`,
     `minDescriptiveCard (ω + 1) = 2`, and that `pairCode` is a least-cardinality descriptive pattern
     for BOTH `ω` and `ω + 1` with `CodeCovers pairCode pairCode` — showing why unpointed
     Corollary 4.11 must pass to `κ`-minimal ordinals (while `PointedCodeCovers` separates them).
   - `R1Calculator.endpoint` and `R1Calculator.intervalCheck` (`by decide`) checks below `ε₀`.
-/

namespace LogicUnity.CrossRepo.RnWilken2018Independence

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Alexander313.Carlson
open LogicUnity.CrossRepo.RnKruskalCover (CodeCovers codeCovers_of pat)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedOrderType CarlsonHardWall
  mem_unmarkedMaxima_iff_carlsonHardWall encodeFinset pattern_encodeFinset)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (unmarkedMaxima_eq_canonicalRange
  canonicalAnswer_two_eq_unmarkedOrderType)
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex valueIndex_lt_answer)
open LogicUnity.CrossRepo.RnKappaIndex (Laws Min1 IsLh root canonical_hardWall canonical_root laws)
open LogicUnity.CrossRepo.RnKappaRecursion (lhVal kappaVal lhVal_mem lhVal_lt_coreBound
  valueIndex_lhVal lhVal_strictMono kappaVal_spec kappaVal_omega lhVal_omega
  kappaVal_nat lhVal_nat)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (smallVeblenOrdinal_le_canonicalAnswer)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Covering Monotonicity of Isominimal Realizations (`CodeCovers` & `PointedCodeCovers`) -/

section CoveringMonotonicity

/-- A valid pure order-2 pattern code equipped with a designated mark index. -/
structure MarkedCode where
  code : ℕ
  valid : pattern 2 code
  mark : Fin (size code)

/-- The ordinal realized at the designated mark in the isominimal realization of `p`. -/
noncomputable def markedCoord (p : MarkedCode) : O :=
  RnCarlson313.coord p.code p.mark

/-- Pointed (mark-preserving) order-2 covering between marked valid codes. -/
def PointedCodeCovers (p q : MarkedCode) : Prop :=
  ∃ g : Fin (size p.code) → Fin (size q.code),
    StrictMono g ∧ g p.mark = q.mark ∧
    (∀ i j : Fin (size p.code), rel p.code 1 i j → rel q.code 1 (g i) (g j)) ∧
    (∀ i j : Fin (size p.code), rel p.code 2 i j → rel q.code 2 (g i) (g j))

theorem codeCovers_refl (c : ℕ) : CodeCovers c c :=
  ⟨id, strictMono_id, fun _ _ _ _ h => h⟩

theorem codeCovers_trans {a b c : ℕ} (hab : CodeCovers a b) (hbc : CodeCovers b c) :
    CodeCovers a c := by
  rcases hab with ⟨f, hf_mono, hf_rel⟩
  rcases hbc with ⟨g, hg_mono, hg_rel⟩
  exact ⟨g ∘ f, hg_mono.comp hf_mono, fun r hr i j hij => hg_rel r hr (f i) (f j) (hf_rel r hr i j hij)⟩

theorem pointedCodeCovers_refl (p : MarkedCode) : PointedCodeCovers p p :=
  ⟨id, strictMono_id, rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem pointedCodeCovers_trans {p q r : MarkedCode}
    (hpq : PointedCodeCovers p q) (hqr : PointedCodeCovers q r) :
    PointedCodeCovers p r := by
  rcases hpq with ⟨f, hf_mono, hf_mark, hf1, hf2⟩
  rcases hqr with ⟨g, hg_mono, hg_mark, hg1, hg2⟩
  refine ⟨g ∘ f, hg_mono.comp hf_mono, by simp [hf_mark, hg_mark], ?_, ?_⟩
  · intro i j hij; exact hg1 _ _ (hf1 i j hij)
  · intro i j hij; exact hg2 _ _ (hf2 i j hij)

/-- **Pointwise covering monotonicity:** any order-2 covering map `g` between valid codes
satisfies `coord c i ≤ coord d (g i)` at every coordinate `i`. -/
theorem isominimal_coord_le_of_cover {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    {g : Fin (size c) → Fin (size d)} (hg_mono : StrictMono g)
    (hg1 : ∀ i j : Fin (size c), rel c 1 i j → rel d 1 (g i) (g j))
    (hg2 : ∀ i j : Fin (size c), rel c 2 i j → rel d 2 (g i) (g j))
    (i : Fin (size c)) :
    RnCarlson313.coord c i ≤ RnCarlson313.coord d (g i) := by
  have hcov_d := RnCarlson313.coord_covers hd
  have hcov : covers RnCarlson313.rows 2 c (fun j => RnCarlson313.coord d (g j)) := by
    refine ⟨hcov_d.1.comp hg_mono, ?_⟩
    intro k hk a b hab
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact (hcov_d.1.comp hg_mono).monotone (show a ≤ b from hab)
    · exact hcov_d.2 1 (by decide) (g a) (g b) (hg1 a b hab)
    · exact hcov_d.2 2 le_rfl (g a) (g b) (hg2 a b hab)
  exact RnCarlson313.coord_le hc hcov i

/-- Every coordinate of the isominimal realization of `c` is `≤ value c`. -/
theorem coord_le_value {c : ℕ} (hc : pattern 2 c) (i : Fin (size c)) :
    RnCarlson313.coord c i ≤ RnCarlson313.value c := by
  let tc : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  change RnCarlson313.coord c i ≤ RnCarlson313.coord c tc
  exact (RnCarlson313.coord_covers hc).1.monotone
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- **Canonical-value monotonicity under `CodeCovers`:**
if `c` covers into `d`, then `value c ≤ value d`. -/
theorem value_le_of_codeCovers {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    (hcov : CodeCovers c d) :
    RnCarlson313.value c ≤ RnCarlson313.value d := by
  rcases hcov with ⟨g, hg_mono, hg_rel⟩
  let tc : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  have h1 : RnCarlson313.coord c tc ≤ RnCarlson313.coord d (g tc) :=
    isominimal_coord_le_of_cover hc hd hg_mono
      (fun i j hij => hg_rel 1 (Or.inl rfl) i j hij)
      (fun i j hij => hg_rel 2 (Or.inr rfl) i j hij) tc
  exact h1.trans (coord_le_value hd (g tc))

/-- **Presentation-invariant value monotonicity under `CodeCovers`** in any pure-`R₂`
presentation `presents (· ≤ 2) false rows`. -/
theorem valueIs_le_of_codeCovers {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) (hcov : CodeCovers c d)
    {v₁ v₂ : O} (hv₁ : valueIs rows 2 c v₁) (hv₂ : valueIs rows 2 d v₂) :
    v₁ ≤ v₂ := by
  have hsc := (RnCoreConverse313.signed_comparison hR).1
  have heq₁ : v₁ = RnCarlson313.value c := by
    have hv := hsc c hc
    exact le_antisymm (hv₁.2 hv.1) (hv.2 hv₁.1)
  have heq₂ : v₂ = RnCarlson313.value d := by
    have hv := hsc d hd
    exact le_antisymm (hv₂.2 hv.1) (hv.2 hv₂.1)
  rw [heq₁, heq₂]
  exact value_le_of_codeCovers hc hd hcov

/-- **`κ`-index monotonicity under `CodeCovers`:**
if `c` covers into `d`, then `valueIndex (value c) ≤ valueIndex (value d)`. -/
theorem valueIndex_le_of_codeCovers {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    (hcov : CodeCovers c d) :
    valueIndex (n := 2) ⟨RnCarlson313.value c, unmarkedMaxima_eq_canonicalRange ▸ ⟨c, hc, rfl⟩⟩ ≤
      valueIndex (n := 2) ⟨RnCarlson313.value d, unmarkedMaxima_eq_canonicalRange ▸ ⟨d, hd, rfl⟩⟩ := by
  have hle := value_le_of_codeCovers hc hd hcov
  rcases hle.eq_or_lt with heq | hlt
  · have hsub : (⟨RnCarlson313.value c, unmarkedMaxima_eq_canonicalRange ▸ ⟨c, hc, rfl⟩⟩ :
        canonicalRange 2) =
        ⟨RnCarlson313.value d, unmarkedMaxima_eq_canonicalRange ▸ ⟨d, hd, rfl⟩⟩ :=
      Subtype.ext heq
    rw [hsub]
  · exact ((RnEncoderCore.idx_lt _ _).2 hlt).le

/-- **Marked-coordinate monotonicity under `PointedCodeCovers`:**
if `(c, i)` covers into `(d, j)` sending `i ↦ j`, then `coord c i ≤ coord d j`. -/
theorem markedCoord_le_of_pointedCovers {p q : MarkedCode} (hcov : PointedCodeCovers p q) :
    markedCoord p ≤ markedCoord q := by
  rcases hcov with ⟨g, hg_mono, hg_mark, hg1, hg2⟩
  unfold markedCoord
  rw [← hg_mark]
  exact isominimal_coord_le_of_cover p.valid q.valid hg_mono hg1 hg2 p.mark

end CoveringMonotonicity

/-! ### 2. Isominimal Tightness & Boundary Closure Laws (Wilken 2018, Corollary 4.8) -/

section IsominimalTightness

/-- The maximum `value c` of every isominimal realization is a Carlson hard wall. -/
theorem isominimal_top_isHardWall {c : ℕ} (hc : pattern 2 c) :
    CarlsonHardWall (RnCarlson313.value c) :=
  (mem_unmarkedMaxima_iff_carlsonHardWall.mp ⟨c, hc, rfl⟩).2

/-- In any pure-`R₂` presentation, `value c` is a hard wall (`HardWall rows`). -/
theorem isominimal_top_isHardWall_presents {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    HardWall rows (RnCarlson313.value c) :=
  canonical_hardWall hR ⟨RnCarlson313.value c, unmarkedMaxima_eq_canonicalRange ▸ ⟨c, hc, rfl⟩⟩

/-- **Wilken 2018 Corollary 4.8 (top-tightness in `R₁` and `R₂`):**
no element of an isominimal realization has a `≤₁`- or `≤₂`-connection extending strictly
past the realization's maximum `value c`. -/
theorem isominimal_top_no_strict_exit {c : ℕ} (hc : pattern 2 c) (i : Fin (size c))
    {y : O} (hy : RnCarlson313.value c < y) :
    ¬ Alexander313.Carlson.R1 (RnCarlson313.coord c i) y ∧
      ¬ Alexander313.Carlson.R2 (RnCarlson313.coord c i) y := by
  have h1 : ¬ Alexander313.Carlson.R1 (RnCarlson313.coord c i) y :=
    isominimal_top_isHardWall hc (RnCarlson313.coord c i) (coord_le_value hc i) y hy
  exact ⟨h1, fun h2 => h1 (R2_R1 h2)⟩

/-- In every pure-`R₂` presentation, the maximum of an isominimal realization equals `lh(κ)`
for its `≤₁`-minimal root `κ = root (rows 1) (value c)`. -/
theorem isominimal_top_isLh_root {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    Min1 (rows 1) (root (rows 1) (RnCarlson313.value c)) ∧
      IsLh (rows 1) (root (rows 1) (RnCarlson313.value c)) (RnCarlson313.value c) :=
  canonical_root hR ⟨RnCarlson313.value c, unmarkedMaxima_eq_canonicalRange ▸ ⟨c, hc, rfl⟩⟩

end IsominimalTightness

/-! ### 3. Descriptive Patterns, Least-Cardinality Normal Forms, and `Core(R₂)` (Wilken 2018, Corollaries 4.9–4.10) -/

section DescriptivePatterns

/-- `c` is a descriptive pattern for `α` (Wilken 2018, Corollary 4.9): `c` is a valid order-2
pattern whose unique isominimal realization contains `α`. -/
def IsDescriptivePattern (c : ℕ) (α : O) : Prop :=
  pattern 2 c ∧ ∃ i : Fin (size c), RnCarlson313.coord c i = α

private def packMask (S : Finset ℕ) : ℕ :=
  S.fold (· ||| ·) 0 (fun q => (2 : ℕ) ^ q)

private lemma testBit_packMask (S : Finset ℕ) (p : ℕ) :
    (packMask S).testBit p = decide (p ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [packMask]
  | insert a s ha ih =>
    rw [packMask, Finset.fold_insert ha]
    change ((2 : ℕ) ^ a ||| packMask s).testBit p = decide (p ∈ insert a s)
    rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases hp : p = a
    · subst hp; simp
    · simp [hp, Ne.symm hp]

/-- Pack any finite ordinal set `U` into an original order-2 natural-number code. -/
noncomputable def packFinset (U : Finset O) : ℕ :=
  let m := U.card
  let e : Fin m ≃o U := U.orderIsoOfFin rfl
  let S₁ : Finset ℕ :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun ij => Alexander313.Carlson.R1 (e ij.1).1 (e ij.2).1)).image
      (fun ij => Nat.pair 1 (Nat.pair ij.1.val ij.2.val))
  let S₂ : Finset ℕ :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun ij => Alexander313.Carlson.R2 (e ij.1).1 (e ij.2).1)).image
      (fun ij => Nat.pair 2 (Nat.pair ij.1.val ij.2.val))
  Nat.pair m (packMask (S₁ ∪ S₂))

private lemma size_packFinset (U : Finset O) : size (packFinset U) = U.card := by
  simp [packFinset, size, Nat.unpair_pair]

private lemma rel_packFinset_one (U : Finset O) (i j : Fin U.card) :
    rel (packFinset U) 1 i.val j.val ↔
      Alexander313.Carlson.R1 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [packFinset, rel, Nat.one_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_packMask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨a, b⟩, hab, heq⟩ | ⟨⟨a, b⟩, _, heq⟩)
    · have h1 := congrArg (fun t => t.unpair.2) heq
      simp only [Nat.unpair_pair] at h1
      have ha : a = i := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.1) h1)
      have hb : b = j := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.2) h1)
      subst ha; subst hb; exact hab
    · have h1 := congrArg (fun t => t.unpair.1) heq
      simp [Nat.unpair_pair] at h1
  · intro h
    exact Or.inl ⟨(i, j), h, rfl⟩

private lemma rel_packFinset_two (U : Finset O) (i j : Fin U.card) :
    rel (packFinset U) 2 i.val j.val ↔
      Alexander313.Carlson.R2 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [packFinset, rel, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_packMask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨a, b⟩, _, heq⟩ | ⟨⟨a, b⟩, hab, heq⟩)
    · have h1 := congrArg (fun t => t.unpair.1) heq
      simp [Nat.unpair_pair] at h1
    · have h1 := congrArg (fun t => t.unpair.2) heq
      simp only [Nat.unpair_pair] at h1
      have ha : a = i := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.1) h1)
      have hb : b = j := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.2) h1)
      subst ha; subst hb; exact hab
  · intro h
    exact Or.inr ⟨(i, j), h, rfl⟩

theorem pattern_packFinset {U : Finset O} (hU : U.Nonempty) :
    pattern 2 (packFinset U) := by
  refine ⟨by rw [size_packFinset]; exact hU.card_pos, ?_⟩
  intro k hk x hx y hy z hz
  rw [size_packFinset] at hx hy hz
  let i : Fin U.card := ⟨x, hx⟩
  let j : Fin U.card := ⟨y, hy⟩
  let l : Fin U.card := ⟨z, hz⟩
  let e := U.orderIsoOfFin rfl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨(rel_packFinset_one U i i).mpr (R1_refl _),
      fun h => by
        have h1 := (rel_packFinset_one U i j).mp h
        simp only [rel, ↓reduceIte]
        exact Fin.le_def.mp (e.le_iff_le.mp (R1_le h1)),
      fun h1 h2 => (rel_packFinset_one U i l).mpr
        (R1_trans ((rel_packFinset_one U i j).mp h1) ((rel_packFinset_one U j l).mp h2)),
      fun hxy hyz h1 => by
        simp only [rel, ↓reduceIte] at hxy hyz
        exact (rel_packFinset_one U i j).mpr
          (R1_between ((rel_packFinset_one U i l).mp h1)
            (e.monotone (show i ≤ j from Fin.le_def.mpr hxy))
            (e.monotone (show j ≤ l from Fin.le_def.mpr hyz)))⟩
  · refine ⟨(rel_packFinset_two U i i).mpr (R2_refl _),
      fun h => (rel_packFinset_one U i j).mpr (R2_R1 ((rel_packFinset_two U i j).mp h)),
      fun h1 h2 => (rel_packFinset_two U i l).mpr
        (R2_trans ((rel_packFinset_two U i j).mp h1) ((rel_packFinset_two U j l).mp h2)),
      fun hxy hyz h2 => (rel_packFinset_two U i j).mpr
        (R2_respects_R1 ((rel_packFinset_two U i l).mp h2)
          (R1_le ((rel_packFinset_one U i j).mp hxy))
          ((rel_packFinset_one U j l).mp hyz))⟩

/-- For any isominimal finite ordinal set `U`, `RnCarlson313.coord (packFinset U)` enumerates `U`. -/
theorem coord_packFinset_eq {U : Finset O} (hU : U.Nonempty)
    (hIso : IsominimalOrdinalSet U) (i : Fin (size (packFinset U))) :
    RnCarlson313.coord (packFinset U) i =
      (U.orderIsoOfFin rfl (Fin.cast (size_packFinset U) i)).1 := by
  let c := packFinset U
  have hc : pattern 2 c := pattern_packFinset hU
  have hsz : size c = U.card := size_packFinset U
  let e : Fin (size c) ≃o U := (Fin.castOrderIso hsz).trans (U.orderIsoOfFin rfl)
  let f : Fin (size c) → O := fun j => (e j).1
  have hf_cov : covers RnCarlson313.rows 2 c f := by
    refine ⟨fun a b hab => e.strictMono hab, ?_⟩
    intro k hk a b hrel
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact e.monotone (show a ≤ b from hrel)
    · simpa [RnCarlson313.rows, f, e] using
        (rel_packFinset_one U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
    · simpa [RnCarlson313.rows, f, e] using
        (rel_packFinset_two U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
  have hle_all : ∀ j : Fin (size c), RnCarlson313.coord c j ≤ f j :=
    fun j => RnCarlson313.coord_le hc hf_cov j
  let g : O → O := fun x => if hx : x ∈ U then RnCarlson313.coord c (e.symm ⟨x, hx⟩) else 0
  have hg_apply (j : Fin (size c)) : g (f j) = RnCarlson313.coord c j := by
    simp only [g, f, (e j).2, ↓reduceDIte]
    rw [e.symm_apply_apply j]
  have hIsoG : Str.IsIso (Str.ofOrdinals U) (Str.ofOrdinals (U.image g)) g := by
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx y hy hxy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx' : f ix = x := by simp [f, ix]
      have hy' : f iy = y := by simp [f, iy]
      rw [← hx', ← hy', hg_apply, hg_apply]
      exact (RnCarlson313.coord_covers hc).1 (e.symm.strictMono hxy)
    · intro x hx y hy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx' : f ix = x := by simp [f, ix]
      have hy' : f iy = y := by simp [f, iy]
      rw [← hx', ← hy', hg_apply, hg_apply]
      have h1 := RnCarlson313.exact_rows hc ix iy
      have hr1 : rel c 1 ix iy ↔ R1 (f ix) (f iy) := by
        simpa [f, e] using rel_packFinset_one U (Fin.cast hsz ix) (Fin.cast hsz iy)
      have hr2 : rel c 2 ix iy ↔ R2 (f ix) (f iy) := by
        simpa [f, e] using rel_packFinset_two U (Fin.cast hsz ix) (Fin.cast hsz iy)
      exact ⟨hr1.symm.trans h1.1, hr2.symm.trans h1.2⟩
  have hg_le : ∀ x ∈ U, g x ≤ x := by
    intro x hx
    let ix := e.symm ⟨x, hx⟩
    have hx' : f ix = x := by simp [f, ix]
    rw [← hx', hg_apply]
    exact hle_all ix
  have hTU : U.image g = U := hIso _ g hIsoG hg_le
  have hEq : Finset.univ.image (RnCarlson313.coord c) = U := by
    rw [← hTU]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨f j, (e j).2, hj ▸ hg_apply j⟩,
      fun ⟨z, hz, hgz⟩ => ⟨e.symm ⟨z, hz⟩, by
        have := hg_apply (e.symm ⟨z, hz⟩)
        simp only [f, OrderIso.apply_symm_apply] at this
        exact this.symm.trans hgz⟩⟩
  have hbij : Function.Bijective
      (fun j : Fin (size c) => (⟨RnCarlson313.coord c j,
        hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : U)) := by
    refine ⟨fun a b h => (RnCarlson313.coord_covers hc).1.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [← hEq] at hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨j, rfl⟩
  let e₁ : Fin (size c) ≃o U :=
    ⟨Equiv.ofBijective _ hbij, (RnCarlson313.coord_covers hc).1.le_iff_le⟩
  have hiso₁ : e₁ = e := Subsingleton.elim _ _
  exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe hiso₁) i)

/-- **Wilken 2018 Corollary 4.10 (`Core(R₂)` characterization):**
the union of all isominimal realizations of valid pure order-2 patterns (`RF₂`) is exactly
the initial segment `[0, coreBound)`. -/
theorem exists_descriptivePattern_iff_lt_coreBound (α : O) :
    (∃ c : ℕ, IsDescriptivePattern c α) ↔ α < coreBound := by
  constructor
  · rintro ⟨c, hc, i, rfl⟩
    exact (coord_le_value hc i).trans_lt (RnCarlson313.value_lt_coreBound c)
  · intro hα
    obtain ⟨U, hαU, hIso⟩ := (corePoint_iff_isominimal α).mp ((corePoint_iff_lt_coreBound α).mpr hα)
    have hU : U.Nonempty := ⟨α, hαU⟩
    let c := packFinset U
    have hsz : size c = U.card := size_packFinset U
    let i : Fin (size c) := Fin.cast hsz.symm ((U.orderIsoOfFin rfl).symm ⟨α, hαU⟩)
    refine ⟨c, pattern_packFinset hU, i, ?_⟩
    rw [coord_packFinset_eq hU hIso i]
    simp [i]

/-- Existence of a marked descriptive pattern for every `α < coreBound`. -/
theorem exists_markedCode_of_lt_coreBound {α : O} (hα : α < coreBound) :
    ∃ p : MarkedCode, markedCoord p = α := by
  obtain ⟨c, hc, i, hi⟩ := (exists_descriptivePattern_iff_lt_coreBound α).mpr hα
  exact ⟨⟨c, hc, i⟩, hi⟩

/-- The least possible cardinality of a descriptive pattern for `α < coreBound`. -/
noncomputable def minDescriptiveCard (α : O) (hα : α < coreBound) : ℕ :=
  Nat.find (show ∃ n : ℕ, ∃ p : MarkedCode, markedCoord p = α ∧ size p.code = n from by
    obtain ⟨p, hp⟩ := exists_markedCode_of_lt_coreBound hα
    exact ⟨size p.code, p, hp, rfl⟩)

/-- **Wilken 2018 Corollary 4.9 (least-cardinality descriptive pattern `P(α)`):**
for every `α < coreBound`, a marked valid order-2 pattern whose isominimal realization
contains `α` at its mark and has minimum possible cardinality among all descriptive patterns. -/
noncomputable def minMarkedPattern (α : O) (hα : α < coreBound) : MarkedCode :=
  Classical.choose (Nat.find_spec (show ∃ n : ℕ, ∃ p : MarkedCode, markedCoord p = α ∧ size p.code = n from by
    obtain ⟨p, hp⟩ := exists_markedCode_of_lt_coreBound hα
    exact ⟨size p.code, p, hp, rfl⟩))

theorem minMarkedPattern_coord {α : O} (hα : α < coreBound) :
    markedCoord (minMarkedPattern α hα) = α :=
  (Classical.choose_spec (Nat.find_spec (show ∃ n : ℕ, ∃ p : MarkedCode, markedCoord p = α ∧ size p.code = n from by
    obtain ⟨p, hp⟩ := exists_markedCode_of_lt_coreBound hα
    exact ⟨size p.code, p, hp, rfl⟩))).1

theorem minMarkedPattern_size {α : O} (hα : α < coreBound) :
    size (minMarkedPattern α hα).code = minDescriptiveCard α hα :=
  (Classical.choose_spec (Nat.find_spec (show ∃ n : ℕ, ∃ p : MarkedCode, markedCoord p = α ∧ size p.code = n from by
    obtain ⟨p, hp⟩ := exists_markedCode_of_lt_coreBound hα
    exact ⟨size p.code, p, hp, rfl⟩))).2

theorem minMarkedPattern_min_card {α : O} (hα : α < coreBound) (p : MarkedCode)
    (hp : markedCoord p = α) :
    size (minMarkedPattern α hα).code ≤ size p.code := by
  rw [minMarkedPattern_size hα]
  exact Nat.find_min' _ ⟨p, hp, rfl⟩

/-- Every `ξ < canonicalAnswer 2` has a valid order-2 pattern attaining `value c = lhVal ξ`. -/
theorem exists_kappaPattern_of_lt {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    ∃ c : ℕ, pattern 2 c ∧ RnCarlson313.value c = lhVal ξ := by
  have hmem : lhVal ξ ∈ unmarkedMaxima := unmarkedMaxima_eq_canonicalRange.symm ▸ lhVal_mem hξ
  exact hmem

/-- **Least-cardinality `κ`-indexed descriptive pattern `P_κ(ξ)`** for `ξ < canonicalAnswer 2`:
attains `value = lhVal ξ` (`κ`-index `ξ`) with minimum possible pattern size. -/
noncomputable def kappaPattern (ξ : O) (hξ : ξ < canonicalAnswer 2) : ℕ :=
  Classical.choose (Nat.find_spec (show ∃ n : ℕ, ∃ c : ℕ,
      pattern 2 c ∧ RnCarlson313.value c = lhVal ξ ∧ size c = n from by
    obtain ⟨c, hc, hval⟩ := exists_kappaPattern_of_lt hξ
    exact ⟨size c, c, hc, hval, rfl⟩))

theorem kappaPattern_valid {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    pattern 2 (kappaPattern ξ hξ) :=
  (Classical.choose_spec (Nat.find_spec (show ∃ n : ℕ, ∃ c : ℕ,
      pattern 2 c ∧ RnCarlson313.value c = lhVal ξ ∧ size c = n from by
    obtain ⟨c, hc, hval⟩ := exists_kappaPattern_of_lt hξ
    exact ⟨size c, c, hc, hval, rfl⟩))).1

theorem kappaPattern_value {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    RnCarlson313.value (kappaPattern ξ hξ) = lhVal ξ :=
  (Classical.choose_spec (Nat.find_spec (show ∃ n : ℕ, ∃ c : ℕ,
      pattern 2 c ∧ RnCarlson313.value c = lhVal ξ ∧ size c = n from by
    obtain ⟨c, hc, hval⟩ := exists_kappaPattern_of_lt hξ
    exact ⟨size c, c, hc, hval, rfl⟩))).2.1

theorem kappaPattern_valueIndex {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    valueIndex (n := 2) ⟨RnCarlson313.value (kappaPattern ξ hξ),
      unmarkedMaxima_eq_canonicalRange ▸ ⟨kappaPattern ξ hξ, kappaPattern_valid hξ, rfl⟩⟩ = ξ := by
  have hsub : (⟨RnCarlson313.value (kappaPattern ξ hξ),
      unmarkedMaxima_eq_canonicalRange ▸ ⟨kappaPattern ξ hξ, kappaPattern_valid hξ, rfl⟩⟩ :
      canonicalRange 2) = ⟨lhVal ξ, lhVal_mem hξ⟩ :=
    Subtype.ext (kappaPattern_value hξ)
  rw [hsub, valueIndex_lhVal hξ]

theorem kappaPattern_min_card {ξ : O} (hξ : ξ < canonicalAnswer 2) {c : ℕ}
    (hc : pattern 2 c) (hval : RnCarlson313.value c = lhVal ξ) :
    size (kappaPattern ξ hξ) ≤ size c := by
  have hspec := Classical.choose_spec (Nat.find_spec (show ∃ n : ℕ, ∃ c : ℕ,
      pattern 2 c ∧ RnCarlson313.value c = lhVal ξ ∧ size c = n from by
    obtain ⟨c', hc', hval'⟩ := exists_kappaPattern_of_lt hξ
    exact ⟨size c', c', hc', hval', rfl⟩))
  unfold kappaPattern
  rw [hspec.2.2]
  exact Nat.find_min' _ ⟨c, hc, hval, rfl⟩

theorem kappaPattern_isDescriptive {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    IsDescriptivePattern (kappaPattern ξ hξ) (lhVal ξ) := by
  have hc := kappaPattern_valid hξ
  refine ⟨hc, ⟨size (kappaPattern ξ hξ) - 1, by have := hc.1; omega⟩, ?_⟩
  exact kappaPattern_value hξ

end DescriptivePatterns

/-! ### 4. Concrete Independence / Well-Ordering Principle Reduction (Wilken 2018, Corollary 4.11) -/

section ConcreteIndependence

/-- Well-quasi-ordering predicate on a subset `P` under a relation `R`. -/
def IsWQO {α : Type*} (P : α → Prop) (R : α → α → Prop) : Prop :=
  ∀ f : ℕ → α, (∀ n, P (f n)) → ∃ i j : ℕ, i < j ∧ R (f i) (f j)

/-- **Wilken 2018 Corollary 4.11 (unpointed covering non-embeddability on `κ`-indices):**
for all `α < β < canonicalAnswer 2`, `kappaPattern β` does NOT cover into `kappaPattern α`. -/
theorem not_codeCovers_kappaPattern_of_lt {α β : O} (hαβ : α < β) (hβ : β < canonicalAnswer 2) :
    ¬ CodeCovers (kappaPattern β hβ) (kappaPattern α (hαβ.trans hβ)) := by
  intro hcov
  have hle := value_le_of_codeCovers (kappaPattern_valid hβ)
    (kappaPattern_valid (hαβ.trans hβ)) hcov
  rw [kappaPattern_value hβ, kappaPattern_value (hαβ.trans hβ)] at hle
  exact (lhVal_strictMono hαβ hβ).not_ge hle

/-- **Exact `ω^α`-indexed form of Wilken 2018 Corollary 4.11:**
for all `α < β` with `ω ^ β < canonicalAnswer 2`, `kappaPattern (ω ^ β)` does NOT cover into
`kappaPattern (ω ^ α)`. -/
theorem not_codeCovers_kappaPattern_opow {α β : O} (hαβ : α < β)
    (hβ : (ω : O) ^ β < canonicalAnswer 2) :
    ¬ CodeCovers (kappaPattern ((ω : O) ^ β) hβ)
        (kappaPattern ((ω : O) ^ α)
          (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαβ).trans hβ)) :=
  not_codeCovers_kappaPattern_of_lt
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαβ) hβ

private lemma strictAnti_of_step {f : ℕ → O} (hstep : ∀ n, f (n + 1) < f n) :
    StrictAnti f :=
  strictAnti_nat_of_succ_lt hstep

/-- **Wilken 2018 Corollary 4.11 (descending sequence → infinite bad sequence in `RF₂`):**
any infinite strictly descending sequence below `canonicalAnswer 2` produces an infinite bad
sequence of valid pure order-2 patterns under `CodeCovers`. -/
theorem bad_seq_of_descending_lt_canonicalAnswer {f : ℕ → O}
    (hb : ∀ n, f n < canonicalAnswer 2) (hdec : ∀ n, f (n + 1) < f n) :
    let P : ℕ → ℕ := fun n => kappaPattern (f n) (hb n)
    (∀ n, pattern 2 (P n)) ∧ (∀ i j : ℕ, i < j → ¬ CodeCovers (P i) (P j)) := by
  refine ⟨fun n => kappaPattern_valid (hb n), fun i j hij => ?_⟩
  have hlt : f j < f i := strictAnti_of_step hdec hij
  exact not_codeCovers_kappaPattern_of_lt hlt (hb i)

/-- **Direct WQO → Well-Foundedness reduction for `canonicalAnswer 2`:**
`IsWQO (pattern 2) CodeCovers` directly implies that no infinite strictly descending sequence
exists below `canonicalAnswer 2` (using only the WQO hypothesis and `not_codeCovers_kappaPattern_of_lt`). -/
theorem no_descending_canonicalAnswer_of_codeCovers_wqo
    (hwqo : IsWQO (pattern 2) CodeCovers) :
    ¬ ∃ f : ℕ → O, (∀ n, f n < canonicalAnswer 2) ∧ (∀ n, f (n + 1) < f n) := by
  rintro ⟨f, hb, hdec⟩
  have ⟨hpat, hbad⟩ := bad_seq_of_descending_lt_canonicalAnswer hb hdec
  obtain ⟨i, j, hij, hcov⟩ := hwqo (fun n => kappaPattern (f n) (hb n)) hpat
  exact hbad i j hij hcov

/-- **Concrete quantitative WQO → Well-Foundedness transfer to the Small Veblen Ordinal:**
`IsWQO (pattern 2) CodeCovers` implies no infinite strictly descending sequence below
`smallVeblenOrdinal` (unconditional in pure `R₂`, via `RnSmallVeblenOrdinal`). -/
theorem no_descending_svo_of_codeCovers_wqo
    (hwqo : IsWQO (pattern 2) CodeCovers) :
    ¬ ∃ f : ℕ → O, (∀ n, f n < smallVeblenOrdinal) ∧ (∀ n, f (n + 1) < f n) := by
  rintro ⟨f, hb, hdec⟩
  exact no_descending_canonicalAnswer_of_codeCovers_wqo hwqo
    ⟨f, fun n => (hb n).trans_le smallVeblenOrdinal_le_canonicalAnswer, hdec⟩

/-- **Conditional `coreBound` transfer under `unmarkedOrderType = coreBound`:**
if `unmarkedOrderType = coreBound`, then `IsWQO (pattern 2) CodeCovers` implies no infinite
strictly descending sequence below `coreBound`. -/
theorem no_descending_coreBound_of_codeCovers_wqo_of_eq
    (heq : unmarkedOrderType = coreBound) (hwqo : IsWQO (pattern 2) CodeCovers) :
    ¬ ∃ f : ℕ → O, (∀ n, f n < coreBound) ∧ (∀ n, f (n + 1) < f n) := by
  rintro ⟨f, hb, hdec⟩
  exact no_descending_canonicalAnswer_of_codeCovers_wqo hwqo
    ⟨f, fun n => by rw [canonicalAnswer_two_eq_unmarkedOrderType, heq]; exact hb n, hdec⟩

/-- **Unconditional pointed covering non-embeddability across ALL of `coreBound`:**
for every `α < β < coreBound`, `minMarkedPattern β` does NOT pointed-cover into
`minMarkedPattern α` (no `unmarkedOrderType = coreBound` hypothesis needed). -/
theorem not_pointedCodeCovers_minMarkedPattern_of_lt {α β : O} (hαβ : α < β) (hβ : β < coreBound) :
    ¬ PointedCodeCovers (minMarkedPattern β hβ) (minMarkedPattern α (hαβ.trans hβ)) := by
  intro hcov
  have hle := markedCoord_le_of_pointedCovers hcov
  rw [minMarkedPattern_coord hβ, minMarkedPattern_coord (hαβ.trans hβ)] at hle
  exact hαβ.not_ge hle

/-- **Unconditional full-`coreBound` descending-sequence → bad-sequence reduction**
for pointed coverings `PointedCodeCovers`. -/
theorem bad_seq_pointed_of_descending_lt_coreBound {f : ℕ → O}
    (hb : ∀ n, f n < coreBound) (hdec : ∀ n, f (n + 1) < f n) :
    let P : ℕ → MarkedCode := fun n => minMarkedPattern (f n) (hb n)
    ∀ i j : ℕ, i < j → ¬ PointedCodeCovers (P i) (P j) := by
  intro P i j hij
  exact not_pointedCodeCovers_minMarkedPattern_of_lt (strictAnti_of_step hdec hij) (hb i)

/-- **Unconditional WQO → Well-Foundedness reduction on all of `coreBound` for `PointedCodeCovers`.** -/
theorem no_descending_coreBound_of_pointedCovers_wqo
    (hwqo : IsWQO (fun _ : MarkedCode => True) PointedCodeCovers) :
    ¬ ∃ f : ℕ → O, (∀ n, f n < coreBound) ∧ (∀ n, f (n + 1) < f n) := by
  rintro ⟨f, hb, hdec⟩
  have hbad := bad_seq_pointed_of_descending_lt_coreBound hb hdec
  obtain ⟨i, j, hij, hcov⟩ := hwqo (fun n => minMarkedPattern (f n) (hb n)) (fun _ => trivial)
  exact hbad i j hij hcov

end ConcreteIndependence

/-! ### 5. Sharp `< ε₀` Counterexample to Unpointed Arbitrary-Ordinal `P(α)` + `R1Calculator` Checks -/

section SharpCounterexample

/-- Explicit 2-element code `{0 <₁ 1}` with no proper `<₂`-edge. -/
def pairCode : ℕ :=
  Nat.pair 2 (packMask ({Nat.pair 1 (Nat.pair 0 0), Nat.pair 1 (Nat.pair 0 1),
    Nat.pair 1 (Nat.pair 1 1), Nat.pair 2 (Nat.pair 0 0), Nat.pair 2 (Nat.pair 1 1)} : Finset ℕ))

theorem pairCode_size : size pairCode = 2 := by
  simp [pairCode, size, Nat.unpair_pair]

theorem pairCode_rel1 (i j : Fin 2) : rel pairCode 1 i.val j.val ↔ i ≤ j := by
  fin_cases i <;> fin_cases j <;>
    simp [pairCode, rel, Nat.unpair_pair, testBit_packMask]

theorem pairCode_rel2 (i j : Fin 2) : rel pairCode 2 i.val j.val ↔ i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [pairCode, rel, Nat.unpair_pair, testBit_packMask]

theorem pairCode_valid : pattern 2 pairCode := by
  refine ⟨by rw [pairCode_size]; decide, ?_⟩
  intro k hk x hx y hy z hz
  rw [pairCode_size] at hx hy hz
  let i : Fin 2 := ⟨x, hx⟩
  let j : Fin 2 := ⟨y, hy⟩
  let l : Fin 2 := ⟨z, hz⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨(pairCode_rel1 i i).mpr le_rfl,
      fun h => by
        simp only [rel, ↓reduceIte]
        exact Fin.le_def.mp ((pairCode_rel1 i j).mp h),
      fun h1 h2 => (pairCode_rel1 i l).mpr
        (((pairCode_rel1 i j).mp h1).trans ((pairCode_rel1 j l).mp h2)),
      fun hxy _ _ => by
        simp only [rel, ↓reduceIte] at hxy
        exact (pairCode_rel1 i j).mpr (Fin.le_def.mpr hxy)⟩
  · refine ⟨(pairCode_rel2 i i).mpr rfl,
      fun h => (pairCode_rel1 i j).mpr (le_of_eq ((pairCode_rel2 i j).mp h)),
      fun h1 h2 => (pairCode_rel2 i l).mpr
        (((pairCode_rel2 i j).mp h1).trans ((pairCode_rel2 j l).mp h2)),
      fun hxy hyz h2 => by
        have hil : i = l := (pairCode_rel2 i l).mp h2
        have hij : i ≤ j := (pairCode_rel1 i j).mp hxy
        have hjl : j ≤ l := (pairCode_rel1 j l).mp hyz
        rw [← hil] at hjl
        exact (pairCode_rel2 i j).mpr (le_antisymm hij hjl)⟩

private theorem omega_lt_canonicalAnswer : (ω : O) < canonicalAnswer 2 := by
  have hω : (ω : O) < ε₀ := by
    have hnote : (ONote.omega.repr : O) < ε₀ := RnLowChains.note_repr_lt_epsilon ONote.omega
    simpa [ONote.omega, ONote.repr] using hnote
  exact RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 hω.le

/-- Any valid order-2 code of size `1` has unique coordinate `0`. -/
theorem size_one_coord_zero {c : ℕ} (hc : pattern 2 c) (hsz : size c = 1)
    (i : Fin (size c)) : RnCarlson313.coord c i = 0 := by
  have hcov : covers RnCarlson313.rows 2 c (fun _ => (0 : O)) := by
    refine ⟨fun a b hab => by omega, ?_⟩
    intro k hk a b _
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact le_rfl
    · exact R1_refl 0
    · exact R2_refl 0
  exact nonpos_iff_eq_zero.mp (RnCarlson313.coord_le hc hcov i)

private theorem R1_omega_omega_add_one : Alexander313.Carlson.R1 (ω : O) (ω + 1) := by
  have hspec := kappaVal_spec RnWilken313.presents_rows omega_lt_canonicalAnswer
  rw [kappaVal_omega RnWilken313.presents_rows, lhVal_omega] at hspec
  have hlt : (ω : O) + 1 < coreBound := by
    rw [← lhVal_omega]
    exact lhVal_lt_coreBound omega_lt_canonicalAnswer
  exact (RnCoreConverse313.agreement (ω : O) (ω + 1) hlt).1.mp hspec.2.1.1

private theorem omega_le_of_strict_R1 {a b : O} (hab : a < b) (hR1 : Alexander313.Carlson.R1 a b) :
    (ω : O) ≤ a := by
  by_contra hlt
  have hlt' : a < ω := not_le.mp hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt'
  have hn_lt : (n : O) < canonicalAnswer 2 := (Ordinal.natCast_lt_omega0 n).trans omega_lt_canonicalAnswer
  have hwall : HardWall RnWilken313.rows (n : O) := by
    simpa [lhVal_nat] using
      canonical_hardWall RnWilken313.presents_rows ⟨lhVal (n : O), lhVal_mem hn_lt⟩
  have hb_lt : b < coreBound :=
    core_lt_of_R1 (((Ordinal.natCast_lt_omega0 n).trans omega_lt_canonicalAnswer).trans_le
      (canonicalAnswer_two_eq_unmarkedOrderType ▸ RnUnmarkedCore313.unmarkedOrderType_le_coreBound)) hR1
  have hr : RnWilken313.rows 1 (n : O) b := (RnCoreConverse313.agreement (n : O) b hb_lt).1.mpr hR1
  exact hwall (n : O) le_rfl b hab hr

private theorem pairCode_cov_omega :
    covers RnCarlson313.rows 2 pairCode
      (fun i : Fin (size pairCode) => if i.val = 0 then (ω : O) else ω + 1) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have ha : a.val < 2 := pairCode_size ▸ a.2
    have hb : b.val < 2 := pairCode_size ▸ b.2
    have h0 : a.val = 0 := by omega
    have h1 : b.val = 1 := by omega
    simp [h0, h1]
  · intro k hk a b hrel
    have ha : a.val < 2 := pairCode_size ▸ a.2
    have hb : b.val < 2 := pairCode_size ▸ b.2
    let a' : Fin 2 := ⟨a.val, ha⟩
    let b' : Fin 2 := ⟨b.val, hb⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hab : a.val ≤ b.val := hrel
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1 <;>
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
      · simp [ha0, hb0, RnCarlson313.rows]
      · simp [ha0, hb1, RnCarlson313.rows]
      · omega
      · simp [ha1, hb1, RnCarlson313.rows]
    · have hab : a' ≤ b' := (pairCode_rel1 a' b').mp hrel
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1 <;>
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
      · simp [ha0, hb0, RnCarlson313.rows]; exact R1_refl ω
      · simp [ha0, hb1, RnCarlson313.rows]; exact R1_omega_omega_add_one
      · simp [a', b', ha1, hb0] at hab
      · simp [ha1, hb1, RnCarlson313.rows]; exact R1_refl (ω + 1)
    · have hab : a' = b' := (pairCode_rel2 a' b').mp hrel
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1 <;>
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
      · simp [ha0, hb0, RnCarlson313.rows]; exact R2_refl ω
      · have : (0 : ℕ) = 1 := by simpa [a', b', ha0, hb1] using congrArg Fin.val hab
        omega
      · have : (1 : ℕ) = 0 := by simpa [a', b', ha1, hb0] using congrArg Fin.val hab
        omega
      · simp [ha1, hb1, RnCarlson313.rows]; exact R2_refl (ω + 1)

/-- Exact coordinate 0 of `pairCode`: `coord pairCode 0 = ω`. -/
theorem pairCode_coord_zero :
    RnCarlson313.coord pairCode ⟨0, by rw [pairCode_size]; decide⟩ = (ω : O) := by
  let i0 : Fin (size pairCode) := ⟨0, by rw [pairCode_size]; decide⟩
  let i1 : Fin (size pairCode) := ⟨1, by rw [pairCode_size]; decide⟩
  have hle : RnCarlson313.coord pairCode i0 ≤ ω := by
    simpa [i0] using RnCarlson313.coord_le pairCode_valid pairCode_cov_omega i0
  have hlt : RnCarlson313.coord pairCode i0 < RnCarlson313.coord pairCode i1 :=
    (RnCarlson313.coord_covers pairCode_valid).1 (Fin.mk_lt_mk.2 (by decide))
  have hr1 : Alexander313.Carlson.R1 (RnCarlson313.coord pairCode i0) (RnCarlson313.coord pairCode i1) :=
    (RnCarlson313.exact_rows pairCode_valid i0 i1).1.mp
      ((pairCode_rel1 ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide))
  exact le_antisymm hle (omega_le_of_strict_R1 hlt hr1)

/-- Exact coordinate 1 of `pairCode`: `coord pairCode 1 = ω + 1`. -/
theorem pairCode_coord_one :
    RnCarlson313.coord pairCode ⟨1, by rw [pairCode_size]; decide⟩ = (ω : O) + 1 := by
  let i0 : Fin (size pairCode) := ⟨0, by rw [pairCode_size]; decide⟩
  let i1 : Fin (size pairCode) := ⟨1, by rw [pairCode_size]; decide⟩
  have hle : RnCarlson313.coord pairCode i1 ≤ ω + 1 := by
    simpa [i1] using RnCarlson313.coord_le pairCode_valid pairCode_cov_omega i1
  have hlt : (ω : O) < RnCarlson313.coord pairCode i1 := by
    rw [← pairCode_coord_zero]
    exact (RnCarlson313.coord_covers pairCode_valid).1 (Fin.mk_lt_mk.2 (by decide))
  exact le_antisymm hle (Order.add_one_le_of_lt hlt)

theorem pairCode_value : RnCarlson313.value pairCode = (ω : O) + 1 := by
  have h := pairCode_coord_one
  change RnCarlson313.coord pairCode ⟨size pairCode - 1, by rw [pairCode_size]; decide⟩ = (ω : O) + 1
  have hidx : (⟨size pairCode - 1, by rw [pairCode_size]; decide⟩ : Fin (size pairCode)) =
      ⟨1, by rw [pairCode_size]; decide⟩ := Fin.ext (by simp [pairCode_size])
  rw [hidx]
  exact h

/-- `pairCode` is a descriptive pattern for BOTH `ω` and `ω + 1`. -/
theorem pairCode_describes_omega_and_succ :
    IsDescriptivePattern pairCode (ω : O) ∧ IsDescriptivePattern pairCode ((ω : O) + 1) :=
  ⟨⟨pairCode_valid, ⟨0, by rw [pairCode_size]; decide⟩, pairCode_coord_zero⟩,
   ⟨pairCode_valid, ⟨1, by rw [pairCode_size]; decide⟩, pairCode_coord_one⟩⟩

theorem omega_lt_coreBound : (ω : O) < coreBound :=
  (exists_descriptivePattern_iff_lt_coreBound ω).mp ⟨pairCode, pairCode_describes_omega_and_succ.1⟩

theorem omega_succ_lt_coreBound : (ω : O) + 1 < coreBound :=
  (exists_descriptivePattern_iff_lt_coreBound (ω + 1)).mp ⟨pairCode, pairCode_describes_omega_and_succ.2⟩

/-- Both `ω` and `ω + 1` have minimum descriptive pattern cardinality `2`, attained by `pairCode`. -/
theorem minDescriptiveCard_omega : minDescriptiveCard (ω : O) omega_lt_coreBound = 2 := by
  apply le_antisymm
  · have h := minMarkedPattern_min_card omega_lt_coreBound
      ⟨pairCode, pairCode_valid, ⟨0, by rw [pairCode_size]; decide⟩⟩ pairCode_coord_zero
    rwa [minMarkedPattern_size, pairCode_size] at h
  · by_contra hlt
    have hle1 : size (minMarkedPattern (ω : O) omega_lt_coreBound).code ≤ 1 := by
      rw [minMarkedPattern_size]; omega
    have hpos := (minMarkedPattern (ω : O) omega_lt_coreBound).valid.1
    have hsz1 : size (minMarkedPattern (ω : O) omega_lt_coreBound).code = 1 := by omega
    have h0 := size_one_coord_zero (minMarkedPattern (ω : O) omega_lt_coreBound).valid hsz1
      (minMarkedPattern (ω : O) omega_lt_coreBound).mark
    have hω := minMarkedPattern_coord omega_lt_coreBound
    change RnCarlson313.coord _ _ = ω at hω
    rw [h0] at hω
    exact (Ordinal.omega0_pos.ne hω).elim

theorem minDescriptiveCard_omega_succ : minDescriptiveCard ((ω : O) + 1) omega_succ_lt_coreBound = 2 := by
  apply le_antisymm
  · have h := minMarkedPattern_min_card omega_succ_lt_coreBound
      ⟨pairCode, pairCode_valid, ⟨1, by rw [pairCode_size]; decide⟩⟩ pairCode_coord_one
    rwa [minMarkedPattern_size, pairCode_size] at h
  · by_contra hlt
    have hle1 : size (minMarkedPattern ((ω : O) + 1) omega_succ_lt_coreBound).code ≤ 1 := by
      rw [minMarkedPattern_size]; omega
    have hpos := (minMarkedPattern ((ω : O) + 1) omega_succ_lt_coreBound).valid.1
    have hsz1 : size (minMarkedPattern ((ω : O) + 1) omega_succ_lt_coreBound).code = 1 := by omega
    have h0 := size_one_coord_zero (minMarkedPattern ((ω : O) + 1) omega_succ_lt_coreBound).valid hsz1
      (minMarkedPattern ((ω : O) + 1) omega_succ_lt_coreBound).mark
    have hω := minMarkedPattern_coord omega_succ_lt_coreBound
    change RnCarlson313.coord _ _ = ω + 1 at hω
    rw [h0] at hω
    exact ((Ordinal.omega0_pos.trans (lt_add_one ω)).ne hω).elim

/-- **Sharp `< ε₀` counterexample to unpointed covering non-embeddability on arbitrary ordinals:**
`ω < ω + 1`, `pairCode` is a least-cardinality descriptive pattern for BOTH `ω` and `ω + 1`,
yet `CodeCovers pairCode pairCode` holds trivially. In contrast, `PointedCodeCovers` separates
`(pairCode, 1)` from `(pairCode, 0)`. -/
theorem unpointed_vs_pointed_at_omega :
    (ω : O) < (ω : O) + 1 ∧
      IsDescriptivePattern pairCode (ω : O) ∧
      IsDescriptivePattern pairCode ((ω : O) + 1) ∧
      CodeCovers pairCode pairCode ∧
      ¬ PointedCodeCovers
        ⟨pairCode, pairCode_valid, ⟨1, by rw [pairCode_size]; decide⟩⟩
        ⟨pairCode, pairCode_valid, ⟨0, by rw [pairCode_size]; decide⟩⟩ := by
  refine ⟨lt_add_one ω, pairCode_describes_omega_and_succ.1,
    pairCode_describes_omega_and_succ.2, codeCovers_refl pairCode, ?_⟩
  intro hcov
  have hle := markedCoord_le_of_pointedCovers hcov
  change RnCarlson313.coord pairCode ⟨1, _⟩ ≤ RnCarlson313.coord pairCode ⟨0, _⟩ at hle
  rw [pairCode_coord_one, pairCode_coord_zero] at hle
  exact (lt_add_one (ω : O)).not_ge hle

/-! #### `R1Calculator` decidable checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmega1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmega2 : NONote := ⟨ONote.oadd nOne.val 1 nTwo.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSq1 : NONote := ⟨ONote.oadd nTwo.val 1 nOne.val, by decide⟩
private def nOmegaSq2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmega1.val, by decide⟩

theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmega1.val := by decide
theorem r1calc_omega_reaches_omega1 : intervalCheck nOmega nOmega1 = true := by decide
theorem r1calc_omega_not_reaches_omega2 : intervalCheck nOmega nOmega2 = false := by decide
theorem r1calc_omega1_endpoint : endpoint nOmega1.val = nOmega1.val := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSq2.val := by decide
theorem r1calc_omegaSq_reaches_omegaSq1 : intervalCheck nOmegaSq nOmegaSq1 = true := by decide
theorem r1calc_omegaSq_reaches_omegaSq2 : intervalCheck nOmegaSq nOmegaSq2 = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide

end R1CalculatorChecks

end SharpCounterexample

end LogicUnity.CrossRepo.RnWilken2018Independence

#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.isominimal_coord_le_of_cover
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.value_le_of_codeCovers
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.valueIs_le_of_codeCovers
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.valueIndex_le_of_codeCovers
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.markedCoord_le_of_pointedCovers
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.isominimal_top_isHardWall
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.isominimal_top_isHardWall_presents
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.isominimal_top_no_strict_exit
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.isominimal_top_isLh_root
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.exists_descriptivePattern_iff_lt_coreBound
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.minMarkedPattern_coord
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.minMarkedPattern_min_card
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.kappaPattern_valid
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.kappaPattern_value
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.kappaPattern_valueIndex
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.kappaPattern_min_card
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.not_codeCovers_kappaPattern_of_lt
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.not_codeCovers_kappaPattern_opow
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.bad_seq_of_descending_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.no_descending_canonicalAnswer_of_codeCovers_wqo
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.no_descending_svo_of_codeCovers_wqo
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.no_descending_coreBound_of_codeCovers_wqo_of_eq
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.not_pointedCodeCovers_minMarkedPattern_of_lt
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.bad_seq_pointed_of_descending_lt_coreBound
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.no_descending_coreBound_of_pointedCovers_wqo
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.pairCode_valid
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.pairCode_coord_zero
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.pairCode_coord_one
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.pairCode_value
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.minDescriptiveCard_omega
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.minDescriptiveCard_omega_succ
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.unpointed_vs_pointed_at_omega
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.r1calc_omega_endpoint
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.r1calc_omega_reaches_omega1
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.r1calc_omega_not_reaches_omega2
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.r1calc_omegaSq_endpoint
#print axioms LogicUnity.CrossRepo.RnWilken2018Independence.r1calc_omegaPowOmega_endpoint
