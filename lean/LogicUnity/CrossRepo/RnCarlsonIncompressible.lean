import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.RnSignedCore313
import R1Calculator.Correctness

/-!
# Carlson (2016) Incompressible Sets (Part I §6) and Local Incompressibility (Part II §2) in Pure `R₂`

Formalizes unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`, i.e. `ρ = 1`)
Timothy J. Carlson's theory of incompressible sets from
*Structural Properties of `R₂`, Part I* (arXiv:1603.02106, §6) and
local incompressibility from
*Structural Properties of `R₂`, Part II* (arXiv:1603.02107, §2):

1. **Part I §6 (Incompressible Sets):**
   - `kIndex` (Def 6.2) and its monotonicity, component characterization, `rows 1`-invariance,
     and hard-wall shift law `kIndex (lhVal α + 1 + y) = α + 1 + kIndex y`.
   - `IsCovering`, `IsIsoOn`, `IsIncompressibleCovering`, `IsIncompressible` (Def 6.3).
   - `lemma_6_1`: cofinal isomorphic copies inside `κ_δ` for infinite additively indecomposable `δ`.
   - `lemma_6_4_1` through `lemma_6_4_9`: all nine structural laws of Lemma 6.4 (for `ρ = 1`).
   - `lemma_6_5`: every finite set of ordinals has an incompressible covering.
   - `lemma_6_6` & `lemma_6_7`: realization of CNF-prefix-closed index sets by incompressible sets,
     and incompressible superset extension preserving the maximum index.

2. **Part II §2 (Local Incompressibility):**
   - `baseSet`, `fiber`, `IsLocallyIncompressible` (Def 2.1, modulo `κ_α` for infinite additively
     indecomposable `α < canonicalAnswer 2`).
   - RTSI corollaries for small intervals `[κ_α · q, κ_α · (q + 1))`.
   - `lemma_2_2_1`: fiberwise incompressible coverings assemble into a global covering.
   - `lemma_2_2_2`: locally incompressible superset extension inside `[μ₁, μ₂ + κ_γ)`.
   - `lemma_2_2_3`: `κ_γ`-lower-bound law `h μ + κ_γ ≤ h (μ + χ)` for coverings preserving `κ_α`-divisibility.
   - `lemma_2_3`: cofinal uniformization of bounded-cardinality families by a single incompressible
     fiber `R ⊆ κ_α`.

3. **Sub-`ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck` (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnCarlsonIncompressible

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 (canonicalAnswer canonicalRange)
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound FirstCondition CoveringCopy)
open LogicUnity.CrossRepo.RnSerialCalibration
  (HardWall rows_le rows2_rows1 rows_refl hardWall_zero shift_iff shift_row)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRecurrence
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (canonicalAnswer_two_add_indecomp)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of coreBound_rowOne_all)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: `kIndex`, Coverings, Isomorphisms, and `Σ₁`-Reflection Pullback -/

section KIndexAndCoverings

/-- Carlson (2016) Part I Def 6.2 (`ρ = 1`): the unique `α < canonicalAnswer 2` such that
`x ∈ CompI rows α` when `x < coreBound`, and `canonicalAnswer 2` when `coreBound ≤ x`.
Defined purely in terms of `lhVal` so it is presentation-independent. -/
noncomputable def kIndex (x : O) : O :=
  if ∃ α < canonicalAnswer 2, x ≤ lhVal α then
    sInf {α : O | α < canonicalAnswer 2 ∧ x ≤ lhVal α}
  else
    canonicalAnswer 2

theorem exists_le_lhVal_iff_lt_coreBound {x : O} :
    (∃ α < canonicalAnswer 2, x ≤ lhVal α) ↔ x < coreBound := by
  constructor
  · rintro ⟨α, hα, hx⟩
    exact hx.trans_lt (lhVal_lt_coreBound hα)
  · intro hx
    rw [← iSup_lhVal_eq_coreBound] at hx
    obtain ⟨⟨α, hα⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hx
    exact ⟨α, hα, hlt.le⟩

theorem kIndex_eq_canonicalAnswer_of_ge {x : O} (hx : coreBound ≤ x) :
    kIndex x = canonicalAnswer 2 := by
  have hne : ¬ ∃ α < canonicalAnswer 2, x ≤ lhVal α := by
    rw [exists_le_lhVal_iff_lt_coreBound]; exact not_lt.mpr hx
  simp [kIndex, hne]

theorem kIndex_spec_of_lt_coreBound {x : O} (hx : x < coreBound) :
    kIndex x < canonicalAnswer 2 ∧ x ≤ lhVal (kIndex x) := by
  have hex : ∃ α < canonicalAnswer 2, x ≤ lhVal α :=
    exists_le_lhVal_iff_lt_coreBound.mpr hx
  have hmem := Set.mem_setOf.mp (csInf_mem (s := {α : O | α < canonicalAnswer 2 ∧ x ≤ lhVal α}) hex)
  simpa only [kIndex, if_pos hex] using hmem

theorem kIndex_le_of_le_lhVal {x α : O} (hα : α < canonicalAnswer 2) (hx : x ≤ lhVal α) :
    kIndex x ≤ α := by
  have hex : ∃ β < canonicalAnswer 2, x ≤ lhVal β := ⟨α, hα, hx⟩
  simp only [kIndex, if_pos hex]
  exact csInf_le' (show α ∈ {β : O | β < canonicalAnswer 2 ∧ x ≤ lhVal β} from ⟨hα, hx⟩)

theorem kIndex_le_canonicalAnswer (x : O) : kIndex x ≤ canonicalAnswer 2 := by
  by_cases hx : x < coreBound
  · exact (kIndex_spec_of_lt_coreBound hx).1.le
  · rw [kIndex_eq_canonicalAnswer_of_ge (not_lt.mp hx)]

theorem kIndex_lt_canonicalAnswer_iff {x : O} :
    kIndex x < canonicalAnswer 2 ↔ x < coreBound := by
  constructor
  · intro h
    by_contra hge
    rw [kIndex_eq_canonicalAnswer_of_ge (not_lt.mp hge)] at h
    exact lt_irrefl _ h
  · intro hx
    exact (kIndex_spec_of_lt_coreBound hx).1

theorem kIndex_mono {x y : O} (hxy : x ≤ y) : kIndex x ≤ kIndex y := by
  by_cases hy : y < coreBound
  · obtain ⟨hα, hyle⟩ := kIndex_spec_of_lt_coreBound hy
    exact kIndex_le_of_le_lhVal hα (hxy.trans hyle)
  · rw [kIndex_eq_canonicalAnswer_of_ge (not_lt.mp hy)]
    exact kIndex_le_canonicalAnswer x

theorem kIndex_eq_iff_mem_compI {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x α : O} (hα : α < canonicalAnswer 2) :
    kIndex x = α ↔ x ∈ CompI rows α := by
  constructor
  · intro h
    have hxlt : x < coreBound := kIndex_lt_canonicalAnswer_iff.mp (h.symm ▸ hα)
    obtain ⟨β, hβ, hκβ, hβlh⟩ := exists_kappaIndex_component_of_lt_coreBound hR hxlt
    have hkβ : kIndex x = β := by
      refine le_antisymm (kIndex_le_of_le_lhVal hβ hβlh) ?_
      by_contra hlt
      have hlt' : kIndex x < β := not_le.mp hlt
      have h1 : lhVal (kIndex x) < kappaVal rows β := lhVal_lt_kappaVal_of_lt hR hlt' hβ
      have h2 : x ≤ lhVal (kIndex x) := (kIndex_spec_of_lt_coreBound hxlt).2
      exact not_lt.mpr hκβ (h2.trans_lt h1)
    rw [← h, hkβ]
    exact ⟨hκβ, hβlh⟩
  · rintro ⟨hκ, hlh⟩
    refine le_antisymm (kIndex_le_of_le_lhVal hα hlh) ?_
    by_contra hlt
    have hlt' : kIndex x < α := not_le.mp hlt
    have hxlt : x < coreBound := hlh.trans_lt (lhVal_lt_coreBound hα)
    have h1 : lhVal (kIndex x) < kappaVal rows α := lhVal_lt_kappaVal_of_lt hR hlt' hα
    have h2 : x ≤ lhVal (kIndex x) := (kIndex_spec_of_lt_coreBound hxlt).2
    exact not_lt.mpr hκ (h2.trans_lt h1)

theorem kappaVal_le_of_kIndex_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x α : O} (hα : α < canonicalAnswer 2) (h : kIndex x = α) :
    kappaVal rows α ≤ x :=
  ((kIndex_eq_iff_mem_compI hR hα).mp h).1

theorem le_lhVal_of_kIndex_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x α : O} (hα : α < canonicalAnswer 2) (h : kIndex x = α) :
    x ≤ lhVal α :=
  ((kIndex_eq_iff_mem_compI hR hα).mp h).2

theorem kappaVal_le_of_le_kIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x α : O} (hα : α < canonicalAnswer 2) (h : α ≤ kIndex x) :
    kappaVal rows α ≤ x := by
  by_cases hx : x < coreBound
  · have hβ : kIndex x < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hx
    have h1 : kappaVal rows α ≤ kappaVal rows (kIndex x) := by
      rcases h.lt_or_eq with hlt | rfl
      · exact (kappaVal_strictMono hR hlt hβ).le
      · exact le_rfl
    exact h1.trans (kappaVal_le_of_kIndex_eq hR hβ rfl)
  · exact (kappaVal_lt_coreBound hR hα).le.trans (not_lt.mp hx)

theorem lt_kappaVal_iff_kIndex_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x α : O} (hα : α < canonicalAnswer 2) :
    x < kappaVal rows α ↔ kIndex x < α := by
  constructor
  · intro hx
    by_contra hge
    exact not_lt.mpr (kappaVal_le_of_le_kIndex hR hα (not_lt.mp hge)) hx
  · intro hlt
    have hβ : kIndex x < canonicalAnswer 2 := hlt.trans hα
    exact (le_lhVal_of_kIndex_eq hR hβ rfl).trans_lt (lhVal_lt_kappaVal_of_lt hR hlt hα)

theorem kIndex_kappaVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) :
    kIndex (kappaVal rows α) = α :=
  (kIndex_eq_iff_mem_compI hR hα).mpr ⟨le_rfl, kappaVal_le_lhVal hR hα⟩

theorem kIndex_lhVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) :
    kIndex (lhVal α) = α :=
  (kIndex_eq_iff_mem_compI hR hα).mpr ⟨kappaVal_le_lhVal hR hα, le_rfl⟩

theorem kIndex_zero : kIndex 0 = 0 :=
  le_antisymm (kIndex_le_of_le_lhVal zero_lt_canonicalAnswer_two (by rw [lhVal_zero])) bot_le

theorem kIndex_eq_zero_iff {x : O} : kIndex x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hxlt : x < coreBound := kIndex_lt_canonicalAnswer_iff.mp (h ▸ zero_lt_canonicalAnswer_two)
    have hle : x ≤ lhVal 0 := h ▸ (kIndex_spec_of_lt_coreBound hxlt).2
    rw [lhVal_zero] at hle
    exact le_antisymm hle bot_le
  · rintro rfl; exact kIndex_zero

theorem kIndex_eq_of_rowOne {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x y : O} (h1 : rows 1 x y) : kIndex x = kIndex y := by
  by_cases hx : x < coreBound
  · have hα : kIndex x < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hx
    have hmem : x ∈ CompI rows (kIndex x) := (kIndex_eq_iff_mem_compI hR hα).mp rfl
    have hspec := kappaVal_spec hR hα
    have hκx : rows 1 (kappaVal rows (kIndex x)) x :=
      (component_mem_iff (laws hR) hspec.2.1 x).mpr hmem
    have hκy : rows 1 (kappaVal rows (kIndex x)) y := (laws hR).trans hκx h1
    have hymem : y ∈ CompI rows (kIndex x) :=
      (component_mem_iff (laws hR) hspec.2.1 y).mp hκy
    exact ((kIndex_eq_iff_mem_compI hR hα).mpr hymem).symm
  · have hy : coreBound ≤ y := (not_lt.mp hx).trans ((laws hR).le h1)
    rw [kIndex_eq_canonicalAnswer_of_ge (not_lt.mp hx), kIndex_eq_canonicalAnswer_of_ge hy]

theorem lhVal_add_one_add_kappaVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α ξ : O} (hα : α < canonicalAnswer 2) (hξ : ξ < canonicalAnswer 2) :
    kappaVal rows (α + 1 + ξ) = lhVal α + 1 + kappaVal rows ξ := by
  have h1 : (1 : O) < canonicalAnswer 2 := by
    have := nat_lt_canonicalAnswer_two 1; simpa using this
  have hα1 : α + 1 < canonicalAnswer 2 := by
    calc α + 1 < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 h1
      _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα
  rcases eq_or_lt_of_le (show (0 : O) ≤ ξ from bot_le) with rfl | hξpos
  · rw [add_zero, kappaVal_zero hR, add_zero, kappaVal_succ hR hα1]
  · rw [kappaVal_add hR hα1 hξ hξpos, lhVal_add hα h1, lhVal_one]

theorem lhVal_add_one_add_lhVal {α ξ : O} (hα : α < canonicalAnswer 2) (hξ : ξ < canonicalAnswer 2) :
    lhVal (α + 1 + ξ) = lhVal α + 1 + lhVal ξ := by
  have h1 : (1 : O) < canonicalAnswer 2 := by
    have := nat_lt_canonicalAnswer_two 1; simpa using this
  have hα1 : α + 1 < canonicalAnswer 2 := by
    calc α + 1 < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 h1
      _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα
  rw [lhVal_add hα1 hξ, lhVal_add hα h1, lhVal_one]

/-- Carlson's Claim for Part 7 of Lemma 6.4 (`ρ = 1`): shifting past `lhVal α + 1` adds
`α + 1` to `kIndex` for ALL ordinals `y`. -/
theorem kIndex_lhVal_add_one_add {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) (y : O) :
    kIndex (lhVal α + 1 + y) = α + 1 + kIndex y := by
  have h1 : (1 : O) < canonicalAnswer 2 := by
    have := nat_lt_canonicalAnswer_two 1; simpa using this
  have hα1 : α + 1 < canonicalAnswer 2 := by
    calc α + 1 < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 h1
      _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα
  by_cases hy : y < coreBound
  · have hξ : kIndex y < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hy
    have hsum : α + 1 + kIndex y < canonicalAnswer 2 := by
      calc α + 1 + kIndex y < α + 1 + canonicalAnswer 2 := (add_lt_add_iff_left (α + 1)).2 hξ
        _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα1
    have hmem : y ∈ CompI rows (kIndex y) := (kIndex_eq_iff_mem_compI hR hξ).mp rfl
    rw [kIndex_eq_iff_mem_compI hR hsum]
    simp only [CompI, Set.mem_Icc, lhVal_add_one_add_kappaVal hR hα hξ,
      lhVal_add_one_add_lhVal hα hξ]
    exact ⟨(add_le_add_iff_left _).2 hmem.1, (add_le_add_iff_left _).2 hmem.2⟩
  · have hyge : coreBound ≤ y := not_lt.mp hy
    have hge : coreBound ≤ lhVal α + 1 + y := hyge.trans le_add_self
    rw [kIndex_eq_canonicalAnswer_of_ge hge, kIndex_eq_canonicalAnswer_of_ge hyge,
      canonicalAnswer_two_add_indecomp hα1]

/-- A pure-`R₂` covering of a finite set of ordinals `X` (strictly order-preserving,
preserving `rows 1` and `rows 2`). -/
def IsCovering (rows : Rows) (X : Finset O) (h : O → O) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x < y → h x < h y) ∧
  (∀ x ∈ X, ∀ y ∈ X, rows 1 x y → rows 1 (h x) (h y)) ∧
  (∀ x ∈ X, ∀ y ∈ X, rows 2 x y → rows 2 (h x) (h y))

/-- A pure-`R₂` isomorphism on a finite set of ordinals `X` (strictly order-preserving,
preserving and reflecting `rows 1` and `rows 2`). -/
def IsIsoOn (rows : Rows) (X : Finset O) (h : O → O) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x < y → h x < h y) ∧
  (∀ x ∈ X, ∀ y ∈ X, rows 1 x y ↔ rows 1 (h x) (h y)) ∧
  (∀ x ∈ X, ∀ y ∈ X, rows 2 x y ↔ rows 2 (h x) (h y))

theorem isCovering_id (rows : Rows) (X : Finset O) : IsCovering rows X id :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem IsIsoOn.toCovering {rows : Rows} {X : Finset O} {h : O → O} (hh : IsIsoOn rows X h) :
    IsCovering rows X h :=
  ⟨hh.1, fun x hx y hy => (hh.2.1 x hx y hy).mp, fun x hx y hy => (hh.2.2 x hx y hy).mp⟩

theorem IsCovering.mono_set {rows : Rows} {X Y : Finset O} {h : O → O}
    (hh : IsCovering rows Y h) (hXY : X ⊆ Y) : IsCovering rows X h :=
  ⟨fun x hx y hy => hh.1 x (hXY hx) y (hXY hy),
   fun x hx y hy => hh.2.1 x (hXY hx) y (hXY hy),
   fun x hx y hy => hh.2.2 x (hXY hx) y (hXY hy)⟩

theorem IsCovering.comp {rows : Rows} {X : Finset O} {h g : O → O}
    (hh : IsCovering rows X h) (hg : IsCovering rows (X.image h) g) :
    IsCovering rows X (g ∘ h) :=
  ⟨fun x hx y hy hxy => hg.1 _ (Finset.mem_image_of_mem h hx) _ (Finset.mem_image_of_mem h hy)
     (hh.1 x hx y hy hxy),
   fun x hx y hy h1 => hg.2.1 _ (Finset.mem_image_of_mem h hx) _ (Finset.mem_image_of_mem h hy)
     (hh.2.1 x hx y hy h1),
   fun x hx y hy h2 => hg.2.2 _ (Finset.mem_image_of_mem h hx) _ (Finset.mem_image_of_mem h hy)
     (hh.2.2 x hx y hy h2)⟩

theorem IsCovering.congr {rows : Rows} {X : Finset O} {h g : O → O}
    (hh : IsCovering rows X h) (heq : ∀ x ∈ X, h x = g x) :
    IsCovering rows X g :=
  ⟨fun x hx y hy hxy => by rw [← heq x hx, ← heq y hy]; exact hh.1 x hx y hy hxy,
   fun x hx y hy h1 => by rw [← heq x hx, ← heq y hy]; exact hh.2.1 x hx y hy h1,
   fun x hx y hy h2 => by rw [← heq x hx, ← heq y hy]; exact hh.2.2 x hx y hy h2⟩

theorem IsCovering.injOn {rows : Rows} {X : Finset O} {h : O → O} (hh : IsCovering rows X h) :
    Set.InjOn h X := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (ne_of_lt (hh.1 x hx y hy hlt))
  · rfl
  · exact absurd hxy (ne_of_gt (hh.1 y hy x hx hgt))

theorem IsCovering.le_iff {rows : Rows} {X : Finset O} {h : O → O} (hh : IsCovering rows X h)
    {x y : O} (hx : x ∈ X) (hy : y ∈ X) : h x ≤ h y ↔ x ≤ y := by
  constructor
  · intro hle
    by_contra hgt
    exact not_lt.mpr hle (hh.1 y hy x hx (not_le.mp hgt))
  · intro hle
    rcases hle.lt_or_eq with hlt | rfl
    · exact (hh.1 x hx y hy hlt).le
    · exact le_rfl

theorem IsCovering.max'_image {rows : Rows} {X : Finset O} {h : O → O}
    (hh : IsCovering rows X h) (hX : X.Nonempty) :
    (X.image h).max' (hX.image h) = h (X.max' hX) := by
  refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem h (Finset.max'_mem X hX)))
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (hh.le_iff hx (Finset.max'_mem X hX)).mpr (Finset.le_max' X x hx)

/-- Carlson (2016) Part I Def 6.3 (`ρ = 1`): `h` is an incompressible covering of `X` if
`h` is a covering of `X` minimizing `kIndex (h x)` pointwise over all coverings of `X`. -/
def IsIncompressibleCovering (rows : Rows) (X : Finset O) (h : O → O) : Prop :=
  IsCovering rows X h ∧
    ∀ h', IsCovering rows X h' → ∀ x ∈ X, kIndex (h x) ≤ kIndex (h' x)

/-- Carlson (2016) Part I Def 6.3 (`ρ = 1`): `X` is incompressible if `id` is an
incompressible covering of `X`. -/
def IsIncompressible (rows : Rows) (X : Finset O) : Prop :=
  IsIncompressibleCovering rows X id

theorem IsIncompressibleCovering.congr {rows : Rows} {X : Finset O} {h g : O → O}
    (hh : IsIncompressibleCovering rows X h) (heq : ∀ x ∈ X, h x = g x) :
    IsIncompressibleCovering rows X g :=
  ⟨hh.1.congr heq, fun h' hh' x hx => by rw [← heq x hx]; exact hh.2 h' hh' x hx⟩

theorem IsIncompressibleCovering.range_incompressible {rows : Rows} {X : Finset O} {h : O → O}
    (hh : IsIncompressibleCovering rows X h) :
    IsIncompressible rows (X.image h) := by
  refine ⟨isCovering_id rows _, fun g hg y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact hh.2 (g ∘ h) (hh.1.comp hg) x hx

/-- `Σ₁`-reflection pullback from `rows 1 a b` (`RnSignedCovering313.forward`):
any finite set `Z ⊆ b` admits a covering into `a` fixing `Z ∩ a` (hence pointwise `≤ id`). -/
theorem covering_lt_of_rowOne {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : O} (h1 : rows 1 a b) {Z : Finset O} (hZ : ∀ z ∈ Z, z < b) :
    ∃ f : O → O, IsCovering rows Z f ∧ (∀ z ∈ Z, f z < a) ∧ (∀ z ∈ Z, f z ≤ z) := by
  have hfc : FirstCondition (rows 1) (rows 2) a b := ((RnSignedCovering313.forward hR a b).1 h1).2
  obtain ⟨f, hlo, hfix, hlt, hr1, hr2⟩ := hfc Z hZ
  refine ⟨f, ⟨hlt, hr1, hr2⟩, hlo, fun z hz => ?_⟩
  rcases lt_or_ge z a with hza | haz
  · rw [hfix z hz hza]
  · exact (hlo z hz).le.trans haz

/-- Every finite set `X` has a covering into `coreBound` with `f ≤ id`. -/
theorem covering_into_coreBound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (X : Finset O) :
    ∃ f : O → O, IsCovering rows X f ∧ (∀ x ∈ X, f x < coreBound) ∧ (∀ x ∈ X, f x ≤ x) := by
  by_cases hX : X.Nonempty
  · set b := max coreBound (X.max' hX + 1)
    have h1 : rows 1 coreBound b := coreBound_rowOne_all hR (le_max_left _ _)
    have hXb : ∀ x ∈ X, x < b := fun x hx =>
      (Finset.le_max' X x hx).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
    exact covering_lt_of_rowOne hR h1 hXb
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨id, isCovering_id rows ∅, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Carlson's Claim 1 (proof of Lemma 6.4): if `h` is a covering of `X` whose max lands in
`CompI rows α` strictly below `lhVal α`, then there is a covering `h'` of `X` with `h' ≤ h`
and `h'[X] ⊆ kappaVal rows α`. -/
theorem covering_lt_kappaVal_of_lt_lhVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} {h : O → O} (hh : IsCovering rows X h)
    {α : O} (hα : α < canonicalAnswer 2) (hlt : ∀ x ∈ X, h x < lhVal α) :
    ∃ h' : O → O, IsCovering rows X h' ∧
      (∀ x ∈ X, h' x < kappaVal rows α) ∧ (∀ x ∈ X, h' x ≤ h x) := by
  have h1 : rows 1 (kappaVal rows α) (lhVal α) := (kappaVal_spec hR hα).2.1.1
  have hZ : ∀ z ∈ X.image h, z < lhVal α := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hlt x hx
  obtain ⟨f, hf, hflo, hfle⟩ := covering_lt_of_rowOne hR h1 hZ
  exact ⟨f ∘ h, hh.comp hf,
    fun x hx => hflo (h x) (Finset.mem_image_of_mem h hx),
    fun x hx => hfle (h x) (Finset.mem_image_of_mem h hx)⟩

/-- Every element in the image of an incompressible covering lies strictly below `coreBound`. -/
theorem incompressibleCovering_lt_coreBound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} {h : O → O} (hh : IsIncompressibleCovering rows X h)
    {x : O} (hx : x ∈ X) : h x < coreBound := by
  obtain ⟨f, hf, hflt, _⟩ := covering_into_coreBound hR X
  have hle : kIndex (h x) ≤ kIndex (f x) := hh.2 f hf x hx
  exact kIndex_lt_canonicalAnswer_iff.mp (hle.trans_lt (kIndex_lt_canonicalAnswer_iff.mpr (hflt x hx)))

/-- Carlson's Claim 2 (proof of Lemma 6.4, `ρ = 1`): if `h` is an incompressible covering of
nonempty `X` and `β = X.max' hX`, then `h β = lhVal (kIndex (h β))` and `h β ≤ h' β` for
every covering `h'` of `X`. -/
theorem incompressibleCovering_max_eq_lhVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} (hX : X.Nonempty) {h : O → O} (hh : IsIncompressibleCovering rows X h) :
    let β := X.max' hX
    kIndex (h β) < canonicalAnswer 2 ∧
    h β = lhVal (kIndex (h β)) ∧
    ∀ h', IsCovering rows X h' → h β ≤ h' β := by
  intro β
  have hβ : β ∈ X := Finset.max'_mem X hX
  have hβlt : h β < coreBound := incompressibleCovering_lt_coreBound hR hh hβ
  have hα : kIndex (h β) < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hβlt
  have hle_lh : h β ≤ lhVal (kIndex (h β)) := le_lhVal_of_kIndex_eq hR hα rfl
  have heq : h β = lhVal (kIndex (h β)) := by
    refine le_antisymm hle_lh ?_
    by_contra hlt
    have hlt' : h β < lhVal (kIndex (h β)) := not_le.mp hlt
    have hall : ∀ x ∈ X, h x < lhVal (kIndex (h β)) := fun x hx =>
      ((hh.1.le_iff hx hβ).mpr (Finset.le_max' X x hx)).trans_lt hlt'
    obtain ⟨h', hh', h'lt, _⟩ := covering_lt_kappaVal_of_lt_lhVal hR hh.1 hα hall
    have hklt : kIndex (h' β) < kIndex (h β) :=
      (lt_kappaVal_iff_kIndex_lt hR hα).mp (h'lt β hβ)
    exact not_lt.mpr (hh.2 h' hh' β hβ) hklt
  refine ⟨hα, heq, fun h' hh' => ?_⟩
  have hkle : kIndex (h β) ≤ kIndex (h' β) := hh.2 h' hh' β hβ
  rcases hkle.lt_or_eq with hklt | hkeq
  · rw [heq]
    by_cases h'lt : h' β < coreBound
    · have hγ : kIndex (h' β) < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr h'lt
      exact (lhVal_lt_kappaVal_of_lt hR hklt hγ).le.trans (kappaVal_le_of_kIndex_eq hR hγ rfl)
    · exact (lhVal_lt_coreBound hα).le.trans (not_lt.mp h'lt)
  · rw [heq]
    by_contra hlt
    have hlt' : h' β < lhVal (kIndex (h β)) := not_le.mp hlt
    have hall : ∀ x ∈ X, h' x < lhVal (kIndex (h β)) := fun x hx =>
      ((hh'.le_iff hx hβ).mpr (Finset.le_max' X x hx)).trans_lt hlt'
    obtain ⟨h'', hh'', h''lt, _⟩ := covering_lt_kappaVal_of_lt_lhVal hR hh' hα hall
    have hklt : kIndex (h'' β) < kIndex (h β) :=
      (lt_kappaVal_iff_kIndex_lt hR hα).mp (h''lt β hβ)
    exact not_lt.mpr (hh.2 h'' hh'' β hβ) hklt

end KIndexAndCoverings

/-! ### Section 2: Carlson (2016) Part I §6 — Incompressible Sets (Lemmas 6.1, 6.4–6.7) -/

section CarlsonPartISection6

/-- Helper: `lhVal α` is a hard wall for every `α < canonicalAnswer 2`. -/
theorem hardWall_lhVal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) : HardWall rows (lhVal α) :=
  canonical_hardWall hR ⟨lhVal α, lhVal_mem hα⟩

/-- Helper: shifting by `lhVal α + 1` is an exact `{≤, rows 1, rows 2}`-isomorphism on all of `O`. -/
theorem shift_lhVal_add_one_iso {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) (X : Finset O) :
    IsIsoOn rows X (fun x => lhVal α + 1 + x) := by
  have h1 : (1 : O) < canonicalAnswer 2 := by
    have := nat_lt_canonicalAnswer_two 1; simpa using this
  have hα1 : α + 1 < canonicalAnswer 2 := by
    calc α + 1 < α + canonicalAnswer 2 := (add_lt_add_iff_left α).2 h1
      _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hα
  have hW : HardWall rows (lhVal (α + 1)) := hardWall_lhVal hR hα1
  have hEq : lhVal (α + 1) = lhVal α + 1 := by rw [lhVal_add hα h1, lhVal_one]
  rw [hEq] at hW
  refine ⟨fun x _ y _ hxy => (add_lt_add_iff_left _).2 hxy, fun x _ y _ => ?_, fun x _ y _ => ?_⟩
  · constructor
    · intro h1xy
      exact (shift_iff hR hW y x ((laws hR).le h1xy)).1.2 h1xy
    · intro h1xy
      have hxy : x ≤ y := (add_le_add_iff_left _).1 ((laws hR).le h1xy)
      exact (shift_iff hR hW y x hxy).1.1 h1xy
  · constructor
    · intro h2xy
      have hxy : x ≤ y := (laws hR).le (rows2_rows1 hR h2xy)
      exact (shift_iff hR hW y x hxy).2.2 h2xy
    · intro h2xy
      have hxy : x ≤ y := (add_le_add_iff_left _).1 ((laws hR).le (rows2_rows1 hR h2xy))
      exact (shift_iff hR hW y x hxy).2.1 h2xy

/-- **Carlson (2016) Part I Lemma 6.1 (`ρ = 1`):**
For every infinite additively indecomposable `δ < canonicalAnswer 2` and every finite subset
`Y ⊆ κ_δ`, there are cofinally many subsets of `κ_δ` isomorphic to `Y`. -/
theorem lemma_6_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {δ : O} (h1δ : 1 < δ) (hδ : δ < canonicalAnswer 2) (hInd : AddIndecomp δ)
    (Y : Finset O) (hY : ∀ y ∈ Y, y < kappaVal rows δ) (ξ : O) (hξ : ξ < kappaVal rows δ) :
    ∃ h : O → O, IsIsoOn rows Y h ∧ ∀ y ∈ Y, ξ < h y ∧ h y < kappaVal rows δ := by
  obtain ⟨β, hβ⟩ := addIndecomp_iff_exists_opow.mp hInd
  have hβpos : 0 < β := by
    by_contra h0
    have h0' : β = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [h0', opow_zero] at hβ
    exact not_lt.mpr (le_of_eq hβ) h1δ
  have hlimδ : IsSuccLimit δ := hβ ▸ isSuccLimit_omega0_opow hβpos
  have hκlim : kappaVal rows δ = ⨆ γ : Set.Iio δ, kappaVal rows γ.1 :=
    kappaVal_limit hR hlimδ hδ
  set b := max ξ (if hne : Y.Nonempty then Y.max' hne else 0)
  have hb : b < kappaVal rows δ := by
    refine max_lt hξ ?_
    split_ifs with hne
    · exact hY _ (Finset.max'_mem Y hne)
    · rw [← kappaVal_zero hR]
      exact kappaVal_strictMono hR (zero_lt_one.trans h1δ) hδ
  rw [hκlim] at hb
  obtain ⟨⟨γ₀, hγ₀δ⟩, hbγ₀⟩ := Ordinal.lt_iSup_iff.mp hb
  set γ := max γ₀ 1
  have hγpos : 0 < γ := zero_lt_one.trans_le (le_max_right _ _)
  have hγδ : γ < δ := max_lt hγ₀δ h1δ
  have hγ_lt_c : γ < canonicalAnswer 2 := hγδ.trans hδ
  have hγ1δ : γ + 1 < δ := addIndecomp_add_lt hInd hγδ h1δ
  have hγ1_lt_c : γ + 1 < canonicalAnswer 2 := hγ1δ.trans hδ
  have hsumδ : γ + 1 + γ < δ := addIndecomp_add_lt hInd hγ1δ hγδ
  have hsum_lt_c : γ + 1 + γ < canonicalAnswer 2 := hsumδ.trans hδ
  have hκγ₀_le : kappaVal rows γ₀ ≤ kappaVal rows γ := by
    rcases (le_max_left γ₀ 1).lt_or_eq with hlt | heq
    · exact (kappaVal_strictMono hR hlt hγ_lt_c).le
    · rw [heq]
  have hbγ : b < kappaVal rows γ := hbγ₀.trans_le hκγ₀_le
  refine ⟨fun y => lhVal γ + 1 + y, shift_lhVal_add_one_iso hR hγ_lt_c Y, fun y hy => ?_⟩
  have hne : Y.Nonempty := ⟨y, hy⟩
  have hy_lt : y < kappaVal rows γ := by
    have : y ≤ b := (Finset.le_max' Y y hy).trans (by simp [b, hne])
    exact this.trans_lt hbγ
  have hξ_lt : ξ < kappaVal rows γ := (le_max_left _ _).trans_lt hbγ
  constructor
  · calc ξ < kappaVal rows γ := hξ_lt
      _ ≤ lhVal γ := kappaVal_le_lhVal hR hγ_lt_c
      _ < lhVal γ + 1 := lt_add_one _
      _ ≤ lhVal γ + 1 + y := le_self_add
  · calc lhVal γ + 1 + y < lhVal γ + 1 + kappaVal rows γ := (add_lt_add_iff_left _).2 hy_lt
      _ = kappaVal rows (γ + 1 + γ) := (lhVal_add_one_add_kappaVal hR hγ_lt_c hγ_lt_c).symm
      _ < kappaVal rows δ := kappaVal_strictMono hR hsumδ hδ

/-- **Carlson (2016) Part I Lemma 6.4(1):** Any finite union of incompressible sets is incompressible. -/
theorem lemma_6_4_1 {rows : Rows} {X Y : Finset O}
    (hX : IsIncompressible rows X) (hY : IsIncompressible rows Y) :
    IsIncompressible rows (X ∪ Y) := by
  refine ⟨isCovering_id rows _, fun h hh z hz => ?_⟩
  rcases Finset.mem_union.mp hz with hzX | hzY
  · exact hX.2 h (hh.mono_set Finset.subset_union_left) z hzX
  · exact hY.2 h (hh.mono_set Finset.subset_union_right) z hzY

/-- **Carlson (2016) Part I Lemma 6.4(2):** Any two incompressible coverings of `X` assign the
same `kIndex` to every element of `X`. -/
theorem lemma_6_4_2 {rows : Rows} {X : Finset O} {h h' : O → O}
    (hh : IsIncompressibleCovering rows X h) (hh' : IsIncompressibleCovering rows X h') :
    ∀ x ∈ X, kIndex (h x) = kIndex (h' x) :=
  fun x hx => le_antisymm (hh.2 h' hh'.1 x hx) (hh'.2 h hh.1 x hx)

/-- **Carlson (2016) Part I Lemma 6.4(3):** If `X` is incompressible and meets `CompI rows α`,
then `insert (kappaVal rows α) X` is incompressible. -/
theorem lemma_6_4_3 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} (hX : IsIncompressible rows X)
    {α : O} (hα : α < canonicalAnswer 2) {x₀ : O} (hx₀ : x₀ ∈ X) (hmem : x₀ ∈ CompI rows α) :
    IsIncompressible rows (insert (kappaVal rows α) X) := by
  refine ⟨isCovering_id rows _, fun h hh z hz => ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hzX
  · have h1 : rows 1 (kappaVal rows α) x₀ :=
      (component_mem_iff (laws hR) (kappaVal_spec hR hα).2.1 x₀).mpr hmem
    have h1' : rows 1 (h (kappaVal rows α)) (h x₀) :=
      hh.2.1 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hx₀) h1
    have hkeq : kIndex (h (kappaVal rows α)) = kIndex (h x₀) := kIndex_eq_of_rowOne hR h1'
    have hle : kIndex x₀ ≤ kIndex (h x₀) :=
      hX.2 h (hh.mono_set (Finset.subset_insert _ _)) x₀ hx₀
    dsimp only [id]
    rw [kIndex_kappaVal hR hα, hkeq]
    rwa [(kIndex_eq_iff_mem_compI hR hα).mpr hmem] at hle
  · exact hX.2 h (hh.mono_set (Finset.subset_insert _ _)) z hzX

/-- **Carlson (2016) Part I Lemma 6.4(4):** If `X` is incompressible, contains `κ_α` whenever
it meets `CompI rows α`, and `kIndex[Y] ⊆ kIndex[X]`, then `X ∪ Y` is incompressible. -/
theorem lemma_6_4_4 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y : Finset O} (hX : IsIncompressible rows X)
    (hκ : ∀ α < canonicalAnswer 2, (∃ x ∈ X, x ∈ CompI rows α) → kappaVal rows α ∈ X)
    (hsub : ∀ y ∈ Y, ∃ x ∈ X, kIndex y = kIndex x) :
    IsIncompressible rows (X ∪ Y) := by
  refine ⟨isCovering_id rows _, fun h hh z hz => ?_⟩
  rcases Finset.mem_union.mp hz with hzX | hzY
  · exact hX.2 h (hh.mono_set Finset.subset_union_left) z hzX
  · obtain ⟨x, hxX, hkyx⟩ := hsub z hzY
    have hxlt : x < coreBound := incompressibleCovering_lt_coreBound hR hX hxX
    have hα : kIndex x < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hxlt
    have hxmem : x ∈ CompI rows (kIndex x) := (kIndex_eq_iff_mem_compI hR hα).mp rfl
    have hκX : kappaVal rows (kIndex x) ∈ X := hκ (kIndex x) hα ⟨x, hxX, hxmem⟩
    have hzmem : z ∈ CompI rows (kIndex x) := (kIndex_eq_iff_mem_compI hR hα).mp hkyx
    have h1 : rows 1 (kappaVal rows (kIndex x)) z :=
      (component_mem_iff (laws hR) (kappaVal_spec hR hα).2.1 z).mpr hzmem
    have h1' : rows 1 (h (kappaVal rows (kIndex x))) (h z) :=
      hh.2.1 _ (Finset.mem_union_left Y hκX) _ (Finset.mem_union_right X hzY) h1
    dsimp only [id]
    rw [hkyx, ← kIndex_kappaVal hR hα, ← kIndex_eq_of_rowOne hR h1']
    exact hX.2 h (hh.mono_set Finset.subset_union_left) (kappaVal rows (kIndex x)) hκX

/-- **Carlson (2016) Part I Lemma 6.4(5):** If `X` is nonempty and `rows 1 (min X) (max X)`,
then a covering `h` of `X` is incompressible iff `h[X]` lies in `CompI rows α` for the least `α`
such that some covering of `X` lands in `CompI rows α`. -/
theorem lemma_6_4_5 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} (hX : X.Nonempty)
    (h1mm : rows 1 (X.min' hX) (X.max' hX)) {h : O → O} (hh : IsCovering rows X h) :
    IsIncompressibleCovering rows X h ↔
      ∃ α < canonicalAnswer 2, (∀ x ∈ X, h x ∈ CompI rows α) ∧
        ∀ β < α, ¬ ∃ h', IsCovering rows X h' ∧ ∀ x ∈ X, h' x ∈ CompI rows β := by
  have hconst : ∀ (g : O → O), IsCovering rows X g →
      ∀ x ∈ X, kIndex (g x) = kIndex (g (X.min' hX)) := by
    intro g hg x hx
    have h1x : rows 1 (X.min' hX) x :=
      (laws hR).between h1mm (Finset.min'_le X x hx) (Finset.le_max' X x hx)
    exact (kIndex_eq_of_rowOne hR (hg.2.1 _ (Finset.min'_mem X hX) _ hx h1x)).symm
  constructor
  · intro hinc
    set α := kIndex (h (X.min' hX))
    have hα : α < canonicalAnswer 2 :=
      kIndex_lt_canonicalAnswer_iff.mpr (incompressibleCovering_lt_coreBound hR hinc (Finset.min'_mem X hX))
    refine ⟨α, hα, fun x hx => (kIndex_eq_iff_mem_compI hR hα).mp (hconst h hh x hx), ?_⟩
    rintro β hβα ⟨h', hh', h'mem⟩
    have hle : α ≤ kIndex (h' (X.min' hX)) := hinc.2 h' hh' (X.min' hX) (Finset.min'_mem X hX)
    have heq : kIndex (h' (X.min' hX)) = β :=
      (kIndex_eq_iff_mem_compI hR (hβα.trans hα)).mpr (h'mem _ (Finset.min'_mem X hX))
    exact not_lt.mpr (heq ▸ hle) hβα
  · rintro ⟨α, hα, hmem, hmin⟩
    refine ⟨hh, fun h' hh' x hx => ?_⟩
    rw [(kIndex_eq_iff_mem_compI hR hα).mpr (hmem x hx)]
    by_contra hlt
    have hβ : kIndex (h' x) < α := not_le.mp hlt
    refine hmin (kIndex (h' x)) hβ ⟨h', hh', fun y hy => ?_⟩
    rw [← kIndex_eq_iff_mem_compI hR (hβ.trans hα)]
    rw [hconst h' hh' y hy, hconst h' hh' x hx]

/-- **Carlson (2016) Part I Lemma 6.4(7) (`ρ = 1`):**
For nonempty finite sets `X < Y` with `X ≰₁ Y`, a covering `h` of `X ∪ Y` is incompressible iff
`h` is an incompressible covering of `X` and `y ↦ h y - (h (max X) + 1)` is an incompressible
covering of `Y`. -/
theorem lemma_6_4_7 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y : Finset O} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hlt : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hno1 : ∀ x ∈ X, ∀ y ∈ Y, ¬ rows 1 x y)
    {h : O → O} (hh : IsCovering rows (X ∪ Y) h) :
    IsIncompressibleCovering rows (X ∪ Y) h ↔
      IsIncompressibleCovering rows X h ∧
      ∃ g : O → O, IsIncompressibleCovering rows Y g ∧
        ∀ y ∈ Y, h y = h (X.max' hX) + 1 + g y := by
  have hno2 : ∀ x ∈ X, ∀ y ∈ Y, ¬ rows 2 x y := fun x hx y hy h2 =>
    hno1 x hx y hy (rows2_rows1 hR h2)
  have hglue : ∀ (f₁ f₂ : O → O), IsCovering rows X f₁ → IsCovering rows Y f₂ →
      (∀ x ∈ X, ∀ y ∈ Y, f₁ x < f₂ y) →
      IsCovering rows (X ∪ Y) (fun z => if z ∈ X then f₁ z else f₂ z) := by
    intro f₁ f₂ hf₁ hf₂ hsep
    have hdisj : ∀ y ∈ Y, y ∉ X := fun y hy hyX => lt_irrefl y (hlt y hyX y hy)
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_union.mp ha with haX | haY <;>
      rcases Finset.mem_union.mp hb with hbX | hbY
      · simp only [haX, hbX, ↓reduceIte]; exact hf₁.1 a haX b hbX hab
      · simp only [haX, hdisj b hbY, ↓reduceIte]; exact hsep a haX b hbY
      · exact absurd (hlt b hbX a haY) (not_lt.mpr hab.le)
      · simp only [hdisj a haY, hdisj b hbY, ↓reduceIte]; exact hf₂.1 a haY b hbY hab
    · intro a ha b hb h1
      rcases Finset.mem_union.mp ha with haX | haY <;>
      rcases Finset.mem_union.mp hb with hbX | hbY
      · simp only [haX, hbX, ↓reduceIte]; exact hf₁.2.1 a haX b hbX h1
      · exact absurd h1 (hno1 a haX b hbY)
      · exact absurd (hlt b hbX a haY) (not_lt.mpr ((laws hR).le h1))
      · simp only [hdisj a haY, hdisj b hbY, ↓reduceIte]; exact hf₂.2.1 a haY b hbY h1
    · intro a ha b hb h2
      rcases Finset.mem_union.mp ha with haX | haY <;>
      rcases Finset.mem_union.mp hb with hbX | hbY
      · simp only [haX, hbX, ↓reduceIte]; exact hf₁.2.2 a haX b hbX h2
      · exact absurd h2 (hno2 a haX b hbY)
      · exact absurd (hlt b hbX a haY) (not_lt.mpr ((laws hR).le (rows2_rows1 hR h2)))
      · simp only [hdisj a haY, hdisj b hbY, ↓reduceIte]; exact hf₂.2.2 a haY b hbY h2
  constructor
  · intro hinc
    -- Step (a): h restricted to X is incompressible
    have hincX : IsIncompressibleCovering rows X h := by
      refine ⟨hh.mono_set Finset.subset_union_left, fun f hf x hx => ?_⟩
      obtain ⟨f₀, hf₀, hf₀lt, hf₀le⟩ := covering_into_coreBound hR (X.image f)
      let f' := f₀ ∘ f
      have hf' : IsCovering rows X f' := hf.comp hf₀
      have hf'lt : ∀ a ∈ X, f' a < coreBound := fun a ha =>
        hf₀lt (f a) (Finset.mem_image_of_mem f ha)
      have hf'le : ∀ a ∈ X, kIndex (f' a) ≤ kIndex (f a) := fun a ha =>
        kIndex_mono (hf₀le (f a) (Finset.mem_image_of_mem f ha))
      -- Find δ = ω ^ (γ + 1) < canonicalAnswer 2 strictly above f'[X] and h[Y]
      set m1 := (X.image f').max' (hX.image f')
      set m2 := (Y.image h).max' (hY.image h)
      have hm1_lt : m1 < coreBound := by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hX.image f'))
        change (X.image f').max' (hX.image f') < coreBound
        rw [← haeq]; exact hf'lt a ha
      have hm2_lt : m2 < coreBound := by
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hY.image h))
        change (Y.image h).max' (hY.image h) < coreBound
        rw [← hbeq]
        exact incompressibleCovering_lt_coreBound hR hinc (Finset.mem_union_right X hb)
      set γ := max (kIndex m1) (kIndex m2) + 1
      have hγ_lt : γ < canonicalAnswer 2 := by
        have hmax : max (kIndex m1) (kIndex m2) < canonicalAnswer 2 :=
          max_lt (kIndex_lt_canonicalAnswer_iff.mpr hm1_lt) (kIndex_lt_canonicalAnswer_iff.mpr hm2_lt)
        have h1 : (1 : O) < canonicalAnswer 2 := by
          have := nat_lt_canonicalAnswer_two 1; simpa using this
        calc γ < max (kIndex m1) (kIndex m2) + canonicalAnswer 2 := (add_lt_add_iff_left _).2 h1
          _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp hmax
      set δ := (ω : O) ^ γ
      have h1δ : 1 < δ := by
        have hγpos : 0 < γ := lt_of_le_of_lt bot_le (lt_add_one _)
        calc (1 : O) = (ω : O) ^ (0 : O) := (opow_zero _).symm
          _ < (ω : O) ^ γ := (Ordinal.isNormal_opow one_lt_omega0).strictMono hγpos
      have hδ_lt : δ < canonicalAnswer 2 := opow_lt_canonicalAnswer_two hγ_lt
      have hIndδ : AddIndecomp δ := addIndecomp_opow_omega γ
      have hγ_le_δ : γ ≤ δ := Ordinal.right_le_opow γ one_lt_omega0
      have hm1_lt_κ : m1 < kappaVal rows δ :=
        (lt_kappaVal_iff_kIndex_lt hR hδ_lt).mpr
          (((le_max_left _ _).trans_lt (lt_add_one _)).trans_le hγ_le_δ)
      have hY_lt_κ : ∀ z ∈ Y.image h, z < kappaVal rows δ := by
        intro z hz
        have hzm2 : z ≤ m2 := Finset.le_max' _ z hz
        exact (lt_kappaVal_iff_kIndex_lt hR hδ_lt).mpr
          ((kIndex_mono hzm2).trans_lt
            (((le_max_right _ _).trans_lt (lt_add_one _)).trans_le hγ_le_δ))
      obtain ⟨p, hpIso, hpBnd⟩ := lemma_6_1 hR h1δ hδ_lt hIndδ (Y.image h) hY_lt_κ m1 hm1_lt_κ
      have hp_cov : IsCovering rows Y (p ∘ h) :=
        (hh.mono_set Finset.subset_union_right).comp hpIso.toCovering
      have hsep : ∀ a ∈ X, ∀ b ∈ Y, f' a < (p ∘ h) b := fun a ha b hb =>
        (Finset.le_max' (X.image f') (f' a) (Finset.mem_image_of_mem f' ha)).trans_lt
          (hpBnd (h b) (Finset.mem_image_of_mem h hb)).1
      let h' := fun z => if z ∈ X then f' z else (p ∘ h) z
      have hh' : IsCovering rows (X ∪ Y) h' := hglue f' (p ∘ h) hf' hp_cov hsep
      have hle : kIndex (h x) ≤ kIndex (h' x) := hinc.2 h' hh' x (Finset.mem_union_left Y hx)
      simp only [h', hx, ↓reduceIte] at hle
      exact hle.trans (hf'le x hx)
    -- Step (b): shift Y down by h (max X) + 1
    obtain ⟨hσ, hmX_eq, _⟩ := incompressibleCovering_max_eq_lhVal hR hX hincX
    set σ := kIndex (h (X.max' hX))
    let g : O → O := fun y => h y - (h (X.max' hX) + 1)
    have hshift_eq : ∀ y ∈ Y, h y = h (X.max' hX) + 1 + g y := by
      intro y hy
      have hlt_y : h (X.max' hX) < h y :=
        hh.1 _ (Finset.mem_union_left Y (Finset.max'_mem X hX)) _ (Finset.mem_union_right X hy)
          (hlt _ (Finset.max'_mem X hX) y hy)
      have hle_y : h (X.max' hX) + 1 ≤ h y := Order.add_one_le_of_lt hlt_y
      exact (Ordinal.add_sub_cancel_of_le hle_y).symm
    have hg_cov : IsCovering rows Y g := by
      have hiso := shift_lhVal_add_one_iso hR hσ (Y.image g)
      have hYcov := hh.mono_set Finset.subset_union_right
      refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb hab
        have hlt' : h a < h b := hYcov.1 a ha b hb hab
        rw [hshift_eq a ha, hshift_eq b hb] at hlt'
        exact (add_lt_add_iff_left _).1 hlt'
      · intro a ha b hb h1ab
        have h1' : rows 1 (h a) (h b) := hYcov.2.1 a ha b hb h1ab
        rw [hshift_eq a ha, hshift_eq b hb, hmX_eq] at h1'
        exact (hiso.2.1 _ (Finset.mem_image_of_mem g ha) _ (Finset.mem_image_of_mem g hb)).2 h1'
      · intro a ha b hb h2ab
        have h2' : rows 2 (h a) (h b) := hYcov.2.2 a ha b hb h2ab
        rw [hshift_eq a ha, hshift_eq b hb, hmX_eq] at h2'
        exact (hiso.2.2 _ (Finset.mem_image_of_mem g ha) _ (Finset.mem_image_of_mem g hb)).2 h2'
    refine ⟨hincX, g, ⟨hg_cov, fun g' hg' y hy => ?_⟩, hshift_eq⟩
    have hg'_shift : IsCovering rows Y (fun z => lhVal σ + 1 + g' z) :=
      hg'.comp (shift_lhVal_add_one_iso hR hσ (Y.image g')).toCovering
    have hsep' : ∀ a ∈ X, ∀ b ∈ Y, h a < lhVal σ + 1 + g' b := fun a ha b _ => by
      have hle : h a ≤ h (X.max' hX) :=
        (hincX.1.le_iff ha (Finset.max'_mem X hX)).mpr (Finset.le_max' X a ha)
      rw [hmX_eq] at hle
      exact hle.trans_lt ((lt_add_one _).trans_le le_self_add)
    let h' := fun z => if z ∈ X then h z else lhVal σ + 1 + g' z
    have hh' : IsCovering rows (X ∪ Y) h' := hglue h (fun z => lhVal σ + 1 + g' z) hincX.1 hg'_shift hsep'
    have hdisj : y ∉ X := fun hyX => lt_irrefl y (hlt y hyX y hy)
    have hle : kIndex (h y) ≤ kIndex (h' y) := hinc.2 h' hh' y (Finset.mem_union_right X hy)
    simp only [h', hdisj, ↓reduceIte] at hle
    rw [hshift_eq y hy, hmX_eq, kIndex_lhVal_add_one_add hR hσ, kIndex_lhVal_add_one_add hR hσ] at hle
    exact (add_le_add_iff_left (σ + 1)).1 hle
  · rintro ⟨hincX, g, hincY, hshift_eq⟩
    obtain ⟨hσ, hmX_eq, hmX_le⟩ := incompressibleCovering_max_eq_lhVal hR hX hincX
    set σ := kIndex (h (X.max' hX))
    refine ⟨hh, fun h' hh' z hz => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact hincX.2 h' (hh'.mono_set Finset.subset_union_left) z hzX
    · have hmX_le' : lhVal σ ≤ h' (X.max' hX) :=
        hmX_eq ▸ hmX_le h' (hh'.mono_set Finset.subset_union_left)
      let g' : O → O := fun y => h' y - (lhVal σ + 1)
      have hshift_eq' : ∀ y ∈ Y, h' y = lhVal σ + 1 + g' y := by
        intro y hy
        have hlt_y : lhVal σ < h' y :=
          hmX_le'.trans_lt (hh'.1 _ (Finset.mem_union_left Y (Finset.max'_mem X hX)) _
            (Finset.mem_union_right X hy) (hlt _ (Finset.max'_mem X hX) y hy))
        exact (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hlt_y)).symm
      have hg'_cov : IsCovering rows Y g' := by
        have hiso := shift_lhVal_add_one_iso hR hσ (Y.image g')
        have hYcov' := hh'.mono_set Finset.subset_union_right
        refine ⟨?_, ?_, ?_⟩
        · intro a ha b hb hab
          have hlt' : h' a < h' b := hYcov'.1 a ha b hb hab
          rw [hshift_eq' a ha, hshift_eq' b hb] at hlt'
          exact (add_lt_add_iff_left _).1 hlt'
        · intro a ha b hb h1ab
          have h1' : rows 1 (h' a) (h' b) := hYcov'.2.1 a ha b hb h1ab
          rw [hshift_eq' a ha, hshift_eq' b hb] at h1'
          exact (hiso.2.1 _ (Finset.mem_image_of_mem g' ha) _ (Finset.mem_image_of_mem g' hb)).2 h1'
        · intro a ha b hb h2ab
          have h2' : rows 2 (h' a) (h' b) := hYcov'.2.2 a ha b hb h2ab
          rw [hshift_eq' a ha, hshift_eq' b hb] at h2'
          exact (hiso.2.2 _ (Finset.mem_image_of_mem g' ha) _ (Finset.mem_image_of_mem g' hb)).2 h2'
      have hgle : kIndex (g z) ≤ kIndex (g' z) := hincY.2 g' hg'_cov z hzY
      rw [hshift_eq z hzY, hmX_eq, hshift_eq' z hzY,
        kIndex_lhVal_add_one_add hR hσ, kIndex_lhVal_add_one_add hR hσ]
      exact (add_le_add_iff_left (σ + 1)).2 hgle

/-- **Carlson (2016) Part I Lemma 6.4(8):** If `X < Y`, `X ≰₁ Y`, and `h` is an incompressible
covering of `X ∪ Y`, then `h` is an incompressible covering of `X`. -/
theorem lemma_6_4_8 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y : Finset O} (hlt : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hno1 : ∀ x ∈ X, ∀ y ∈ Y, ¬ rows 1 x y)
    {h : O → O} (hh : IsIncompressibleCovering rows (X ∪ Y) h) :
    IsIncompressibleCovering rows X h := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · exact ((lemma_6_4_7 hR hX hY hlt hno1 hh.1).mp hh).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hY
      simpa [hY] using hh
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨hh.1.mono_set (Finset.empty_subset _), fun _ _ _ hx => by simp at hx⟩

theorem lemma_6_4_8_incompressible {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y : Finset O} (hlt : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hno1 : ∀ x ∈ X, ∀ y ∈ Y, ¬ rows 1 x y)
    (hXY : IsIncompressible rows (X ∪ Y)) :
    IsIncompressible rows X :=
  lemma_6_4_8 hR hlt hno1 hXY

/-- **Carlson (2016) Part I Lemma 6.4(9):** If `h` is an incompressible covering of `X` and
`h[X]` meets `CompI rows α`, then `α < canonicalAnswer 2`, `lhVal α ∈ X.image h`, and
whenever `h x = lhVal α` (`x ∈ X`), `h x ≤ h' x` for every covering `h'` of `X`. -/
theorem lemma_6_4_9 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} {h : O → O} (hh : IsIncompressibleCovering rows X h)
    {α : O} {x₀ : O} (hx₀ : x₀ ∈ X) (hk : kIndex (h x₀) = α) :
    α < canonicalAnswer 2 ∧
    lhVal α ∈ X.image h ∧
    ∀ x ∈ X, h x = lhVal α → ∀ h', IsCovering rows X h' → h x ≤ h' x := by
  have hα : α < canonicalAnswer 2 := by
    rw [← hk]
    exact kIndex_lt_canonicalAnswer_iff.mpr (incompressibleCovering_lt_coreBound hR hh hx₀)
  set X₀ := X.filter (fun x => h x ≤ lhVal α)
  set Y₀ := X.filter (fun x => lhVal α < h x)
  have hunion : X₀ ∪ Y₀ = X := by
    ext x
    simp only [X₀, Y₀, Finset.mem_union, Finset.mem_filter, ← and_or_left, le_or_gt, and_true]
  have hlt : ∀ x ∈ X₀, ∀ y ∈ Y₀, x < y := by
    intro x hx y hy
    have h1 : h x < h y := (Finset.mem_filter.mp hx).2.trans_lt (Finset.mem_filter.mp hy).2
    by_contra hge
    exact not_lt.mpr ((hh.1.le_iff (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hx).1).mpr
      (not_lt.mp hge)) h1
  have hno1 : ∀ x ∈ X₀, ∀ y ∈ Y₀, ¬ rows 1 x y := by
    intro x hx y hy h1
    have h1' : rows 1 (h x) (h y) :=
      hh.1.2.1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h1
    exact hardWall_lhVal hR hα (h x) (Finset.mem_filter.mp hx).2 (h y)
      (Finset.mem_filter.mp hy).2 h1'
  have hincX₀ : IsIncompressibleCovering rows X₀ h :=
    lemma_6_4_8 hR hlt hno1 (hunion.symm ▸ hh)
  have hx₀X₀ : x₀ ∈ X₀ := Finset.mem_filter.mpr ⟨hx₀, le_lhVal_of_kIndex_eq hR hα hk⟩
  have hX₀ne : X₀.Nonempty := ⟨x₀, hx₀X₀⟩
  obtain ⟨_, hmax_eq, hmax_le⟩ := incompressibleCovering_max_eq_lhVal hR hX₀ne hincX₀
  set β := X₀.max' hX₀ne
  have hβX₀ : β ∈ X₀ := Finset.max'_mem X₀ hX₀ne
  have hβX : β ∈ X := (Finset.mem_filter.mp hβX₀).1
  have hkβ : kIndex (h β) = α := by
    refine le_antisymm (kIndex_le_of_le_lhVal hα (Finset.mem_filter.mp hβX₀).2) ?_
    rw [← hk]
    exact kIndex_mono ((hh.1.le_iff hx₀ hβX).mpr (Finset.le_max' X₀ x₀ hx₀X₀))
  rw [hkβ] at hmax_eq
  refine ⟨hα, hmax_eq ▸ Finset.mem_image_of_mem h hβX, fun x hx hxeq h' hh' => ?_⟩
  have hxβ : x = β := hh.1.injOn hx hβX (hxeq.trans hmax_eq.symm)
  rw [hxβ]
  exact hmax_le h' (hh'.mono_set (Finset.filter_subset _ X))

/-- **Carlson (2016) Part I Lemma 6.5 (`ρ = 1`):**
Every finite set of ordinals `X` has an incompressible covering `h`. -/
theorem lemma_6_5 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∀ X : Finset O, ∃ h : O → O, IsIncompressibleCovering rows X h := by
  intro X
  induction hcard : X.card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hX : X.Nonempty
    · set m := X.min' hX
      set X₁ := X.filter (fun x => rows 1 m x)
      set X₂ := X.filter (fun x => ¬ rows 1 m x)
      have hunion : X₁ ∪ X₂ = X := by
        ext x
        simp only [X₁, X₂, Finset.mem_union, Finset.mem_filter, ← and_or_left, Classical.em, and_true]
      have hmX₁ : m ∈ X₁ := Finset.mem_filter.mpr ⟨Finset.min'_mem X hX, (laws hR).refl m⟩
      have hX₁ne : X₁.Nonempty := ⟨m, hmX₁⟩
      have hlt : ∀ x ∈ X₁, ∀ y ∈ X₂, x < y := by
        intro x hx y hy
        by_contra hge
        have hmy : m ≤ y := Finset.min'_le X y (Finset.mem_filter.mp hy).1
        have h1my : rows 1 m y :=
          (laws hR).between (Finset.mem_filter.mp hx).2 hmy (not_lt.mp hge)
        exact (Finset.mem_filter.mp hy).2 h1my
      have hno1 : ∀ x ∈ X₁, ∀ y ∈ X₂, ¬ rows 1 x y := fun x hx y hy h1xy =>
        (Finset.mem_filter.mp hy).2 ((laws hR).trans (Finset.mem_filter.mp hx).2 h1xy)
      -- Incompressible covering of X₁ via Lemma 6.4(5)
      have h1mm : rows 1 (X₁.min' hX₁ne) (X₁.max' hX₁ne) := by
        have hm_eq : X₁.min' hX₁ne = m :=
          le_antisymm (Finset.min'_le X₁ m hmX₁)
            (Finset.min'_le X _ (Finset.mem_filter.mp (Finset.min'_mem X₁ hX₁ne)).1)
        rw [hm_eq]
        exact (Finset.mem_filter.mp (Finset.max'_mem X₁ hX₁ne)).2
      let S := {α : O | α < canonicalAnswer 2 ∧
        ∃ h₁ : O → O, IsCovering rows X₁ h₁ ∧ ∀ x ∈ X₁, h₁ x ∈ CompI rows α}
      have hSne : S.Nonempty := by
        obtain ⟨f, hf, hflt, _⟩ := covering_into_coreBound hR X₁
        have hα : kIndex (f (X₁.min' hX₁ne)) < canonicalAnswer 2 :=
          kIndex_lt_canonicalAnswer_iff.mpr (hflt _ (Finset.min'_mem X₁ hX₁ne))
        refine ⟨kIndex (f (X₁.min' hX₁ne)), hα, f, hf, fun x hx => ?_⟩
        rw [← kIndex_eq_iff_mem_compI hR hα]
        have h1x : rows 1 (X₁.min' hX₁ne) x :=
          (laws hR).between h1mm (Finset.min'_le X₁ x hx) (Finset.le_max' X₁ x hx)
        exact (kIndex_eq_of_rowOne hR (hf.2.1 _ (Finset.min'_mem X₁ hX₁ne) _ hx h1x)).symm
      set α := sInf S
      have hαmem : α ∈ S := csInf_mem hSne
      obtain ⟨hα_lt, h₁, hh₁_cov, hh₁_mem⟩ := hαmem
      have h₁_inc : IsIncompressibleCovering rows X₁ h₁ := by
        rw [lemma_6_4_5 hR hX₁ne h1mm hh₁_cov]
        refine ⟨α, hα_lt, hh₁_mem, fun β hβα ⟨h', hh', h'mem⟩ => ?_⟩
        have hβS : β ∈ S := ⟨hβα.trans hα_lt, h', hh', h'mem⟩
        exact not_lt.mpr (csInf_le' hβS) hβα
      by_cases hX₂ : X₂.Nonempty
      · have hcard2 : X₂.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨Finset.filter_subset _ X, ?_⟩
          intro hsub
          exact (Finset.mem_filter.mp (hsub (Finset.min'_mem X hX))).2 ((laws hR).refl m)
        obtain ⟨g, hg_inc⟩ := ih X₂.card hcard2 X₂ rfl
        obtain ⟨hσ, hm₁_eq, _⟩ := incompressibleCovering_max_eq_lhVal hR hX₁ne h₁_inc
        set σ := kIndex (h₁ (X₁.max' hX₁ne))
        let h : O → O := fun z => if z ∈ X₁ then h₁ z else h₁ (X₁.max' hX₁ne) + 1 + g z
        have hdisj : ∀ y ∈ X₂, y ∉ X₁ := fun y hy hy₁ => lt_irrefl y (hlt y hy₁ y hy)
        have hh_cov : IsCovering rows (X₁ ∪ X₂) h := by
          have hg_shift : IsCovering rows X₂ (fun y => h₁ (X₁.max' hX₁ne) + 1 + g y) := by
            rw [hm₁_eq]
            exact hg_inc.1.comp (shift_lhVal_add_one_iso hR hσ (X₂.image g)).toCovering
          refine ⟨?_, ?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
            rcases Finset.mem_union.mp hb with hb₁ | hb₂
            · simp only [h, ha₁, hb₁, ↓reduceIte]; exact h₁_inc.1.1 a ha₁ b hb₁ hab
            · simp only [h, ha₁, hdisj b hb₂, ↓reduceIte]
              exact ((h₁_inc.1.le_iff ha₁ (Finset.max'_mem X₁ hX₁ne)).mpr
                (Finset.le_max' X₁ a ha₁)).trans_lt
                ((lt_add_one _).trans_le le_self_add)
            · exact absurd (hlt b hb₁ a ha₂) (not_lt.mpr hab.le)
            · simp only [h, hdisj a ha₂, hdisj b hb₂, ↓reduceIte]; exact hg_shift.1 a ha₂ b hb₂ hab
          · intro a ha b hb h1ab
            rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
            rcases Finset.mem_union.mp hb with hb₁ | hb₂
            · simp only [h, ha₁, hb₁, ↓reduceIte]; exact h₁_inc.1.2.1 a ha₁ b hb₁ h1ab
            · exact absurd h1ab (hno1 a ha₁ b hb₂)
            · exact absurd (hlt b hb₁ a ha₂) (not_lt.mpr ((laws hR).le h1ab))
            · simp only [h, hdisj a ha₂, hdisj b hb₂, ↓reduceIte]; exact hg_shift.2.1 a ha₂ b hb₂ h1ab
          · intro a ha b hb h2ab
            rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
            rcases Finset.mem_union.mp hb with hb₁ | hb₂
            · simp only [h, ha₁, hb₁, ↓reduceIte]; exact h₁_inc.1.2.2 a ha₁ b hb₁ h2ab
            · exact absurd (rows2_rows1 hR h2ab) (hno1 a ha₁ b hb₂)
            · exact absurd (hlt b hb₁ a ha₂) (not_lt.mpr ((laws hR).le (rows2_rows1 hR h2ab)))
            · simp only [h, hdisj a ha₂, hdisj b hb₂, ↓reduceIte]; exact hg_shift.2.2 a ha₂ b hb₂ h2ab
        refine ⟨h, ?_⟩
        rw [← hunion, lemma_6_4_7 hR hX₁ne hX₂ hlt hno1 hh_cov]
        refine ⟨h₁_inc.congr (fun x hx => by simp [h, hx]), g, hg_inc, fun y hy => ?_⟩
        simp only [h, hdisj y hy, Finset.max'_mem X₁ hX₁ne, ↓reduceIte]
      · rw [Finset.not_nonempty_iff_eq_empty] at hX₂
        rw [hX₂, Finset.union_empty] at hunion
        exact ⟨h₁, hunion ▸ h₁_inc⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hX
      subst hX
      exact ⟨id, isCovering_id rows ∅, fun _ _ _ hx => by simp at hx⟩

/-- **Carlson (2016) Part I Lemma 6.6 Claim 1 (`ρ = 1`):**
For every infinite additively indecomposable `δ < canonicalAnswer 2`, there exists a nonempty
finite incompressible set `Y ⊆ CompI rows δ` (so `Y.image kIndex = {δ}`). -/
theorem lemma_6_6_claim1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {δ : O} (h1δ : 1 < δ) (hδ : δ < canonicalAnswer 2) (hInd : AddIndecomp δ) :
    ∃ Y : Finset O, Y.Nonempty ∧ IsIncompressible rows Y ∧ ∀ y ∈ Y, y ∈ CompI rows δ := by
  have hmem_range : lhVal δ ∈ canonicalRange 2 := lhVal_mem hδ
  rw [canonicalRange_two_eq] at hmem_range
  obtain ⟨c, hc, hval⟩ := hmem_range
  have hV : valueIs rows 2 c (lhVal δ) := hval ▸ (RnCoreConverse313.signed_comparison hR).1 c hc
  obtain ⟨μ, hμ, hμV⟩ := hV.1
  set Z : Finset O := Finset.univ.image μ
  have hlhZ : lhVal δ ∈ Z := by
    obtain ⟨i₀, hi₀⟩ := hμV.1
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hZ_le : ∀ z ∈ Z, z ≤ lhVal δ := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hμV.2 ⟨i, rfl⟩
  have hZ_opt : ∀ f : O → O, IsCovering rows Z f → lhVal δ ≤ f (lhVal δ) := by
    intro f hf
    have hfμ : covers rows 2 c (f ∘ μ) := by
      refine ⟨fun i j hij => hf.1 _ (Finset.mem_image_of_mem μ (Finset.mem_univ i)) _
        (Finset.mem_image_of_mem μ (Finset.mem_univ j)) (hμ.1 hij), fun k hk i j hrel => ?_⟩
      interval_cases k
      · have h0 := hμ.2 0 (by omega) i j hrel
        rw [hR.1] at h0 ⊢
        exact (hf.le_iff (Finset.mem_image_of_mem μ (Finset.mem_univ i))
          (Finset.mem_image_of_mem μ (Finset.mem_univ j))).mpr h0
      · exact hf.2.1 _ (Finset.mem_image_of_mem μ (Finset.mem_univ i)) _
          (Finset.mem_image_of_mem μ (Finset.mem_univ j)) (hμ.2 1 (by omega) i j hrel)
      · exact hf.2.2 _ (Finset.mem_image_of_mem μ (Finset.mem_univ i)) _
          (Finset.mem_image_of_mem μ (Finset.mem_univ j)) (hμ.2 2 le_rfl i j hrel)
    have hfmax : IsGreatest (Set.range (f ∘ μ)) (f (lhVal δ)) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i₀, hi₀⟩ := hμV.1
        exact ⟨i₀, congrArg f hi₀⟩
      · rintro _ ⟨i, rfl⟩
        exact (hf.le_iff (Finset.mem_image_of_mem μ (Finset.mem_univ i)) hlhZ).mpr
          (hμV.2 ⟨i, rfl⟩)
    exact hV.2 ⟨f ∘ μ, hfμ, hfmax⟩
  set κ := kappaVal rows δ
  set X : Finset O := Z.filter (· < κ)
  set Y : Finset O := insert κ (Z.filter (κ ≤ ·))
  have hκY : κ ∈ Y := Finset.mem_insert_self _ _
  have hlhY : lhVal δ ∈ Y :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hlhZ, kappaVal_le_lhVal hR hδ⟩)
  have hYcomp : ∀ y ∈ Y, y ∈ CompI rows δ := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyf
    · exact ⟨le_rfl, kappaVal_le_lhVal hR hδ⟩
    · exact ⟨(Finset.mem_filter.mp hyf).2, hZ_le y (Finset.mem_filter.mp hyf).1⟩
  refine ⟨Y, ⟨κ, hκY⟩, ⟨isCovering_id rows Y, fun g hg y hy => ?_⟩, hYcomp⟩
  dsimp only [id]
  rw [(kIndex_eq_iff_mem_compI hR hδ).mpr (hYcomp y hy)]
  have hspec := kappaVal_spec hR hδ
  have h1y : rows 1 κ y := (component_mem_iff (laws hR) hspec.2.1 y).mpr (hYcomp y hy)
  have h1lh : rows 1 κ (lhVal δ) := hspec.2.1.1
  have hkeq : kIndex (g y) = kIndex (g (lhVal δ)) := by
    rw [← kIndex_eq_of_rowOne hR (hg.2.1 κ hκY y hy h1y),
      kIndex_eq_of_rowOne hR (hg.2.1 κ hκY (lhVal δ) hlhY h1lh)]
  rw [hkeq]
  by_contra hlt
  have hklt : kIndex (g (lhVal δ)) < δ := not_le.mp hlt
  have hgY_lt : ∀ z ∈ Y.image g, z < κ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have h1w : rows 1 κ w := (component_mem_iff (laws hR) hspec.2.1 w).mpr (hYcomp w hw)
    have hkw : kIndex (g w) = kIndex (g (lhVal δ)) := by
      rw [← kIndex_eq_of_rowOne hR (hg.2.1 κ hκY w hw h1w),
        kIndex_eq_of_rowOne hR (hg.2.1 κ hκY (lhVal δ) hlhY h1lh)]
    exact (lt_kappaVal_iff_kIndex_lt hR hδ).mpr (hkw ▸ hklt)
  set ξ := if hXne : X.Nonempty then X.max' hXne else 0
  have hξ_lt : ξ < κ := by
    dsimp only [ξ]
    split_ifs with hXne
    · exact (Finset.mem_filter.mp (Finset.max'_mem X hXne)).2
    · rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR (zero_lt_one.trans h1δ) hδ
  obtain ⟨p, hpIso, hpBnd⟩ := lemma_6_1 hR h1δ hδ hInd (Y.image g) hgY_lt ξ hξ_lt
  let f : O → O := fun z => if z < κ then z else p (g z)
  have hf_cov : IsCovering rows Z f := by
    have hpg : IsCovering rows Y (p ∘ g) := hg.comp hpIso.toCovering
    have hmemY : ∀ z ∈ Z, ¬ z < κ → z ∈ Y := fun z hz hge =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, not_lt.mp hge⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases haκ : a < κ <;> by_cases hbκ : b < κ
      · simp only [f, haκ, hbκ, ↓reduceIte]; exact hab
      · simp only [f, haκ, hbκ, ↓reduceIte]
        have haX : a ∈ X := Finset.mem_filter.mpr ⟨ha, haκ⟩
        have hXne : X.Nonempty := ⟨a, haX⟩
        have haξ : a ≤ ξ := by simp only [ξ, hXne, ↓reduceDIte]; exact Finset.le_max' X a haX
        exact haξ.trans_lt (hpBnd (g b) (Finset.mem_image_of_mem g (hmemY b hb hbκ))).1
      · exact absurd (hbκ.trans_le (not_lt.mp haκ)) (not_lt.mpr hab.le)
      · simp only [f, haκ, hbκ, ↓reduceIte]
        exact hpg.1 a (hmemY a ha haκ) b (hmemY b hb hbκ) hab
    · intro a ha b hb h1ab
      by_cases haκ : a < κ <;> by_cases hbκ : b < κ
      · simp only [f, haκ, hbκ, ↓reduceIte]; exact h1ab
      · exact absurd ((laws hR).between h1ab haκ.le (not_lt.mp hbκ)) (hspec.1 a haκ)
      · exact absurd (hbκ.trans_le (not_lt.mp haκ)) (not_lt.mpr ((laws hR).le h1ab))
      · simp only [f, haκ, hbκ, ↓reduceIte]
        exact hpg.2.1 a (hmemY a ha haκ) b (hmemY b hb hbκ) h1ab
    · intro a ha b hb h2ab
      by_cases haκ : a < κ <;> by_cases hbκ : b < κ
      · simp only [f, haκ, hbκ, ↓reduceIte]; exact h2ab
      · exact absurd ((laws hR).between (rows2_rows1 hR h2ab) haκ.le (not_lt.mp hbκ)) (hspec.1 a haκ)
      · exact absurd (hbκ.trans_le (not_lt.mp haκ))
          (not_lt.mpr ((laws hR).le (rows2_rows1 hR h2ab)))
      · simp only [f, haκ, hbκ, ↓reduceIte]
        exact hpg.2.2 a (hmemY a ha haκ) b (hmemY b hb hbκ) h2ab
  have hge := hZ_opt f hf_cov
  have hnotlt : ¬ lhVal δ < κ := not_lt.mpr (kappaVal_le_lhVal hR hδ)
  simp only [f, hnotlt, ↓reduceIte] at hge
  have hlt_κ : p (g (lhVal δ)) < κ := (hpBnd (g (lhVal δ)) (Finset.mem_image_of_mem g hlhY)).2
  exact not_lt.mpr (kappaVal_le_lhVal hR hδ) (hge.trans_lt hlt_κ)

/-- **Carlson (2016) Part I Lemma 6.6 Claim 2 (`ρ = 1`):**
For every `n : ℕ`, the finite set `{0, 1, ..., n}` is incompressible and has `kIndex`-image `{0, ..., n}`. -/
noncomputable def natRangeOrd (n : ℕ) : Finset O := (Finset.range (n + 1)).image (fun i : ℕ => (i : O))

theorem kIndex_nat (n : ℕ) : kIndex (n : O) = (n : O) := by
  refine le_antisymm (kIndex_le_of_le_lhVal (nat_lt_canonicalAnswer_two n) (by rw [lhVal_nat])) ?_
  by_contra hlt
  have hlt' : kIndex (n : O) < (n : O) := not_le.mp hlt
  have hn_lt : (n : O) < coreBound :=
    (le_of_eq (lhVal_nat n).symm).trans_lt (lhVal_lt_coreBound (nat_lt_canonicalAnswer_two n))
  have hle := (kIndex_spec_of_lt_coreBound hn_lt).2
  have hlt_lh : lhVal (kIndex (n : O)) < (n : O) := by
    have hk_nat : ∃ m : ℕ, kIndex (n : O) = (m : O) ∧ m < n := by
      have hω : kIndex (n : O) < ω := hlt'.trans (natCast_lt_omega0 n)
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hω
      exact ⟨m, hm, by exact_mod_cast (hm ▸ hlt' : (m : O) < (n : O))⟩
    obtain ⟨m, hm, hmn⟩ := hk_nat
    rw [hm, lhVal_nat]
    exact_mod_cast hmn
  exact not_lt.mpr hle hlt_lh

theorem lemma_6_6_claim2 {rows : Rows} (n : ℕ) :
    IsIncompressible rows (natRangeOrd n) ∧
    (natRangeOrd n).image kIndex = natRangeOrd n := by
  have himg : (natRangeOrd n).image kIndex = natRangeOrd n := by
    ext x
    simp only [natRangeOrd, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (kIndex_nat i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i : O), ⟨i, hi, rfl⟩, kIndex_nat i⟩
  refine ⟨⟨isCovering_id rows _, fun h hh x hx => ?_⟩, himg⟩
  dsimp only [id]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [kIndex_nat i]
  -- By induction on i: strict monotonicity of h on {0, ..., i} forces i ≤ h i, hence i ≤ kIndex (h i)
  have hle : ∀ j ≤ i, (j : O) ≤ h (j : O) := by
    intro j hj
    induction j with
    | zero => exact bot_le
    | succ k ih =>
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      have hk_lt : k < n + 1 := by omega
      have hks_lt : k + 1 < n + 1 := by omega
      have hlt : h (k : O) < h ((k + 1 : ℕ) : O) :=
        hh.1 (k : O) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩)
          ((k + 1 : ℕ) : O) (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hks_lt, rfl⟩)
          (by exact_mod_cast Nat.lt_succ_self k)
      have h1 : ((k : O) + 1) ≤ h ((k + 1 : ℕ) : O) :=
        Order.add_one_le_of_lt ((ih (Nat.le_of_succ_le hj)).trans_lt hlt)
      simpa [Nat.cast_succ] using h1
  have h_le_h : (i : O) ≤ h (i : O) := hle i le_rfl
  calc (i : O) = kIndex (i : O) := (kIndex_nat i).symm
    _ ≤ kIndex (h (i : O)) := kIndex_mono h_le_h

/-- Nonempty prefix sums of a list `ds` starting from accumulator `acc`. -/
noncomputable def prefixSums (acc : O) : List O → Finset O
  | [] => ∅
  | d :: rest => insert (acc + d) (prefixSums (acc + d) rest)

theorem prefixSums_append_singleton (acc : O) (ds : List O) (d : O) :
    prefixSums acc (ds ++ [d]) = insert (acc + ds.sum + d) (prefixSums acc ds) := by
  induction ds generalizing acc with
  | nil => simp [prefixSums]
  | cons a rest ih =>
    simp only [List.cons_append, prefixSums, List.sum_cons, ih (acc + a), add_assoc]
    exact Finset.insert_comm _ _ _

theorem mem_prefixSums_le_sum (acc : O) (ds : List O) {x : O} (hx : x ∈ prefixSums acc ds) :
    x ≤ acc + ds.sum := by
  induction ds generalizing acc with
  | nil => simp [prefixSums] at hx
  | cons a rest ih =>
    simp only [prefixSums, Finset.mem_insert] at hx
    rcases hx with rfl | hrest
    · simp only [List.sum_cons, ← add_assoc]; exact le_self_add
    · have := ih (acc + a) hrest
      simpa only [List.sum_cons, add_assoc] using this

theorem sum_mem_prefixSums (acc : O) {ds : List O} (hne : ds ≠ []) :
    acc + ds.sum ∈ prefixSums acc ds := by
  induction ds generalizing acc with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [prefixSums]
    | cons b rest' =>
      have hih := ih (acc + a) (List.cons_ne_nil b rest')
      rw [prefixSums, Finset.mem_insert]
      right
      simpa only [List.sum_cons, add_assoc] using hih

/-- **Carlson (2016) Part I Lemma 6.6 Claim 3 (`ρ = 1`):**
For any nonempty list `ds` of additively indecomposable ordinals with head `> 1` and
`ds.sum < canonicalAnswer 2`, there exists a nonempty incompressible set `X` whose
`kIndex`-image is `prefixSums 0 ds`. -/
theorem lemma_6_6_claim3 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∀ ds : List O, (hne : ds ≠ []) →
      (∀ d ∈ ds, AddIndecomp d) →
      1 < ds.head hne →
      ds.sum < canonicalAnswer 2 →
      ∃ X : Finset O, X.Nonempty ∧ IsIncompressible rows X ∧ X.image kIndex = prefixSums 0 ds := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton init d ih =>
    intro hne hall hhead hsum
    cases init with
    | nil =>
      simp only [List.nil_append, List.head_cons, List.sum_cons, List.sum_nil, add_zero] at hhead hsum ⊢
      have hdInd : AddIndecomp d := hall d (List.mem_singleton_self d)
      obtain ⟨Y, hYne, hYinc, hYcomp⟩ := lemma_6_6_claim1 hR hhead hsum hdInd
      refine ⟨Y, hYne, hYinc, ?_⟩
      ext x
      simp only [prefixSums, zero_add, Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (kIndex_eq_iff_mem_compI hR hsum).mpr (hYcomp y hy)
      · rintro rfl
        obtain ⟨y, hy⟩ := hYne
        exact ⟨y, hy, (kIndex_eq_iff_mem_compI hR hsum).mpr (hYcomp y hy)⟩
    | cons a rest =>
      set ds0 := a :: rest
      have hds0_ne : ds0 ≠ [] := List.cons_ne_nil a rest
      have hds0_all : ∀ x ∈ ds0, AddIndecomp x := fun x hx =>
        hall x (List.mem_append_left [d] hx)
      have hds0_head : 1 < ds0.head hds0_ne := by simpa [ds0] using hhead
      have hsum_eq : (ds0 ++ [d]).sum = ds0.sum + d := by simp
      have hS_lt : ds0.sum < canonicalAnswer 2 :=
        (le_self_add : ds0.sum ≤ ds0.sum + d).trans_lt (hsum_eq ▸ hsum)
      obtain ⟨X, hXne, hXinc, hXimg⟩ := ih hds0_ne hds0_all hds0_head hS_lt
      have hdInd : AddIndecomp d := hall d (List.mem_append_right ds0 (List.mem_singleton_self d))
      have hd_lt : d < canonicalAnswer 2 :=
        (le_add_self : d ≤ ds0.sum + d).trans_lt (hsum_eq ▸ hsum)
      -- Max element of X is lhVal (ds0.sum)
      obtain ⟨_, hmaxX_eq, _⟩ := incompressibleCovering_max_eq_lhVal hR hXne hXinc
      have hk_maxX : kIndex (X.max' hXne) = ds0.sum := by
        refine le_antisymm ?_ ?_
        · have hmem : kIndex (X.max' hXne) ∈ prefixSums 0 ds0 := by
            rw [← hXimg]; exact Finset.mem_image_of_mem kIndex (Finset.max'_mem X hXne)
          simpa using mem_prefixSums_le_sum 0 ds0 hmem
        · have hmem : ds0.sum ∈ X.image kIndex := by
            rw [hXimg]; simpa using sum_mem_prefixSums 0 hds0_ne
          obtain ⟨x, hx, hkx⟩ := Finset.mem_image.mp hmem
          rw [← hkx]
          exact kIndex_mono (Finset.le_max' X x hx)
      rw [show id (X.max' hXne) = X.max' hXne from rfl, hk_maxX] at hmaxX_eq
      -- Build Y* for d⁻ (0 if d = 1, else d)
      have hYstar : ∃ Ys : Finset O, Ys.Nonempty ∧ IsIncompressible rows Ys ∧
          ∀ y ∈ Ys, 1 + kIndex y = d := by
        have hd_pos : 0 < d := hdInd.1
        rcases (Order.one_le_iff_pos.mpr hd_pos).lt_or_eq with h1d | h1eq
        · obtain ⟨Ys, hYsne, hYsinc, hYscomp⟩ := lemma_6_6_claim1 hR h1d hd_lt hdInd
          refine ⟨Ys, hYsne, hYsinc, fun y hy => ?_⟩
          rw [(kIndex_eq_iff_mem_compI hR hd_lt).mpr (hYscomp y hy)]
          exact hdInd.2 1 h1d
        · refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun y hy => ?_⟩
          · refine ⟨isCovering_id rows {0}, fun h _ x hx => ?_⟩
            rcases Finset.mem_singleton.mp hx with rfl
            dsimp only [id]; rw [kIndex_zero]; exact bot_le
          · rcases Finset.mem_singleton.mp hy with rfl
            rw [kIndex_zero, add_zero, h1eq]
      obtain ⟨Ys, hYsne, hYsinc, hYsk⟩ := hYstar
      set Y : Finset O := Ys.image (fun y => lhVal ds0.sum + 1 + y)
      have hYne : Y.Nonempty := hYsne.image _
      have hltXY : ∀ x ∈ X, ∀ y ∈ Y, x < y := by
        intro x hx y hy
        obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
        have hxle : x ≤ lhVal ds0.sum := hmaxX_eq ▸ Finset.le_max' X x hx
        exact hxle.trans_lt ((lt_add_one _).trans_le le_self_add)
      have hno1XY : ∀ x ∈ X, ∀ y ∈ Y, ¬ rows 1 x y := by
        intro x hx y hy h1xy
        have hxle : x ≤ lhVal ds0.sum := hmaxX_eq ▸ Finset.le_max' X x hx
        obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
        have hylt : lhVal ds0.sum < lhVal ds0.sum + 1 + y' := (lt_add_one _).trans_le le_self_add
        exact hardWall_lhVal hR hS_lt x hxle _ hylt h1xy
      have hXYinc : IsIncompressible rows (X ∪ Y) := by
        unfold IsIncompressible
        rw [lemma_6_4_7 hR hXne hYne hltXY hno1XY (isCovering_id rows (X ∪ Y))]
        refine ⟨hXinc, fun y => y - (lhVal ds0.sum + 1), ?_, fun y hy => ?_⟩
        · have hiso := shift_lhVal_add_one_iso hR hS_lt Ys
          have hg_cov : IsCovering rows Y (fun y => y - (lhVal ds0.sum + 1)) := by
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb hab
              obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
              simp only [Ordinal.add_sub_cancel]
              exact (add_lt_add_iff_left _).1 hab
            · intro a ha b hb h1ab
              obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
              simp only [Ordinal.add_sub_cancel]
              exact (hiso.2.1 a' ha' b' hb').2 h1ab
            · intro a ha b hb h2ab
              obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
              simp only [Ordinal.add_sub_cancel]
              exact (hiso.2.2 a' ha' b' hb').2 h2ab
          refine ⟨hg_cov, fun g' hg' y hy => ?_⟩
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          simp only [Ordinal.add_sub_cancel]
          exact hYsinc.2 (fun z => g' (lhVal ds0.sum + 1 + z))
            (hiso.toCovering.comp hg') y' hy'
        · obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
          dsimp only [id]
          rw [hmaxX_eq, Ordinal.add_sub_cancel]
      refine ⟨X ∪ Y, hXne.mono Finset.subset_union_left, hXYinc, ?_⟩
      rw [Finset.image_union, hXimg, prefixSums_append_singleton 0 ds0 d, zero_add]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hz | ⟨y, hy, rfl⟩)
        · exact Or.inr hz
        · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          left
          rw [kIndex_lhVal_add_one_add hR hS_lt y', add_assoc, hYsk y' hy']
      · rintro (rfl | hz)
        · right
          obtain ⟨y', hy'⟩ := hYsne
          refine ⟨lhVal ds0.sum + 1 + y', Finset.mem_image_of_mem _ hy', ?_⟩
          rw [kIndex_lhVal_add_one_add hR hS_lt y', add_assoc, hYsk y' hy']
        · exact Or.inl hz

/-- Cantor normal form decomposition of any ordinal `α` as a nonincreasing list of additively
indecomposable ordinals summing to `α` (empty iff `α = 0`). -/
theorem exists_cnf_list : ∀ α : O,
    ∃ ds : List O, (∀ d ∈ ds, AddIndecomp d) ∧ ds.Pairwise (· ≥ ·) ∧ ds.sum = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (show (0 : O) ≤ α from bot_le) with rfl | hαpos
    · exact ⟨[], fun _ h => by simp at h, List.Pairwise.nil, rfl⟩
    · obtain ⟨β, γ, hγlt, hαeq⟩ := exists_add_opow_last α hαpos
      -- Note: exists_add_opow_last gives α = γ + ω^β with γ < α; better: use Ordinal.log ω α
      -- Wait: let's extract the LEADING ω^e directly via Ordinal.log!
      set e := Ordinal.log ω α
      have hpow_le : (ω : O) ^ e ≤ α := Ordinal.opow_log_le_self ω (ne_of_gt hαpos)
      set r := α - (ω : O) ^ e
      have hr_lt : r < α := by
        have hr_le : r ≤ α := Ordinal.sub_le_self α _
        rcases eq_or_lt_of_le hr_le with hreq | hlt
        · exfalso
          have hadd : (ω : O) ^ e + α = α := by
            have := Ordinal.add_sub_cancel_of_le hpow_le
            change (ω : O) ^ e + r = α at this
            rwa [hreq] at this
          have hmul : ∀ n : ℕ, (ω : O) ^ e * (n : O) ≤ α := by
            intro n
            induction n with
            | zero => simp
            | succ k ih =>
              calc (ω : O) ^ e * ((k + 1 : ℕ) : O)
                  = (ω : O) ^ e * ((1 : O) + (k : O)) := by
                    congr 1; exact_mod_cast (Nat.add_comm k 1)
                _ = (ω : O) ^ e + (ω : O) ^ e * (k : O) := by rw [mul_add, mul_one]
                _ ≤ (ω : O) ^ e + α := add_le_add le_rfl ih
                _ = α := hadd
          have hα_lt : α < (ω : O) ^ e * ω := by
            simpa [Ordinal.opow_add, Ordinal.opow_one] using
              Ordinal.lt_opow_succ_log_self one_lt_omega0 α
          have hq_lt : α / (ω : O) ^ e < ω := by
            by_contra hle
            have h1 : (ω : O) ^ e * ω ≤ (ω : O) ^ e * (α / (ω : O) ^ e) :=
              mul_le_mul_right (not_lt.mp hle) _
            exact not_lt.mpr (h1.trans (Ordinal.mul_div_le α _)) hα_lt
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq_lt
          have hlt_succ : α < (ω : O) ^ e * ((n + 1 : ℕ) : O) := by
            have := Ordinal.lt_mul_succ_div α (ne_of_gt (Ordinal.opow_pos e omega0_pos))
            simpa [hn, Nat.cast_succ] using this
          exact not_lt.mpr (hmul (n + 1)) hlt_succ
        · exact hlt
      obtain ⟨ds, hds_all, hds_pw, hds_sum⟩ := ih r hr_lt
      refine ⟨(ω : O) ^ e :: ds, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact addIndecomp_opow_omega e
        · exact hds_all d hd'
      · refine List.pairwise_cons.mpr ⟨fun d hd => ?_, hds_pw⟩
        have hd_le_r : d ≤ r := by
          rw [← hds_sum]
          clear hds_sum hds_pw hds_all
          induction ds with
          | nil => simp at hd
          | cons a as iha =>
            rcases List.mem_cons.mp hd with rfl | hd'
            · simp only [List.sum_cons]; exact le_self_add
            · exact (iha hd').trans (by simp only [List.sum_cons]; exact le_add_self)
        by_contra hgt
        have hlt : (ω : O) ^ e < d := not_le.mp hgt
        have hr_lt_pow : r < (ω : O) ^ (e + 1) := by
          have hα_lt : α < (ω : O) ^ (e + 1) := Ordinal.lt_opow_succ_log_self one_lt_omega0 α
          exact (Ordinal.sub_le_self α _).trans_lt hα_lt
        obtain ⟨e', he'⟩ := addIndecomp_iff_exists_opow.mp (hds_all d hd)
        have he_lt : e < e' := by
          by_contra hle
          have h1 : (ω : O) ^ e' ≤ (ω : O) ^ e :=
            (Ordinal.isNormal_opow one_lt_omega0).monotone (not_lt.mp hle)
          exact not_lt.mpr (he' ▸ h1) hlt
        have he1_le : e + 1 ≤ e' := Order.add_one_le_of_lt he_lt
        have hpow_le_d : (ω : O) ^ (e + 1) ≤ d :=
          he' ▸ (Ordinal.isNormal_opow one_lt_omega0).monotone he1_le
        exact not_lt.mpr (hpow_le_d.trans hd_le_r) hr_lt_pow
      · simp only [List.sum_cons, hds_sum]
        exact Ordinal.add_sub_cancel_of_le hpow_le

/-- Helper: for any `α < canonicalAnswer 2`, there is a nonempty incompressible set `X` with
`α ∈ X.image kIndex` and `∀ x ∈ X, kIndex x ≤ α`. -/
theorem exists_incompressible_reaching_kIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) :
    ∃ X : Finset O, X.Nonempty ∧ IsIncompressible rows X ∧
      α ∈ X.image kIndex ∧ ∀ x ∈ X, kIndex x ≤ α := by
  by_cases hfin : α < ω
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
    obtain ⟨hinc, himg⟩ := lemma_6_6_claim2 (rows := rows) n
    refine ⟨natRangeOrd n, ⟨(n : O), Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩⟩,
      hinc, ?_, ?_⟩
    · rw [himg]; exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [kIndex_nat i]
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · have hωα : ω ≤ α := not_lt.mp hfin
    obtain ⟨ds, hds_all, hds_pw, hds_sum⟩ := exists_cnf_list α
    have hne : ds ≠ [] := by
      rintro rfl; simp at hds_sum; subst hds_sum
      exact not_lt.mpr hωα omega0_pos
    have hhead : 1 < ds.head hne := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons a rest =>
        simp only [List.head_cons]
        by_contra hle
        have ha1 : a = 1 := le_antisymm (not_lt.mp hle) (Order.one_le_iff_pos.mpr (hds_all a (List.mem_cons_self ..)).1)
        have hall1 : ∀ d ∈ a :: rest, d = 1 := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact ha1
          · have hda : d ≤ a := (List.pairwise_cons.mp hds_pw).1 d hd'
            exact le_antisymm (hda.trans (le_of_eq ha1)) (Order.one_le_iff_pos.mpr (hds_all d hd).1)
        have hsum_nat : ∀ l : List O, (∀ d ∈ l, d = 1) → l.sum = (l.length : O) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons b bs ih =>
            intro hl
            rw [List.sum_cons, hl b (List.mem_cons_self ..),
              ih (fun d hd => hl d (List.mem_cons_of_mem b hd)),
              List.length_cons, Nat.cast_succ]
            exact_mod_cast Nat.add_comm 1 bs.length
        rw [hsum_nat (a :: rest) hall1] at hds_sum
        exact not_lt.mpr (hds_sum ▸ hωα) (natCast_lt_omega0 _)
    obtain ⟨X, hXne, hXinc, hXimg⟩ := lemma_6_6_claim3 hR ds hne hds_all hhead (hds_sum ▸ hα)
    refine ⟨X, hXne, hXinc, ?_, ?_⟩
    · rw [hXimg, ← hds_sum]; simpa using sum_mem_prefixSums 0 hne
    · intro x hx
      have hmem : kIndex x ∈ prefixSums 0 ds := hXimg ▸ Finset.mem_image_of_mem kIndex hx
      simpa [hds_sum] using mem_prefixSums_le_sum 0 ds hmem

/-- **Carlson (2016) Part I Lemma 6.6 (`ρ = 1`):**
If `K` is a finite set of ordinals `< canonicalAnswer 2` closed under finite predecessors
(`n + 1 ∈ K → {0, ..., n} ⊆ K`) and Cantor-normal-form prefix sums, then there exists a finite
incompressible set `X` with `X.image kIndex = K`. -/
theorem lemma_6_6 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (K : Finset O) (hKlt : ∀ α ∈ K, α < canonicalAnswer 2)
    (hKnat : ∀ n : ℕ, ((n + 1 : ℕ) : O) ∈ K → ∀ i ≤ n, (i : O) ∈ K)
    (hKcnf : ∀ (ds : List O) (hne : ds ≠ []),
      (∀ d ∈ ds, AddIndecomp d) → ds.Pairwise (· ≥ ·) → 1 < ds.head hne →
      ds.sum ∈ K → ∀ x ∈ prefixSums 0 ds, x ∈ K) :
    ∃ X : Finset O, IsIncompressible rows X ∧ X.image kIndex = K := by
  -- For each α ∈ K, build an incompressible set X_α with α ∈ X_α.image kIndex ⊆ K
  have hpiece : ∀ α ∈ K, ∃ X : Finset O, IsIncompressible rows X ∧
      α ∈ X.image kIndex ∧ X.image kIndex ⊆ K := by
    intro α hαK
    by_cases hfin : α < ω
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
      obtain ⟨hinc, himg⟩ := lemma_6_6_claim2 (rows := rows) n
      refine ⟨natRangeOrd n, hinc, ?_, ?_⟩
      · rw [himg]; exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
      · rw [himg]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with rfl | hilt
        · exact hαK
        · cases n with
          | zero => omega
          | succ m => exact hKnat m hαK i (Nat.le_of_lt_succ hilt)
    · have hωα : ω ≤ α := not_lt.mp hfin
      obtain ⟨ds, hds_all, hds_pw, hds_sum⟩ := exists_cnf_list α
      have hne : ds ≠ [] := by
        rintro rfl; simp at hds_sum; subst hds_sum
        exact not_lt.mpr hωα omega0_pos
      have hhead : 1 < ds.head hne := by
        cases ds with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp only [List.head_cons]
          by_contra hle
          have ha1 : a = 1 := le_antisymm (not_lt.mp hle) (Order.one_le_iff_pos.mpr (hds_all a (List.mem_cons_self ..)).1)
          have hall1 : ∀ d ∈ a :: rest, d = 1 := by
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact ha1
            · exact le_antisymm (((List.pairwise_cons.mp hds_pw).1 d hd').trans (le_of_eq ha1))
                (Order.one_le_iff_pos.mpr (hds_all d hd).1)
          have hsum_nat : ∀ l : List O, (∀ d ∈ l, d = 1) → l.sum = (l.length : O) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons b bs ih =>
              intro hl
              rw [List.sum_cons, hl b (List.mem_cons_self ..),
                ih (fun d hd => hl d (List.mem_cons_of_mem b hd)),
                List.length_cons, Nat.cast_succ]
              exact_mod_cast Nat.add_comm 1 bs.length
          rw [hsum_nat (a :: rest) hall1] at hds_sum
          exact not_lt.mpr (hds_sum ▸ hωα) (natCast_lt_omega0 _)
      obtain ⟨X, _, hXinc, hXimg⟩ := lemma_6_6_claim3 hR ds hne hds_all hhead (hds_sum ▸ hKlt α hαK)
      refine ⟨X, hXinc, ?_, ?_⟩
      · rw [hXimg, ← hds_sum]; simpa using sum_mem_prefixSums 0 hne
      · rw [hXimg]
        exact fun x hx => hKcnf ds hne hds_all hds_pw hhead (hds_sum ▸ hαK) x hx
  choose f hf_inc hf_mem hf_sub using hpiece
  -- Take finite union over K using Finset.induction
  have hunion : ∀ S : Finset O, (hSK : S ⊆ K) →
      ∃ X : Finset O, IsIncompressible rows X ∧ S ⊆ X.image kIndex ∧ X.image kIndex ⊆ K := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, ⟨isCovering_id rows ∅, fun _ _ _ h => by simp at h⟩,
        Finset.empty_subset _, Finset.empty_subset _⟩
    | insert a s ha ih =>
      intro hSK
      obtain ⟨X, hXinc, hsX, hXK⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hSK)
      have haK : a ∈ K := hSK (Finset.mem_insert_self a s)
      refine ⟨f a haK ∪ X, lemma_6_4_1 (hf_inc a haK) hXinc, ?_, ?_⟩
      · intro x hx
        rw [Finset.image_union]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Finset.mem_union_left _ (hf_mem x haK)
        · exact Finset.mem_union_right _ (hsX hxs)
      · rw [Finset.image_union]
        exact Finset.union_subset (hf_sub a haK) hXK
  obtain ⟨X, hXinc, hKX, hXK⟩ := hunion K Finset.Subset.rfl
  exact ⟨X, hXinc, Finset.Subset.antisymm hXK hKX⟩

/-- **Carlson (2016) Part I Lemma 6.7 (`ρ = 1`):**
Every nonempty finite set `X ⊆ coreBound` extends to a finite incompressible set `X⁺ ⊇ X`
with `∀ x ∈ X⁺, kIndex x ≤ max_{y ∈ X} kIndex y` (same maximum `kIndex`). -/
theorem lemma_6_7 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X : Finset O} (hX : X.Nonempty) (hXlt : ∀ x ∈ X, x < coreBound) :
    ∃ Xplus : Finset O, IsIncompressible rows Xplus ∧ X ⊆ Xplus ∧
      ∀ x ∈ Xplus, kIndex x ≤ (X.image kIndex).max' (hX.image kIndex) := by
  set M := (X.image kIndex).max' (hX.image kIndex)
  -- Build an incompressible set X₀ whose kIndex-image contains X.image kIndex and is ≤ M
  have hpiece : ∀ x ∈ X, ∃ S : Finset O, IsIncompressible rows S ∧
      kIndex x ∈ S.image kIndex ∧ ∀ s ∈ S, kIndex s ≤ M := by
    intro x hx
    have hkx_lt : kIndex x < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr (hXlt x hx)
    obtain ⟨S, _, hSinc, hSmem, hSle⟩ := exists_incompressible_reaching_kIndex hR hkx_lt
    have hkx_le : kIndex x ≤ M := Finset.le_max' (X.image kIndex) (kIndex x) (Finset.mem_image_of_mem kIndex hx)
    exact ⟨S, hSinc, hSmem, fun s hs => (hSle s hs).trans hkx_le⟩
  choose f hf_inc hf_mem hf_le using hpiece
  have hbuild : ∀ U : Finset O, (hUX : U ⊆ X) →
      ∃ S : Finset O, IsIncompressible rows S ∧
        (∀ u ∈ U, kIndex u ∈ S.image kIndex) ∧ ∀ s ∈ S, kIndex s ≤ M := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, ⟨isCovering_id rows ∅, fun _ _ _ h => by simp at h⟩,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    | insert a u ha ih =>
      intro hUX
      obtain ⟨S, hSinc, huS, hSle⟩ := ih (Finset.Subset.trans (Finset.subset_insert a u) hUX)
      have haX : a ∈ X := hUX (Finset.mem_insert_self a u)
      refine ⟨f a haX ∪ S, lemma_6_4_1 (hf_inc a haX) hSinc, fun z hz => ?_, fun s hs => ?_⟩
      · rw [Finset.image_union]
        rcases Finset.mem_insert.mp hz with rfl | hzu
        · exact Finset.mem_union_left _ (hf_mem z haX)
        · exact Finset.mem_union_right _ (huS z hzu)
      · rcases Finset.mem_union.mp hs with h1 | h2
        · exact hf_le a haX s h1
        · exact hSle s h2
  obtain ⟨S₀, hS₀inc, hS₀mem, hS₀le⟩ := hbuild X Finset.Subset.rfl
  -- Insert kappaVal rows α for every α ∈ S₀.image kIndex using Lemma 6.4(3)
  have haddκ : ∀ A : Finset O, (∀ α ∈ A, ∃ s ∈ S₀, s ∈ CompI rows α ∧ α < canonicalAnswer 2) →
      ∃ S₁ : Finset O, IsIncompressible rows S₁ ∧ S₀ ⊆ S₁ ∧
        (∀ α ∈ A, kappaVal rows α ∈ S₁) ∧
        (∀ s ∈ S₁, kIndex s ∈ S₀.image kIndex) ∧
        ∀ s ∈ S₁, kIndex s ≤ M := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨S₀, hS₀inc, Finset.Subset.rfl, fun _ h => by simp at h,
        fun s hs => Finset.mem_image_of_mem kIndex hs, hS₀le⟩
    | insert α A' hαA ih =>
      intro hA
      obtain ⟨S₁, hS₁inc, hS₀S₁, hA'κ, hS₁img, hS₁le⟩ :=
        ih (fun β hβ => hA β (Finset.mem_insert_of_mem hβ))
      obtain ⟨s₀, hs₀, hs₀comp, hαlt⟩ := hA α (Finset.mem_insert_self α A')
      refine ⟨insert (kappaVal rows α) S₁,
        lemma_6_4_3 hR hS₁inc hαlt (hS₀S₁ hs₀) hs₀comp,
        Finset.Subset.trans hS₀S₁ (Finset.subset_insert _ _),
        fun β hβ => ?_, fun s hs => ?_, fun s hs => ?_⟩
      · rcases Finset.mem_insert.mp hβ with rfl | hβ'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hA'κ β hβ')
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · rw [kIndex_kappaVal hR hαlt, ← (kIndex_eq_iff_mem_compI hR hαlt).mpr hs₀comp]
          exact Finset.mem_image_of_mem kIndex hs₀
        · exact hS₁img s hs'
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · rw [kIndex_kappaVal hR hαlt, ← (kIndex_eq_iff_mem_compI hR hαlt).mpr hs₀comp]
          exact hS₀le s₀ hs₀
        · exact hS₁le s hs'
  have hAcond : ∀ α ∈ S₀.image kIndex, ∃ s ∈ S₀, s ∈ CompI rows α ∧ α < canonicalAnswer 2 := by
    intro α hα
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hα
    have hslt : s < coreBound := incompressibleCovering_lt_coreBound hR hS₀inc hs
    have hklt : kIndex s < canonicalAnswer 2 := kIndex_lt_canonicalAnswer_iff.mpr hslt
    exact ⟨s, hs, (kIndex_eq_iff_mem_compI hR hklt).mp rfl, hklt⟩
  obtain ⟨S₁, hS₁inc, hS₀S₁, hS₁κ, hS₁img, hS₁le⟩ := haddκ (S₀.image kIndex) hAcond
  have hS₁_hasκ : ∀ α < canonicalAnswer 2, (∃ s ∈ S₁, s ∈ CompI rows α) → kappaVal rows α ∈ S₁ := by
    intro α hα ⟨s, hs, hscomp⟩
    have hαeq : kIndex s = α := (kIndex_eq_iff_mem_compI hR hα).mpr hscomp
    exact hS₁κ α (hαeq ▸ hS₁img s hs)
  have hXsub : ∀ x ∈ X, ∃ s ∈ S₁, kIndex x = kIndex s := by
    intro x hx
    obtain ⟨s, hs₀, hkeq⟩ := Finset.mem_image.mp (hS₀mem x hx)
    exact ⟨s, hS₀S₁ hs₀, hkeq.symm⟩
  refine ⟨S₁ ∪ X, lemma_6_4_4 hR hS₁inc hS₁_hasκ hXsub, Finset.subset_union_right, fun z hz => ?_⟩
  rcases Finset.mem_union.mp hz with hz1 | hzX
  · exact hS₁le z hz1
  · exact Finset.le_max' (X.image kIndex) (kIndex z) (Finset.mem_image_of_mem kIndex hzX)

end CarlsonPartISection6

/-! ## Section 3: Carlson (2016) Part II §2 — Local Incompressibility (`ρ = 1`) -/

section CarlsonPartIISection2

/-! ### RTSI Corollaries for Small Intervals `[κ_α · q, κ_α · (q + 1))` -/

/-- **RTSI Corollary 1:** No `rows 1`-edge leaves the open interior `(κ_α · q, κ_α · (q + 1))`
to `≥ κ_α · (q + 1)`. -/
theorem rtsi_not_rowOne_leave {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (q χ y : O) (hχ0 : 0 < χ) (hχlt : χ < kappaVal rows α)
    (hy : kappaVal rows α * q + kappaVal rows α ≤ y) :
    ¬ rows 1 (kappaVal rows α * q + χ) y := by
  intro h1
  have hlt : kappaVal rows α * q + χ ≤ kappaVal rows α * q + kappaVal rows α :=
    add_le_add_right hχlt.le _
  have h1mid : rows 1 (kappaVal rows α * q + χ) (kappaVal rows α * q + kappaVal rows α) :=
    (laws hR).between h1 hlt hy
  have h1χ : rows 1 χ (kappaVal rows α) :=
    (smallInterval_recurrence hR h1α hα hInd q χ (kappaVal rows α) hχ0 hχlt.le le_rfl).1.mp h1mid
  exact (kappaVal_spec hR hα).1 χ hχlt h1χ

/-- **RTSI Corollary 2:** No `rows 2`-edge enters `(κ_α · q, κ_α · (q + 1))` from `≤ κ_α · q`. -/
theorem rtsi_not_rowTwo_enter {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    (q u χ : O) (hu : u ≤ kappaVal rows α * q) (hχ0 : 0 < χ) (hχlt : χ < kappaVal rows α) :
    ¬ rows 2 u (kappaVal rows α * q + χ) :=
  smallInterval_noRow2Across hR h1α hα hInd q u hu (kappaVal rows α * q + χ)
    (lt_add_of_pos_right _ hχ0) (add_lt_add_right hχlt _)

/-- **RTSI Corollary 3:** For `q₁ ≤ q₂` and `0 < χ < κ_α`, `rows 1 (κ_α · q₁) (κ_α · q₂ + χ)`
holds iff `rows 1 (κ_α · q₁) (κ_α · q₂ + κ_{kIndex χ})`. -/
theorem rtsi_rowOne_base_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {q₁ q₂ χ : O} (hq : q₁ ≤ q₂) (hχ0 : 0 < χ) (hχlt : χ < kappaVal rows α) :
    rows 1 (kappaVal rows α * q₁) (kappaVal rows α * q₂ + χ) ↔
      rows 1 (kappaVal rows α * q₁) (kappaVal rows α * q₂ + kappaVal rows (kIndex χ)) := by
  set κ := kappaVal rows α
  set γ := kIndex χ
  have hγα : γ < α := (lt_kappaVal_iff_kIndex_lt hR hα).mp hχlt
  have hγlt : γ < canonicalAnswer 2 := hγα.trans hα
  have hγpos : 0 < γ := by
    by_contra h0
    have hγ0 : γ = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hχle : χ ≤ lhVal 0 := hγ0 ▸ ((kIndex_eq_iff_mem_compI hR hγlt).mp rfl).2
    rw [lhVal_zero] at hχle
    exact not_lt.mpr hχle hχ0
  have hκγ_pos : 0 < kappaVal rows γ := by
    rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR hγpos hγlt
  have hmem : χ ∈ CompI rows γ := (kIndex_eq_iff_mem_compI hR hγlt).mp rfl
  have h1γ : rows 1 (kappaVal rows γ) χ :=
    (component_mem_iff (laws hR) (kappaVal_spec hR hγlt).2.1 χ).mpr hmem
  have h1shift : rows 1 (κ * q₂ + kappaVal rows γ) (κ * q₂ + χ) :=
    (smallInterval_recurrence hR h1α hα hInd q₂ (kappaVal rows γ) χ hκγ_pos hmem.1 hχlt.le).1.mpr h1γ
  have hqle : κ * q₁ ≤ κ * q₂ := mul_le_mul_right hq κ
  constructor
  · intro h1
    exact (laws hR).between h1 (hqle.trans le_self_add) (add_le_add_right hmem.1 _)
  · intro h1
    exact (laws hR).trans h1 h1shift

/-! ### Interval Decomposition & Local Incompressibility (Carlson Part II Definition 2.1) -/

/-- Largest multiple of `κ` that is `≤ x`. -/
noncomputable def baseOf (κ x : O) : O := κ * (x / κ)

/-- The set `M` of multiples of `κ` whose small interval `[μ, μ + κ)` intersects `X`. -/
noncomputable def baseSet (κ : O) (X : Finset O) : Finset O := X.image (baseOf κ)

/-- The fiber `R_μ ⊆ κ` of `X` above `μ`: `{χ < κ | μ + χ ∈ X}`. -/
noncomputable def fiber (κ : O) (X : Finset O) (μ : O) : Finset O :=
  (X.filter (fun x => baseOf κ x = μ)).image (fun x => x % κ)

/-- **Carlson (2016) Part II Definition 2.1 (`ρ = 1`):**
`X` is locally incompressible modulo `κ` if for every `μ ∈ baseSet κ X`,
`0 ∈ fiber κ X μ` and `fiber κ X μ` is incompressible. -/
def IsLocallyIncompressible (rows : Rows) (κ : O) (X : Finset O) : Prop :=
  ∀ μ ∈ baseSet κ X, (0 : O) ∈ fiber κ X μ ∧ IsIncompressible rows (fiber κ X μ)

private theorem ord_add_left_cancel {a b c : O} (h : a + b = a + c) : b = c := by
  have := congrArg (· - a) h
  simpa [Ordinal.add_sub_cancel] using this

private theorem ord_add_lt_add_iff_left {a b c : O} : a + b < a + c ↔ b < c :=
  ⟨fun h => by
    by_contra hle
    exact not_le.mpr h (add_le_add_right (not_lt.mp hle) a),
   fun h => add_lt_add_right h a⟩

private theorem ord_lt_add_iff_pos_right {a b : O} : a < a + b ↔ 0 < b := by
  simp

private theorem ord_div_mono {κ x y : O} (hκ : 0 < κ) (hxy : x ≤ y) : x / κ ≤ y / κ := by
  by_contra hlt
  have h1 : y / κ + 1 ≤ x / κ := Order.add_one_le_of_lt (not_le.mp hlt)
  have h2 : y < κ * (y / κ + 1) := Ordinal.lt_mul_succ_div y (ne_of_gt hκ)
  have h3 : κ * (y / κ + 1) ≤ κ * (x / κ) := mul_le_mul_right h1 κ
  exact not_lt.mpr ((h3.trans (Ordinal.mul_div_le x κ)).trans hxy) h2

private theorem lhVal_le_of_le {α β : O} (hαβ : α ≤ β) (hβ : β < canonicalAnswer 2) :
    lhVal α ≤ lhVal β := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact le_rfl
  · exact (lhVal_strictMono hlt hβ).le

theorem baseOf_add_mod (κ x : O) : baseOf κ x + x % κ = x :=
  Ordinal.div_add_mod x κ

theorem baseOf_le (κ x : O) : baseOf κ x ≤ x := by
  calc baseOf κ x = baseOf κ x + 0 := (add_zero _).symm
    _ ≤ baseOf κ x + x % κ := add_le_add_right bot_le _
    _ = x := baseOf_add_mod κ x

theorem mod_lt_of_pos {κ : O} (hκ : 0 < κ) (x : O) : x % κ < κ :=
  Ordinal.mod_lt x (ne_of_gt hκ)

theorem baseOf_mul_add {κ : O} (hκ : 0 < κ) (q χ : O) (hχ : χ < κ) :
    baseOf κ (κ * q + χ) = κ * q ∧ (κ * q + χ) % κ = χ := by
  have hdiv : (κ * q + χ) / κ = q := by
    apply le_antisymm
    · by_contra hgt
      have h1 : q + 1 ≤ (κ * q + χ) / κ := Order.add_one_le_of_lt (not_le.mp hgt)
      have h2 : κ * q + κ ≤ κ * ((κ * q + χ) / κ) := by
        calc κ * q + κ = κ * (q + 1) := by rw [mul_add, mul_one]
          _ ≤ κ * ((κ * q + χ) / κ) := mul_le_mul_right h1 κ
      have h3 : κ * q + κ ≤ κ * q + χ := h2.trans (Ordinal.mul_div_le _ κ)
      exact not_lt.mpr h3 (add_lt_add_right hχ _)
    · by_contra hlt
      have h1 : (κ * q + χ) / κ + 1 ≤ q := Order.add_one_le_of_lt (not_le.mp hlt)
      have h2 : κ * q + χ < κ * ((κ * q + χ) / κ + 1) :=
        Ordinal.lt_mul_succ_div (κ * q + χ) (ne_of_gt hκ)
      have h3 : κ * ((κ * q + χ) / κ + 1) ≤ κ * q := mul_le_mul_right h1 κ
      have h4 : κ * q ≤ κ * q + χ := le_self_add
      exact lt_irrefl _ (h2.trans_le (h3.trans h4))
  have hmod : (κ * q + χ) % κ = χ := by
    have h1 := Ordinal.div_add_mod (κ * q + χ) κ
    rw [hdiv] at h1
    exact ord_add_left_cancel h1
  exact ⟨by simp [baseOf, hdiv], hmod⟩

theorem baseOf_mono {κ : O} (hκ : 0 < κ) {x y : O} (hxy : x ≤ y) :
    baseOf κ x ≤ baseOf κ y :=
  mul_le_mul_right (ord_div_mono hκ hxy) κ

theorem mem_baseSet_exists_q {κ : O} {X : Finset O} {μ : O} (hμ : μ ∈ baseSet κ X) :
    ∃ q : O, μ = κ * q := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hμ
  exact ⟨x / κ, rfl⟩

theorem mem_fiber_lt {κ : O} (hκ : 0 < κ) {X : Finset O} {μ χ : O} (hχ : χ ∈ fiber κ X μ) :
    χ < κ := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hχ
  exact mod_lt_of_pos hκ x

theorem mem_fiber_iff {κ : O} (hκ : 0 < κ) {X : Finset O} {q χ : O} (hχ : χ < κ) :
    χ ∈ fiber κ X (κ * q) ↔ κ * q + χ ∈ X := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxX, hbase⟩, rfl⟩
    rwa [← hbase, baseOf_add_mod]
  · intro hmem
    refine ⟨κ * q + χ, ⟨hmem, (baseOf_mul_add hκ q χ hχ).1⟩, (baseOf_mul_add hκ q χ hχ).2⟩

theorem add_mem_of_mem_fiber {κ : O} {X : Finset O} {μ χ : O} (hχ : χ ∈ fiber κ X μ) :
    μ + χ ∈ X := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hχ
  obtain ⟨hxX, hbase⟩ := Finset.mem_filter.mp hx
  rwa [← hbase, baseOf_add_mod]

theorem mod_mem_fiber {κ : O} {X : Finset O} {x : O} (hx : x ∈ X) :
    x % κ ∈ fiber κ X (baseOf κ x) :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

theorem fiber_nonempty {κ : O} {X : Finset O} {μ : O} (hμ : μ ∈ baseSet κ X) :
    (fiber κ X μ).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hμ
  exact ⟨x % κ, mod_mem_fiber hx⟩

theorem baseOf_add_le_of_lt {κ : O} (_hκ : 0 < κ) {μ₁ μ₂ : O}
    (h1 : ∃ q₁, μ₁ = κ * q₁) (h2 : ∃ q₂, μ₂ = κ * q₂) (hlt : μ₁ < μ₂) :
    μ₁ + κ ≤ μ₂ := by
  obtain ⟨q₁, rfl⟩ := h1
  obtain ⟨q₂, rfl⟩ := h2
  have hq : q₁ < q₂ := by
    by_contra hle
    exact not_lt.mpr (mul_le_mul_right (not_lt.mp hle) κ) hlt
  calc κ * q₁ + κ = κ * (q₁ + 1) := by rw [mul_add, mul_one]
    _ ≤ κ * q₂ := mul_le_mul_right (Order.add_one_le_of_lt hq) κ

/-! ### Carlson (2016) Part II Lemma 2.2 (Parts 1, 2, 3) -/

/-- Helper: any covering `g` of `S ⊆ κ_α` that is either incompressible or `id` satisfies
`kIndex (g χ) ≤ kIndex χ`, `g χ < κ_α`, and `g 0 = 0` when `0 ∈ S`. -/
private theorem fiber_map_props {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α < canonicalAnswer 2) {S : Finset O}
    (hS : ∀ χ ∈ S, χ < kappaVal rows α) {g : O → O}
    (hg : IsIncompressibleCovering rows S g ∨ ∀ χ ∈ S, g χ = χ) :
    IsCovering rows S g ∧
    (∀ χ ∈ S, kIndex (g χ) ≤ kIndex χ) ∧
    (∀ χ ∈ S, g χ < kappaVal rows α) ∧
    (∀ χ ∈ S, χ = 0 → g χ = 0) := by
  have hcov : IsCovering rows S g := by
    rcases hg with hinc | hid
    · exact hinc.1
    · refine ⟨fun a ha b hb hab => by rw [hid a ha, hid b hb]; exact hab,
        fun a ha b hb h1 => by rw [hid a ha, hid b hb]; exact h1,
        fun a ha b hb h2 => by rw [hid a ha, hid b hb]; exact h2⟩
  have hkle : ∀ χ ∈ S, kIndex (g χ) ≤ kIndex χ := by
    intro χ hχ
    rcases hg with hinc | hid
    · exact hinc.2 id (isCovering_id rows S) χ hχ
    · rw [hid χ hχ]
  have hlt : ∀ χ ∈ S, g χ < kappaVal rows α := by
    intro χ hχ
    exact (lt_kappaVal_iff_kIndex_lt hR hα).mpr
      ((hkle χ hχ).trans_lt ((lt_kappaVal_iff_kIndex_lt hR hα).mp (hS χ hχ)))
  have hzero : ∀ χ ∈ S, χ = 0 → g χ = 0 := by
    intro χ hχ hχ0
    subst hχ0
    have hk0 : kIndex (g 0) ≤ 0 := (hkle 0 hχ).trans (le_of_eq kIndex_zero)
    have hlt_cb : g 0 < coreBound := (hlt 0 hχ).trans (kappaVal_lt_coreBound hR hα)
    have hle : g 0 ≤ lhVal 0 :=
      (kIndex_spec_of_lt_coreBound hlt_cb).2.trans
        (lhVal_le_of_le hk0 ((bot_le : (0 : O) ≤ α).trans_lt hα))
    rw [lhVal_zero] at hle
    exact le_antisymm hle bot_le
  exact ⟨hcov, hkle, hlt, hzero⟩

/-- **Carlson (2016) Part II Lemma 2.2(1) (`ρ = 1`):**
If for each `μ ∈ baseSet κ_α X`, `h_μ` is either an incompressible covering of `fiber κ_α X μ`
or the identity on `fiber κ_α X μ`, then the assembled map `x ↦ baseOf κ_α x + h_μ (baseOf κ_α x) (x % κ_α)`
is a covering of `X`. -/
theorem lemma_2_2_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {X : Finset O} (hμ : O → O → O)
    (hhμ : ∀ μ ∈ baseSet (kappaVal rows α) X,
      IsIncompressibleCovering rows (fiber (kappaVal rows α) X μ) (hμ μ) ∨
      ∀ χ ∈ fiber (kappaVal rows α) X μ, hμ μ χ = χ) :
    IsCovering rows X (fun x => baseOf (kappaVal rows α) x + hμ (baseOf (kappaVal rows α) x) (x % kappaVal rows α)) := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := (kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).mpr hInd |>.1
  have hprops : ∀ μ ∈ baseSet κ X,
      IsCovering rows (fiber κ X μ) (hμ μ) ∧
      (∀ χ ∈ fiber κ X μ, kIndex (hμ μ χ) ≤ kIndex χ) ∧
      (∀ χ ∈ fiber κ X μ, hμ μ χ < κ) ∧
      (∀ χ ∈ fiber κ X μ, χ = 0 → hμ μ χ = 0) :=
    fun μ hμM => fiber_map_props hR hα (fun χ hχ => mem_fiber_lt hκ0 hχ) (hhμ μ hμM)
  let h : O → O := fun x => baseOf κ x + hμ (baseOf κ x) (x % κ)
  -- Helper for both rows 1 and rows 2
  have hrow : ∀ k : ℕ, (hk : k = 1 ∨ k = 2) → ∀ a ∈ X, ∀ b ∈ X, rows k a b → rows k (h a) (h b) := by
    intro k hk a ha b hb hrab
    rcases eq_or_lt_of_le (show a ≤ b from by
      rcases hk with rfl | rfl
      · exact (laws hR).le hrab
      · exact (laws hR).le (rows2_rows1 hR hrab)) with rfl | hab
    · rcases hk with rfl | rfl
      · exact (laws hR).refl _
      · exact rows_refl hR (by decide) (by decide) _
    set μ₁ := baseOf κ a; set χ₁ := a % κ
    set μ₂ := baseOf κ b; set χ₂ := b % κ
    have hμ₁M : μ₁ ∈ baseSet κ X := Finset.mem_image_of_mem _ ha
    have hμ₂M : μ₂ ∈ baseSet κ X := Finset.mem_image_of_mem _ hb
    have hχ₁F : χ₁ ∈ fiber κ X μ₁ := mod_mem_fiber ha
    have hχ₂F : χ₂ ∈ fiber κ X μ₂ := mod_mem_fiber hb
    have ha_eq : μ₁ + χ₁ = a := baseOf_add_mod κ a
    have hb_eq : μ₂ + χ₂ = b := baseOf_add_mod κ b
    have hμ_le : μ₁ ≤ μ₂ := baseOf_mono hκ0 hab.le
    rcases eq_zero_or_pos χ₁ with hχ₁0 | hχ₁pos
    · -- Case χ₁ = 0: h a = μ₁
      have hha : h a = μ₁ := by
        change μ₁ + hμ μ₁ χ₁ = μ₁
        rw [(hprops μ₁ hμ₁M).2.2.2 χ₁ hχ₁F hχ₁0, add_zero]
      have ha_is_μ₁ : a = μ₁ := by rw [← ha_eq, hχ₁0, add_zero]
      rcases eq_zero_or_pos χ₂ with hχ₂0 | hχ₂pos
      · have hhb : h b = μ₂ := by
          change μ₂ + hμ μ₂ χ₂ = μ₂
          rw [(hprops μ₂ hμ₂M).2.2.2 χ₂ hχ₂F hχ₂0, add_zero]
        have hb_is_μ₂ : b = μ₂ := by rw [← hb_eq, hχ₂0, add_zero]
        rwa [hha, hhb, ← ha_is_μ₁, ← hb_is_μ₂]
      · -- χ₁ = 0, χ₂ > 0
        have hχ₂lt : χ₂ < κ := mod_lt_of_pos hκ0 b
        rcases hk with rfl | rfl
        · -- k = 1: use RTSI + kIndex(hμ μ₂ χ₂) ≤ kIndex χ₂
          set γ := kIndex χ₂
          have hγα : γ < α := (lt_kappaVal_iff_kIndex_lt hR hα).mp hχ₂lt
          have hγlt : γ < canonicalAnswer 2 := hγα.trans hα
          have hγpos : 0 < γ := by
            by_contra h0
            have hγ0 : γ = 0 := le_antisymm (not_lt.mp h0) bot_le
            have hle : χ₂ ≤ lhVal 0 := hγ0 ▸ ((kIndex_eq_iff_mem_compI hR hγlt).mp rfl).2
            rw [lhVal_zero] at hle
            exact not_lt.mpr hle hχ₂pos
          have hκγ_pos : 0 < kappaVal rows γ := by
            rw [← kappaVal_zero hR]; exact kappaVal_strictMono hR hγpos hγlt
          have hlhγ_lt : lhVal γ < κ :=
            (lhVal_lt_kappaVal_of_lt hR hγα hα)
          have h1base : rows 1 μ₁ (μ₂ + kappaVal rows γ) := by
            have hq : a / κ ≤ b / κ := ord_div_mono hκ0 hab.le
            have h1' : rows 1 (κ * (a / κ)) (κ * (b / κ) + χ₂) := by
              change rows 1 μ₁ (μ₂ + χ₂)
              rwa [← ha_is_μ₁, hb_eq]
            exact (rtsi_rowOne_base_iff hR h1α hα hInd hq hχ₂pos hχ₂lt).mp h1'
          have h1comp : rows 1 (μ₂ + kappaVal rows γ) (μ₂ + lhVal γ) :=
            (smallInterval_recurrence hR h1α hα hInd (b / κ) (kappaVal rows γ) (lhVal γ)
              hκγ_pos (kappaVal_le_lhVal hR hγlt) hlhγ_lt.le).1.mpr (kappaVal_spec hR hγlt).2.1.1
          have h1lh : rows 1 μ₁ (μ₂ + lhVal γ) := (laws hR).trans h1base h1comp
          have h_img_le : hμ μ₂ χ₂ ≤ lhVal γ := by
            have hlt_cb : hμ μ₂ χ₂ < coreBound :=
              ((hprops μ₂ hμ₂M).2.2.1 χ₂ hχ₂F).trans (kappaVal_lt_coreBound hR hα)
            have hk_le : kIndex (hμ μ₂ χ₂) ≤ γ := (hprops μ₂ hμ₂M).2.1 χ₂ hχ₂F
            exact (kIndex_spec_of_lt_coreBound hlt_cb).2.trans (lhVal_le_of_le hk_le hγlt)
          rw [hha]
          exact (laws hR).between h1lh (hμ_le.trans le_self_add) (add_le_add_right h_img_le _)
        · -- k = 2: impossible by rtsi_not_rowTwo_enter
          exfalso
          have h2' : rows 2 μ₁ (κ * (b / κ) + χ₂) := by rwa [ha_is_μ₁, ← hb_eq] at hrab
          exact rtsi_not_rowTwo_enter hR h1α hα hInd (b / κ) μ₁ χ₂ hμ_le hχ₂pos hχ₂lt h2'
    · -- Case χ₁ > 0: must have μ₁ = μ₂ by rtsi_not_rowOne_leave
      have hχ₁lt : χ₁ < κ := mod_lt_of_pos hκ0 a
      have hχ₂lt : χ₂ < κ := mod_lt_of_pos hκ0 b
      have hμ_eq : μ₁ = μ₂ := by
        rcases eq_or_lt_of_le hμ_le with heq | hlt
        · exact heq
        · exfalso
          have h1ab : rows 1 a b := by
            rcases hk with rfl | rfl
            · exact hrab
            · exact rows2_rows1 hR hrab
          have hbound : μ₁ + κ ≤ b :=
            (baseOf_add_le_of_lt hκ0 ⟨a / κ, rfl⟩ ⟨b / κ, rfl⟩ hlt).trans (baseOf_le κ b)
          exact rtsi_not_rowOne_leave hR h1α hα hInd (a / κ) χ₁ b hχ₁pos hχ₁lt hbound
            (by change rows 1 (μ₁ + χ₁) b; rwa [ha_eq])
      have hχlt : χ₁ < χ₂ := by
        have : μ₁ + χ₁ < μ₁ + χ₂ := by rwa [ha_eq, hμ_eq, hb_eq]
        exact ord_add_lt_add_iff_left.mp this
      have hχ₂F' : χ₂ ∈ fiber κ X μ₁ := hμ_eq ▸ hχ₂F
      have hrχ : rows k χ₁ χ₂ := by
        have hrec := smallInterval_recurrence hR h1α hα hInd (a / κ) χ₁ χ₂ hχ₁pos hχlt.le hχ₂lt.le
        have hr' : rows k (κ * (a / κ) + χ₁) (κ * (a / κ) + χ₂) := by
          change rows k (μ₁ + χ₁) (μ₁ + χ₂)
          rwa [ha_eq, hμ_eq, hb_eq]
        rcases hk with rfl | rfl
        · exact hrec.1.mp hr'
        · exact hrec.2.mp hr'
      have hcovμ := (hprops μ₁ hμ₁M).1
      have hlt_img : hμ μ₁ χ₁ < hμ μ₁ χ₂ := hcovμ.1 χ₁ hχ₁F χ₂ hχ₂F' hχlt
      have hr_img : rows k (hμ μ₁ χ₁) (hμ μ₁ χ₂) := by
        rcases hk with rfl | rfl
        · exact hcovμ.2.1 χ₁ hχ₁F χ₂ hχ₂F' hrχ
        · exact hcovμ.2.2 χ₁ hχ₁F χ₂ hχ₂F' hrχ
      have h1_img : rows 1 (hμ μ₁ χ₁) (hμ μ₁ χ₂) := by
        rcases hk with rfl | rfl
        · exact hr_img
        · exact rows2_rows1 hR hr_img
      have hpos_img : 0 < hμ μ₁ χ₁ := by
        rcases eq_zero_or_pos (hμ μ₁ χ₁) with h0 | hpos
        · exfalso
          rw [h0] at h1_img hlt_img
          exact hardWall_zero hR 0 le_rfl (hμ μ₁ χ₂) hlt_img h1_img
        · exact hpos
      have hlt_κ_img : hμ μ₁ χ₂ < κ := (hprops μ₁ hμ₁M).2.2.1 χ₂ hχ₂F'
      have hrec' := smallInterval_recurrence hR h1α hα hInd (a / κ) (hμ μ₁ χ₁) (hμ μ₁ χ₂)
        hpos_img hlt_img.le hlt_κ_img.le
      change rows k (μ₁ + hμ μ₁ χ₁) (μ₂ + hμ μ₂ χ₂)
      rw [← hμ_eq]
      rcases hk with rfl | rfl
      · exact hrec'.1.mpr hr_img
      · exact hrec'.2.mpr hr_img
  refine ⟨?_, hrow 1 (Or.inl rfl), hrow 2 (Or.inr rfl)⟩
  intro a ha b hb hab
  have hμ_le : baseOf κ a ≤ baseOf κ b := baseOf_mono hκ0 hab.le
  rcases eq_or_lt_of_le hμ_le with hμeq | hμlt
  · have hχlt : a % κ < b % κ := by
      have : baseOf κ a + a % κ < baseOf κ a + b % κ := by
        rw [baseOf_add_mod, hμeq, baseOf_add_mod]; exact hab
      exact ord_add_lt_add_iff_left.mp this
    change baseOf κ a + hμ (baseOf κ a) (a % κ) < baseOf κ b + hμ (baseOf κ b) (b % κ)
    rw [← hμeq]
    exact add_lt_add_right ((hprops (baseOf κ a) (Finset.mem_image_of_mem _ ha)).1.1
      (a % κ) (mod_mem_fiber ha) (b % κ) (hμeq ▸ mod_mem_fiber hb) hχlt) _
  · have hlt_κ : hμ (baseOf κ a) (a % κ) < κ :=
      (hprops (baseOf κ a) (Finset.mem_image_of_mem _ ha)).2.2.1 (a % κ) (mod_mem_fiber ha)
    calc baseOf κ a + hμ (baseOf κ a) (a % κ)
        < baseOf κ a + κ := add_lt_add_right hlt_κ _
      _ ≤ baseOf κ b := baseOf_add_le_of_lt hκ0 ⟨a / κ, rfl⟩ ⟨b / κ, rfl⟩ hμlt
      _ ≤ baseOf κ b + hμ (baseOf κ b) (b % κ) := le_self_add

/-- **Carlson (2016) Part II Lemma 2.2(2) (`ρ = 1`):**
If `μ₁ ≤ μ₂` are multiples of `κ_α`, `γ < α`, and `μ₁ ≤ X < μ₂ + κ_γ`, then `X` extends to a
finite locally incompressible set `X' ⊇ X` with `μ₁ ≤ X' < μ₂ + κ_γ`. -/
theorem lemma_2_2_2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {q₁ q₂ γ : O} (_hq : q₁ ≤ q₂) (hγα : γ < α)
    {X : Finset O}
    (hX : ∀ x ∈ X, kappaVal rows α * q₁ ≤ x ∧ x < kappaVal rows α * q₂ + kappaVal rows γ) :
    ∃ X' : Finset O, IsLocallyIncompressible rows (kappaVal rows α) X' ∧ X ⊆ X' ∧
      ∀ x ∈ X', kappaVal rows α * q₁ ≤ x ∧ x < kappaVal rows α * q₂ + kappaVal rows γ := by
  set κ := kappaVal rows α
  set μ₁ := κ * q₁
  set μ₂ := κ * q₂
  have hκ0 : 0 < κ := ((kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).mpr hInd).1
  have hγlt : γ < canonicalAnswer 2 := hγα.trans hα
  -- For each μ ∈ baseSet κ X, extend insert 0 (fiber κ X μ) to an incompressible R'_μ via Lemma 6.7
  have hfiber_ext : ∀ μ ∈ baseSet κ X,
      ∃ R' : Finset O, IsIncompressible rows R' ∧
        insert (0 : O) (fiber κ X μ) ⊆ R' ∧
        (∀ r ∈ R', r < κ) ∧
        (∀ r ∈ R', μ₁ ≤ μ + r ∧ μ + r < μ₂ + kappaVal rows γ) := by
    intro μ hμM
    set F := insert (0 : O) (fiber κ X μ)
    have hFne : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hFlt_κ : ∀ χ ∈ F, χ < κ := by
      intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | hχf
      · exact hκ0
      · exact mem_fiber_lt hκ0 hχf
    have hFlt_cb : ∀ χ ∈ F, χ < coreBound :=
      fun χ hχ => (hFlt_κ χ hχ).trans (kappaVal_lt_coreBound hR hα)
    obtain ⟨R', hR'inc, hFR', hR'max⟩ := lemma_6_7 hR hFne hFlt_cb
    have hR'lt_κ : ∀ r ∈ R', r < κ := by
      intro r hr
      have hmax_lt : (F.image kIndex).max' (hFne.image kIndex) < α := by
        rw [Finset.max'_lt_iff]
        intro β hβ
        obtain ⟨χ, hχF, rfl⟩ := Finset.mem_image.mp hβ
        exact (lt_kappaVal_iff_kIndex_lt hR hα).mp (hFlt_κ χ hχF)
      exact (lt_kappaVal_iff_kIndex_lt hR hα).mpr ((hR'max r hr).trans_lt hmax_lt)
    have hμ_ge : μ₁ ≤ μ := by
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hμM
      have h1 := (hX x hxX).1
      have h2 := baseOf_mono hκ0 h1
      have hbase_μ₁ : baseOf κ μ₁ = μ₁ := by
        simpa [μ₁, add_zero] using (baseOf_mul_add hκ0 q₁ 0 hκ0).1
      rwa [hbase_μ₁] at h2
    have hμ_le : μ ≤ μ₂ := by
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hμM
      have h1 := (hX x hxX).2
      have hκγ_lt : kappaVal rows γ < κ := kappaVal_strictMono hR hγα hα
      have hbase_le : baseOf κ x ≤ baseOf κ (μ₂ + kappaVal rows γ) := baseOf_mono hκ0 h1.le
      rwa [(baseOf_mul_add hκ0 q₂ (kappaVal rows γ) hκγ_lt).1] at hbase_le
    refine ⟨R', hR'inc, hFR', hR'lt_κ, fun r hr => ⟨hμ_ge.trans le_self_add, ?_⟩⟩
    rcases eq_or_lt_of_le hμ_le with hμeq | hμlt
    · -- μ = μ₂: every χ ∈ F has χ < κ_γ, so kIndex r < γ, hence r < κ_γ
      subst hμeq
      have hκγ_pos : 0 < kappaVal rows γ := by
        obtain ⟨x, hxX, hbx⟩ := Finset.mem_image.mp hμM
        have hxlt := (hX x hxX).2
        have hμle : μ₂ ≤ x := hbx ▸ baseOf_le κ x
        have : μ₂ < μ₂ + kappaVal rows γ := hμle.trans_lt hxlt
        exact ord_lt_add_iff_pos_right.mp this
      have hFlt_γ : ∀ χ ∈ F, kIndex χ < γ := by
        intro χ hχ
        rcases Finset.mem_insert.mp hχ with rfl | hχf
        · exact (lt_kappaVal_iff_kIndex_lt hR hγlt).mp hκγ_pos
        · have hmemX : μ₂ + χ ∈ X := add_mem_of_mem_fiber hχf
          have hlt : μ₂ + χ < μ₂ + kappaVal rows γ := (hX (μ₂ + χ) hmemX).2
          exact (lt_kappaVal_iff_kIndex_lt hR hγlt).mp (ord_add_lt_add_iff_left.mp hlt)
      have hmax_lt_γ : (F.image kIndex).max' (hFne.image kIndex) < γ := by
        rw [Finset.max'_lt_iff]
        intro β hβ
        obtain ⟨χ, hχF, rfl⟩ := Finset.mem_image.mp hβ
        exact hFlt_γ χ hχF
      have hr_lt_γ : r < kappaVal rows γ :=
        (lt_kappaVal_iff_kIndex_lt hR hγlt).mpr ((hR'max r hr).trans_lt hmax_lt_γ)
      exact add_lt_add_right hr_lt_γ _
    · -- μ < μ₂: μ + r < μ + κ ≤ μ₂ ≤ μ₂ + κ_γ
      calc μ + r < μ + κ := add_lt_add_right (hR'lt_κ r hr) _
        _ ≤ μ₂ := baseOf_add_le_of_lt hκ0 (mem_baseSet_exists_q hμM) ⟨q₂, rfl⟩ hμlt
        _ ≤ μ₂ + kappaVal rows γ := le_self_add
  choose R' hR'inc hFR' hR'lt hR'bnd using hfiber_ext
  let X' : Finset O := (baseSet κ X).attach.biUnion (fun ⟨μ, hμ⟩ => (R' μ hμ).image (μ + ·))
  have hXsub : X ⊆ X' := by
    intro x hx
    have hμM : baseOf κ x ∈ baseSet κ X := Finset.mem_image_of_mem _ hx
    refine Finset.mem_biUnion.mpr ⟨⟨baseOf κ x, hμM⟩, Finset.mem_attach _ _, ?_⟩
    exact Finset.mem_image.mpr ⟨x % κ,
      hFR' (baseOf κ x) hμM (Finset.mem_insert_of_mem (mod_mem_fiber hx)),
      baseOf_add_mod κ x⟩
  have hbase_eq : baseSet κ X' = baseSet κ X := by
    ext μ
    constructor
    · intro hμ
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hμ
      obtain ⟨⟨μ₀, hμ₀M⟩, _, hmem⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q hμ₀M
      rw [hq₀, (baseOf_mul_add hκ0 q₀ r (hR'lt μ₀ hμ₀M r hr)).1, ← hq₀]
      exact hμ₀M
    · intro hμM
      exact Finset.image_subset_image hXsub hμM
  have hfiber_eq : ∀ (μ : O) (hμM : μ ∈ baseSet κ X), fiber κ X' μ = R' μ hμM := by
    intro μ hμM
    obtain ⟨q, hq⟩ := mem_baseSet_exists_q hμM
    ext r
    constructor
    · intro hr
      have hrlt : r < κ := mem_fiber_lt hκ0 hr
      have hmem : μ + r ∈ X' := add_mem_of_mem_fiber hr
      obtain ⟨⟨μ₀, hμ₀M⟩, _, hmem₀⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨r₀, hr₀, heq⟩ := Finset.mem_image.mp hmem₀
      obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q hμ₀M
      have hb1 := (baseOf_mul_add hκ0 q r hrlt).1
      have hb2 := (baseOf_mul_add hκ0 q₀ r₀ (hR'lt μ₀ hμ₀M r₀ hr₀)).1
      have hμeq : μ₀ = μ := by
        rw [hq₀, hq]; rw [← hb2, ← hq₀, heq, hq, hb1]
      subst hμeq
      have hreq : r₀ = r := ord_add_left_cancel heq
      exact hreq ▸ hr₀
    · intro hr
      have hrlt : r < κ := hR'lt μ hμM r hr
      rw [hq, mem_fiber_iff hκ0 hrlt, ← hq]
      exact Finset.mem_biUnion.mpr ⟨⟨μ, hμM⟩, Finset.mem_attach _ _,
        Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  refine ⟨X', ?_, hXsub, ?_⟩
  · intro μ hμ'
    have hμM : μ ∈ baseSet κ X := hbase_eq ▸ hμ'
    rw [hfiber_eq μ hμM]
    exact ⟨hFR' μ hμM (Finset.mem_insert_self _ _), hR'inc μ hμM⟩
  · intro x hx'
    obtain ⟨⟨μ, hμM⟩, _, hmem⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    exact hR'bnd μ hμM r hr

/-- **Carlson (2016) Part II Lemma 2.2(3) (`ρ = 1`):**
If `X` is locally incompressible modulo `κ_α` and `h` is a covering of `X` mapping every
`μ ∈ baseSet κ_α X` to a multiple of `κ_α`, then for every `μ ∈ baseSet κ_α X`,
`χ ∈ fiber κ_α X μ`, and `γ < α` with `χ ∈ CompI rows γ`, we have `h μ + κ_γ ≤ h (μ + χ)`. -/
theorem lemma_2_2_3 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {X : Finset O} (hloc : IsLocallyIncompressible rows (kappaVal rows α) X)
    {h : O → O} (hh : IsCovering rows X h)
    (hdiv : ∀ μ ∈ baseSet (kappaVal rows α) X, ∃ q : O, h μ = kappaVal rows α * q)
    {μ χ γ : O} (hμM : μ ∈ baseSet (kappaVal rows α) X)
    (hχF : χ ∈ fiber (kappaVal rows α) X μ) (hγα : γ < α) (hχγ : χ ∈ CompI rows γ) :
    h μ + kappaVal rows γ ≤ h (μ + χ) := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := ((kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).mpr hInd).1
  have hγlt : γ < canonicalAnswer 2 := hγα.trans hα
  have h0F : (0 : O) ∈ fiber κ X μ := (hloc μ hμM).1
  have hRinc : IsIncompressible rows (fiber κ X μ) := (hloc μ hμM).2
  have hμX : μ ∈ X := by simpa using add_mem_of_mem_fiber h0F
  obtain ⟨q_μ, hq_μ⟩ := mem_baseSet_exists_q hμM
  obtain ⟨q_h, hq_h⟩ := hdiv μ hμM
  set R := fiber κ X μ
  set Q₁ := R.filter (fun r => h (μ + r) < h μ + κ)
  set Q₂ := R.filter (fun r => h μ + κ ≤ h (μ + r))
  by_cases hχ1 : h (μ + χ) < h μ + κ
  · -- χ ∈ Q₁
    have hχQ₁ : χ ∈ Q₁ := Finset.mem_filter.mpr ⟨hχF, hχ1⟩
    have hQ₁inc : IsIncompressible rows Q₁ := by
      by_cases hQ₂ne : Q₂.Nonempty
      · have hQ₁ne : Q₁.Nonempty := ⟨χ, hχQ₁⟩
        have hRunion : Q₁ ∪ Q₂ = R := by
          ext r; simp only [Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => h.elim And.left And.left,
            fun hr => (lt_or_ge (h (μ + r)) (h μ + κ)).elim (fun h1 => Or.inl ⟨hr, h1⟩)
              (fun h2 => Or.inr ⟨hr, h2⟩)⟩
        have hQlt : ∀ a ∈ Q₁, ∀ b ∈ Q₂, a < b := by
          intro a ha b hb
          have haX : μ + a ∈ X := add_mem_of_mem_fiber (Finset.mem_filter.mp ha).1
          have hbX : μ + b ∈ X := add_mem_of_mem_fiber (Finset.mem_filter.mp hb).1
          have hlt_h : h (μ + a) < h (μ + b) :=
            (Finset.mem_filter.mp ha).2.trans_le (Finset.mem_filter.mp hb).2
          have hlt_μ : μ + a < μ + b :=
            not_le.mp (fun hle => not_lt.mpr ((hh.le_iff hbX haX).mpr hle) hlt_h)
          exact ord_add_lt_add_iff_left.mp hlt_μ
        have hQno1 : ∀ a ∈ Q₁, ∀ b ∈ Q₂, ¬ rows 1 a b := by
          intro a ha b hb h1ab
          have hab : a < b := hQlt a ha b hb
          rcases eq_zero_or_pos a with rfl | ha0
          · exact hardWall_zero hR 0 le_rfl b hab h1ab
          · have haF : a ∈ R := (Finset.mem_filter.mp ha).1
            have hbF : b ∈ R := (Finset.mem_filter.mp hb).1
            have hblt : b < κ := mem_fiber_lt hκ0 hbF
            have h1μ : rows 1 (μ + a) (μ + b) := by
              rw [hq_μ]
              exact (smallInterval_recurrence hR h1α hα hInd q_μ a b ha0 hab.le hblt.le).1.mpr h1ab
            have h1h : rows 1 (h (μ + a)) (h (μ + b)) :=
              hh.2.1 _ (add_mem_of_mem_fiber haF) _ (add_mem_of_mem_fiber hbF) h1μ
            have hhμ_lt : h μ < h (μ + a) :=
              hh.1 μ hμX (μ + a) (add_mem_of_mem_fiber haF) (lt_add_of_pos_right μ ha0)
            have hha_lt : h (μ + a) < h μ + κ := (Finset.mem_filter.mp ha).2
            have hhb_ge : h μ + κ ≤ h (μ + b) := (Finset.mem_filter.mp hb).2
            set d := h (μ + a) - h μ
            have hd_eq : h μ + d = h (μ + a) := Ordinal.add_sub_cancel_of_le hhμ_lt.le
            have hd0 : 0 < d := by
              by_contra h0
              have hd0' : d = 0 := le_antisymm (not_lt.mp h0) bot_le
              rw [hd0', add_zero] at hd_eq
              exact lt_irrefl _ (hd_eq ▸ hhμ_lt)
            have hdlt : d < κ := ord_add_lt_add_iff_left.mp (hd_eq.symm ▸ hha_lt)
            exact rtsi_not_rowOne_leave hR h1α hα hInd q_h d (h (μ + b)) hd0 hdlt
              (hq_h ▸ hhb_ge) (by rwa [← hq_h, hd_eq])
        exact lemma_6_4_8_incompressible hR hQlt hQno1 (hRunion ▸ hRinc)
      · have hQ₁eq : Q₁ = R := by
          ext r; simp only [Q₁, Finset.mem_filter]
          refine ⟨And.left, fun hr => ⟨hr, ?_⟩⟩
          by_contra hge
          exact hQ₂ne ⟨r, Finset.mem_filter.mpr ⟨hr, not_lt.mp hge⟩⟩
        exact hQ₁eq ▸ hRinc
    -- Define f r := h (μ + r) - h μ on Q₁
    let f : O → O := fun r => h (μ + r) - h μ
    have hf_add : ∀ r ∈ Q₁, h μ + f r = h (μ + r) := by
      intro r hr
      have hrX : μ + r ∈ X := add_mem_of_mem_fiber (Finset.mem_filter.mp hr).1
      exact Ordinal.add_sub_cancel_of_le ((hh.le_iff hμX hrX).mpr le_self_add)
    have hf_lt_κ : ∀ r ∈ Q₁, f r < κ := by
      intro r hr
      exact ord_add_lt_add_iff_left.mp ((hf_add r hr).symm ▸ (Finset.mem_filter.mp hr).2)
    have hf_cov : IsCovering rows Q₁ f := by
      have hf_mono : ∀ a ∈ Q₁, ∀ b ∈ Q₁, a < b → f a < f b := by
        intro a ha b hb hab
        have hlt_h : h (μ + a) < h (μ + b) :=
          hh.1 _ (add_mem_of_mem_fiber (Finset.mem_filter.mp ha).1)
            _ (add_mem_of_mem_fiber (Finset.mem_filter.mp hb).1) (add_lt_add_right hab μ)
        exact ord_add_lt_add_iff_left.mp (by rw [hf_add a ha, hf_add b hb]; exact hlt_h)
      have hf_row : ∀ k : ℕ, (hk : k = 1 ∨ k = 2) → ∀ a ∈ Q₁, ∀ b ∈ Q₁, rows k a b → rows k (f a) (f b) := by
        intro k hk a ha b hb hrab
        rcases eq_or_lt_of_le (show a ≤ b from by
          rcases hk with rfl | rfl
          · exact (laws hR).le hrab
          · exact (laws hR).le (rows2_rows1 hR hrab)) with rfl | hab
        · rcases hk with rfl | rfl
          · exact (laws hR).refl _
          · exact rows_refl hR (by decide) (by decide) _
        have ha0 : 0 < a := by
          rcases eq_zero_or_pos a with rfl | hpos
          · exfalso
            have h1 : rows 1 0 b := by
              rcases hk with rfl | rfl
              · exact hrab
              · exact rows2_rows1 hR hrab
            exact hardWall_zero hR 0 le_rfl b hab h1
          · exact hpos
        have haF : a ∈ R := (Finset.mem_filter.mp ha).1
        have hbF : b ∈ R := (Finset.mem_filter.mp hb).1
        have hblt : b < κ := mem_fiber_lt hκ0 hbF
        have hrμ : rows k (μ + a) (μ + b) := by
          rw [hq_μ]
          have hrec := smallInterval_recurrence hR h1α hα hInd q_μ a b ha0 hab.le hblt.le
          rcases hk with rfl | rfl
          · exact hrec.1.mpr hrab
          · exact hrec.2.mpr hrab
        have hrh : rows k (h (μ + a)) (h (μ + b)) := by
          rcases hk with rfl | rfl
          · exact hh.2.1 _ (add_mem_of_mem_fiber haF) _ (add_mem_of_mem_fiber hbF) hrμ
          · exact hh.2.2 _ (add_mem_of_mem_fiber haF) _ (add_mem_of_mem_fiber hbF) hrμ
        have hfa_pos : 0 < f a := by
          have hlt_h : h μ < h (μ + a) :=
            hh.1 μ hμX (μ + a) (add_mem_of_mem_fiber haF) (lt_add_of_pos_right μ ha0)
          exact ord_lt_add_iff_pos_right.mp (hf_add a ha ▸ hlt_h)
        have hfa_lt : f a < f b := hf_mono a ha b hb hab
        have hrec' := smallInterval_recurrence hR h1α hα hInd q_h (f a) (f b)
          hfa_pos hfa_lt.le (hf_lt_κ b hb).le
        have hrh' : rows k (κ * q_h + f a) (κ * q_h + f b) := by
          rwa [← hq_h, hf_add a ha, hf_add b hb]
        rcases hk with rfl | rfl
        · exact hrec'.1.mp hrh'
        · exact hrec'.2.mp hrh'
      exact ⟨hf_mono, hf_row 1 (Or.inl rfl), hf_row 2 (Or.inr rfl)⟩
    have hk_le : γ ≤ kIndex (f χ) := by
      have h1 := hQ₁inc.2 f hf_cov χ hχQ₁
      dsimp only [id] at h1
      rwa [(kIndex_eq_iff_mem_compI hR hγlt).mpr hχγ] at h1
    have hκγ_le : kappaVal rows γ ≤ f χ := by
      by_contra hlt
      exact not_le.mpr ((lt_kappaVal_iff_kIndex_lt hR hγlt).mp (not_le.mp hlt)) hk_le
    rw [← hf_add χ hχQ₁]
    exact add_le_add_right hκγ_le _
  · -- χ ∈ Q₂: h μ + κ_γ ≤ h μ + κ ≤ h (μ + χ)
    have hge : h μ + κ ≤ h (μ + χ) := not_lt.mp hχ1
    exact (add_le_add_right (kappaVal_strictMono hR hγα hα).le _).trans hge

/-! ### Carlson (2016) Part II Lemma 2.3 (Cofinal Uniformization via Finite Isomorphism Types) -/

/-- Finite encoding of the `{<, rows 1, rows 2}` isomorphism type of a finite set of ordinals
of cardinality `≤ m + 1`. -/
abbrev IsoCode (m : ℕ) :=
  Σ k : Fin (m + 2), (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)

/-- Compute the finite isomorphism-type code of `S` (given `S.card ≤ m + 1`). -/
noncomputable def isoCodeOf (rows : Rows) (m : ℕ) (S : Finset O) (hcard : S.card ≤ m + 1) :
    IsoCode m :=
  letI := Classical.propDecidable
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  ⟨⟨S.card, Nat.lt_succ_of_le hcard⟩,
   (fun i j => decide (rows 1 (e i).1 (e j).1),
    fun i j => decide (rows 2 (e i).1 (e j).1))⟩

/-- Two finite sets with the same `isoCodeOf` are `{<, rows 1, rows 2}`-isomorphic. -/
theorem iso_of_isoCodeOf_eq {rows : Rows} {m : ℕ} {S₁ S₂ : Finset O}
    (h₁ : S₁.card ≤ m + 1) (h₂ : S₂.card ≤ m + 1)
    (heq : isoCodeOf rows m S₁ h₁ = isoCodeOf rows m S₂ h₂) :
    ∃ φ : O → O, IsIsoOn rows S₁ φ ∧ S₁.image φ = S₂ := by
  classical
  have hcard_eq : S₁.card = S₂.card := by
    have := congrArg (fun c : IsoCode m => c.1.val) heq
    simpa [isoCodeOf] using this
  let e₁ : Fin S₁.card ≃o S₁ := S₁.orderIsoOfFin rfl
  let e₂ : Fin S₂.card ≃o S₂ := S₂.orderIsoOfFin rfl
  let castFin : Fin S₁.card ≃o Fin S₂.card := Fin.castOrderIso hcard_eq
  let φ : O → O := fun x => if hx : x ∈ S₁ then (e₂ (castFin (e₁.symm ⟨x, hx⟩))).1 else 0
  have hrel1 : ∀ i j : Fin S₁.card, rows 1 (e₁ i).1 (e₁ j).1 ↔ rows 1 (e₂ (castFin i)).1 (e₂ (castFin j)).1 := by
    intro i j
    -- Transport equality across Sigma type using hcard_eq
    have hbody : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < m + 2) (hk₂ : k₂ < m + 2)
        (r₁ r₁' : Fin k₁ → Fin k₁ → Bool) (r₂ r₂' : Fin k₂ → Fin k₂ → Bool),
        (⟨⟨k₁, hk₁⟩, (r₁, r₁')⟩ : IsoCode m) = ⟨⟨k₂, hk₂⟩, (r₂, r₂')⟩ →
        ∀ (hkk : k₁ = k₂) (a b : Fin k₁),
          r₁ a b = r₂ (Fin.castOrderIso hkk a) (Fin.castOrderIso hkk b) ∧
          r₁' a b = r₂' (Fin.castOrderIso hkk a) (Fin.castOrderIso hkk b) := by
      rintro k₁ _ hk₁ hk₂ r₁ r₁' r₂ r₂' h rfl a b
      have h' : (r₁, r₁') = (r₂, r₂') := by simpa using h
      cases h'
      exact ⟨rfl, rfl⟩
    have hpair := hbody S₁.card S₂.card _ _ _ _ _ _ heq hcard_eq i j
    have h1 := hpair.1
    simpa only [decide_eq_decide] using h1
  have hrel2 : ∀ i j : Fin S₁.card, rows 2 (e₁ i).1 (e₁ j).1 ↔ rows 2 (e₂ (castFin i)).1 (e₂ (castFin j)).1 := by
    intro i j
    have hbody : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < m + 2) (hk₂ : k₂ < m + 2)
        (r₁ r₁' : Fin k₁ → Fin k₁ → Bool) (r₂ r₂' : Fin k₂ → Fin k₂ → Bool),
        (⟨⟨k₁, hk₁⟩, (r₁, r₁')⟩ : IsoCode m) = ⟨⟨k₂, hk₂⟩, (r₂, r₂')⟩ →
        ∀ (hkk : k₁ = k₂) (a b : Fin k₁),
          r₁' a b = r₂' (Fin.castOrderIso hkk a) (Fin.castOrderIso hkk b) := by
      rintro k₁ _ hk₁ hk₂ r₁ r₁' r₂ r₂' h rfl a b
      have h' : (r₁, r₁') = (r₂, r₂') := by simpa using h
      cases h'
      rfl
    have h2 := hbody S₁.card S₂.card _ _ _ _ _ _ heq hcard_eq i j
    simpa only [decide_eq_decide] using h2
  refine ⟨φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp only [φ, ha, hb, ↓reduceDIte]
    have hlt : e₁.symm ⟨a, ha⟩ < e₁.symm ⟨b, hb⟩ :=
      e₁.symm.strictMono (Subtype.mk_lt_mk.mpr hab)
    exact Subtype.mk_lt_mk.mp (e₂.strictMono (castFin.strictMono hlt))
  · intro a ha b hb
    simp only [φ, ha, hb, ↓reduceDIte]
    have ha' : (e₁ (e₁.symm ⟨a, ha⟩)).1 = a := by simp
    have hb' : (e₁ (e₁.symm ⟨b, hb⟩)).1 = b := by simp
    simpa only [ha', hb'] using hrel1 (e₁.symm ⟨a, ha⟩) (e₁.symm ⟨b, hb⟩)
  · intro a ha b hb
    simp only [φ, ha, hb, ↓reduceDIte]
    have ha' : (e₁ (e₁.symm ⟨a, ha⟩)).1 = a := by simp
    have hb' : (e₁ (e₁.symm ⟨b, hb⟩)).1 = b := by simp
    simpa only [ha', hb'] using hrel2 (e₁.symm ⟨a, ha⟩) (e₁.symm ⟨b, hb⟩)
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [φ, hx, ↓reduceDIte]
      exact (e₂ _).2
    · intro hy
      set i := castFin.symm (e₂.symm ⟨y, hy⟩)
      refine ⟨(e₁ i).1, (e₁ i).2, ?_⟩
      simp only [φ, (e₁ i).2, ↓reduceDIte, i]
      simp

/-- Precomposing an incompressible covering of `S₂` with an isomorphism `φ : S₁ ≃ S₂` yields an
incompressible covering of `S₁`. -/
theorem incompressibleCovering_comp_iso {rows : Rows} {S₁ S₂ : Finset O} {φ g : O → O}
    (hφ : IsIsoOn rows S₁ φ) (himg : S₁.image φ = S₂)
    (hg : IsIncompressibleCovering rows S₂ g) :
    IsIncompressibleCovering rows S₁ (g ∘ φ) := by
  refine ⟨hφ.toCovering.comp (himg ▸ hg.1), fun f hf x hx => ?_⟩
  -- Define f' on S₂ by transporting f along φ⁻¹
  classical
  have hpre : ∀ y ∈ S₂, ∃ x ∈ S₁, φ x = y := fun y hy => Finset.mem_image.mp (himg ▸ hy)
  let ψ : O → O := fun y => if hy : y ∈ S₂ then Classical.choose (hpre y hy) else 0
  have hψ_mem : ∀ y (hy : y ∈ S₂), ψ y ∈ S₁ := fun y hy => by
    simp only [ψ, hy, ↓reduceDIte]; exact (Classical.choose_spec (hpre y hy)).1
  have hφψ : ∀ y (hy : y ∈ S₂), φ (ψ y) = y := fun y hy => by
    simp only [ψ, hy, ↓reduceDIte]; exact (Classical.choose_spec (hpre y hy)).2
  have hψφ : ∀ z ∈ S₁, ψ (φ z) = z := by
    intro z hz
    have hmem : φ z ∈ S₂ := himg ▸ Finset.mem_image_of_mem φ hz
    have heq : φ (ψ (φ z)) = φ z := hφψ (φ z) hmem
    have h1 := hψ_mem (φ z) hmem
    rcases lt_trichotomy (ψ (φ z)) z with hlt | heq' | hgt
    · exact absurd heq (ne_of_lt (hφ.1 _ h1 _ hz hlt))
    · exact heq'
    · exact absurd heq.symm (ne_of_lt (hφ.1 _ hz _ h1 hgt))
  have hf'_cov : IsCovering rows S₂ (f ∘ ψ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      have hlt : ψ a < ψ b := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
        · exact ne_of_lt hab (by rw [← hφψ a ha, ← hφψ b hb, heq])
        · exact not_lt.mpr hab.le (by rw [← hφψ a ha, ← hφψ b hb]; exact hφ.1 _ (hψ_mem b hb) _ (hψ_mem a ha) hgt)
      exact hf.1 _ (hψ_mem a ha) _ (hψ_mem b hb) hlt
    · intro a ha b hb h1ab
      have h1ψ : rows 1 (ψ a) (ψ b) :=
        (hφ.2.1 _ (hψ_mem a ha) _ (hψ_mem b hb)).mpr (by rwa [hφψ a ha, hφψ b hb])
      exact hf.2.1 _ (hψ_mem a ha) _ (hψ_mem b hb) h1ψ
    · intro a ha b hb h2ab
      have h2ψ : rows 2 (ψ a) (ψ b) :=
        (hφ.2.2 _ (hψ_mem a ha) _ (hψ_mem b hb)).mpr (by rwa [hφψ a ha, hφψ b hb])
      exact hf.2.2 _ (hψ_mem a ha) _ (hψ_mem b hb) h2ψ
  have hmem : φ x ∈ S₂ := himg ▸ Finset.mem_image_of_mem φ hx
  have hle := hg.2 (f ∘ ψ) hf'_cov (φ x) hmem
  simpa only [Function.comp_apply, hψφ x hx] using hle

/-- **Carlson (2016) Part II Lemma 2.3 (`ρ = 1`):**
Let `λ` be a limit ordinal, `ν < λ` a multiple of `κ_α`, `X ⊆ ν` finite, and `Y` a cofinal family
of nonempty finite subsets of `λ` of fixed cardinality `m`. Then there exist a finite incompressible
`R ⊆ κ_α` with `0 ∈ R` and a cofinal subfamily `Y' ⊆ Y` such that for every `y ∈ Y'`, there is a
covering `h` of `X ∪ y` mapping `X ∪ y` into `X ∪ (baseSet κ_α y).biUnion (fun μ => R.image (μ + ·))`
(and fixing `X` pointwise). -/
theorem lemma_2_3 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (h1α : 1 < α) (hα : α < canonicalAnswer 2) (hInd : AddIndecomp α)
    {lam ν : O} (_hlim : Order.IsSuccLimit lam) (hνlt : ν < lam)
    (hνdiv : ∃ q_ν : O, ν = kappaVal rows α * q_ν)
    {X : Finset O} (hXlt : ∀ x ∈ X, x < ν)
    {m : ℕ} {Y : Set (Finset O)}
    (hYcof : ∀ β < lam, ∃ y ∈ Y, ∀ z ∈ y, β ≤ z)
    (hYcard : ∀ y ∈ Y, y.card = m) :
    ∃ (R : Finset O) (Y' : Set (Finset O)),
      IsIncompressible rows R ∧ (0 : O) ∈ R ∧ (∀ r ∈ R, r < kappaVal rows α) ∧
      Y' ⊆ Y ∧ (∀ β < lam, ∃ y ∈ Y', ∀ z ∈ y, β ≤ z) ∧
      ∀ y ∈ Y', ∃ h : O → O, IsCovering rows (X ∪ y) h ∧
        (∀ x ∈ X, h x = x) ∧
        ∀ z ∈ X ∪ y, h z ∈ X ∪ (baseSet (kappaVal rows α) y).biUnion (fun μ => R.image (μ + ·)) := by
  set κ := kappaVal rows α
  have hκ0 : 0 < κ := ((kappaVal_add_indecomp_iff hR (zero_lt_one.trans h1α) hα).mpr hInd).1
  -- For each y : Finset O, define R_y := insert 0 (y.image (· % κ))
  let Ry : Finset O → Finset O := fun y => insert (0 : O) (y.image (fun z => z % κ))
  have hRy_card : ∀ y ∈ Y, (Ry y).card ≤ m + 1 := by
    intro y hy
    calc (Ry y).card ≤ (y.image (fun z => z % κ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ y.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = m + 1 := by rw [hYcard y hy]
  have hRy_lt : ∀ y : Finset O, ∀ r ∈ Ry y, r < κ := by
    intro y r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hκ0
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr'
      exact mod_lt_of_pos hκ0 z
  -- Pigeonhole over finite IsoCode m on Y_ν := {y ∈ Y | ∀ z ∈ y, ν ≤ z}
  have hex_code : ∃ c : IsoCode m,
      ∀ β < lam, ∃ y ∈ Y, (∀ z ∈ y, β ≤ z) ∧ (∀ z ∈ y, ν ≤ z) ∧
        ∃ hy : y ∈ Y, isoCodeOf rows m (Ry y) (hRy_card y hy) = c := by
    by_contra hall
    push Not at hall
    choose β hβlt hβfail using hall
    -- Take finite supremum of β c over c : IsoCode m
    have hsup_lt : (Finset.univ.sup (fun c : IsoCode m => β c)) < lam := by
      have hne : (Finset.univ : Finset (IsoCode m)).Nonempty :=
        ⟨⟨⟨0, by omega⟩, (fun _ _ => false, fun _ _ => false)⟩, Finset.mem_univ _⟩
      have hmem := Finset.exists_mem_eq_sup Finset.univ hne (fun c : IsoCode m => β c)
      obtain ⟨c₀, _, hc₀⟩ := hmem
      rw [hc₀]
      exact hβlt c₀
    set B := max ν (Finset.univ.sup (fun c : IsoCode m => β c))
    have hBlt : B < lam := max_lt hνlt hsup_lt
    obtain ⟨y, hyY, hyB⟩ := hYcof B hBlt
    have hyν : ∀ z ∈ y, ν ≤ z := fun z hz => (le_max_left _ _).trans (hyB z hz)
    set c := isoCodeOf rows m (Ry y) (hRy_card y hyY)
    have hyβ : ∀ z ∈ y, β c ≤ z := fun z hz =>
      ((Finset.le_sup (f := fun c : IsoCode m => β c) (Finset.mem_univ c)).trans
        (le_max_right _ _)).trans (hyB z hz)
    exact hβfail c y hyY hyβ hyν hyY rfl
  obtain ⟨c, hc_cof⟩ := hex_code
  let Y' : Set (Finset O) :=
    {y | ∃ hy : y ∈ Y, (∀ z ∈ y, ν ≤ z) ∧ isoCodeOf rows m (Ry y) (hRy_card y hy) = c}
  have hY'sub : Y' ⊆ Y := fun _ ⟨hy, _, _⟩ => hy
  have hY'cof : ∀ β < lam, ∃ y ∈ Y', ∀ z ∈ y, β ≤ z := by
    intro β hβ
    obtain ⟨y, hyY, hyβ, hyν, hyY', hc⟩ := hc_cof β hβ
    exact ⟨y, ⟨hyY', hyν, hc⟩, hyβ⟩
  -- Pick a representative y₀ ∈ Y' and take an incompressible covering g₀ of Ry y₀
  have h0lam : (0 : O) < lam := bot_le.trans_lt hνlt
  obtain ⟨y₀, ⟨hy₀Y, _, hy₀c⟩, _⟩ := hY'cof 0 h0lam
  obtain ⟨g₀, hg₀inc⟩ := lemma_6_5 hR (Ry y₀)
  set R := (Ry y₀).image g₀
  have hRinc : IsIncompressible rows R := by
    refine ⟨isCovering_id rows R, fun f hf z hz => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    exact hg₀inc.2 (f ∘ g₀) (hg₀inc.1.comp hf) s hs
  have hRlt : ∀ r ∈ R, r < κ := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    have hkle : kIndex (g₀ s) ≤ kIndex s := hg₀inc.2 id (isCovering_id rows _) s hs
    exact (lt_kappaVal_iff_kIndex_lt hR hα).mpr
      (hkle.trans_lt ((lt_kappaVal_iff_kIndex_lt hR hα).mp (hRy_lt y₀ s hs)))
  have h0R : (0 : O) ∈ R := by
    have h0mem : (0 : O) ∈ Ry y₀ := Finset.mem_insert_self _ _
    have hg0 : g₀ 0 = 0 :=
      (fiber_map_props hR hα (hRy_lt y₀) (Or.inl hg₀inc)).2.2.2 0 h0mem rfl
    exact Finset.mem_image.mpr ⟨0, h0mem, hg0⟩
  refine ⟨R, Y', hRinc, h0R, hRlt, hY'sub, hY'cof, ?_⟩
  -- For any y ∈ Y', construct covering of X ∪ y via Lemma 2.2(1) on Z := X ∪ (baseSet κ y + Ry y)
  intro y ⟨hyY, hyν, hyc⟩
  obtain ⟨φ, hφiso, hφimg⟩ := iso_of_isoCodeOf_eq (hRy_card y hyY) (hRy_card y₀ hy₀Y) (hyc.trans hy₀c.symm)
  have hgy_inc : IsIncompressibleCovering rows (Ry y) (g₀ ∘ φ) :=
    incompressibleCovering_comp_iso hφiso hφimg hg₀inc
  set Z : Finset O := X ∪ (baseSet κ y).biUnion (fun μ => (Ry y).image (μ + ·))
  -- Show X and (baseSet κ y) lie in disjoint κ-blocks
  obtain ⟨q_ν, hq_ν⟩ := hνdiv
  have hbaseX_lt : ∀ μ ∈ baseSet κ X, μ < ν := by
    intro μ hμ
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hμ
    exact (baseOf_le κ x).trans_lt (hXlt x hxX)
  have hbasey_ge : ∀ μ ∈ baseSet κ y, ν ≤ μ := by
    intro μ hμ
    obtain ⟨z, hzY, rfl⟩ := Finset.mem_image.mp hμ
    have hbase_ν : baseOf κ ν = ν := by
      simpa [hq_ν, add_zero] using (baseOf_mul_add hκ0 q_ν 0 hκ0).1
    simpa [hbase_ν] using baseOf_mono hκ0 (hyν z hzY)
  have hdisj : ∀ μ ∈ baseSet κ X, μ ∉ baseSet κ y := fun μ hXμ hyμ =>
    not_lt.mpr (hbasey_ge μ hyμ) (hbaseX_lt μ hXμ)
  -- Compute baseSet κ Z and fiber κ Z μ
  have hbaseZ : baseSet κ Z = baseSet κ X ∪ baseSet κ y := by
    ext μ
    simp only [Z, baseSet, Finset.image_union, Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨μ₀, hμ₀, hmem⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q hμ₀
        rw [hq₀, (baseOf_mul_add hκ0 q₀ r (hRy_lt y r hr)).1, ← hq₀]
        exact hμ₀
    · rintro (h | h)
      · exact Or.inl h
      · right
        obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q h
        refine Finset.mem_image.mpr ⟨μ + 0, ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨μ, h, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩⟩
        · rw [hq₀, (baseOf_mul_add hκ0 q₀ 0 hκ0).1]
  have hfiberZ_X : ∀ μ ∈ baseSet κ X, fiber κ Z μ = fiber κ X μ := by
    intro μ hμX
    obtain ⟨q, hq⟩ := mem_baseSet_exists_q hμX
    ext r
    constructor
    · intro hr
      have hrlt : r < κ := mem_fiber_lt hκ0 hr
      have hmem : μ + r ∈ Z := add_mem_of_mem_fiber hr
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [hq, mem_fiber_iff hκ0 hrlt, ← hq]; exact h1
      · exfalso
        obtain ⟨μ₀, hμ₀, hmem₀⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨r₀, hr₀, heq⟩ := Finset.mem_image.mp hmem₀
        obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q hμ₀
        have hb1 := (baseOf_mul_add hκ0 q r hrlt).1
        have hb2 := (baseOf_mul_add hκ0 q₀ r₀ (hRy_lt y r₀ hr₀)).1
        have hμeq : μ₀ = μ := by rw [hq₀, hq]; rw [← hb2, ← hq₀, heq, hq, hb1]
        exact hdisj μ hμX (hμeq ▸ hμ₀)
    · intro hr
      have hrlt : r < κ := mem_fiber_lt hκ0 hr
      rw [hq, mem_fiber_iff hκ0 hrlt, ← hq]
      exact Finset.mem_union_left _ (add_mem_of_mem_fiber hr)
  have hfiberZ_y : ∀ μ ∈ baseSet κ y, fiber κ Z μ = Ry y := by
    intro μ hμy
    obtain ⟨q, hq⟩ := mem_baseSet_exists_q hμy
    ext r
    constructor
    · intro hr
      have hrlt : r < κ := mem_fiber_lt hκ0 hr
      have hmem : μ + r ∈ Z := add_mem_of_mem_fiber hr
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exfalso
        have hμX : μ ∈ baseSet κ X := by
          refine Finset.mem_image.mpr ⟨μ + r, h1, ?_⟩
          rw [hq, (baseOf_mul_add hκ0 q r hrlt).1]
        exact hdisj μ hμX hμy
      · obtain ⟨μ₀, hμ₀, hmem₀⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨r₀, hr₀, heq⟩ := Finset.mem_image.mp hmem₀
        obtain ⟨q₀, hq₀⟩ := mem_baseSet_exists_q hμ₀
        have hb1 := (baseOf_mul_add hκ0 q r hrlt).1
        have hb2 := (baseOf_mul_add hκ0 q₀ r₀ (hRy_lt y r₀ hr₀)).1
        have hμeq : μ₀ = μ := by rw [hq₀, hq]; rw [← hb2, ← hq₀, heq, hq, hb1]
        subst hμeq
        exact (ord_add_left_cancel heq) ▸ hr₀
    · intro hr
      have hrlt : r < κ := hRy_lt y r hr
      rw [hq, mem_fiber_iff hκ0 hrlt, ← hq]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨μ, hμy, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
  -- Apply Lemma 2.2(1) to Z with h_μ = id on baseSet κ X and g₀ ∘ φ on baseSet κ y
  classical
  let hμ : O → O → O := fun μ => if μ ∈ baseSet κ X then id else g₀ ∘ φ
  have hhμ : ∀ μ ∈ baseSet κ Z,
      IsIncompressibleCovering rows (fiber κ Z μ) (hμ μ) ∨
      ∀ χ ∈ fiber κ Z μ, hμ μ χ = χ := by
    intro μ hμZ
    rw [hbaseZ] at hμZ
    rcases Finset.mem_union.mp hμZ with hμX | hμy
    · right; intro χ _; simp [hμ, hμX]
    · left
      have hnotX : μ ∉ baseSet κ X := fun hX => hdisj μ hX hμy
      simp only [hμ, hnotX, ↓reduceIte, hfiberZ_y μ hμy]
      exact hgy_inc
  have hcovZ := lemma_2_2_1 hR h1α hα hInd (X := Z) hμ hhμ
  have hXy_sub_Z : X ∪ y ⊆ Z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzy
    · exact Finset.mem_union_left _ hzX
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨baseOf κ z, Finset.mem_image_of_mem _ hzy, ?_⟩)
      exact Finset.mem_image.mpr ⟨z % κ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzy),
        baseOf_add_mod κ z⟩
  refine ⟨fun z => baseOf κ z + hμ (baseOf κ z) (z % κ), hcovZ.mono_set hXy_sub_Z, ?_, ?_⟩
  · intro x hx
    have hμX : baseOf κ x ∈ baseSet κ X := Finset.mem_image_of_mem _ hx
    simp only [hμ, hμX, ↓reduceIte, id_eq, baseOf_add_mod]
  · intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzy
    · have hμX : baseOf κ z ∈ baseSet κ X := Finset.mem_image_of_mem _ hzX
      simp only [hμ, hμX, ↓reduceIte, id_eq, baseOf_add_mod]
      exact Finset.mem_union_left _ hzX
    · have hμy : baseOf κ z ∈ baseSet κ y := Finset.mem_image_of_mem _ hzy
      have hnotX : baseOf κ z ∉ baseSet κ X := fun hX => hdisj _ hX hμy
      simp only [hμ, hnotX, ↓reduceIte, Function.comp_apply]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨baseOf κ z, hμy, ?_⟩)
      have hmemRy : z % κ ∈ Ry y := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzy)
      have hmemR : g₀ (φ (z % κ)) ∈ R :=
        Finset.mem_image_of_mem g₀ (hφimg ▸ Finset.mem_image_of_mem φ hmemRy)
      exact Finset.mem_image.mpr ⟨g₀ (φ (z % κ)), hmemR, rfl⟩

end CarlsonPartIISection2

/-! ## Section 4: Sub-`ε₀` Concrete Calibrations, `R1Calculator` Checks, and Axiom Audit -/

section ConcreteCalibrations

/-- Concrete `kIndex` values below and at `ε₀`: `kIndex 0 = 0`, `kIndex 1 = 1`, `kIndex 2 = 2`,
`kIndex ω = ω`, `kIndex (ω + 1) = ω`, and `kIndex ε₀ = ε₀`. -/
theorem kIndex_concrete_values {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    kIndex (0 : O) = 0 ∧
    kIndex (1 : O) = 1 ∧
    kIndex (2 : O) = 2 ∧
    kIndex (ω : O) = ω ∧
    kIndex ((ω : O) + 1) = ω ∧
    kIndex (ε₀ : O) = ε₀ := by
  have hωlt : (ω : O) < canonicalAnswer 2 := by
    by_contra hle
    have hle1 : ¬ ((ω : O) + 1) < canonicalAnswer 2 :=
      fun h => hle (le_self_add.trans_lt h)
    have h1 : (ω : O) + 1 = coreBound := by rw [← lhVal_omega, lhVal, dif_neg hle]
    have h2 : (ω : O) + 2 = coreBound := by
      have := lhVal_omega_succ
      rw [lhVal, dif_neg hle1] at this
      exact this.symm
    have h12 : (ω : O) + 1 = (ω : O) + 2 := h1.trans h2.symm
    have h12' : (1 : O) = 2 := ord_add_left_cancel h12
    exact ne_of_lt (by exact_mod_cast (show 1 < 2 by omega)) h12'
  have hω_le : (ω : O) ≤ lhVal ω := by
    rw [lhVal_omega]; exact le_self_add
  have hω1_le : (ω : O) + 1 ≤ lhVal ω := by
    rw [lhVal_omega]
  have hω_eq : kIndex (ω : O) = ω := by
    refine le_antisymm (kIndex_le_of_le_lhVal hωlt hω_le) ?_
    by_contra hlt
    have hk_lt : kIndex (ω : O) < ω := not_le.mp hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hk_lt
    have hcb : (ω : O) < coreBound := hω_le.trans_lt (lhVal_lt_coreBound hωlt)
    have hle := (kIndex_spec_of_lt_coreBound hcb).2
    rw [hn, lhVal_nat] at hle
    exact not_lt.mpr hle (natCast_lt_omega0 n)
  have hω1_eq : kIndex ((ω : O) + 1) = ω :=
    le_antisymm (kIndex_le_of_le_lhVal hωlt hω1_le)
      (calc (ω : O) = kIndex (ω : O) := hω_eq.symm
        _ ≤ kIndex ((ω : O) + 1) := kIndex_mono le_self_add)
  have hε0_eq : kIndex (ε₀ : O) = ε₀ := by
    calc kIndex (ε₀ : O) = kIndex (kappaVal rows ε₀) := by rw [kappaVal_eps0 hR]
      _ = ε₀ := kIndex_kappaVal hR (lt_canonicalAnswer_of_le_eps0 le_rfl)
  exact ⟨kIndex_zero, by simpa using kIndex_nat 1, by simpa using kIndex_nat 2, hω_eq, hω1_eq, hε0_eq⟩

section R1CalculatorChecks

open R1Calculator

private def cOne : ONote := .oadd .zero 1 .zero
private def cTwo : ONote := .oadd .zero 2 .zero
private def cOmega : ONote := .oadd cOne 1 .zero
private def cOmegaP1 : ONote := .oadd cOne 1 cOne
private def cOmegaP2 : ONote := .oadd cOne 1 cTwo
private def cOmega2 : ONote := .oadd cOne 2 .zero
private def cOmega2P1 : ONote := .oadd cOne 2 cOne
private def cOmega3 : ONote := .oadd cOne 3 .zero
private def cOmegaSq : ONote := .oadd cTwo 1 .zero
private def cOmegaSqP1 : ONote := .oadd cTwo 1 cOne
private def cOmegaSqP2 : ONote := .oadd cTwo 1 cTwo
private def cOmegaSqP3 : ONote := .oadd cTwo 1 (.oadd .zero 3 .zero)
private def cOmegaPowOmega : ONote := .oadd cOmega 1 .zero
private def cOmegaPowOmegaPlusOmega : ONote := .oadd cOmega 1 cOmega
private def cOmegaPowOmegaPlusOmegaP1 : ONote := .oadd cOmega 1 cOmegaP1
private def cOmegaPowOmegaPlusOmegaP2 : ONote := .oadd cOmega 1 cOmegaP2

/-- `R1Calculator` check: `I_ω = [ω, ω + 1]` (`endpoint ω = ω + 1`, `ω ≤₁ ω + 1`, `ω ≰₁ ω + 2`). -/
theorem r1calc_compI_omega :
    endpoint cOmega = cOmegaP1 ∧
    intervalCheck ⟨cOmega, by decide⟩ ⟨cOmegaP1, by decide⟩ = true ∧
    intervalCheck ⟨cOmega, by decide⟩ ⟨cOmegaP2, by decide⟩ = false := by decide

/-- `R1Calculator` RTSI small-interval check for `κ_ω = ω`, `q = 2`:
`ω · 2 + 1 ≰₁ ω · 3` (no `rows 1`-edge leaves `(ω · 2, ω · 3)`). -/
theorem r1calc_rtsi_omega_smallInterval :
    intervalCheck ⟨cOmega2P1, by decide⟩ ⟨cOmega3, by decide⟩ = false := by decide

/-- `R1Calculator` check: `I_{ω²} = [ω², ω² + 2]` (`endpoint (ω²) = ω² + 2`, `ω² ≤₁ ω² + 2`, `ω² ≰₁ ω² + 3`). -/
theorem r1calc_compI_omegaSq :
    endpoint cOmegaSq = cOmegaSqP2 ∧
    intervalCheck ⟨cOmegaSq, by decide⟩ ⟨cOmegaSqP2, by decide⟩ = true ∧
    intervalCheck ⟨cOmegaSq, by decide⟩ ⟨cOmegaSqP3, by decide⟩ = false := by decide

/-- `R1Calculator` RTSI small-interval check for `κ_{ω^ω} = ω^ω`, `q = 1`:
`endpoint (ω^ω + ω) = ω^ω + ω + 1` (mirrors `endpoint ω = ω + 1` inside `[ω^ω, ω^ω · 2)`). -/
theorem r1calc_rtsi_omegaPowOmega_shift :
    endpoint cOmegaPowOmegaPlusOmega = cOmegaPowOmegaPlusOmegaP1 ∧
    intervalCheck ⟨cOmegaPowOmegaPlusOmega, by decide⟩ ⟨cOmegaPowOmegaPlusOmegaP1, by decide⟩ = true ∧
    intervalCheck ⟨cOmegaPowOmegaPlusOmega, by decide⟩ ⟨cOmegaPowOmegaPlusOmegaP2, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end ConcreteCalibrations

end LogicUnity.CrossRepo.RnCarlsonIncompressible

#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_1
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_1
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_2
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_3
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_4
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_5
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_7
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_8
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_4_9
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_5
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_6
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_6_7
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_2_2_1
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_2_2_2
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_2_2_3
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.lemma_2_3
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.kIndex_concrete_values
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.r1calc_compI_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.r1calc_rtsi_omega_smallInterval
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.r1calc_compI_omegaSq
#print axioms LogicUnity.CrossRepo.RnCarlsonIncompressible.r1calc_rtsi_omegaPowOmega_shift
