-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKappaIndexValue; 62 of 201 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnEncoderCore
import LogicUnity.CrossRepo.RnII3Canonical313
import LogicUnity.CrossRepo.RnKappaIndex
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-! # RnKappaIndexValue

11 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnKappaIndex:
`rows1_congr`, `canonicalRange_two_eq`, `mem_canonicalRange_iff`, `canonical_hardWall`,
`canonical_lt_coreBound`, `canonical_root`, `isKappaIndex_valueIndex`.
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.TrackA

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnUnmarkedCore313

variable {rows : Rows}

/-! ### 1. Canonical values are the hard walls below `coreBound`, for every presentation -/

theorem rows1_congr {rows' : Rows} (hR : presents (· ≤ 2) false rows)
    (hR' : presents (· ≤ 2) false rows') (a b : Ord) : rows 1 a b ↔ rows' 1 a b :=
  presents_unique hR hR' b 1 (Or.inr (show (1 : ℕ) ≤ 2 by decide)) a

theorem hardWall_congr {rows' : Rows} (hR : presents (· ≤ 2) false rows)
    (hR' : presents (· ≤ 2) false rows') (H : Ord) : HardWall rows H ↔ HardWall rows' H :=
  ⟨fun h u hu y hy hr => h u hu y hy ((rows1_congr hR hR' u y).2 hr),
    fun h u hu y hy hr => h u hu y hy ((rows1_congr hR hR' u y).1 hr)⟩

theorem canonicalRange_two_eq : canonicalRange 2 = unmarkedMaxima := by
  unfold canonicalRange unmarkedMaxima
  exact Set.image_congr fun c hc => (RnII3Canonical313.value_eq_canonical hc).symm

/-- The complete order-two canonical image is the set of hard walls below `coreBound`. -/
theorem mem_canonicalRange_iff (hR : presents (· ≤ 2) false rows) {v : Ord} :
    v ∈ canonicalRange 2 ↔ v < coreBound ∧ HardWall rows v := by
  rw [canonicalRange_two_eq, mem_unmarkedMaxima_iff_wilkenHardWall]
  exact and_congr_right fun _ => hardWall_congr RnWilken313.presents_rows hR v

theorem canonical_hardWall (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    HardWall rows v.1 := ((mem_canonicalRange_iff hR).1 v.2).2

theorem canonical_lt_coreBound (v : canonicalRange 2) : v.1 < coreBound :=
  ((mem_canonicalRange_iff RnWilken313.presents_rows).1 v.2).1

/-- A canonical value is the `lh` of its root, and the root is `≤₁`-minimal. -/
theorem canonical_root (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    Min1 (rows 1) (root (rows 1) v.1) ∧ IsLh (rows 1) (root (rows 1) v.1) v.1 :=
  hardWall_root hR (canonical_hardWall hR v)

/-- The canonical values below `v` have order type `valueIndex v`. -/
noncomputable def belowIso (v : canonicalRange 2) :
    {w : canonicalRange 2 // w < v} ≃o Set.Iio (valueIndex v) :=
  StrictMono.orderIsoOfSurjective
    (fun w => ⟨valueIndex w.1, (RnEncoderCore.idx_lt w.1 v).2 w.2⟩)
    (fun a b hab => Subtype.mk_lt_mk.2
      ((RnEncoderCore.idx_lt a.1 b.1).2 (show a.1 < b.1 from hab)))
    (fun i => by
      obtain ⟨a, ha⟩ := valueIndex_surjective_below
        ((show i.1 < valueIndex v from i.2).trans (valueIndex_lt_answer v))
      have hlt : valueIndex a < valueIndex v := by rw [ha]; exact i.2
      exact ⟨⟨a, (RnEncoderCore.idx_lt a v).1 hlt⟩, Subtype.ext ha⟩)

/-- The canonical values below `v` are, through their roots, the `≤₁`-minimal ordinals
below the root of `v`. -/
noncomputable def rootIso (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    {w : canonicalRange 2 // w < v} ≃o
      {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} :=
  StrictMono.orderIsoOfSurjective
    (fun w => ⟨root (rows 1) w.1.1, root_min (laws hR) _,
      (root_lt_root_iff (laws hR) (canonical_hardWall hR w.1) (canonical_hardWall hR v)).2
        (show w.1.1 < v.1 from w.2)⟩)
    (fun a b hab => Subtype.mk_lt_mk.2
      ((root_lt_root_iff (laws hR) (canonical_hardWall hR a.1) (canonical_hardWall hR b.1)).2
        (show a.1.1 < b.1.1 from hab)))
    (fun κ => by
      obtain ⟨H', hW', hlt, hr⟩ :=
        exists_wall_of_min_lt_root (laws hR) (closed hR) κ.2.1 κ.2.2
      have hmem : H' ∈ canonicalRange 2 :=
        (mem_canonicalRange_iff hR).2 ⟨hlt.trans (canonical_lt_coreBound v), hW'⟩
      exact ⟨⟨⟨H', hmem⟩, hlt⟩, Subtype.ext hr⟩)

/-- **Value index = κ-index (order isomorphism).** The `≤₁`-minimal ordinals below the root
of a canonical value `v` are order isomorphic to `Iio (valueIndex v)`. -/
noncomputable def kappaIndexIso (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} ≃o Set.Iio (valueIndex v) :=
  (rootIso hR v).symm.trans (belowIso v)

/-- The root of `v` is the `(valueIndex v)`-th `≤₁`-minimal ordinal. -/
theorem isKappaIndex_valueIndex (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    IsKappaIndex (rows 1) (root (rows 1) v.1) (valueIndex v) :=
  ⟨(canonical_root hR v).1, ⟨kappaIndexIso hR v⟩⟩

end LogicUnity.CrossRepo.RnKappaIndex
