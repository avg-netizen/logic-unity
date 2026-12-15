import LogicUnity.CrossRepo.RnKappaIndex
import LogicUnity.CrossRepo.RnUnmarkedCore313
import LogicUnity.CrossRepo.RnEncoderUnitForest

/-!
# Value index = κ-index for the complete pure order-two canonical image

Lane: claudep F1 (`lanes/claudep/F1-kappa-index`), part (d).  Uses `RnKappaIndex`.

For any `rows` with `presents (· ≤ 2) false rows`:

* `mem_canonicalRange_iff`: `v ∈ canonicalRange 2 ↔ v < coreBound ∧ HardWall rows v`
  (A-R1048 transported from Wilken's rows by uniqueness of the presentation).
* `kappaIndexIso`: the `≤₁`-minimal ordinals below the root of a canonical value `v` are
  order isomorphic to `Iio (valueIndex v)`.
* `valueIndex_eq_iff_kappaIndex`: `valueIndex v = ξ ↔` the root of `v` is the `ξ`-th
  `≤₁`-minimal ordinal; `lift_valueIndex_eq_type` is the same as an equation of order types.
* `hasValueU_iff_kappaIndex`: `HasValueU 2 x v ↔` the root of `v` is the `(U.t x)`-th
  `≤₁`-minimal ordinal (restatement of `RnEncoderUnitForest.hasValueU_iff`).
* `limit_next_value`: below `coreBound`, a strict limit `σ` of hard walls is `≤₁`-minimal,
  `lh(σ)` exists and is the least canonical value above `σ`.
  `iterationSup_next_value`: in particular for `σ = sup_n B(n)`.
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313
open LogicUnity.CrossRepo.RnEncoderUnitForest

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

/-! ### 2. The index -/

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

/-- **Value index = κ-index.** `valueIndex v = ξ` iff the root of `v` is the `ξ`-th
`≤₁`-minimal ordinal. -/
theorem valueIndex_eq_iff_kappaIndex (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2)
    (ξ : Ord) : valueIndex v = ξ ↔ IsKappaIndex (rows 1) (root (rows 1) v.1) ξ :=
  ⟨fun h => h ▸ isKappaIndex_valueIndex hR v, fun h => (isKappaIndex_valueIndex hR v).unique h⟩

/-- **Value index = κ-index (order types).** `valueIndex v` is the order type of the
`≤₁`-minimal ordinals below the root of `v` (the subtype lives one universe up). -/
theorem lift_valueIndex_eq_type (hR : presents (· ≤ 2) false rows) (v : canonicalRange 2) :
    Ordinal.lift.{1} (valueIndex v) =
      Ordinal.type (fun a b : {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} => a < b) := by
  have e : {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} ≃o (valueIndex v).ToType :=
    (kappaIndexIso hR v).trans (Ordinal.ToType.mk : Set.Iio (valueIndex v) ≃o _)
  have h := Ordinal.lift_type_eq.{1, 0, 0}.2 ⟨e.toRelIsoLT⟩
  simpa using h.symm

/-- **Restatement of `hasValueU_iff`.** The encoder recursion holds at `(x, v)` iff the root
of `v` is the `(U.t x)`-th `≤₁`-minimal ordinal. -/
theorem hasValueU_iff_kappaIndex (hR : presents (· ≤ 2) false rows) (x : U)
    (v : canonicalRange 2) :
    HasValueU 2 x v ↔ IsKappaIndex (rows 1) (root (rows 1) v.1) (U.t x) :=
  (hasValueU_iff x v).trans (valueIndex_eq_iff_kappaIndex hR v (U.t x))

/-! ### 3. Limits of hard walls below `coreBound` -/

/-- **(c) below `coreBound`.** A strict limit `σ` of hard walls below `coreBound` is
`≤₁`-minimal, is not a hard wall, has an `lh`, and `lh(σ)` is the least canonical value
above `σ`. -/
theorem limit_next_value (hR : presents (· ≤ 2) false rows) {σ : Ord}
    (hlim : IsLimitOfHardWalls rows σ) (hσ : σ < coreBound) :
    Min1 (rows 1) σ ∧ ¬ HardWall rows σ ∧
      ∃ ν, IsLh (rows 1) σ ν ∧ IsLeast {w | w ∈ canonicalRange 2 ∧ σ < w} ν := by
  have hlimW : IsLimitOfHardWalls RnWilken313.rows σ :=
    ⟨hlim.1, fun α hα => by
      obtain ⟨H, h1, h2, h3⟩ := hlim.2 α hα
      exact ⟨H, h1, h2, (hardWall_congr hR RnWilken313.presents_rows H).1 h3⟩⟩
  have hnot : σ ∉ canonicalRange 2 := by
    rw [canonicalRange_two_eq]; exact limit_hardWall_not_mem_unmarkedMaxima hlimW
  have hn : ¬ HardWall rows σ := fun hW => hnot ((mem_canonicalRange_iff hR).2 ⟨hσ, hW⟩)
  obtain ⟨H, hH, hσH⟩ := unmarkedMaxima_cofinal_coreBound hσ
  rw [← canonicalRange_two_eq] at hH
  obtain ⟨hHlt, hHW⟩ := (mem_canonicalRange_iff hR).1 hH
  obtain ⟨ν, hν⟩ := exists_isLh (laws hR) (closed hR) (boundedReach_of_wall_ge hHW hσH)
  have hleast := limit_lh_isLeast_gt hR hlim hn hν
  have hσH' : σ < H := lt_of_le_of_ne hσH fun e => hnot (e ▸ hH)
  refine ⟨limit_min1 hlim, hn, ν, hν, ⟨?_, hleast.1.2⟩, fun w hw => ?_⟩
  · exact (mem_canonicalRange_iff hR).2
      ⟨(hleast.2 ⟨hHW, hσH'⟩).trans_lt hHlt, hleast.1.1⟩
  · exact hleast.2 ⟨((mem_canonicalRange_iff hR).1 hw.1).2, hw.2⟩

/-- Below `coreBound`, the least canonical value `ν` above a strict limit `σ` of hard walls
has root `σ`; hence `σ` is the `(valueIndex ν)`-th `≤₁`-minimal ordinal. -/
theorem limit_isKappaIndex (hR : presents (· ≤ 2) false rows) {σ : Ord}
    (hlim : IsLimitOfHardWalls rows σ) (hσ : σ < coreBound) (ν : canonicalRange 2)
    (hν : IsLeast {w | w ∈ canonicalRange 2 ∧ σ < w} ν.1) :
    root (rows 1) ν.1 = σ ∧ IsKappaIndex (rows 1) σ (valueIndex ν) := by
  obtain ⟨h1, -, ν', hν', hleast⟩ := limit_next_value hR hlim hσ
  have hroot : root (rows 1) ν.1 = σ := by
    rw [hν.unique hleast]; exact root_eq_of_isLh (laws hR) h1 hν'
  exact ⟨hroot, hroot ▸ isKappaIndex_valueIndex hR ν⟩

/-- **ν = lh(σ).** `σ = sup_n B(n)` is `≤₁`-minimal and the least canonical value above it
is `lh(σ)`. -/
theorem iterationSup_next_value (hR : presents (· ≤ 2) false rows) :
    Min1 (rows 1) RnLimitIterationCode.iterationSup ∧
      ∃ ν, IsLh (rows 1) RnLimitIterationCode.iterationSup ν ∧
        IsLeast {w | w ∈ canonicalRange 2 ∧ RnLimitIterationCode.iterationSup < w} ν := by
  have hmem : RnSigmaIntervening.value ∈ canonicalRange 2 :=
    ⟨RnSigmaIntervening.code, RnSigmaIntervening.code_pattern, rfl⟩
  have hlt : RnLimitIterationCode.iterationSup < coreBound :=
    (RnSigmaIntervening.iterationSup_lt_value hR).trans
      (canonical_lt_coreBound ⟨_, hmem⟩)
  obtain ⟨h1, -, h3⟩ :=
    limit_next_value hR (RnHardWallSigma.iterationSup_isLimitOfHardWalls hR) hlt
  exact ⟨h1, h3⟩

end LogicUnity.CrossRepo.RnKappaIndex

#print axioms LogicUnity.CrossRepo.RnKappaIndex.mem_canonicalRange_iff
#print axioms LogicUnity.CrossRepo.RnKappaIndex.canonical_root
#print axioms LogicUnity.CrossRepo.RnKappaIndex.kappaIndexIso
#print axioms LogicUnity.CrossRepo.RnKappaIndex.valueIndex_eq_iff_kappaIndex
#print axioms LogicUnity.CrossRepo.RnKappaIndex.lift_valueIndex_eq_type
#print axioms LogicUnity.CrossRepo.RnKappaIndex.hasValueU_iff_kappaIndex
#print axioms LogicUnity.CrossRepo.RnKappaIndex.limit_next_value
#print axioms LogicUnity.CrossRepo.RnKappaIndex.limit_isKappaIndex
#print axioms LogicUnity.CrossRepo.RnKappaIndex.iterationSup_next_value
