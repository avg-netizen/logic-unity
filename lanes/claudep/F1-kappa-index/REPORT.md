# F1 — the κ-index law for pure order two (2026-12-15)

**Result: (a), (b), (c) and (d) are all Lean-checked.** No property was unavailable from
`presents`. Two were not in the repo and are proved here from the presentation:
transitivity of row one, and closure of row-one reach under limits (needed for `lh` to exist).

## Files (new; no existing file edited)

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnKappaIndex.lean` | 372 | abstract law, the laws from `presents`, (a)–(c) |
| `lean/LogicUnity/CrossRepo/RnKappaIndexValue.lean` | 201 | (d): `valueIndex`, `HasValueU`, limits below `coreBound` |

Namespace for both: `LogicUnity.CrossRepo.RnKappaIndex`.

## Build status and axioms (LEAN-CHECKED)

`lake build LogicUnity.CrossRepo.RnKappaIndex LogicUnity.CrossRepo.RnKappaIndexValue`, run
from `lean/` under `timeout`: **Build completed successfully (3654 jobs)**, no errors and no
warnings from either new file. No `sorry`, no `native_decide`, no `axiom` (grep of both
files is empty). `#print axioms` at the end of each file reports
`[propext, Classical.choice, Quot.sound]` for all 21 listed theorems:

- `RnKappaIndex.lean`: `rows1_trans`, `rows1_closed`, `hardWall_iff_lh`,
  `hardWall_iff_lh_bounded`, `exists_lh_iff_boundedReach`, `lh_strictMono`,
  `hardWallsBelowIso`, `isKappaIndex_root_iff_hardWalls`, `IsKappaIndex.unique`,
  `limit_min1`, `limit_lh_isLeast_ge`, `limit_lh_isLeast_gt`.
- `RnKappaIndexValue.lean`: `mem_canonicalRange_iff`, `canonical_root`, `kappaIndexIso`,
  `valueIndex_eq_iff_kappaIndex`, `lift_valueIndex_eq_type`, `hasValueU_iff_kappaIndex`,
  `limit_next_value`, `limit_isKappaIndex`, `iterationSup_next_value`.

## Definitions (for `R : Ord → Ord → Prop`; applied with `R = rows 1`)

```lean
structure Laws (R) : Prop where
  refl : ∀ a, R a a
  le : ∀ {a b}, R a b → a ≤ b
  trans : ∀ {a b c}, R a b → R b c → R a c
  between : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b
def Closed (R) : Prop := ∀ κ L, κ ≤ L → (∀ α < L, ∃ y, α < y ∧ y < L ∧ R κ y) → R κ L
def Wall (R) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ R u y     -- HardWall rows H, by rfl
def Min1 (R) (κ : Ord) : Prop := ∀ u < κ, ¬ R u κ                  -- κ is ≤₁-minimal
def IsLh (R) (κ H : Ord) : Prop := IsGreatest {y | R κ y} H        -- H = lh(κ)
def BoundedReach (R) (κ : Ord) : Prop := ∃ c, κ < c ∧ ¬ R κ c
noncomputable def root (R) (H : Ord) : Ord := sInf {κ | R κ H}     -- least κ with κ ≤₁ H
def IsKappaIndex (R) (ρ ξ : Ord) : Prop :=                         -- ρ is the ξ-th ≤₁-minimal ordinal
  Min1 R ρ ∧ Nonempty ({κ : Ord // Min1 R κ ∧ κ < ρ} ≃o Set.Iio ξ)
```

## Where the four properties come from

| Property | Source |
|---|---|
| reflexivity | `RnSerialCalibration.rows_refl` (existing) |
| `a ≤₁ b → a ≤ b` | `RnSerialCalibration.rows_le` (existing) |
| interval property | `Proofs.N61.rowOne_between` (existing) |
| transitivity | **new** `rows1_trans`, three lines from `presents` (not found in the repo by name) |
| limit closure of reach | **new** `rows1_closed`, from `presents`: a one-block existential has finitely many witnesses, all below some reached point |

`laws hR : Laws (rows 1)` and `closed hR : Closed (rows 1)` package them, for every
`hR : presents (· ≤ 2) false rows`.

## Exact statements (all with `hR : presents (· ≤ 2) false rows`)

**(a)**
```lean
theorem hardWall_iff_lh : HardWall rows H ↔ ∃ κ, Min1 (rows 1) κ ∧ IsLh (rows 1) κ H
theorem hardWall_iff_lh_bounded :
  HardWall rows H ↔ ∃ κ, Min1 (rows 1) κ ∧ BoundedReach (rows 1) κ ∧ IsLh (rows 1) κ H
theorem exists_lh_iff_boundedReach : (∃ H, IsLh (rows 1) κ H) ↔ BoundedReach (rows 1) κ
theorem hardWall_root (hH : HardWall rows H) :
  Min1 (rows 1) (root (rows 1) H) ∧ IsLh (rows 1) (root (rows 1) H) H
```
The witness κ is unique: abstract `root_eq_of_isLh : Min1 R κ → IsLh R κ H → root R H = κ`.

**(b)**
```lean
theorem lh_strictMono (hκ : Min1 (rows 1) κ) (hκ' : Min1 (rows 1) κ')
  (h : IsLh (rows 1) κ H) (h' : IsLh (rows 1) κ' H') : H < H' ↔ κ < κ'
theorem hardWall_root_lt_iff (hH : HardWall rows H) (hH' : HardWall rows H') :
  root (rows 1) H < root (rows 1) H' ↔ H < H'
noncomputable def hardWallsBelowIso (hH : HardWall rows H) :
  {H' : Ord // HardWall rows H' ∧ H' < H} ≃o {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) H}
theorem isKappaIndex_root_iff_hardWalls (hH : HardWall rows H) (ξ : Ord) :
  IsKappaIndex (rows 1) (root (rows 1) H) ξ ↔
    Nonempty ({H' : Ord // HardWall rows H' ∧ H' < H} ≃o Set.Iio ξ)
theorem IsKappaIndex.unique : IsKappaIndex R ρ ξ → IsKappaIndex R ρ ξ' → ξ = ξ'
```
Also abstract `wallIso : {H // Wall R H} ≃o {κ // Min1 R κ ∧ BoundedReach R κ}`.

**(c)**
```lean
theorem limit_min1 (hlim : IsLimitOfHardWalls rows σ) : Min1 (rows 1) σ
theorem limit_lh_isLeast_ge (hlim : IsLimitOfHardWalls rows σ) (h : IsLh (rows 1) σ ν) :
  IsLeast {H | HardWall rows H ∧ σ ≤ H} ν
theorem limit_lh_isLeast_gt (hlim : IsLimitOfHardWalls rows σ) (hn : ¬ HardWall rows σ)
  (h : IsLh (rows 1) σ ν) : IsLeast {H | HardWall rows H ∧ σ < H} ν
-- below coreBound, the two hypotheses are discharged:
theorem limit_next_value (hlim : IsLimitOfHardWalls rows σ) (hσ : σ < coreBound) :
  Min1 (rows 1) σ ∧ ¬ HardWall rows σ ∧
    ∃ ν, IsLh (rows 1) σ ν ∧ IsLeast {w | w ∈ canonicalRange 2 ∧ σ < w} ν
theorem limit_isKappaIndex (hlim : IsLimitOfHardWalls rows σ) (hσ : σ < coreBound)
  (ν : canonicalRange 2) (hν : IsLeast {w | w ∈ canonicalRange 2 ∧ σ < w} ν.1) :
  root (rows 1) ν.1 = σ ∧ IsKappaIndex (rows 1) σ (valueIndex ν)
theorem iterationSup_next_value :           -- "ν = lh(σ)" for σ = sup_n B(n)
  Min1 (rows 1) iterationSup ∧
    ∃ ν, IsLh (rows 1) iterationSup ν ∧ IsLeast {w | w ∈ canonicalRange 2 ∧ iterationSup < w} ν
```

**(d)**
```lean
theorem mem_canonicalRange_iff : v ∈ canonicalRange 2 ↔ v < coreBound ∧ HardWall rows v
theorem canonical_root (v : canonicalRange 2) :
  Min1 (rows 1) (root (rows 1) v.1) ∧ IsLh (rows 1) (root (rows 1) v.1) v.1
noncomputable def kappaIndexIso (v : canonicalRange 2) :
  {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} ≃o Set.Iio (valueIndex v)
theorem valueIndex_eq_iff_kappaIndex (v : canonicalRange 2) (ξ : Ord) :
  valueIndex v = ξ ↔ IsKappaIndex (rows 1) (root (rows 1) v.1) ξ
theorem lift_valueIndex_eq_type (v : canonicalRange 2) :
  Ordinal.lift.{1} (valueIndex v) =
    Ordinal.type (fun a b : {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) v.1} => a < b)
theorem hasValueU_iff_kappaIndex (x : U) (v : canonicalRange 2) :
  HasValueU 2 x v ↔ IsKappaIndex (rows 1) (root (rows 1) v.1) (U.t x)
```
`mem_canonicalRange_iff` holds for every presentation, not only Wilken's rows: it moves
`mem_unmarkedMaxima_iff_wilkenHardWall` across `Proofs.N27.presents_unique` and
`RnII3Canonical313.value_eq_canonical`.

## What did not go as the brief states

1. **(c), strict form, needs one hypothesis the four laws do not give.** "The least hard wall
   *above* H\* is lh(H\*)" is false for the four laws alone when "above" is strict: with
   `R` = equality every ordinal is a wall, so a limit of walls is a wall and `lh(H*) = H*`
   (PAPER remark, not Lean-checked). The Lean statements are therefore: non-strict with no
   extra hypothesis (`limit_lh_isLeast_ge`); strict given `¬ HardWall rows σ`
   (`limit_lh_isLeast_gt`); strict and unconditional below `coreBound`
   (`limit_next_value`, using A-R1043 limit exclusion and A-R1048). Whether a strict limit
   of hard walls at or above `coreBound` can be a hard wall is **not decided here**.
2. **`lh` existence needs limit closure**, a fifth property not in the brief's list. It is
   provable from `presents` (`rows1_closed`), so nothing is blocked. Only (b)'s order-type
   form and (d) use it; (a), `lh_strictMono` and (c) non-strict use the four laws only.
3. **The order-type equation is lifted one universe.** `{κ : Ord // …}` lives in `Type 1`,
   so the literal form is `lift.{1} (valueIndex v) = type …`. The universe-free forms are
   `kappaIndexIso` and `IsKappaIndex`.
4. (d) is for `n = 2` only (`canonicalRange 2`, `HasValueU 2`), as the brief asks.
5. The module docstring of `RnKappaIndexValue.lean` does not list `limit_isKappaIndex`
   (added last; left as is rather than rebuild for a comment).

## Not checked here

- The numerical identifications in S1 §0 (σ = ε_ω, ν = ε_ω·(ω+1)+1, ι(V(Q₂)) = φ(2,0)) remain
  CONJECTURE/READING. What is now Lean-checked is the structural half: ν = lh(σ), root(ν) = σ,
  and ι(ν) is the κ-index of σ.
- `RnEncoderUnitForest.lean` was read for statements only, as instructed.

## Single next step

Turn `IsKappaIndex` into an explicit enumeration κ_ξ by adding the two missing recursion
clauses in a new `RnKappaIndexEnum.lean`: the base "0 is the 0-th ≤₁-minimal ordinal" and the
successor step "the next ≤₁-minimal ordinal after κ is `lh(κ) + 1`" (PAPER, not attempted:
`H + 1` is ≤₁-minimal for a wall `H` straight from the definition of a wall, and nothing in
`(κ, lh κ]` is minimal because κ reaches it). With `limit_isKappaIndex` as the limit clause
this gives κ_ξ by recursion, so Wilken's κ-table can be tested against `B k`, σ and ν.
