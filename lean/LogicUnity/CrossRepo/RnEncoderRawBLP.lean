import LogicUnity.CrossRepo.RnEncoderCore
import LogicUnity.CrossRepo.RnEncoderUnitForest
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.BranchThreshold
import LogicUnity.CrossRepo.DeepTermCompareCofinal
import LogicUnity.CrossRepo.DeepTermCompare4
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness

/-!
# General Raw-BLP → `R_n` Order-Type-Continuous Encoder and Unconditional `Roots` → `R₂` Bridge Through the Small Veblen Ordinal

Lane: I-1 / Front 2 & Component 6 (generalizing A-R1053 `RnEncoderUnitForest` from `UnitForest.U`
below `φ(2, 0)` to arbitrary raw Candidate A BLPs `Pat` / `HasRankRaw` and all `Roots` below
`smallVeblenOrdinal`, discharged unconditionally at order 2 via A-R1101 `RnSmallVeblenOrdinal`).

## Main results

1. **`IsSupValue`** (`isSupValue_iff_valueIndex`, `isSupValue_iff_isLeastAbove`,
   `isSupValue_iff_iSup`): positional characterization of suprema in `canonicalRange n` without
   requiring `NoMax`, coinciding with `IsLeastAbove` and Gemini's raw-supremum formulation at
   order 2 whenever `NoMax` holds.
2. **Raw Qi rank steps & downward closure** (`RawStep`, `RawReach`, `rawReach_down`,
   `RawStepClosed.down`): every ordinal below the raw rank of a pattern `p : Pat` is the raw rank
   of a pattern reachable from `p` by raw Qi steps (`del`, `succ`, `E (m + 1)`, `M`).
3. **Value-side raw Qi recursion `HasValueRaw n : Pat → canonicalRange n → Prop`**:
   * `hasValueRaw_iff`: `HasValueRaw n p v ↔ HasRankRaw p (valueIndex v)` (value-side Theorem J
     for arbitrary raw BLPs).
   * `hasValueRaw_unique`, `exists_hasValueRaw_iff`.
   * `eq_rawEncoder_of_recursion`: uniqueness of any encoder satisfying the 5 raw Qi recursion
     clauses on a `RawStepClosed` class of ranked patterns.
   * `index_ge_rawRank_of_stepClosed` & `rawEncoder_le_of_strictMono`: pointwise minimality among
     ALL strictly rank-monotone encoders on a `RawStepClosed` class (no continuity assumed).
4. **Unconditional `Roots` → `R₂` bridge through `smallVeblenOrdinal`**:
   * `exists_hasValueRaw_of_lt_svo`: every raw BLP with raw rank `< smallVeblenOrdinal` has a
     unique `HasValueRaw 2 p v` in `canonicalRange 2`.
   * `rootsEncoder : AstraA3.Roots → canonicalRange 2`: total, strictly rank-faithful,
     order-type continuous, surjective onto `{v : canonicalRange 2 | valueIndex v < smallVeblenOrdinal}`.
   * `exists_strictMono_roots_iff`: a strictly rank-monotone encoder of all `Roots` into
     `canonicalRange n` exists iff `smallVeblenOrdinal ≤ canonicalAnswer n` (unconditionally
     satisfied at `n = 2` via A-R1101).
   * `copyWithChild_hasValueRaw_iff`: exact boundary at Qi's first rank-`S` pattern
     `copyWithChild` — `(∃ v, HasValueRaw 2 copyWithChild v) ↔ smallVeblenOrdinal < canonicalAnswer 2`.
5. **Compatibility & computable comparison**:
   * `hasValueRaw_iff_hasValueU` & `rawEncoder_eq_unitEncoder`: literal agreement with A-R1053's
     `UnitForest.U` encoder (and hence A-R1055/A-R1086's `V`/`A`/`W` families).
   * `inF4Encoder` & `cmp4_eq_compare_inF4Encoder`: A-R1015's executable `cmp4` decides the exact
     order of `R₂` canonical values for all `InF4` `DeepItems.Roots` (cofinal in `smallVeblenOrdinal`
     via `bareUnit`).
6. **`R1Calculator` checks below `ε₀`** (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnEncoderRawBLP

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal candidate_eq_smallVeblenOrdinal)
open scoped Ordinal

/-! ### 1. Suprema in `canonicalRange n` and order-type continuity -/

/-- `v` is the least image value at or above every term of `g`. Unlike `IsLeastAbove`,
this handles both non-degenerate (`NoMax`) and degenerate (eventually attaining a maximum)
limit sequences uniformly. -/
def IsSupValue {n : ℕ} (g : ℕ → canonicalRange n) (v : canonicalRange n) : Prop :=
  IsLeast {w : canonicalRange n | ∀ m, g m ≤ w} v

/-- **Positional characterization of `IsSupValue`** (for arbitrary `g`, with no `NoMax` hypothesis). -/
theorem isSupValue_iff_valueIndex {n : ℕ} {g : ℕ → canonicalRange n} (v : canonicalRange n) :
    IsSupValue g v ↔ valueIndex v = ⨆ m, valueIndex (g m) := by
  constructor
  · intro hv
    have hle : (⨆ m, valueIndex (g m)) ≤ valueIndex v :=
      Ordinal.iSup_le fun m => (idx_le _ _).2 (hv.1 m)
    refine le_antisymm ?_ hle
    by_contra hlt
    have hlt' : (⨆ m, valueIndex (g m)) < valueIndex v := lt_of_not_ge hlt
    have hA : (⨆ m, valueIndex (g m)) < canonicalAnswer n := hlt'.trans (valueIndex_lt_answer v)
    let w := enumValue n (⨆ m, valueIndex (g m)) hA
    have hw : ∀ m, g m ≤ w := fun m => by
      rw [← idx_le, valueIndex_enumValue]
      exact Ordinal.le_iSup (fun k => valueIndex (g k)) m
    have hvw := (idx_le v w).2 (hv.2 hw)
    rw [valueIndex_enumValue] at hvw
    exact (not_le.2 hlt') hvw
  · intro hv
    refine ⟨fun m => ?_, fun w hw => ?_⟩
    · rw [← idx_le, hv]
      exact Ordinal.le_iSup (fun k => valueIndex (g k)) m
    · rw [← idx_le, hv]
      exact Ordinal.iSup_le fun m => (idx_le _ _).2 (hw m)

/-- On non-degenerate sequences (`NoMax g`), `IsSupValue` and `IsLeastAbove` coincide. -/
theorem isSupValue_iff_isLeastAbove {n : ℕ} {g : ℕ → canonicalRange n} (hg : NoMax g)
    (v : canonicalRange n) :
    IsSupValue g v ↔ IsLeastAbove g v := by
  rw [isSupValue_iff_valueIndex, isLeastAbove_iff_valueIndex hg]

/-- At order 2, on non-degenerate sequences (`NoMax g`), `IsSupValue` also coincides with
Gemini's raw-supremum formulation. -/
theorem isSupValue_iff_iSup {g : ℕ → canonicalRange 2} (hg : NoMax g) (v : canonicalRange 2) :
    IsSupValue g v ↔ IsLeast {w : canonicalRange 2 | (⨆ m, (g m).val) < w.val} v := by
  rw [isSupValue_iff_isLeastAbove hg, isLeastAbove_iff_iSup hg]

/-! ### 2. Raw Qi rank steps, reachability, and downward closure -/

/-- One step of Qi's raw rank recursion (`HasRankRaw`). -/
inductive RawStep : Pat → Pat → Prop
  | del {p : Pat} : Raw.case p = .del → RawStep p p.dropLast
  | succ {p : Pat} : Raw.case p = .successor → RawStep p p.dropLast
  | lim {p q : Pat} (m : ℕ) : Raw.case p = .limit → Raw.E p (m + 1) = some q → RawStep p q
  | trans {p q : Pat} : Raw.case p = .M → Raw.M p = some q → RawStep p q

/-- Reflexive-transitive closure of raw Qi rank steps. -/
def RawReach : Pat → Pat → Prop := Relation.ReflTransGen RawStep

/-- A class of raw patterns closed under raw Qi rank steps. -/
def RawStepClosed (D : Set Pat) : Prop := ∀ p ∈ D, ∀ q, RawStep p q → q ∈ D

/-- Every raw step from a ranked pattern lands on a ranked pattern of rank at most the source. -/
theorem rawStep_rank_le {p q : Pat} {α : Ord} (hp : HasRankRaw p α) (hst : RawStep p q) :
    ∃ β ≤ α, HasRankRaw q β := by
  cases hst with
  | del hc =>
    cases hp with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del _ hq => exact ⟨α, le_rfl, hq⟩
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | succ hc =>
    cases hp with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ _ hq => exact ⟨_, le_self_add, hq⟩
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | lim m hc hE =>
    cases hp with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim f q' _ hE' hq' =>
      have eq : q = q' m := Option.some.inj (hE.symm.trans (hE' m))
      exact ⟨f m, Ordinal.le_iSup f m, eq ▸ hq' m⟩
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | trans hc hM =>
    cases hp with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans _ hM' hq =>
      have eq : q = _ := Option.some.inj (hM.symm.trans hM')
      exact ⟨α, le_rfl, eq ▸ hq⟩

theorem rawReach_rank_le {p q : Pat} {α : Ord} (hp : HasRankRaw p α) (hr : RawReach p q) :
    ∃ β ≤ α, HasRankRaw q β := by
  induction hr with
  | refl => exact ⟨α, le_rfl, hp⟩
  | tail _ hst ih =>
    obtain ⟨β, hβα, hβ⟩ := ih
    obtain ⟨γ, hγβ, hγ⟩ := rawStep_rank_le hβ hst
    exact ⟨γ, hγβ.trans hβα, hγ⟩

/-- **Downward closure of raw BLP ranks.** Every ordinal strictly below the raw rank of `p`
is the raw rank of a pattern reachable from `p` by raw Qi steps. -/
theorem rawReach_down {p : Pat} {α : Ord} (hp : HasRankRaw p α) :
    ∀ β < α, ∃ q : Pat, RawReach p q ∧ HasRankRaw q β := by
  induction hp with
  | zero _ => intro β hβ; exact absurd hβ (not_lt.2 zero_le)
  | @del p α hc _ ih =>
    intro β hβ
    obtain ⟨q, hq, hβq⟩ := ih β hβ
    exact ⟨q, (Relation.ReflTransGen.single (RawStep.del hc)).trans hq, hβq⟩
  | @succ p α hc hdrop ih =>
    intro β hβ
    have hst : RawReach p p.dropLast := Relation.ReflTransGen.single (RawStep.succ hc)
    rcases (Order.lt_add_one_iff.1 hβ).lt_or_eq with h | h
    · obtain ⟨q, hq, hβq⟩ := ih β h
      exact ⟨q, hst.trans hq, hβq⟩
    · exact ⟨p.dropLast, hst, h ▸ hdrop⟩
  | @lim p f q hc hE _ ih =>
    intro β hβ
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hβ
    obtain ⟨r, hr, hβr⟩ := ih m β hm
    exact ⟨r, (Relation.ReflTransGen.single (RawStep.lim m hc (hE m))).trans hr, hβr⟩
  | @trans p q α hc hM _ ih =>
    intro β hβ
    obtain ⟨r, hr, hβr⟩ := ih β hβ
    exact ⟨r, (Relation.ReflTransGen.single (RawStep.trans hc hM)).trans hr, hβr⟩

theorem RawStepClosed.reach {D : Set Pat} (hD : RawStepClosed D) {p q : Pat} (hp : p ∈ D)
    (hr : RawReach p q) : q ∈ D := by
  induction hr with
  | refl => exact hp
  | tail _ hst ih => exact hD _ ih _ hst

theorem RawStepClosed.down {D : Set Pat} (hD : RawStepClosed D)
    {p : Pat} (hpD : p ∈ D) {α : Ord} (hp : HasRankRaw p α) :
    ∀ β < α, ∃ q ∈ D, HasRankRaw q β := by
  intro β hβ
  obtain ⟨q, hr, hq⟩ := rawReach_down hp β hβ
  exact ⟨q, hD.reach hpD hr, hq⟩

/-- For any ordinal bound `θ`, the set of raw BLPs with raw rank `< θ` is `RawStepClosed`. -/
theorem rawStepClosed_ranked_lt (θ : Ord) :
    RawStepClosed {p : Pat | ∃ α < θ, HasRankRaw p α} := by
  rintro p ⟨α, hα, hp⟩ q hst
  obtain ⟨β, hβα, hβ⟩ := rawStep_rank_le hp hst
  exact ⟨β, hβα.trans_lt hα, hβ⟩

/-- The set of all ranked raw BLPs is `RawStepClosed`. -/
theorem rawStepClosed_ranked : RawStepClosed {p : Pat | ∃ α, HasRankRaw p α} := by
  rintro p ⟨α, hp⟩ q hst
  obtain ⟨β, _, hβ⟩ := rawStep_rank_le hp hst
  exact ⟨β, hβ⟩

/-! ### 3. The value-side raw Qi recursion `HasValueRaw` -/

/-- Value-side analogue of Qi's raw rank recursion `HasRankRaw` into `canonicalRange n`. -/
inductive HasValueRaw (n : ℕ) : Pat → canonicalRange n → Prop
  | zero {p : Pat} {v : canonicalRange n} :
      Raw.case p = .zero → IsLeast Set.univ v → HasValueRaw n p v
  | del {p : Pat} {v : canonicalRange n} :
      Raw.case p = .del → HasValueRaw n p.dropLast v → HasValueRaw n p v
  | succ {p : Pat} {w v : canonicalRange n} :
      Raw.case p = .successor → HasValueRaw n p.dropLast w → IsLeast {z | w < z} v →
      HasValueRaw n p v
  | lim {p : Pat} {v : canonicalRange n} (g : ℕ → canonicalRange n) (q : ℕ → Pat) :
      Raw.case p = .limit → (∀ m, Raw.E p (m + 1) = some (q m)) →
      (∀ m, HasValueRaw n (q m) (g m)) → IsSupValue g v → HasValueRaw n p v
  | trans {p q : Pat} {v : canonicalRange n} :
      Raw.case p = .M → Raw.M p = some q → HasValueRaw n q v → HasValueRaw n p v

theorem hasValueRaw_hasRankRaw {n : ℕ} {p : Pat} {v : canonicalRange n} (h : HasValueRaw n p v) :
    HasRankRaw p (valueIndex v) := by
  induction h with
  | zero hc hv =>
    rw [(isLeast_univ_iff_valueIndex _).1 hv]
    exact HasRankRaw.zero hc
  | del hc _ ih =>
    exact HasRankRaw.del hc ih
  | @succ p w v hc _ hv ih =>
    rw [(isLeast_gt_iff_valueIndex w v).1 hv]
    exact HasRankRaw.succ hc ih
  | @lim p v g q hc hE _ hv ih =>
    rw [(isSupValue_iff_valueIndex v).1 hv]
    exact HasRankRaw.lim (fun m => valueIndex (g m)) q hc hE ih
  | trans hc hM _ ih =>
    exact HasRankRaw.trans hc hM ih

theorem hasValueRaw_of_hasRankRaw {n : ℕ} {p : Pat} {α : Ord} (hp : HasRankRaw p α) :
    ∀ {v : canonicalRange n}, valueIndex v = α → HasValueRaw n p v := by
  induction hp with
  | zero hc =>
    intro v hv
    exact HasValueRaw.zero hc ((isLeast_univ_iff_valueIndex v).2 hv)
  | del hc _ ih =>
    intro v hv
    exact HasValueRaw.del hc (ih hv)
  | @succ p α hc _ ih =>
    intro v hv
    have hα : α < canonicalAnswer n := by
      have hlt := valueIndex_lt_answer v
      rw [hv] at hlt
      exact le_self_add.trans_lt hlt
    let w := enumValue n α hα
    have hw : valueIndex w = α := valueIndex_enumValue n α hα
    refine HasValueRaw.succ hc (ih hw) ?_
    rw [isLeast_gt_iff_valueIndex, hw, hv]
  | @lim p f q hc hE _ ih =>
    intro v hv
    have hfm : ∀ m, f m < canonicalAnswer n := fun m => by
      have hlt := valueIndex_lt_answer v
      rw [hv] at hlt
      exact (Ordinal.le_iSup f m).trans_lt hlt
    let g : ℕ → canonicalRange n := fun m => enumValue n (f m) (hfm m)
    have hg : ∀ m, valueIndex (g m) = f m := fun m => valueIndex_enumValue n (f m) (hfm m)
    refine HasValueRaw.lim g q hc hE (fun m => ih m (hg m)) ?_
    rw [isSupValue_iff_valueIndex, hv]
    exact congrArg _ (funext fun m => (hg m).symm)
  | trans hc hM _ ih =>
    intro v hv
    exact HasValueRaw.trans hc hM (ih hv)

/-- **Value-side Theorem J for arbitrary raw BLPs.**
`HasValueRaw n p v` holds iff `p` has raw rank equal to the position `valueIndex v`. -/
theorem hasValueRaw_iff {n : ℕ} (p : Pat) (v : canonicalRange n) :
    HasValueRaw n p v ↔ HasRankRaw p (valueIndex v) :=
  ⟨hasValueRaw_hasRankRaw, fun h => hasValueRaw_of_hasRankRaw h rfl⟩

/-- Functionality of `HasValueRaw`. -/
theorem hasValueRaw_unique {n : ℕ} {p : Pat} {v₁ v₂ : canonicalRange n}
    (h₁ : HasValueRaw n p v₁) (h₂ : HasValueRaw n p v₂) : v₁ = v₂ :=
  (eq_iff_valueIndex_eq v₁ v₂).2
    (hasRankRaw_unique (hasValueRaw_hasRankRaw h₁) (hasValueRaw_hasRankRaw h₂))

/-- Existence criterion for `HasValueRaw`. -/
theorem exists_hasValueRaw_iff {n : ℕ} (p : Pat) :
    (∃ v : canonicalRange n, HasValueRaw n p v) ↔ ∃ α < canonicalAnswer n, HasRankRaw p α := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨valueIndex v, valueIndex_lt_answer v, hasValueRaw_hasRankRaw hv⟩
  · rintro ⟨α, hα, hp⟩
    exact ⟨enumValue n α hα, (hasValueRaw_iff p _).2 (by rw [valueIndex_enumValue]; exact hp)⟩

/-- The canonical position-faithful raw-BLP encoder. -/
noncomputable def rawEncoder (n : ℕ) (p : Pat) (α : Ord) (_hp : HasRankRaw p α)
    (h : α < canonicalAnswer n) : canonicalRange n :=
  enumValue n α h

theorem valueIndex_rawEncoder {n : ℕ} {p : Pat} {α : Ord} (hp : HasRankRaw p α)
    (h : α < canonicalAnswer n) :
    valueIndex (rawEncoder n p α hp h) = α :=
  valueIndex_enumValue n α h

theorem rawEncoder_hasValueRaw {n : ℕ} {p : Pat} {α : Ord} (hp : HasRankRaw p α)
    (h : α < canonicalAnswer n) :
    HasValueRaw n p (rawEncoder n p α hp h) :=
  (hasValueRaw_iff p _).2 (by rw [valueIndex_rawEncoder]; exact hp)

theorem rawEncoder_lt_iff {n : ℕ} {p₁ p₂ : Pat} {α₁ α₂ : Ord}
    (hp₁ : HasRankRaw p₁ α₁) (hp₂ : HasRankRaw p₂ α₂)
    (h₁ : α₁ < canonicalAnswer n) (h₂ : α₂ < canonicalAnswer n) :
    rawEncoder n p₁ α₁ hp₁ h₁ < rawEncoder n p₂ α₂ hp₂ h₂ ↔ α₁ < α₂ :=
  enumValue_lt_iff h₁ h₂

theorem rawEncoder_eq_iff {n : ℕ} {p₁ p₂ : Pat} {α₁ α₂ : Ord}
    (hp₁ : HasRankRaw p₁ α₁) (hp₂ : HasRankRaw p₂ α₂)
    (h₁ : α₁ < canonicalAnswer n) (h₂ : α₂ < canonicalAnswer n) :
    rawEncoder n p₁ α₁ hp₁ h₁ = rawEncoder n p₂ α₂ hp₂ h₂ ↔ α₁ = α₂ := by
  rw [eq_iff_valueIndex_eq, valueIndex_rawEncoder, valueIndex_rawEncoder]

/-- Order-type continuity of `rawEncoder` at every raw limit pattern (both `IsSupValue`
and, when the approximant ranks have no maximum, `IsLeastAbove` and order-2 raw `iSup`). -/
theorem rawEncoder_lim_isSup {n : ℕ} {p : Pat} {f : ℕ → Ord} {q : ℕ → Pat}
    (hc : Raw.case p = .limit) (hE : ∀ m, Raw.E p (m + 1) = some (q m))
    (hq : ∀ m, HasRankRaw (q m) (f m)) (h : (⨆ m, f m) < canonicalAnswer n) :
    IsSupValue (fun m => rawEncoder n (q m) (f m) (hq m) ((Ordinal.le_iSup f m).trans_lt h))
      (rawEncoder n p (⨆ m, f m) (HasRankRaw.lim f q hc hE hq) h) := by
  rw [isSupValue_iff_valueIndex, valueIndex_rawEncoder]
  exact congrArg _ (funext fun m => (valueIndex_rawEncoder (hq m) _).symm)

theorem rawEncoder_lim_iSup {p : Pat} {f : ℕ → Ord} {q : ℕ → Pat}
    (hc : Raw.case p = .limit) (hE : ∀ m, Raw.E p (m + 1) = some (q m))
    (hq : ∀ m, HasRankRaw (q m) (f m)) (h : (⨆ m, f m) < canonicalAnswer 2)
    (hnomax : ∀ m, ∃ m', f m < f m') :
    IsLeast {w : canonicalRange 2 |
      (⨆ m, (rawEncoder 2 (q m) (f m) (hq m) ((Ordinal.le_iSup f m).trans_lt h)).val) < w.val}
      (rawEncoder 2 p (⨆ m, f m) (HasRankRaw.lim f q hc hE hq) h) := by
  have hg : NoMax (fun m => rawEncoder 2 (q m) (f m) (hq m) ((Ordinal.le_iSup f m).trans_lt h)) := by
    intro m
    obtain ⟨m', hm'⟩ := hnomax m
    exact ⟨m', (rawEncoder_lt_iff (hq m) (hq m') _ _).2 hm'⟩
  exact (isSupValue_iff_iSup hg _).1 (rawEncoder_lim_isSup hc hE hq h)

/-! ### 4. Uniqueness and pointwise minimality on raw-step-closed classes -/

/-- **Uniqueness of the recursive raw-BLP encoder.** Any encoder obeying the 5 raw Qi recursion
clauses on a `RawStepClosed` class `D` of ranked patterns satisfies `HasValueRaw n p (H p)`
and therefore agrees identically with `rawEncoder`. -/
theorem hasValueRaw_of_recursion {n : ℕ} (D : Set Pat) (hD : RawStepClosed D)
    (H : Pat → canonicalRange n)
    (hzero : ∀ p ∈ D, Raw.case p = .zero → IsLeast Set.univ (H p))
    (hdel : ∀ p ∈ D, Raw.case p = .del → H p = H p.dropLast)
    (hsucc : ∀ p ∈ D, Raw.case p = .successor → IsLeast {z | H p.dropLast < z} (H p))
    (hlim : ∀ p ∈ D, ∀ q : ℕ → Pat, Raw.case p = .limit →
      (∀ m, Raw.E p (m + 1) = some (q m)) → IsSupValue (fun m => H (q m)) (H p))
    (htrans : ∀ p ∈ D, ∀ q, Raw.case p = .M → Raw.M p = some q → H p = H q) :
    ∀ {p : Pat} {α : Ord}, p ∈ D → HasRankRaw p α → HasValueRaw n p (H p) := by
  intro p α hpD hp
  induction hp with
  | zero hc => exact HasValueRaw.zero hc (hzero _ hpD hc)
  | @del p α hc _ ih =>
    rw [hdel p hpD hc]
    exact HasValueRaw.del hc (ih (hD p hpD p.dropLast (RawStep.del hc)))
  | @succ p α hc _ ih =>
    exact HasValueRaw.succ hc (ih (hD p hpD p.dropLast (RawStep.succ hc))) (hsucc p hpD hc)
  | @lim p f q hc hE _ ih =>
    exact HasValueRaw.lim (fun m => H (q m)) q hc hE
      (fun m => ih m (hD p hpD (q m) (RawStep.lim m hc (hE m)))) (hlim p hpD q hc hE)
  | @trans p q α hc hM _ ih =>
    rw [htrans p hpD q hc hM]
    exact HasValueRaw.trans hc hM (ih (hD p hpD q (RawStep.trans hc hM)))

theorem eq_rawEncoder_of_recursion {n : ℕ} (D : Set Pat) (hD : RawStepClosed D)
    (H : Pat → canonicalRange n)
    (hzero : ∀ p ∈ D, Raw.case p = .zero → IsLeast Set.univ (H p))
    (hdel : ∀ p ∈ D, Raw.case p = .del → H p = H p.dropLast)
    (hsucc : ∀ p ∈ D, Raw.case p = .successor → IsLeast {z | H p.dropLast < z} (H p))
    (hlim : ∀ p ∈ D, ∀ q : ℕ → Pat, Raw.case p = .limit →
      (∀ m, Raw.E p (m + 1) = some (q m)) → IsSupValue (fun m => H (q m)) (H p))
    (htrans : ∀ p ∈ D, ∀ q, Raw.case p = .M → Raw.M p = some q → H p = H q)
    {p : Pat} {α : Ord} (hpD : p ∈ D) (hp : HasRankRaw p α) (h : α < canonicalAnswer n) :
    H p = rawEncoder n p α hp h :=
  hasValueRaw_unique (hasValueRaw_of_recursion D hD H hzero hdel hsucc hlim htrans hpD hp)
    (rawEncoder_hasValueRaw hp h)

/-- Helper: classical rank function on ranked raw patterns. -/
noncomputable def rawRank (p : Pat) : Ord :=
  if h : ∃ α, HasRankRaw p α then Classical.choose h else 0

theorem rawRank_eq {p : Pat} {α : Ord} (hp : HasRankRaw p α) : rawRank p = α := by
  have h : ∃ β, HasRankRaw p β := ⟨α, hp⟩
  simp only [rawRank, dif_pos h]
  exact hasRankRaw_unique (Classical.choose_spec h) hp

/-- **General raw-BLP obstruction.** Every rank-strictly-monotone encoder `H` on a
`RawStepClosed` class `D` of ranked patterns (no continuity assumed) places each pattern at or
above its raw rank. -/
theorem index_ge_rawRank_of_stepClosed {n : ℕ} (D : Set Pat) (hD : RawStepClosed D)
    (hranked : ∀ p ∈ D, ∃ α, HasRankRaw p α)
    (H : Pat → canonicalRange n)
    (hH : ∀ p ∈ D, ∀ q ∈ D, ∀ α β, HasRankRaw p α → HasRankRaw q β → α < β → H p < H q)
    {p : Pat} (hpD : p ∈ D) {α : Ord} (hp : HasRankRaw p α) :
    α ≤ valueIndex (H p) := by
  have hdown : ∀ s ∈ D, ∀ β < rawRank s, ∃ t ∈ D, rawRank t = β := by
    intro s hs β hβ
    obtain ⟨γ, hγ⟩ := hranked s hs
    rw [rawRank_eq hγ] at hβ
    obtain ⟨t, htD, hβt⟩ := hD.down hs hγ β hβ
    exact ⟨t, htD, rawRank_eq hβt⟩
  have hmono : ∀ s ∈ D, ∀ t ∈ D, rawRank s < rawRank t → H s < H t := by
    intro s hs t ht hlt
    obtain ⟨γ, hγ⟩ := hranked s hs
    obtain ⟨δ, hδ⟩ := hranked t ht
    rw [rawRank_eq hγ, rawRank_eq hδ] at hlt
    exact hH s hs t ht γ δ hγ hδ hlt
  simpa [rawRank_eq hp] using index_ge_rank rawRank D hdown H hmono p hpD

/-- `rawEncoder` is the pointwise least strictly rank-monotone encoder on any `RawStepClosed`
class of ranked patterns. -/
theorem rawEncoder_le_of_strictMono {n : ℕ} (D : Set Pat) (hD : RawStepClosed D)
    (hranked : ∀ p ∈ D, ∃ α, HasRankRaw p α)
    (H : Pat → canonicalRange n)
    (hH : ∀ p ∈ D, ∀ q ∈ D, ∀ α β, HasRankRaw p α → HasRankRaw q β → α < β → H p < H q)
    {p : Pat} (hpD : p ∈ D) {α : Ord} (hp : HasRankRaw p α) (h : α < canonicalAnswer n) :
    rawEncoder n p α hp h ≤ H p := by
  rw [← idx_le, valueIndex_rawEncoder]
  exact index_ge_rawRank_of_stepClosed D hD hranked H hH hpD hp

/-! ### 5. Unconditional Raw-BLP → `R₂` Bridge Through `smallVeblenOrdinal` -/

/-- **Unconditional raw-BLP encoding below `smallVeblenOrdinal`.**
Using A-R1101 (`smallVeblenOrdinal_le_canonicalAnswer`), every raw BLP with raw rank strictly
below `smallVeblenOrdinal` has a unique canonical `R₂` value satisfying `HasValueRaw 2`. -/
theorem exists_hasValueRaw_of_lt_svo {p : Pat} {α : Ord} (hp : HasRankRaw p α)
    (hα : α < smallVeblenOrdinal) :
    ∃! v : canonicalRange 2, HasValueRaw 2 p v := by
  have hlt : α < canonicalAnswer 2 := hα.trans_le smallVeblenOrdinal_le_canonicalAnswer
  refine ⟨rawEncoder 2 p α hp hlt, rawEncoder_hasValueRaw hp hlt, fun v hv => ?_⟩
  exact hasValueRaw_unique hv (rawEncoder_hasValueRaw hp hlt)

/-- For every `t : AstraA3.Roots`, `t.rows` has raw rank `t.eval.val < smallVeblenOrdinal`. -/
theorem roots_hasRankRaw (t : LogicUnity.Lanes.AstraA3.Roots) :
    HasRankRaw t.rows t.eval.val :=
  (LogicUnity.Lanes.AstraA3.Term.rank_iff t t.eval.val).2 rfl

theorem roots_val_lt_svo (t : LogicUnity.Lanes.AstraA3.Roots) :
    t.eval.val < smallVeblenOrdinal := by
  rw [← candidate_eq_smallVeblenOrdinal]
  exact LogicUnity.Lanes.AstraA3.Term.below_candidate t

/-- **Unconditional total `Roots` → `R₂` encoder.** Maps every `t : AstraA3.Roots` (spanning all
ranks below `smallVeblenOrdinal`) into `canonicalRange 2`. -/
noncomputable def rootsEncoder (t : LogicUnity.Lanes.AstraA3.Roots) : canonicalRange 2 :=
  rawEncoder 2 t.rows t.eval.val (roots_hasRankRaw t)
    ((roots_val_lt_svo t).trans_le smallVeblenOrdinal_le_canonicalAnswer)

theorem valueIndex_rootsEncoder (t : LogicUnity.Lanes.AstraA3.Roots) :
    valueIndex (rootsEncoder t) = t.eval.val :=
  valueIndex_rawEncoder (roots_hasRankRaw t) _

theorem rootsEncoder_hasValueRaw (t : LogicUnity.Lanes.AstraA3.Roots) :
    HasValueRaw 2 t.rows (rootsEncoder t) :=
  rawEncoder_hasValueRaw (roots_hasRankRaw t) _

theorem rootsEncoder_lt_iff (t₁ t₂ : LogicUnity.Lanes.AstraA3.Roots) :
    rootsEncoder t₁ < rootsEncoder t₂ ↔ t₁.eval.val < t₂.eval.val :=
  rawEncoder_lt_iff (roots_hasRankRaw t₁) (roots_hasRankRaw t₂) _ _

theorem rootsEncoder_eq_iff (t₁ t₂ : LogicUnity.Lanes.AstraA3.Roots) :
    rootsEncoder t₁ = rootsEncoder t₂ ↔ t₁.eval.val = t₂.eval.val :=
  rawEncoder_eq_iff (roots_hasRankRaw t₁) (roots_hasRankRaw t₂) _ _

/-- **Exact surjectivity onto `{v : canonicalRange 2 | valueIndex v < smallVeblenOrdinal}`.** -/
theorem rootsEncoder_surj_lt_svo {v : canonicalRange 2} (hv : valueIndex v < smallVeblenOrdinal) :
    ∃ t : LogicUnity.Lanes.AstraA3.Roots, rootsEncoder t = v := by
  obtain ⟨t, ht⟩ := (LogicUnity.CrossRepo.local_terminal_iff (valueIndex v)).2 hv
  have hval : valueIndex v = t.eval.val := (LogicUnity.Lanes.AstraA3.Term.rank_iff t _).1 ht
  exact ⟨t, (eq_iff_valueIndex_eq _ _).2 (by rw [valueIndex_rootsEncoder, hval])⟩

/-- **Exact threshold criterion for `Roots`** (generalizing A-R1053 `exists_strictMono_iff` from
`UnitForest.U` / `φ(2, 0)` to `Roots` / `smallVeblenOrdinal`): a strictly rank-monotone encoder
of all `Roots` into `canonicalRange n` exists iff `smallVeblenOrdinal ≤ canonicalAnswer n`. -/
theorem exists_strictMono_roots_iff (n : ℕ) :
    (∃ H : LogicUnity.Lanes.AstraA3.Roots → canonicalRange n,
      ∀ t₁ t₂ : LogicUnity.Lanes.AstraA3.Roots, t₁.eval.val < t₂.eval.val → H t₁ < H t₂) ↔
      smallVeblenOrdinal ≤ canonicalAnswer n := by
  constructor
  · rintro ⟨H, hH⟩
    have hdown : ∀ s ∈ (Set.univ : Set LogicUnity.Lanes.AstraA3.Roots),
        ∀ β < s.eval.val, ∃ t ∈ (Set.univ : Set LogicUnity.Lanes.AstraA3.Roots), t.eval.val = β := by
      intro s _ β hβ
      obtain ⟨t, ht⟩ := LogicUnity.Lanes.AstraA3.Term.realize_below s β hβ.le
      exact ⟨t, Set.mem_univ t, ht⟩
    apply le_of_forall_lt
    intro α hα
    obtain ⟨t, ht⟩ := (LogicUnity.CrossRepo.local_terminal_iff α).2 hα
    have hval : α = t.eval.val := (LogicUnity.Lanes.AstraA3.Term.rank_iff t α).1 ht
    rw [hval]
    exact rank_lt_answer_of_strictMono (fun t : LogicUnity.Lanes.AstraA3.Roots => t.eval.val)
      Set.univ hdown H (fun t₁ _ t₂ _ h => hH t₁ t₂ h) (Set.mem_univ t)
  · intro hle
    exact ⟨fun t => rawEncoder n t.rows t.eval.val (roots_hasRankRaw t)
      ((roots_val_lt_svo t).trans_le hle),
      fun t₁ t₂ h => (rawEncoder_lt_iff (roots_hasRankRaw t₁) (roots_hasRankRaw t₂) _ _).2 h⟩

/-- Unconditional discharge of the `Roots` encoder existence threshold at order 2. -/
theorem exists_strictMono_roots_two :
    ∃ H : LogicUnity.Lanes.AstraA3.Roots → canonicalRange 2,
      ∀ t₁ t₂ : LogicUnity.Lanes.AstraA3.Roots, t₁.eval.val < t₂.eval.val → H t₁ < H t₂ :=
  (exists_strictMono_roots_iff 2).2 smallVeblenOrdinal_le_canonicalAnswer

/-- **Exact boundary at `copyWithChild` (rank `smallVeblenOrdinal`).**
Encoding Qi's first non-`Roots` pattern `copyWithChild` into `canonicalRange 2` is equivalent to
the strict inequality `smallVeblenOrdinal < canonicalAnswer 2`. -/
theorem copyWithChild_hasValueRaw_iff :
    (∃ v : canonicalRange 2, HasValueRaw 2 LogicUnity.Lanes.AstraA.copyWithChild v) ↔
      smallVeblenOrdinal < canonicalAnswer 2 := by
  have hQ : HasRankRaw LogicUnity.Lanes.AstraA.copyWithChild smallVeblenOrdinal := by
    rw [← candidate_eq_smallVeblenOrdinal]
    exact LogicUnity.Lanes.AstraA3.raw_Qprime
  rw [exists_hasValueRaw_iff]
  constructor
  · rintro ⟨α, hα, hP⟩
    rwa [hasRankRaw_unique hP hQ] at hα
  · intro hlt
    exact ⟨smallVeblenOrdinal, hlt, hQ⟩

/-! ### 6. Compatibility with A-R1053 (`UnitForest.U`) and A-R1015 (`cmp4`) -/

/-- `HasValueRaw` agrees literally with A-R1053's `HasValueU` whenever a raw BLP `p` has raw rank
equal to `U.t x`. -/
theorem hasValueRaw_iff_hasValueU {n : ℕ} {p : Pat} {x : U} (hp : HasRankRaw p (U.t x))
    (v : canonicalRange n) :
    HasValueRaw n p v ↔ HasValueU n x v := by
  rw [hasValueRaw_iff, hasValueU_iff]
  constructor
  · intro h; exact hasRankRaw_unique h hp
  · intro h; rw [h]; exact hp

theorem rawEncoder_eq_unitEncoder {n : ℕ} {p : Pat} {x : U} (hp : HasRankRaw p (U.t x))
    (h : U.t x < canonicalAnswer n) :
    rawEncoder n p (U.t x) hp h = encoder n x h :=
  rfl

/-- Unconditional `DeepItems.Roots` encoder on the computable fragment `InF4` (A-R1015), which is
cofinal in `smallVeblenOrdinal`. -/
noncomputable def inF4Encoder (t : LogicUnity.CrossRepo.DeepItems.Roots)
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true) : canonicalRange 2 :=
  rawEncoder 2 t.rows t.eval.val
    ((LogicUnity.CrossRepo.DeepItems.Term.rank_iff t t.eval.val).2 rfl)
    ((LogicUnity.CrossRepo.DeepTermCompare4.val_lt_svo4 ht).trans_le
      smallVeblenOrdinal_le_canonicalAnswer)

theorem valueIndex_inF4Encoder (t : LogicUnity.CrossRepo.DeepItems.Roots)
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true) :
    valueIndex (inF4Encoder t ht) = t.eval.val :=
  valueIndex_rawEncoder _ _

theorem inF4Encoder_hasValueRaw (t : LogicUnity.CrossRepo.DeepItems.Roots)
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true) :
    HasValueRaw 2 t.rows (inF4Encoder t ht) :=
  rawEncoder_hasValueRaw _ _

/-- **Executable comparator transport below `smallVeblenOrdinal`.**
A-R1015's computable `cmp4` decides the exact ordinal comparison of the canonical `R₂` values
`inF4Encoder t ht` and `inF4Encoder u hu` for all `InF4` terms. -/
theorem cmp4_eq_compare_inF4Encoder {t u : LogicUnity.CrossRepo.DeepItems.Roots}
    (ht : LogicUnity.CrossRepo.DeepTermCompare4.InF4 t = true)
    (hu : LogicUnity.CrossRepo.DeepTermCompare4.InF4 u = true) :
    LogicUnity.CrossRepo.DeepTermCompare4.cmp4 t u =
      compare (inF4Encoder t ht) (inF4Encoder u hu) := by
  rw [LogicUnity.CrossRepo.DeepTermCompare4.cmp4_spec ht hu]
  have hlt : t.eval.val < u.eval.val ↔ inF4Encoder t ht < inF4Encoder u hu := by
    rw [← idx_lt, valueIndex_inF4Encoder, valueIndex_inF4Encoder]
  have heq : t.eval.val = u.eval.val ↔ inF4Encoder t ht = inF4Encoder u hu := by
    rw [eq_iff_valueIndex_eq, valueIndex_inF4Encoder, valueIndex_inF4Encoder]
  rcases lt_trichotomy t.eval.val u.eval.val with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 (hlt.1 h)]
  · rw [compare_eq_iff_eq.2 h, compare_eq_iff_eq.2 (heq.1 h)]
  · have hgt : inF4Encoder u hu < inF4Encoder t ht := by
      rw [← idx_lt, valueIndex_inF4Encoder, valueIndex_inF4Encoder]; exact h
    rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 hgt]

/-- The `InF4` bare-unit roots are cofinal in `smallVeblenOrdinal` in `valueIndex`. -/
def bareUnitRoot (d : ℕ) : LogicUnity.CrossRepo.DeepItems.Roots :=
  LogicUnity.CrossRepo.DeepTermCompare.root (LogicUnity.CrossRepo.DeepTermCompare4.bareUnit d)

theorem bareUnitRoot_inF4 (d : ℕ) :
    LogicUnity.CrossRepo.DeepTermCompare4.InF4 (bareUnitRoot d) = true := by
  have h := LogicUnity.CrossRepo.DeepTermCompare4.bareUnit_inF4 d
  unfold LogicUnity.CrossRepo.DeepTermCompare4.InF4 at h ⊢
  simp only [bareUnitRoot, LogicUnity.CrossRepo.DeepTermCompare.root,
    LogicUnity.CrossRepo.DeepTermCompare4.nf4, Option.isNone_none, Bool.and_true]
  exact h

theorem bareUnit_encoder_cofinal (d : ℕ) :
    FiniteArityVeblen.svoStep d <
      valueIndex (inF4Encoder (bareUnitRoot d) (bareUnitRoot_inF4 d)) ∧
    valueIndex (inF4Encoder (bareUnitRoot d) (bareUnitRoot_inF4 d)) < smallVeblenOrdinal := by
  rw [valueIndex_inF4Encoder]
  refine ⟨?_, LogicUnity.CrossRepo.DeepTermCompare4.val_lt_svo4 (bareUnitRoot_inF4 d)⟩
  rw [bareUnitRoot, LogicUnity.CrossRepo.DeepTermCompare.root_val]
  exact (LogicUnity.CrossRepo.DeepTermCompare4.svoStep_lt_bare d).trans_le
    ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))

/-! ### 7. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def noteZero : ONote := .zero
private def noteOne : ONote := .oadd .zero 1 .zero
private def noteTwo : ONote := .oadd .zero 2 .zero
private def noteThree : ONote := .oadd .zero 3 .zero
private def noteOmega : ONote := .oadd noteOne 1 .zero
private def noteOmegaPlusOne : ONote := .oadd noteOne 1 noteOne
private def noteOmegaPlusTwo : ONote := .oadd noteOne 1 noteTwo
private def noteOmegaSq : ONote := .oadd noteTwo 1 .zero
private def noteOmegaSqPlusTwo : ONote := .oadd noteTwo 1 noteTwo
private def noteOmegaSqPlusThree : ONote := .oadd noteTwo 1 noteThree
private def noteOmegaPowOmega : ONote := .oadd noteOmega 1 .zero
private def noteOmegaPowOmegaPlusOmegaPlusOne : ONote := .oadd noteOmega 1 noteOmegaPlusOne
private def noteOmegaPowOmegaPlusOmegaPlusTwo : ONote := .oadd noteOmega 1 noteOmegaPlusTwo

/-- `endpoint 1 = 1` (`1` is a hard wall, `0` is the initial value). -/
theorem r1check_endpoint_one : endpoint noteOne = noteOne := by decide

/-- `endpoint ω = ω + 1` (`ω ≤₁ ω + 1`, `ω + 1` is the least hard wall above `ω`). -/
theorem r1check_endpoint_omega : endpoint noteOmega = noteOmegaPlusOne := by decide

/-- `intervalCheck ω (ω + 1) = true` and `intervalCheck ω (ω + 2) = false`. -/
theorem r1check_interval_omega :
    intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaPlusTwo, by decide⟩ = false := by decide

/-- `endpoint (ω²) = ω² + 2`, `intervalCheck (ω²) (ω² + 2) = true`, and
`intervalCheck (ω²) (ω² + 3) = false`. -/
theorem r1check_endpoint_omegaSq :
    endpoint noteOmegaSq = noteOmegaSqPlusTwo ∧
    intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusThree, by decide⟩ = false := by
  decide

/-- `endpoint (ω^ω) = ω^ω + ω + 1`, `intervalCheck (ω^ω) (ω^ω + ω + 1) = true`, and
`intervalCheck (ω^ω) (ω^ω + ω + 2) = false`. -/
theorem r1check_endpoint_omegaPowOmega :
    endpoint noteOmegaPowOmega = noteOmegaPowOmegaPlusOmegaPlusOne ∧
    intervalCheck ⟨noteOmegaPowOmega, by decide⟩ ⟨noteOmegaPowOmegaPlusOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨noteOmegaPowOmega, by decide⟩ ⟨noteOmegaPowOmegaPlusOmegaPlusTwo, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.RnEncoderRawBLP

#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.isSupValue_iff_valueIndex
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.isSupValue_iff_iSup
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.rawReach_down
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.hasValueRaw_iff
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.exists_hasValueRaw_iff
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.eq_rawEncoder_of_recursion
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.index_ge_rawRank_of_stepClosed
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.exists_hasValueRaw_of_lt_svo
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.rootsEncoder_hasValueRaw
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.rootsEncoder_surj_lt_svo
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.exists_strictMono_roots_iff
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.exists_strictMono_roots_two
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.copyWithChild_hasValueRaw_iff
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.hasValueRaw_iff_hasValueU
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.cmp4_eq_compare_inF4Encoder
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.bareUnit_encoder_cofinal
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.r1check_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.r1check_interval_omega
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.r1check_endpoint_omegaSq
#print axioms LogicUnity.CrossRepo.RnEncoderRawBLP.r1check_endpoint_omegaPowOmega
