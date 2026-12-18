import LogicUnity.CrossRepo.Walls3IsominimalCore
import R1Calculator.Correctness

/-!
# `IsoCoreN` Truncation at Hard Walls & `Min1` Ordinals, `leastOutsideIsoCore`–`IsLeastNonPosWall` Coupling, Exact `n = 2` Benchmark, and General `R_k` Cofinal Right-Closure

Target: `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, standard axioms only):

1. **Bounded-Covering Truncation of `IsominimalN` at Hard Walls & `Min1` Ordinals:**
   - `isominimalN_filter_hardWall_bounded`: for any `IsominimalN rows n U` and `HardWall rows H`,
     every `R_n`-covering `f` of `U.filter (· ≤ H)` bounded above by `H` satisfies `x ≤ f x`.
   - `isominimalN_filter_hardWall_max_mem_posMinSet`: the maximum of `U.filter (· ≤ H)` (when
     nonempty) lies in `PosMinSet rows n` (strictly generalizing `hardWall_mem_posMinSet_of_mem_isoCoreN`
     without requiring `H ∈ U`).
   - `isominimalN_filter_min1_bounded` & `isominimalN_filter_min1_max_mem_posMinSet`: the strict-below
     analogs for `U.filter (· < M)` at any `Min1 (rows 1) M`.
   - `exists_posMinSet_between_isoCoreN_hardWall` & `exists_posMinSet_between_isoCoreN_min1`:
     between any `α ∈ IsoCoreN rows n` and any `HardWall rows H ≥ α` (resp. `Min1 (rows 1) M > α`),
     there exists `p ∈ PosMinSet rows n` with `α ≤ p ≤ H` (resp. `α ≤ p < M`).
   - `posMinSet_cofinal_of_isoCoreN_cofinal_min1` & `isLimitOfHardWalls_of_isoCoreN_cofinal_min1`:
     if `IsoCoreN rows n` is cofinal below a positive `Min1` ordinal `L`, then `PosMinSet rows n`
     is cofinal in `L` and `IsLimitOfHardWalls rows L`.

2. **General `root` Hard-Wall-Free Gap & Exact Coupling Between `IsLeastOutsideIsoCore` and
   `IsLeastNonPosWall`:**
   - `no_hardWall_in_root_Ico`: for every ordinal `x`, no hard wall lies in `[root (rows 1) x, x)`.
   - `zero_mem_isoCoreN`, `add_one_mem_isoCoreN`, `coreBoundN_isLimitOfHardWalls`, `coreBoundN_min1`,
     `exists_leastOutsideIsoCore`, and `leastOutside_isSuccLimit`.
   - `leastOutside_le_leastNonPosWall` & `leastOutside_lt_coreBoundN_of_leastNonPosWall`:
     any least non-positive wall `H₀` satisfies `α₀ ≤ H₀`.
   - `leastOutside_le_prevWallSup_of_min1` (**Branch-1 Coupling**): if `Min1 (rows 1) α₀`, then
     `IsLimitOfHardWalls rows α₀`, `α₀ < H₀` strictly, and `α₀ ≤ prevWallSup rows H₀ = root (rows 1) H₀`.
   - `leastOutside_root_le_leastNonPosWall_root` (**Universal Root Coupling**): in *both* branches
     (`Min1` and non-`Min1`), `root (rows 1) α₀ ≤ root (rows 1) H₀ < H₀`.
   - `leastOutside_eq_leastNonPosWall_anatomy`: if `α₀ = H₀`, then `¬ Min1 (rows 1) α₀`,
     `root (rows 1) α₀ = prevWallSup rows H₀ ∈ IsoCoreN rows n`, and `IsLh (rows 1) (prevWallSup rows H₀) α₀`.

3. **Exact `n = 2` Benchmark (`isoCoreN_two_eq_Iio_coreBound`, `leastOutside_two_eq_coreBound`):**
   - For every pure `presents (· ≤ 2) false rows`, `IsoCoreN rows 2 = Set.Iio coreBound` and
     `IsLeastOutsideIsoCore rows 2 coreBound` with `Min1 (rows 1) coreBound`.
     This confirms that the `Min1` branch for `leastOutsideIsoCore` is genuinely realized at
     `coreBoundN 2 = coreBound`, so ruling out Branch 1 at level `n ≥ 3` requires using
     `α₀ < coreBoundN n`.

4. **General `R_k` Cofinal Right-Closure (`2 ≤ k ≤ lvl`):**
   - `rowTwo_of_cofinal_rowTwo`: `∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z → rows 2 x c`.
   - `row_of_cofinal_row_and_lower`: for all `m ≥ 1` with `m + 2 ≤ lvl`,
     `∀ y < c, ∃ z, y < z ∧ z < c ∧ rows (m + 2) x z ∧ rows m z c → rows (m + 2) x c`.
   - `rowThree_of_cofinal_rowThree_and_rowOne`: specialization to `k = 3` (`m = 1`).

5. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   Checks `endpoint` and `intervalCheck` at `ω`, `ω²`, `ω^ω`, and `ω^(ω·2)` illustrating the
   hard-wall-free interval `[root, lh)`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreTruncation

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open Walls3IsominimalCore
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh root root_min root_le root_mem)
open Alexander313.Carlson (coreBound)
open scoped Ordinal

private abbrev O := Ordinal.{0}

private lemma rows_le_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma hardWall_not_rows {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := by
  intro h
  exact hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

private lemma min1_not_rows {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {M x y : O} (hM : Min1 (rows 1) M) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hx : x < M) (hy : M ≤ y) : ¬ rows k x y := by
  intro h
  have h1 : rows 1 x y := Proofs.N61.presented_row_down hR hl hkl hk1 h
  have h1M : rows 1 x M := Proofs.N61.rowOne_between hR hl hx.le hy h1
  exact hM x hx h1M

/-! ### 1. Bounded-Covering Truncation of `IsominimalN` at Hard Walls & `Min1` Ordinals -/

section Truncation

variable {rows : Rows} {n : ℕ}

/-- **Hard-wall bounded truncation of `IsominimalN`:**
If `U` is `n`-isominimal and `H` is a hard wall, then every `R_n`-covering `f` of
`U.filter (· ≤ H)` that maps `U.filter (· ≤ H)` into `Set.Iic H` satisfies `x ≤ f x`
for every `x ∈ U.filter (· ≤ H)`. -/
theorem isominimalN_filter_hardWall_bounded
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hIso : IsominimalN rows n U)
    {H : O} (hHW : HardWall rows H)
    {f : O → O} (hf : IsCoveringN rows n (U.filter (· ≤ H)) f)
    (hf_le : ∀ z ∈ U.filter (· ≤ H), f z ≤ H) :
    ∀ x ∈ U.filter (· ≤ H), x ≤ f x := by
  let g : O → O := fun z => if z ≤ H then f z else z
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxH : x ≤ H <;> by_cases hyH : y ≤ H
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hf.1 x (Finset.mem_filter.mpr ⟨hx, hxH⟩) y (Finset.mem_filter.mpr ⟨hy, hyH⟩) hxy
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact (hf_le x (Finset.mem_filter.mpr ⟨hx, hxH⟩)).trans_lt (lt_of_not_ge hyH)
      · exact absurd (hyH.trans_lt (lt_of_not_ge hxH)) hxy.not_gt
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hxy
    · intro x hx y hy k hk1 hkn hr
      by_cases hxH : x ≤ H <;> by_cases hyH : y ≤ H
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hf.2 x (Finset.mem_filter.mpr ⟨hx, hxH⟩) y (Finset.mem_filter.mpr ⟨hy, hyH⟩) k hk1 hkn hr
      · exact absurd hr (hardWall_not_rows hR hn hHW hk1 hkn hxH (lt_of_not_ge hyH))
      · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
        exact absurd (hxy.trans hyH) hxH
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hr
  intro x hx
  have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
  have hxH : x ≤ H := (Finset.mem_filter.mp hx).2
  have hle := hIso g hg_cov x hxU
  simpa [g, hxH] using hle

/-- **Hard-wall truncation maximum lies in `PosMinSet`:**
For any `IsominimalN rows n U` and any `HardWall rows H`, if `V = U.filter (· ≤ H)` is nonempty,
then `V.max' hV ∈ PosMinSet rows n`. (Does not require `H ∈ U`.) -/
theorem isominimalN_filter_hardWall_max_mem_posMinSet
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hIso : IsominimalN rows n U)
    {H : O} (hHW : HardWall rows H)
    (hV : (U.filter (· ≤ H)).Nonempty) :
    (U.filter (· ≤ H)).max' hV ∈ PosMinSet rows n := by
  let V := U.filter (· ≤ H)
  apply max_mem_posMinSet_of_topMinimal hV
  intro f hf
  by_contra hlt
  push Not at hlt
  have hmax_le_H : V.max' hV ≤ H :=
    (Finset.mem_filter.mp (Finset.max'_mem V hV)).2
  have hf_le : ∀ z ∈ V, f z ≤ H := by
    intro z hz
    have hz_le : z ≤ V.max' hV := Finset.le_max' V z hz
    have hfz : f z ≤ f (V.max' hV) := (hf.le_iff hz (Finset.max'_mem V hV)).mpr hz_le
    exact (hfz.trans_lt hlt).le.trans hmax_le_H
  have hge := isominimalN_filter_hardWall_bounded hR hn hIso hHW hf hf_le
    (V.max' hV) (Finset.max'_mem V hV)
  exact hlt.not_ge hge

/-- **Strict-below `Min1` bounded truncation of `IsominimalN`:**
If `U` is `n`-isominimal and `Min1 (rows 1) M`, then every `R_n`-covering `f` of
`U.filter (· < M)` that maps `U.filter (· < M)` strictly below `M` satisfies `x ≤ f x`
for every `x ∈ U.filter (· < M)`. -/
theorem isominimalN_filter_min1_bounded
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hIso : IsominimalN rows n U)
    {M : O} (hM : Min1 (rows 1) M)
    {f : O → O} (hf : IsCoveringN rows n (U.filter (· < M)) f)
    (hf_lt : ∀ z ∈ U.filter (· < M), f z < M) :
    ∀ x ∈ U.filter (· < M), x ≤ f x := by
  let g : O → O := fun z => if z < M then f z else z
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxM : x < M <;> by_cases hyM : y < M
      · simp only [g, hxM, hyM, ↓reduceIte]
        exact hf.1 x (Finset.mem_filter.mpr ⟨hx, hxM⟩) y (Finset.mem_filter.mpr ⟨hy, hyM⟩) hxy
      · simp only [g, hxM, hyM, ↓reduceIte]
        exact (hf_lt x (Finset.mem_filter.mpr ⟨hx, hxM⟩)).trans_le (le_of_not_gt hyM)
      · exact absurd (hyM.trans_le (le_of_not_gt hxM)) hxy.not_gt
      · simp only [g, hxM, hyM, ↓reduceIte]
        exact hxy
    · intro x hx y hy k hk1 hkn hr
      by_cases hxM : x < M <;> by_cases hyM : y < M
      · simp only [g, hxM, hyM, ↓reduceIte]
        exact hf.2 x (Finset.mem_filter.mpr ⟨hx, hxM⟩) y (Finset.mem_filter.mpr ⟨hy, hyM⟩) k hk1 hkn hr
      · exact absurd hr (min1_not_rows hR hn hM hk1 hkn hxM (le_of_not_gt hyM))
      · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
        exact absurd (hxy.trans_lt hyM) hxM
      · simp only [g, hxM, hyM, ↓reduceIte]
        exact hr
  intro x hx
  have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
  have hxM : x < M := (Finset.mem_filter.mp hx).2
  have hle := hIso g hg_cov x hxU
  simpa [g, hxM] using hle

/-- **Strict-below `Min1` truncation maximum lies in `PosMinSet`:**
For any `IsominimalN rows n U` and any `Min1 (rows 1) M`, if `V = U.filter (· < M)` is nonempty,
then `V.max' hV ∈ PosMinSet rows n`. -/
theorem isominimalN_filter_min1_max_mem_posMinSet
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {U : Finset O} (hIso : IsominimalN rows n U)
    {M : O} (hM : Min1 (rows 1) M)
    (hV : (U.filter (· < M)).Nonempty) :
    (U.filter (· < M)).max' hV ∈ PosMinSet rows n := by
  let V := U.filter (· < M)
  apply max_mem_posMinSet_of_topMinimal hV
  intro f hf
  by_contra hlt
  push Not at hlt
  have hmax_lt_M : V.max' hV < M :=
    (Finset.mem_filter.mp (Finset.max'_mem V hV)).2
  have hf_lt : ∀ z ∈ V, f z < M := by
    intro z hz
    have hz_le : z ≤ V.max' hV := Finset.le_max' V z hz
    have hfz : f z ≤ f (V.max' hV) := (hf.le_iff hz (Finset.max'_mem V hV)).mpr hz_le
    exact (hfz.trans_lt hlt).trans hmax_lt_M
  have hge := isominimalN_filter_min1_bounded hR hn hIso hM hf hf_lt
    (V.max' hV) (Finset.max'_mem V hV)
  exact hlt.not_ge hge

/-- Between any `α ∈ IsoCoreN rows n` and any hard wall `H ≥ α`, there is an element of
`PosMinSet rows n`. -/
theorem exists_posMinSet_between_isoCoreN_hardWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α H : O} (hα : α ∈ IsoCoreN rows n) (hHW : HardWall rows H) (hαH : α ≤ H) :
    ∃ p ∈ PosMinSet rows n, α ≤ p ∧ p ≤ H := by
  obtain ⟨U, hαU, hIso⟩ := hα
  have hαV : α ∈ U.filter (· ≤ H) := Finset.mem_filter.mpr ⟨hαU, hαH⟩
  have hV : (U.filter (· ≤ H)).Nonempty := ⟨α, hαV⟩
  refine ⟨(U.filter (· ≤ H)).max' hV,
    isominimalN_filter_hardWall_max_mem_posMinSet hR hn hIso hHW hV,
    Finset.le_max' _ α hαV,
    (Finset.mem_filter.mp (Finset.max'_mem _ hV)).2⟩

/-- Between any `α ∈ IsoCoreN rows n` and any `Min1 (rows 1) M > α`, there is an element of
`PosMinSet rows n`. -/
theorem exists_posMinSet_between_isoCoreN_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α M : O} (hα : α ∈ IsoCoreN rows n) (hM : Min1 (rows 1) M) (hαM : α < M) :
    ∃ p ∈ PosMinSet rows n, α ≤ p ∧ p < M := by
  obtain ⟨U, hαU, hIso⟩ := hα
  have hαV : α ∈ U.filter (· < M) := Finset.mem_filter.mpr ⟨hαU, hαM⟩
  have hV : (U.filter (· < M)).Nonempty := ⟨α, hαV⟩
  refine ⟨(U.filter (· < M)).max' hV,
    isominimalN_filter_min1_max_mem_posMinSet hR hn hIso hM hV,
    Finset.le_max' _ α hαV,
    (Finset.mem_filter.mp (Finset.max'_mem _ hV)).2⟩

/-- If `IsoCoreN rows n` is cofinal below a `Min1` ordinal `L`, then `PosMinSet rows n` is
cofinal in `L`. -/
theorem posMinSet_cofinal_of_isoCoreN_cofinal_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hL : Min1 (rows 1) L)
    (hcof : ∀ β < L, ∃ α ∈ IsoCoreN rows n, β < α ∧ α < L) :
    ∀ β < L, ∃ p ∈ PosMinSet rows n, β < p ∧ p < L := by
  intro β hβ
  obtain ⟨α, hαCore, hβα, hαL⟩ := hcof β hβ
  obtain ⟨p, hpP, hαp, hpL⟩ := exists_posMinSet_between_isoCoreN_min1 hR hn hαCore hL hαL
  exact ⟨p, hpP, hβα.trans_le hαp, hpL⟩

/-- If `IsoCoreN rows n` is cofinal below a positive `Min1` ordinal `L`, then `L` is a strict
limit of hard walls (`IsLimitOfHardWalls rows L`). -/
theorem isLimitOfHardWalls_of_isoCoreN_cofinal_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hL0 : 0 < L) (hL : Min1 (rows 1) L)
    (hcof : ∀ β < L, ∃ α ∈ IsoCoreN rows n, β < α ∧ α < L) :
    IsLimitOfHardWalls rows L := by
  refine ⟨hL0, fun β hβ => ?_⟩
  obtain ⟨p, hpP, hβp, hpL⟩ := posMinSet_cofinal_of_isoCoreN_cofinal_min1 hR hn hL hcof β hβ
  exact ⟨p, hβp, hpL, signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hpP)⟩

end Truncation

/-! ### 2. General `root` Hard-Wall-Free Gap & `leastOutsideIsoCore`–`IsLeastNonPosWall` Coupling -/

section Coupling

variable {rows : Rows} {n : ℕ}

/-- For every ordinal `x`, no hard wall lies in the half-open interval `[root (rows 1) x, x)`. -/
theorem no_hardWall_in_root_Ico
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {x H : O} (hge : root (rows 1) x ≤ H) (hlt : H < x) :
    ¬ HardWall rows H := by
  intro hHW
  have L := rowOneLaws_N hR hn
  exact hHW (root (rows 1) x) hge x hlt (root_mem L x)

/-- `0` always belongs to `IsoCoreN rows n` (witnessed by `{0}`). -/
theorem zero_mem_isoCoreN : (0 : O) ∈ IsoCoreN rows n :=
  ⟨{0}, Finset.mem_singleton_self 0, fun _ _ x hx => by
    rw [Finset.mem_singleton.mp hx]
    exact zero_le⟩

/-- `IsoCoreN rows n` is closed under `+ 1`. -/
theorem add_one_mem_isoCoreN {β : O} (hβ : β ∈ IsoCoreN rows n) :
    β + 1 ∈ IsoCoreN rows n := by
  obtain ⟨U, hβU, hIso⟩ := hβ
  refine ⟨insert (β + 1) U, Finset.mem_insert_self _ _, fun f hf x hx => ?_⟩
  have hfU : IsCoveringN rows n U f := hf.mono (Finset.subset_insert _ _)
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have hβle : β ≤ f β := hIso f hfU β hβU
    have hlt : f β < f (β + 1) :=
      hf.1 β (Finset.mem_insert_of_mem hβU) (β + 1) (Finset.mem_insert_self _ _) (lt_add_one β)
    exact Order.add_one_le_of_lt (hβle.trans_lt hlt)
  · exact hIso f hfU x hxU

/-- `coreBoundN n` is a strict limit of hard walls in every pure `presents (· ≤ n) false rows`. -/
theorem coreBoundN_isLimitOfHardWalls
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    IsLimitOfHardWalls rows (coreBoundN n) := by
  have h0P : (0 : O) ∈ PosMinSet rows n := zero_mem_posMinSet hR hn
  rw [posMinSet_eq_canonicalRange hn hR] at h0P
  obtain ⟨c0, hc0, hc0_eq⟩ := h0P
  have hcb_pos : 0 < coreBoundN n := hc0_eq ▸ canonicalValue_lt_coreBoundN hc0
  refine ⟨hcb_pos, fun α hα => ?_⟩
  have hlt : α < ⨆ c : {c : ℕ // pattern n c}, canonicalValue n c.1 := hα
  obtain ⟨⟨c, hc⟩, hαc⟩ := Ordinal.lt_iSup_iff.1 hlt
  have hP : canonicalValue n c ∈ PosMinSet rows n := by
    rw [posMinSet_eq_canonicalRange hn hR]
    exact ⟨c, hc, rfl⟩
  exact ⟨canonicalValue n c, hαc, canonicalValue_lt_coreBoundN hc,
    signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hP)⟩

/-- `coreBoundN n` is row-1 minimal (`Min1`) in every pure `presents (· ≤ n) false rows`. -/
theorem coreBoundN_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    Min1 (rows 1) (coreBoundN n) := by
  have hlim := coreBoundN_isLimitOfHardWalls hR hn
  intro u hu hrow
  obtain ⟨W, huW, hWcb, hWW⟩ := hlim.2 u hu
  exact hWW u huW.le (coreBoundN n) hWcb hrow

/-- `α₀` is the least ordinal outside `IsoCoreN rows n`. -/
def IsLeastOutsideIsoCore (rows : Rows) (n : ℕ) (α₀ : O) : Prop :=
  α₀ ∉ IsoCoreN rows n ∧ ∀ β < α₀, β ∈ IsoCoreN rows n

/-- Every pure `presents (· ≤ n) false rows` (`n ≥ 1`) has a unique least ordinal
`α₀ ≤ coreBoundN n` outside `IsoCoreN rows n`. -/
theorem exists_leastOutsideIsoCore
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    ∃ α₀ ≤ coreBoundN n, IsLeastOutsideIsoCore rows n α₀ := by
  let S : Set O := { x : O | x ∉ IsoCoreN rows n }
  have hcb_not : coreBoundN n ∈ S := fun hCore =>
    (lt_irrefl (coreBoundN n)) (isoCoreN_subset_Iio_coreBoundN hR hn hCore)
  have hne : S.Nonempty := ⟨coreBoundN n, hcb_not⟩
  let α₀ : O := sInf S
  have hmem : α₀ ∈ S := csInf_mem hne
  refine ⟨α₀, csInf_le (OrderBot.bddBelow S) hcb_not, hmem, fun β hβ => ?_⟩
  by_contra hnot
  exact hβ.not_ge (csInf_le (OrderBot.bddBelow S) hnot)

/-- The least ordinal outside `IsoCoreN rows n` is always positive (`0 < α₀`). -/
theorem leastOutside_pos {α₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀) : 0 < α₀ :=
  pos_iff_ne_zero.2 fun h0 => hα₀.1 (h0 ▸ zero_mem_isoCoreN)

/-- The least ordinal outside `IsoCoreN rows n` is always a limit ordinal (`Order.IsSuccLimit α₀`). -/
theorem leastOutside_isSuccLimit {α₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀) :
    Order.IsSuccLimit α₀ := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(leastOutside_pos hα₀).ne', fun β hβ => ?_⟩
  have hβ1 : β + 1 ∈ IsoCoreN rows n := add_one_mem_isoCoreN (hα₀.2 β hβ.lt)
  have hlt : β + 1 < α₀ :=
    lt_of_le_of_ne (Order.add_one_le_of_lt hβ.lt) fun hEq => hα₀.1 (hEq ▸ hβ1)
  exact hβ.2 (lt_add_one β) hlt

/-- The least ordinal `α₀` outside `IsoCoreN rows n` never exceeds any least non-positive
hard wall `H₀`. -/
theorem leastOutside_le_leastNonPosWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hmin : IsLeastNonPosWall rows n H₀) :
    α₀ ≤ H₀ := by
  by_contra hgt
  push Not at hgt
  exact leastNonPosWall_not_mem_isoCoreN hR hn hmin (hα₀.2 H₀ hgt)

/-- If `IsLeastNonPosWall rows n H₀` with `H₀ < coreBoundN n`, then `α₀ < coreBoundN n`. -/
theorem leastOutside_lt_coreBoundN_of_leastNonPosWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hmin : IsLeastNonPosWall rows n H₀) (hH₀_lt : H₀ < coreBoundN n) :
    α₀ < coreBoundN n :=
  (leastOutside_le_leastNonPosWall hR hn hα₀ hmin).trans_lt hH₀_lt

/-- Any limit `Min1` ordinal `L ≤ α₀` is a strict limit of hard walls. -/
theorem isLimitOfHardWalls_of_le_leastOutside_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ L : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hL_lim : Order.IsSuccLimit L) (hL_le : L ≤ α₀) (hL_min1 : Min1 (rows 1) L) :
    IsLimitOfHardWalls rows L := by
  apply isLimitOfHardWalls_of_isoCoreN_cofinal_min1 hR hn hL_lim.bot_lt hL_min1
  intro β hβ
  have hβ1_lt : β + 1 < L := hL_lim.succ_lt hβ
  exact ⟨β + 1, hα₀.2 (β + 1) (hβ1_lt.trans_le hL_le), lt_add_one β, hβ1_lt⟩

/-- **Branch-1 Coupling (`leastOutside_le_prevWallSup_of_min1`):**
If `IsLeastOutsideIsoCore rows n α₀`, `IsLeastNonPosWall rows n H₀`, and `Min1 (rows 1) α₀`,
then `IsLimitOfHardWalls rows α₀`, `α₀ < H₀` strictly, and
`α₀ ≤ prevWallSup rows H₀ = root (rows 1) H₀`. -/
theorem leastOutside_le_prevWallSup_of_min1
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hmin : IsLeastNonPosWall rows n H₀)
    (hMin1 : Min1 (rows 1) α₀) :
    IsLimitOfHardWalls rows α₀ ∧ α₀ ≤ prevWallSup rows H₀ ∧ α₀ < H₀ := by
  have hlim : IsLimitOfHardWalls rows α₀ :=
    isLimitOfHardWalls_of_le_leastOutside_min1 hR hn hα₀ (leastOutside_isSuccLimit hα₀) le_rfl hMin1
  have hle : α₀ ≤ H₀ := leastOutside_le_leastNonPosWall hR hn hα₀ hmin
  have hlt : α₀ < H₀ := lt_of_le_of_ne hle fun hEq =>
    not_hardWall_of_isLimitOfHardWalls hR hn hlim (hEq ▸ hmin.1)
  have hle_sup : α₀ ≤ prevWallSup rows H₀ := by
    by_contra hgt
    push Not at hgt
    obtain ⟨W, hsupW, hWα, hWW⟩ := hlim.2 (prevWallSup rows H₀) hgt
    have hA_bdd : BddAbove { H : O | HardWall rows H ∧ H < H₀ } := ⟨H₀, fun _ h => h.2.le⟩
    have hW_le : W ≤ prevWallSup rows H₀ := le_csSup hA_bdd ⟨hWW, hWα.trans hlt⟩
    exact hsupW.not_ge hW_le
  exact ⟨hlim, hle_sup, hlt⟩

/-- **Universal Root Coupling (`leastOutside_root_le_leastNonPosWall_root`):**
For any `IsLeastOutsideIsoCore rows n α₀` and `IsLeastNonPosWall rows n H₀` (in *both* the
`Min1` and non-`Min1` branches), `root (rows 1) α₀ ≤ root (rows 1) H₀ < H₀`. -/
theorem leastOutside_root_le_leastNonPosWall_root
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hmin : IsLeastNonPosWall rows n H₀) :
    root (rows 1) α₀ ≤ root (rows 1) H₀ ∧ root (rows 1) H₀ < H₀ := by
  have L := rowOneLaws_N hR hn
  rw [leastNonPosWall_root_eq_sup hR hn hmin]
  refine ⟨?_, leastNonPosWall_sup_lt hR hn hmin⟩
  by_cases hMin1 : Min1 (rows 1) α₀
  · have hroot_eq : root (rows 1) α₀ = α₀ := by
      apply le_antisymm (root_le L α₀)
      by_contra hlt
      push Not at hlt
      exact hMin1 (root (rows 1) α₀) hlt (root_mem L α₀)
    rw [hroot_eq]
    exact (leastOutside_le_prevWallSup_of_min1 hR hn hα₀ hmin hMin1).2.1
  · have hr_lt : root (rows 1) α₀ < α₀ := by
      refine lt_of_le_of_ne (root_le L α₀) fun hEq => hMin1 ?_
      rw [← hEq]
      exact root_min L α₀
    have hr_lim : Order.IsSuccLimit (root (rows 1) α₀) :=
      Proofs.N61.strict_row_source_isLimit hR one_pos hn hr_lt (root_mem L α₀)
    have hr_min1 : Min1 (rows 1) (root (rows 1) α₀) := root_min L α₀
    have hlim_r : IsLimitOfHardWalls rows (root (rows 1) α₀) :=
      isLimitOfHardWalls_of_le_leastOutside_min1 hR hn hα₀ hr_lim hr_lt.le hr_min1
    have hr_lt_H₀ : root (rows 1) α₀ < H₀ :=
      hr_lt.trans_le (leastOutside_le_leastNonPosWall hR hn hα₀ hmin)
    by_contra hgt
    push Not at hgt
    obtain ⟨W, hsupW, hWr, hWW⟩ := hlim_r.2 (prevWallSup rows H₀) hgt
    have hA_bdd : BddAbove { H : O | HardWall rows H ∧ H < H₀ } := ⟨H₀, fun _ h => h.2.le⟩
    have hW_le : W ≤ prevWallSup rows H₀ := le_csSup hA_bdd ⟨hWW, hWr.trans hr_lt_H₀⟩
    exact hsupW.not_ge hW_le

/-- **Boundary-coincidence anatomy (`leastOutside_eq_leastNonPosWall_anatomy`):**
If `α₀ = H₀`, then `α₀` must lie in the non-`Min1` branch, its root `prevWallSup rows H₀`
belongs to `IsoCoreN rows n`, and `IsLh (rows 1) (prevWallSup rows H₀) α₀`. -/
theorem leastOutside_eq_leastNonPosWall_anatomy
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hα₀ : IsLeastOutsideIsoCore rows n α₀)
    (hmin : IsLeastNonPosWall rows n H₀) (hEq : α₀ = H₀) :
    ¬ Min1 (rows 1) α₀ ∧
    root (rows 1) α₀ = prevWallSup rows H₀ ∧
    prevWallSup rows H₀ ∈ IsoCoreN rows n ∧
    IsLh (rows 1) (prevWallSup rows H₀) α₀ := by
  subst hEq
  refine ⟨?_, leastNonPosWall_root_eq_sup hR hn hmin,
    hα₀.2 _ (leastNonPosWall_sup_lt hR hn hmin),
    leastNonPosWall_isLh hR hn hmin⟩
  intro hMin1
  exact (lt_irrefl α₀) (leastOutside_le_prevWallSup_of_min1 hR hn hα₀ hmin hMin1).2.2

end Coupling

/-! ### 3. Exact `n = 2` Benchmark (`IsoCoreN rows 2 = Set.Iio coreBound`) -/

section BenchmarkN2

/-- **Exact `n = 2` isominimal core:**
In every pure `presents (· ≤ 2) false rows`, `IsoCoreN rows 2 = Set.Iio coreBound`. -/
theorem isoCoreN_two_eq_Iio_coreBound {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    IsoCoreN rows 2 = Set.Iio coreBound := by
  apply Set.Subset.antisymm
  · rw [← coreBoundN_two_eq_coreBound]
    exact isoCoreN_subset_Iio_coreBoundN hR (by decide)
  · exact Iio_coreBound_subset_isoCoreN (le_rfl : 2 ≤ 2) hR

/-- In every pure `presents (· ≤ 2) false rows`, `coreBound` is the exact least ordinal
outside `IsoCoreN rows 2`, and satisfies `Min1 (rows 1) coreBound`. -/
theorem leastOutside_two_eq_coreBound {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    IsLeastOutsideIsoCore rows 2 coreBound ∧ Min1 (rows 1) coreBound := by
  have hEq := isoCoreN_two_eq_Iio_coreBound hR
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hEq]
    exact lt_irrefl coreBound
  · intro β hβ
    rw [hEq]
    exact hβ
  · rw [← coreBoundN_two_eq_coreBound]
    exact coreBoundN_min1 hR (by decide)

end BenchmarkN2

/-! ### 4. General `R_k` Cofinal Right-Closure (`2 ≤ k ≤ lvl`) -/

section CofinalRightClosure

private lemma fin_tuple_lt_exists_bound {k : ℕ} {c : O} (hc : 0 < c)
    (a : Fin k → O) (ha : ∀ i, a i < c) : ∃ y < c, ∀ i, a i ≤ y := by
  refine ⟨Finset.univ.sup a, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  rw [Finset.sup_lt_iff hc]
  intro i _
  exact ha i

private lemma push_lt {b n : ℕ} {B : O} {a : Fin b → O} {v : ℕ → O}
    (ha : ∀ i, a i < B) (hv : ∀ i < n, v i < B) :
    ∀ i < b + n, push b a v i < B := by
  intro i hi
  by_cases h : i < b
  · simp [push, h, ha ⟨i, h⟩]
  · simp [push, h]
    exact hv (i - b) (by omega)

/-- **Right-closure of `rows 2` under strictly cofinal `rows 2`-targets (`rowTwo_of_cofinal_rowTwo`):**
In any pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`), if `x < c` and for every `y < c` there is
`z` with `y < z < c` and `rows 2 x z`, then `rows 2 x c`. -/
theorem rowTwo_of_cofinal_rowTwo {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (h2l : 2 ≤ lvl)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z) :
    rows 2 x c := by
  have hc0 : (0 : O) < c := (zero_le : (0 : O) ≤ x).trans_lt hxc
  rw [hR.2 2 (by decide) h2l x c]
  refine ⟨hxc.le, ?_⟩
  intro blocks hblen n p hscope v hv
  match blocks with
  | [] => simp [sigma]
  | [k₁] =>
    constructor
    · rintro ⟨a, ha, hsat⟩
      exact ⟨a, fun i => (ha i).trans hxc, hsat⟩
    · rintro ⟨a, ha, hsat⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hZ : sigma rows (· ≤ lvl) false z p [k₁] v :=
        ⟨a, fun i => (hay i).trans_lt hyz, hsat⟩
      exact (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₁] hblen n p hscope v hv).mpr hZ
  | [k₁, k₂] =>
    constructor
    · rintro ⟨a, ha, hnot⟩
      refine ⟨a, fun i => (ha i).trans hxc, ?_⟩
      rintro ⟨b, hb, hsat⟩
      obtain ⟨y, hyc, hby⟩ := fin_tuple_lt_exists_bound hc0 b hb
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hv' : ∀ i < k₁ + n, push k₁ a v i < x := push_lt ha hv
      have hscope' : p.inScope ([k₂].sum + (k₁ + n)) := by
        have heq : [k₂].sum + (k₁ + n) = [k₁, k₂].sum + n := by simp; omega
        rw [heq]; exact hscope
      have hZ : sigma rows (· ≤ lvl) false z p [k₂] (push k₁ a v) :=
        ⟨b, fun j => (hby j).trans_lt hyz, hsat⟩
      have hX : sigma rows (· ≤ lvl) false x p [k₂] (push k₁ a v) :=
        (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₂] (by simp) (k₁ + n) p hscope' _ hv').mpr hZ
      exact hnot hX
    · rintro ⟨a, ha, hnot⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hZ : sigma rows (· ≤ lvl) false z p [k₁, k₂] v := by
        refine ⟨a, fun i => (hay i).trans_lt hyz, ?_⟩
        rintro ⟨b, hb, hsat⟩
        exact hnot ⟨b, fun j => (hb j).trans hzc, hsat⟩
      exact (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₁, k₂] hblen n p hscope v hv).mpr hZ
  | _ :: _ :: _ :: _ => simp at hblen

/-- **General `R_{m+2}` cofinal right-closure (`row_of_cofinal_row_and_lower`):**
For every `m ≥ 1` and `m + 2 ≤ lvl`, in any pure `presents (· ≤ lvl) false rows`, if `x < c`
and cofinally many `z < c` satisfy `rows (m + 2) x z ∧ rows m z c`, then `rows (m + 2) x c`. -/
theorem row_of_cofinal_row_and_lower {rows : Rows} {lvl m : ℕ}
    (hR : presents (· ≤ lvl) false rows) (hm : 1 ≤ m) (hml : m + 2 ≤ lvl)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows (m + 2) x z ∧ rows m z c) :
    rows (m + 2) x c := by
  have hc0 : (0 : O) < c := (zero_le : (0 : O) ≤ x).trans_lt hxc
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ lvl := by omega
  have hm2_pos : 0 < m + 2 := by omega
  rw [hR.2 (m + 2) hm2_pos hml x c]
  refine ⟨hxc.le, ?_⟩
  intro blocks hblen n p hscope v hv
  match blocks with
  | [] => simp [sigma]
  | b₁ :: bs =>
    have hbs_len : bs.length ≤ m + 1 := by simp at hblen; omega
    constructor
    · -- Forward (`x → c`)
      rintro ⟨a, ha, hnotX⟩
      refine ⟨a, fun i => (ha i).trans hxc, ?_⟩
      intro hC
      match bs with
      | [] =>
        exact hnotX hC
      | b₂ :: bs' =>
        have hbs'_len : bs'.length ≤ m := by simp at hbs_len; omega
        rcases hC with ⟨b, hb, hnotC'⟩
        obtain ⟨y, hyc, hby⟩ := fin_tuple_lt_exists_bound hc0 b hb
        obtain ⟨z, hyz, hzc, hxz, hzc_m⟩ := hcof y hyc
        have hv1 : ∀ i < b₁ + n, push b₁ a v i < x := push_lt ha hv
        have hxz_le : x ≤ z := rows_le_of_presents hR hml hxz
        have hv2 : ∀ i < b₂ + (b₁ + n), push b₂ b (push b₁ a v) i < z :=
          push_lt (fun j => (hby j).trans_lt hyz)
            (fun i hi => (hv1 i hi).trans_le hxz_le)
        have hscope' : p.inScope (bs'.sum + (b₂ + (b₁ + n))) := by
          have heq : bs'.sum + (b₂ + (b₁ + n)) = (b₁ :: b₂ :: bs').sum + n := by simp; omega
          rw [heq]; exact hscope
        have hscope1 : p.inScope ((b₂ :: bs').sum + (b₁ + n)) := by
          have heq : (b₂ :: bs').sum + (b₁ + n) = (b₁ :: b₂ :: bs').sum + n := by simp; omega
          rw [heq]; exact hscope
        have hnotZ' : ¬ sigma rows (· ≤ lvl) false z p bs' (push b₂ b (push b₁ a v)) := by
          intro hZ'
          exact hnotC' ((((hR.2 m hm_pos hm_le z c).mp hzc_m).2
            bs' hbs'_len (b₂ + (b₁ + n)) p hscope' _ hv2).mp hZ')
        have hZ : sigma rows (· ≤ lvl) false z p (b₂ :: bs') (push b₁ a v) :=
          ⟨b, fun j => (hby j).trans_lt hyz, hnotZ'⟩
        have hX : sigma rows (· ≤ lvl) false x p (b₂ :: bs') (push b₁ a v) :=
          (((hR.2 (m + 2) hm2_pos hml x z).mp hxz).2
            (b₂ :: bs') (by omega) (b₁ + n) p hscope1 _ hv1).mpr hZ
        exact hnotX hX
    · -- Backward (`c → x`)
      rintro ⟨a, ha, hnotC⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, hxz, hzc_m⟩ := hcof y hyc
      have hxz_le : x ≤ z := rows_le_of_presents hR hml hxz
      have hv1z : ∀ i < b₁ + n, push b₁ a v i < z :=
        push_lt (fun i => (hay i).trans_lt hyz)
          (fun i hi => (hv i hi).trans_le hxz_le)
      have hnotZ : ¬ sigma rows (· ≤ lvl) false z p bs (push b₁ a v) := by
        intro hZ
        match bs with
        | [] =>
          exact hnotC hZ
        | b₂ :: bs' =>
          have hbs'_len : bs'.length ≤ m := by simp at hbs_len; omega
          rcases hZ with ⟨b, hb, hnotZ'⟩
          have hv2 : ∀ i < b₂ + (b₁ + n), push b₂ b (push b₁ a v) i < z :=
            push_lt hb hv1z
          have hscope' : p.inScope (bs'.sum + (b₂ + (b₁ + n))) := by
            have heq : bs'.sum + (b₂ + (b₁ + n)) = (b₁ :: b₂ :: bs').sum + n := by simp; omega
            rw [heq]; exact hscope
          have hnotC' : ¬ sigma rows (· ≤ lvl) false c p bs' (push b₂ b (push b₁ a v)) := by
            intro hC'
            exact hnotZ' ((((hR.2 m hm_pos hm_le z c).mp hzc_m).2
              bs' hbs'_len (b₂ + (b₁ + n)) p hscope' _ hv2).mpr hC')
          exact hnotC ⟨b, fun j => (hb j).trans hzc, hnotC'⟩
      have hZ_top : sigma rows (· ≤ lvl) false z p (b₁ :: bs) v :=
        ⟨a, fun i => (hay i).trans_lt hyz, hnotZ⟩
      exact (((hR.2 (m + 2) hm2_pos hml x z).mp hxz).2
        (b₁ :: bs) hblen n p hscope v hv).mpr hZ_top

/-- **Specialization to `R_3` (`rowThree_of_cofinal_rowThree_and_rowOne`):**
In any pure `presents (· ≤ lvl) false rows` (`3 ≤ lvl`), if `x < c` and cofinally many `z < c`
satisfy `rows 3 x z ∧ rows 1 z c`, then `rows 3 x c`. -/
theorem rowThree_of_cofinal_rowThree_and_rowOne {rows : Rows} {lvl : ℕ}
    (hR : presents (· ≤ lvl) false rows) (h3l : 3 ≤ lvl)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 3 x z ∧ rows 1 z c) :
    rows 3 x c :=
  row_of_cofinal_row_and_lower hR le_rfl h3l hxc hcof

end CofinalRightClosure

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmega2 : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmega2Plus1 : NONote := ⟨ONote.oadd nTwo.val 1 nOne.val, by decide⟩
private def nOmega2Plus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd nOmega.val 1 nOmega.val, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

/-- `R1Calculator` checks illustrating the hard-wall-free reach interval `[root, lh)` below `ε₀`:
- `endpoint ω = ω + 1` and `intervalCheck ω (ω + 1) = true`;
- `endpoint (ω²) = ω² + 2` and `intervalCheck (ω²) (ω² + 1) = true`,
  `intervalCheck (ω²) (ω² + 2) = true` (no hard wall in `[ω², ω² + 2)`);
- `endpoint (ω^ω) = ω^ω + ω + 1` and `intervalCheck (ω^ω) (ω^ω + ω) = true`,
  `intervalCheck (ω^ω) (ω^ω + ω + 1) = true` (no hard wall in `[ω^ω, ω^ω + ω + 1)`). -/
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omega2_endpoint : endpoint nOmega2.val = nOmega2Plus2.val := by decide
theorem r1calc_omega2_interval_mid : intervalCheck nOmega2 nOmega2Plus1 = true := by decide
theorem r1calc_omega2_interval_end : intervalCheck nOmega2 nOmega2Plus2 = true := by decide
theorem r1calc_omegaPowOmega_endpoint :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmegaPlus1.val := by decide
theorem r1calc_omegaPowOmega_interval_mid :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega = true := by decide
theorem r1calc_omegaPowOmega_interval_end :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmegaPlus1 = true := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3IsoCoreTruncation

#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isominimalN_filter_hardWall_bounded
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isominimalN_filter_hardWall_max_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isominimalN_filter_min1_bounded
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isominimalN_filter_min1_max_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.exists_posMinSet_between_isoCoreN_hardWall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.exists_posMinSet_between_isoCoreN_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.posMinSet_cofinal_of_isoCoreN_cofinal_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isLimitOfHardWalls_of_isoCoreN_cofinal_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.no_hardWall_in_root_Ico
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.zero_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.add_one_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.coreBoundN_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.coreBoundN_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.exists_leastOutsideIsoCore
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_pos
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_le_leastNonPosWall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_lt_coreBoundN_of_leastNonPosWall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isLimitOfHardWalls_of_le_leastOutside_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_le_prevWallSup_of_min1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_root_le_leastNonPosWall_root
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_eq_leastNonPosWall_anatomy
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.isoCoreN_two_eq_Iio_coreBound
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.leastOutside_two_eq_coreBound
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.rowTwo_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.row_of_cofinal_row_and_lower
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.rowThree_of_cofinal_rowThree_and_rowOne
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omega_endpoint
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omega_interval
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omega2_endpoint
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omega2_interval_mid
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omega2_interval_end
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omegaPowOmega_endpoint
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omegaPowOmega_interval_mid
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreTruncation.r1calc_omegaPowOmega_interval_end
