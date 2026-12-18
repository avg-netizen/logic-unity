import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
import LogicUnity.CrossRepo.RnUnmarkedCore313
import R1Calculator.Correctness

/-!
# General `R_n` Isominimal Core, Limit-Wall `R₁(σ, σ+1)`, and Concrete `R_3` Witnesses

Target: `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, standard axioms only):

1. **General `R_n` Isominimal Core (`IsCoveringN`, `IsominimalN`, `IsoCoreN`) for all `n ≥ 1`:**
   - Closure under empty set and finite unions (`isominimalN_empty`, `isominimalN_union`),
     uniqueness of `n`-isominimal realizations (`isominimalN_eq_of_bij`),
     maximum lies in `PosMinSet rows n = canonicalRange n` (`isominimalN_max_mem_posMinSet`),
     hence `IsoCoreN rows n ⊆ Set.Iio (coreBoundN n)` (`isoCoreN_subset_Iio_coreBoundN`).
   - **Hard-wall truncation (`hardWall_mem_posMinSet_of_mem_isoCoreN`):**
     Every hard wall `H ∈ IsoCoreN rows n` lies in `PosMinSet rows n = canonicalRange n`.
   - **Reduction of `HardWallConverseN n` (`hardWallConverseN_of_isoCoreN`,
     `hardWallConverseN_of_downwardClosed_cofinal`):**
     `Set.Iio (coreBoundN n) ⊆ IsoCoreN (canon (· ≤ n) false) n` implies `HardWallConverseN n`.
     In particular, if `IsoCoreN` is downward-closed and cofinal in `coreBoundN n`, then
     `HardWallConverseN n` holds.
   - **Hard-wall shift closure (`isominimalN_shift_union_of_hardWall`):**
     Shifting any positive `n`-isominimal set `U` above a hard wall `H` witnessed by an
     `n`-isominimal set `V` with `max V = H` yields an `n`-isominimal set `V ∪ (H + ·) '' U`.
2. **Limit-of-Hard-Walls Reach (`rowOne_isLimitOfHardWalls_succ`):**
   For every `n ≥ 1`, every pure `presents (· ≤ n) false rows`, and every strict limit of hard
   walls `σ`, `rows 1 σ (σ + 1)` holds unconditionally. Corollaries:
   `rowOne_mul_omega_succ`, `leastNonPosWall_sup_rowOne_succ`, and `leastNonPosWall_not_mem_isoCoreN`.
3. **Concrete `R_n` & `R_3` Isominimal Witnesses:**
   - `Iio_coreBound_subset_isoCoreN`: for every `n ≥ 2` and pure `presents (· ≤ n) false rows`,
     `Set.Iio coreBound ⊆ IsoCoreN rows n` (lifting `RnUnmarkedCore313` across `coreBound` using
     `IsLimitOfHardWalls rows coreBound` and hard-wall shift).
   - `first_proper_rowN_pair_isominimal`: for every `n ≥ 1`, if `T` is the least proper row-`n`
     target (`RowTargetsAbove rows n T`) and `a₀ < T` is the least source with `rows n a₀ T`,
     then `0 < a₀`, `HardWall rows T`, and `IsominimalN rows n {a₀, T}`.
   - `first_proper_rowN_mul_nat_mem_isoCoreN`: iterating hard-wall shift gives
     `T * (k + 1) ∈ IsoCoreN rows n` and `T * k + a₀ ∈ IsoCoreN rows n` for all `k : ℕ`.
   - `walls3_core_and_first_pair_witnesses`: combined `n = 3` summary.
4. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   Checks `endpoint` at `ω²`, `ω² + 2`, `ω^ω`, and `ω^ω + ω + 1`.
-/

namespace LogicUnity.CrossRepo.Walls3IsominimalCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open R3FirstReduct (RowTargetsAbove)
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma hardWall_not_rows {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := by
  intro h
  exact hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

/-! ### 1. General `R_n` Isominimal Core -/

section IsoCore

variable (rows : Rows) (n : ℕ)

/-- An `R_n`-covering of a finite ordinal set `U` is a map `f : O → O` that is strictly
order-preserving on `U` and preserves `rows k` for all `1 ≤ k ≤ n`. -/
def IsCoveringN (U : Finset O) (f : O → O) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → rows k x y → rows k (f x) (f y))

/-- A finite ordinal set `U` is `n`-isominimal if every `R_n`-covering `f` of `U` satisfies
`x ≤ f x` pointwise on `U`. -/
def IsominimalN (U : Finset O) : Prop :=
  ∀ f : O → O, IsCoveringN rows n U f → ∀ x ∈ U, x ≤ f x

/-- The `n`-isominimal core: ordinals belonging to at least one `n`-isominimal finite set. -/
def IsoCoreN : Set O :=
  { α : O | ∃ U : Finset O, α ∈ U ∧ IsominimalN rows n U }

variable {rows n}

theorem IsCoveringN.mono {U V : Finset O} {f : O → O}
    (hf : IsCoveringN rows n V f) (hUV : U ⊆ V) : IsCoveringN rows n U f :=
  ⟨fun x hx y hy hxy => hf.1 x (hUV hx) y (hUV hy) hxy,
   fun x hx y hy k hk1 hkn hr => hf.2 x (hUV hx) y (hUV hy) k hk1 hkn hr⟩

theorem IsCoveringN.le_iff {U : Finset O} {f : O → O}
    (hf : IsCoveringN rows n U f) {x y : O} (hx : x ∈ U) (hy : y ∈ U) :
    f x ≤ f y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact (hf.1 y hy x hx hlt).not_ge h
  · intro h
    rcases h.lt_or_eq with hlt | rfl
    · exact (hf.1 x hx y hy hlt).le
    · exact le_rfl

theorem isominimalN_empty : IsominimalN rows n ∅ := by
  intro _ _ x hx
  exact absurd hx (Finset.notMem_empty x)

theorem isominimalN_union {U V : Finset O}
    (hU : IsominimalN rows n U) (hV : IsominimalN rows n V) :
    IsominimalN rows n (U ∪ V) := by
  intro f hf x hx
  rcases Finset.mem_union.mp hx with hxU | hxV
  · exact hU f (hf.mono Finset.subset_union_left) x hxU
  · exact hV f (hf.mono Finset.subset_union_right) x hxV

/-- Uniqueness of `n`-isominimal realizations: any `R_n`-isomorphism between two `n`-isominimal
finite sets is the identity on `U`, hence `U = V`. -/
theorem isominimalN_eq_of_bij {U V : Finset O}
    (hU : IsominimalN rows n U) (hV : IsominimalN rows n V)
    {f : O → O} (himg : U.image f = V) (hf : IsCoveringN rows n U f)
    (hf_rev : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → rows k (f x) (f y) → rows k x y) :
    (∀ x ∈ U, f x = x) ∧ U = V := by
  have hle : ∀ x ∈ U, x ≤ f x := hU f hf
  have hfinj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y := by
    intro x hx y hy hEq
    exact le_antisymm ((hf.le_iff hx hy).mp hEq.le) ((hf.le_iff hy hx).mp hEq.ge)
  let g : O → O := fun v => if hv : v ∈ V then
    Classical.choose (Finset.mem_image.mp (himg.symm ▸ hv)) else 0
  have hg_spec : ∀ v (hv : v ∈ V), g v ∈ U ∧ f (g v) = v := by
    intro v hv
    simp only [g, hv, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_image.mp (himg.symm ▸ hv))
  have hg_cov : IsCoveringN rows n V g := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      have hu' := hg_spec u hu
      have hv' := hg_spec v hv
      by_contra hge
      push Not at hge
      have hle' : f (g v) ≤ f (g u) := (hf.le_iff hv'.1 hu'.1).mpr hge
      rw [hu'.2, hv'.2] at hle'
      exact huv.not_ge hle'
    · intro u hu v hv k hk1 hkn hr
      have hu' := hg_spec u hu
      have hv' := hg_spec v hv
      rw [← hu'.2, ← hv'.2] at hr
      exact hf_rev (g u) hu'.1 (g v) hv'.1 k hk1 hkn hr
  have hge : ∀ x ∈ U, f x ≤ x := by
    intro x hx
    have hfxV : f x ∈ V := himg ▸ Finset.mem_image_of_mem f hx
    have hspec := hg_spec (f x) hfxV
    have hgx : g (f x) = x := hfinj (g (f x)) hspec.1 x hx hspec.2
    have hle_g : f x ≤ g (f x) := hV g hg_cov (f x) hfxV
    rwa [hgx] at hle_g
  have hfix : ∀ x ∈ U, f x = x := fun x hx => le_antisymm (hge x hx) (hle x hx)
  refine ⟨hfix, ?_⟩
  rw [← himg]
  ext y
  simp only [Finset.mem_image]
  constructor
  · intro hy
    exact ⟨y, hy, hfix y hy⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [hfix x hx]

/-- Helper: if a nonempty finite set `U` has top `M = U.max' hU` minimal among all `R_n`-coverings
of `U`, then `M ∈ PosMinSet rows n`. -/
theorem max_mem_posMinSet_of_topMinimal
    {U : Finset O} (hU : U.Nonempty)
    (htop : ∀ f : O → O, IsCoveringN rows n U f → U.max' hU ≤ f (U.max' hU)) :
    U.max' hU ∈ PosMinSet rows n := by
  have hcard : 0 < U.card := Finset.card_pos.mpr hU
  let m : ℕ := U.card - 1
  have hm : m + 1 = U.card := Nat.sub_add_cancel hcard
  let e : Fin (m + 1) ≃o U := U.orderIsoOfFin hm.symm
  let w : Fin (m + 1) → O := fun i => (e i).1
  have hw_mono : StrictMono w := fun i j hij => e.strictMono hij
  have hw_mem : ∀ i, w i ∈ U := fun i => (e i).2
  have hw_last : w (Fin.last m) = U.max' hU := by
    apply le_antisymm
    · exact Finset.le_max' U (w (Fin.last m)) (hw_mem _)
    · let iMax : Fin (m + 1) := e.symm ⟨U.max' hU, Finset.max'_mem U hU⟩
      have hEq : w iMax = U.max' hU := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hEq]
      exact hw_mono.monotone (Fin.le_last iMax)
  let D : PosDemand n m := fun i j r => decide (rows (r.val + 1) (w i) (w j))
  refine ⟨m, D, ⟨w, ⟨hw_mono, fun i j r hd => ?_⟩, hw_last⟩, ?_⟩
  · exact of_decide_eq_true hd
  · intro v hv
    let f : O → O := fun z => if hz : z ∈ U then v (e.symm ⟨z, hz⟩) else 0
    have hf_w : ∀ i, f (w i) = v i := by
      intro i
      simp only [f, hw_mem i, ↓reduceDIte]
      have hEq : e.symm ⟨w i, hw_mem i⟩ = i := e.symm_apply_apply i
      rw [hEq]
    have hf_cov : IsCoveringN rows n U f := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        let ix := e.symm ⟨x, hx⟩
        let iy := e.symm ⟨y, hy⟩
        have hx' : w ix = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        have hy' : w iy = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        apply hv.1
        by_contra hge
        push Not at hge
        have hle : w iy ≤ w ix := hw_mono.monotone hge
        rw [hx', hy'] at hle
        exact hxy.not_ge hle
      · intro x hx y hy k hk1 hkn hr
        let ix := e.symm ⟨x, hx⟩
        let iy := e.symm ⟨y, hy⟩
        have hx' : w ix = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        have hy' : w iy = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        let r : Fin n := ⟨k - 1, by omega⟩
        have hrk : r.val + 1 = k := by simp [r]; omega
        rw [← hrk]
        apply hv.2 ix iy r
        simp only [D, hrk, decide_eq_true_eq, hx', hy']
        exact hr
    have hle := htop f hf_cov
    rw [← hw_last, hf_w (Fin.last m)] at hle
    rwa [← hw_last]

/-- The maximum of any nonempty `n`-isominimal set lies in `PosMinSet rows n`. -/
theorem isominimalN_max_mem_posMinSet
    {U : Finset O} (hU : U.Nonempty) (hIso : IsominimalN rows n U) :
    U.max' hU ∈ PosMinSet rows n :=
  max_mem_posMinSet_of_topMinimal hU fun f hf => hIso f hf (U.max' hU) (Finset.max'_mem U hU)

/-- Every element of `IsoCoreN rows n` lies strictly below `coreBoundN n`. -/
theorem isoCoreN_subset_Iio_coreBoundN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    IsoCoreN rows n ⊆ Set.Iio (coreBoundN n) := by
  rintro α ⟨U, hαU, hIso⟩
  have hU : U.Nonempty := ⟨α, hαU⟩
  have hmaxP : U.max' hU ∈ PosMinSet rows n := isominimalN_max_mem_posMinSet hU hIso
  rw [posMinSet_eq_canonicalRange hn hR] at hmaxP
  obtain ⟨c, hc, hEq⟩ := hmaxP
  have hle : α ≤ U.max' hU := Finset.le_max' U α hαU
  rw [← hEq] at hle
  exact hle.trans_lt (canonicalValue_lt_coreBoundN hc)

/-- **Hard-wall truncation into `PosMinSet`:**
If `H` is a hard wall belonging to `IsoCoreN rows n`, then `H ∈ PosMinSet rows n`. -/
theorem hardWall_mem_posMinSet_of_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H) (hCore : H ∈ IsoCoreN rows n) :
    H ∈ PosMinSet rows n := by
  obtain ⟨U, hHU, hIso⟩ := hCore
  let Ule : Finset O := U.filter (· ≤ H)
  have hHUle : H ∈ Ule := Finset.mem_filter.mpr ⟨hHU, le_rfl⟩
  have hUle_ne : Ule.Nonempty := ⟨H, hHUle⟩
  have hmax : Ule.max' hUle_ne = H := by
    apply le_antisymm
    · exact Finset.max'_le Ule hUle_ne H fun x hx => (Finset.mem_filter.mp hx).2
    · exact Finset.le_max' Ule H hHUle
  rw [← hmax]
  apply max_mem_posMinSet_of_topMinimal hUle_ne
  rw [hmax]
  intro f hf
  by_contra hlt
  push Not at hlt
  have hf_lt_H : ∀ z ∈ Ule, f z < H := by
    intro z hz
    have hzH : z ≤ H := (Finset.mem_filter.mp hz).2
    have hfz : f z ≤ f H := (hf.le_iff hz hHUle).mpr hzH
    exact hfz.trans_lt hlt
  let g : O → O := fun z => if z ≤ H then f z else z
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxH : x ≤ H <;> by_cases hyH : y ≤ H
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hf.1 x (Finset.mem_filter.mpr ⟨hx, hxH⟩) y (Finset.mem_filter.mpr ⟨hy, hyH⟩) hxy
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact (hf_lt_H x (Finset.mem_filter.mpr ⟨hx, hxH⟩)).trans (lt_of_not_ge hyH)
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
  have hle : H ≤ g H := hIso g hg_cov H hHU
  simp only [g, le_rfl, ↓reduceIte] at hle
  exact hlt.not_ge hle

/-- **Reduction of `HardWallConverseN n` to `IsoCoreN` coverage:**
If `Set.Iio (coreBoundN n) ⊆ IsoCoreN (canon (· ≤ n) false) n`, then `HardWallConverseN n` holds. -/
theorem hardWallConverseN_of_isoCoreN {n : ℕ} (hn : 1 ≤ n)
    (hcov : Set.Iio (coreBoundN n) ⊆ IsoCoreN (canon (· ≤ n) false) n) :
    HardWallConverseN n := by
  have hR := presents_canon (· ≤ n) false
  intro H hHlt hHW
  rw [← posMinSet_eq_canonicalRange hn hR]
  exact hardWall_mem_posMinSet_of_mem_isoCoreN hR hn hHW (hcov hHlt)

/-- If `IsoCoreN (canon (· ≤ n) false) n` is downward-closed and cofinal in `coreBoundN n`, then
`IsoCoreN = Set.Iio (coreBoundN n)` and `HardWallConverseN n` holds. -/
theorem hardWallConverseN_of_downwardClosed_cofinal {n : ℕ} (hn : 1 ≤ n)
    (hdown : ∀ α β, α < β → β ∈ IsoCoreN (canon (· ≤ n) false) n →
      α ∈ IsoCoreN (canon (· ≤ n) false) n)
    (hcof : ∀ α < coreBoundN n, ∃ β ∈ IsoCoreN (canon (· ≤ n) false) n, α < β) :
    IsoCoreN (canon (· ≤ n) false) n = Set.Iio (coreBoundN n) ∧ HardWallConverseN n := by
  have hsub : Set.Iio (coreBoundN n) ⊆ IsoCoreN (canon (· ≤ n) false) n := by
    intro α hα
    obtain ⟨β, hβ, hαβ⟩ := hcof α hα
    exact hdown α β hαβ hβ
  exact ⟨Set.Subset.antisymm (isoCoreN_subset_Iio_coreBoundN (presents_canon _ _) hn) hsub,
    hardWallConverseN_of_isoCoreN hn hsub⟩

/-- **Hard-wall shift closure of `IsominimalN`:**
If `H` is a hard wall, `V` is `n`-isominimal with `H ∈ V`, and `U` is `n`-isominimal with
`∀ u ∈ U, 0 < u`, then `V ∪ U.image (H + ·)` is `n`-isominimal. -/
theorem isominimalN_shift_union_of_hardWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H)
    {V U : Finset O} (hV : IsominimalN rows n V) (hHV : H ∈ V)
    (hU : IsominimalN rows n U) (hUpos : ∀ u ∈ U, 0 < u) :
    IsominimalN rows n (V ∪ U.image (H + ·)) := by
  let W : Finset O := V ∪ U.image (H + ·)
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hH_le : H ≤ f H := hfV H hHV
  have hH_lt_fHu : ∀ u ∈ U, H < f (H + u) := by
    intro u hu
    have hlt : H < H + u := lt_add_of_pos_right H (hUpos u hu)
    have hmem : H + u ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) hu)
    exact hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + u) hmem hlt)
  let g : O → O := fun u => f (H + u) - H
  have hg_eq : ∀ u ∈ U, H + g u = f (H + u) :=
    fun u hu => Ordinal.add_sub_cancel_of_le (hH_lt_fHu u hu).le
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hflt : f (H + x) < f (H + y) :=
        hf.1 (H + x) hHx (H + y) hHy ((add_lt_add_iff_left H).mpr hxy)
      rw [← hg_eq x hx, ← hg_eq y hy] at hflt
      exact (add_lt_add_iff_left H).mp hflt
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_of_presents hR hkn hr
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hHr : rows k (H + x) (H + y) :=
        (shift_iff_N hR hn hHW y x hxy k hk1 hkn).mpr hr
      have hfr : rows k (f (H + x)) (f (H + y)) := hf.2 (H + x) hHx (H + y) hHy k hk1 hkn hHr
      rw [← hg_eq x hx, ← hg_eq y hy] at hfr
      have hg_le : g x ≤ g y :=
        (add_le_add_iff_left H).mp (rows_le_of_presents hR hkn hfr)
      exact (shift_iff_N hR hn hHW (g y) (g x) hg_le k hk1 hkn).mp hfr
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hfV x hxV
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
    rw [← hg_eq u hu]
    exact (add_le_add_iff_left H).mpr (hg_ge u hu)

end IsoCore

/-! ### 2. Limit-of-Hard-Walls Reach (`R₁(σ, σ + 1)`) -/

section LimitWallReach

variable {rows : Rows} {level : ℕ}

private lemma lt_add_one_iff_le {a b : O} : a < b + 1 ↔ a ≤ b :=
  Order.lt_add_one_iff

/-- **Limit-of-hard-walls reach (`rowOne_isLimitOfHardWalls_succ`):**
For every `level ≥ 1`, every pure `presents (· ≤ level) false rows`, and every strict limit of
hard walls `σ`, `rows 1 σ (σ + 1)` holds unconditionally. -/
theorem rowOne_isLimitOfHardWalls_succ
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {σ : O} (hlim : IsLimitOfHardWalls rows σ) :
    rows 1 σ (σ + 1) := by
  rw [hR.2 1 one_pos hl σ (σ + 1)]
  refine ⟨le_of_lt (lt_add_one σ), ?_⟩
  intro blocks hlen n p hp v hv
  match blocks with
  | [] => exact Iff.rfl
  | [m] =>
    change (∃ x : Fin m → O, (∀ i, x i < σ) ∧ ¬ evN rows level p (push m x v)) ↔
      (∃ x : Fin m → O, (∀ i, x i < σ + 1) ∧ ¬ evN rows level p (push m x v))
    constructor
    · rintro ⟨x, hx, hev⟩
      exact ⟨x, fun i => (hx i).trans (lt_add_one σ), hev⟩
    · rintro ⟨x, hx, hev⟩
      let S_v : Finset O := (Finset.range n).image v
      let S_x : Finset O := (Finset.univ : Finset (Fin m)).image (fun i => if x i < σ then x i else 0)
      let S : Finset O := insert 0 (S_v ∪ S_x)
      have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
      let B : O := S.max' hSne
      have hB_lt : B < σ := by
        refine (Finset.max'_lt_iff S hSne).mpr fun y hy => ?_
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hlim.1
        · rcases Finset.mem_union.mp hy' with hyV | hyX
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyV
            exact hv j (Finset.mem_range.mp hj)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyX
            split_ifs with hlt
            · exact hlt
            · exact hlim.1
      obtain ⟨H, hBH, hHσ, hHW⟩ := hlim.2 B hB_lt
      obtain ⟨H', hHH', hH'σ, _⟩ := hlim.2 H hHσ
      have hH1_lt : H + 1 < σ := (Order.add_one_le_of_lt hHH').trans_lt hH'σ
      let x' : Fin m → O := fun i => if x i = σ then H + 1 else x i
      have hx'_lt : ∀ i, x' i < σ := by
        intro i
        dsimp only [x']
        split_ifs with hEq
        · exact hH1_lt
        · exact lt_of_le_of_ne (lt_add_one_iff_le.mp (hx i)) hEq
      have hw_cases : ∀ idx < m + n,
          (push m x v idx < σ ∧ push m x v idx ≤ B ∧ push m x' v idx = push m x v idx) ∨
          (push m x v idx = σ ∧ push m x' v idx = H + 1) := by
        intro idx hidx
        by_cases hm : idx < m
        · let i : Fin m := ⟨idx, hm⟩
          have hw_eq : push m x v idx = x i := by simp [push, hm, i]
          have hu_eq : push m x' v idx = x' i := by simp [push, hm, i]
          rw [hw_eq, hu_eq]
          by_cases hEq : x i = σ
          · right
            exact ⟨hEq, by simp [x', hEq]⟩
          · left
            have hlt : x i < σ := lt_of_le_of_ne (lt_add_one_iff_le.mp (hx i)) hEq
            have hmem : x i ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hlt]⟩))
            exact ⟨hlt, Finset.le_max' S (x i) hmem, by simp [x', hEq]⟩
        · have hjn : idx - m < n := by omega
          have hw_eq : push m x v idx = v (idx - m) := by simp [push, hm]
          have hu_eq : push m x' v idx = v (idx - m) := by simp [push, hm]
          rw [hw_eq, hu_eq]
          left
          have hmem : v (idx - m) ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨idx - m, Finset.mem_range.mpr hjn, rfl⟩))
          exact ⟨hv (idx - m) hjn, Finset.le_max' S _ hmem, rfl⟩
      have hSame : SameTypeN rows level (m + n) (push m x' v) (push m x v) := by
        intro i hi j hj
        rcases hw_cases i hi with ⟨hi_lt, hi_B, hi_eq⟩ | ⟨hi_σ, hi_H1⟩ <;>
        rcases hw_cases j hj with ⟨hj_lt, hj_B, hj_eq⟩ | ⟨hj_σ, hj_H1⟩
        · rw [hi_eq, hj_eq]
          exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
        · rw [hi_eq, hj_H1, hj_σ]
          have hiH : push m x v i ≤ H := hi_B.trans hBH.le
          refine ⟨iff_of_true (hiH.trans (le_of_lt (lt_add_one H))) hi_lt.le,
            fun k hk1 hkl => iff_of_false
              (hardWall_not_rows hR hl hHW hk1 hkl hiH (lt_add_one H))
              (hardWall_not_rows hR hl hHW hk1 hkl hiH hHσ)⟩
        · rw [hi_H1, hi_σ, hj_eq]
          have hjH : push m x v j ≤ H := hj_B.trans hBH.le
          have hlt1 : push m x v j < H + 1 := hjH.trans_lt (lt_add_one H)
          refine ⟨iff_of_false hlt1.not_ge hj_lt.not_ge,
            fun k hk1 hkl => iff_of_false
              (fun h => hlt1.not_ge (rows_le_of_presents hR hkl h))
              (fun h => hj_lt.not_ge (rows_le_of_presents hR hkl h))⟩
        · rw [hi_H1, hi_σ, hj_H1, hj_σ]
          exact ⟨iff_of_true le_rfl le_rfl, fun k hk1 hkl =>
            iff_of_true (rows_refl_of_presents hR hk1 hkl _)
              (rows_refl_of_presents hR hk1 hkl _)⟩
      have hp' : p.inScope (m + n) := by simpa using hp
      exact ⟨x', hx'_lt, fun h => hev ((eval_congrN hR p (m + n) (push m x' v) (push m x v) hp' hSame).mp h)⟩
  | _ :: _ :: _ => simp at hlen

/-- For any nonzero hard wall `W`, `rows 1 (W * ω) (W * ω + 1)`. -/
theorem rowOne_mul_omega_succ
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {W : O} (hW : HardWall rows W) (hW0 : 0 < W) :
    rows 1 (W * ω) (W * ω + 1) := by
  apply rowOne_isLimitOfHardWalls_succ hR hl
  have hN := Ordinal.isNormal_mul_right hW0
  have hsup : W * ω = ⨆ n : ℕ, W * (n : O) := by
    rw [← Ordinal.iSup_natCast]
    exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩
  refine ⟨?_, ?_⟩
  · exact mul_pos hW0 Ordinal.omega0_pos
  · intro α hα
    rw [hsup] at hα
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hα
    refine ⟨W * (k : O), hk, ?_, hardWall_mul_nat hR hl hW k⟩
    exact hN.strictMono (Ordinal.natCast_lt_omega0 k)

/-- For any least non-positive wall `H₀`, `rows 1 (prevWallSup rows H₀) (prevWallSup rows H₀ + 1)`. -/
theorem leastNonPosWall_sup_rowOne_succ
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    rows 1 (prevWallSup rows H₀) (prevWallSup rows H₀ + 1) :=
  rowOne_isLimitOfHardWalls_succ hR hl (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin)

/-- Any least non-positive wall `H₀` lies outside `IsoCoreN rows level`. -/
theorem leastNonPosWall_not_mem_isoCoreN
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    H₀ ∉ IsoCoreN rows level :=
  fun hCore => hmin.2.1 (hardWall_mem_posMinSet_of_mem_isoCoreN hR hl hmin.1 hCore)

end LimitWallReach

/-! ### 3. Concrete `R_n` & `R_3` Isominimal Witnesses -/

section ConcreteWitnesses

open Alexander313.Carlson (coreBound IsominimalOrdinalSet isominimal_core_iff_lt)
open RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound add_one_lt_coreBound
  add_lt_coreBound_of_hardWall mem_unmarkedMaxima_iff_carlsonHardWall carlsonHardWall_iff_wilken)

/-- Every Carlson-isominimal finite set `U` (`IsominimalOrdinalSet U`) is `2`-isominimal in
`RnCarlson313.rows`: every Carlson covering lies pointwise above `U`. -/
private lemma carlson_isominimal_cov_ge_id {U : Finset O} (hU : U.Nonempty)
    (hIso : IsominimalOrdinalSet U) {g : O → O}
    (hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y)
    (hg1 : ∀ x ∈ U, ∀ y ∈ U, Alexander313.Carlson.R1 x y → Alexander313.Carlson.R1 (g x) (g y))
    (hg2 : ∀ x ∈ U, ∀ y ∈ U, Alexander313.Carlson.R2 x y → Alexander313.Carlson.R2 (g x) (g y)) :
    ∀ x ∈ U, x ≤ g x := by
  have hcard : 0 < U.card := Finset.card_pos.mpr hU
  let m : ℕ := U.card - 1
  have hm : m + 1 = U.card := Nat.sub_add_cancel hcard
  let e : Fin (m + 1) ≃o U := U.orderIsoOfFin hm.symm
  let w : Fin (m + 1) → O := fun i => (e i).1
  have hw_mono : StrictMono w := fun i j hij => e.strictMono hij
  have hw_mem : ∀ i, w i ∈ U := fun i => (e i).2
  have hU_lt : ∀ x ∈ U, x < coreBound :=
    fun x hx => (isominimal_core_iff_lt x).mp ⟨U, hx, hIso⟩
  have hcode : ∃ c : ℕ, ∃ hsz : size c = m + 1, pattern 2 c ∧
      (∀ i j : Fin (size c),
        rel c 1 i.val j.val ↔ Alexander313.Carlson.R1 (w (Fin.cast hsz i)) (w (Fin.cast hsz j))) ∧
      (∀ i j : Fin (size c),
        rel c 2 i.val j.val ↔ Alexander313.Carlson.R2 (w (Fin.cast hsz i)) (w (Fin.cast hsz j))) := by
    refine ⟨inducedCode RnWilken313.rows 2 m w, induced_size,
      induced_pattern RnWilken313.presents_rows hw_mono, ?_, ?_⟩
    · intro i j
      have h1 := induced_edge RnWilken313.presents_rows hw_mono (k := 1) (by decide)
        (Fin.cast induced_size i) (Fin.cast induced_size j)
      rw [Fin.val_cast, Fin.val_cast] at h1
      have hlt : w (Fin.cast induced_size j) < coreBound := hU_lt _ (hw_mem _)
      exact h1.trans (RnCoreConverse313.agreement _ _ hlt).1
    · intro i j
      have h2 := induced_edge RnWilken313.presents_rows hw_mono (k := 2) (by decide)
        (Fin.cast induced_size i) (Fin.cast induced_size j)
      rw [Fin.val_cast, Fin.val_cast] at h2
      have hlt : w (Fin.cast induced_size j) < coreBound := hU_lt _ (hw_mem _)
      exact h2.trans (RnCoreConverse313.agreement _ _ hlt).2
  obtain ⟨c, hsz, hc, hrel1, hrel2⟩ := hcode
  have hw_cov : covers RnCarlson313.rows 2 c (fun i => w (Fin.cast hsz i)) := by
    refine ⟨fun i j hij => hw_mono hij, ?_⟩
    intro r hr i j hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact hw_mono.monotone (show i ≤ j from hrel)
    · exact (hrel1 i j).mp hrel
    · exact (hrel2 i j).mp hrel
  have hcoord_le : ∀ i : Fin (size c), RnCarlson313.coord c i ≤ w (Fin.cast hsz i) :=
    fun i => RnCarlson313.coord_le hc hw_cov i
  have hcoord_eq : ∀ i : Fin (size c), RnCarlson313.coord c i = w (Fin.cast hsz i) := by
    let f : O → O := fun z => if hz : z ∈ U then
      RnCarlson313.coord c (Fin.cast hsz.symm (e.symm ⟨z, hz⟩)) else 0
    have hf_w : ∀ i : Fin (size c), f (w (Fin.cast hsz i)) = RnCarlson313.coord c i := by
      intro i
      simp only [f, hw_mem _, ↓reduceDIte]
      congr 1
      apply Fin.ext
      have h1 : e.symm ⟨w (Fin.cast hsz i), hw_mem (Fin.cast hsz i)⟩ = Fin.cast hsz i :=
        e.symm_apply_apply _
      rw [Fin.val_cast, h1, Fin.val_cast]
    let T : Finset O := U.image f
    have hf_le : ∀ z ∈ U, f z ≤ z := by
      intro z hz
      let i : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨z, hz⟩)
      have hz' : w (Fin.cast hsz i) = z := by
        simp [i, w]
      rw [← hz', hf_w i]
      exact hcoord_le i
    have hcov_coord := RnCarlson313.coord_covers hc
    have hiso_f : Alexander313.Carlson.Str.IsIso
        (Alexander313.Carlson.Str.ofOrdinals U) (Alexander313.Carlson.Str.ofOrdinals T) f := by
      refine ⟨rfl, ?_, ?_⟩
      · intro x hx y hy hxy
        let ix : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨x, hx⟩)
        let iy : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨y, hy⟩)
        have hx' : w (Fin.cast hsz ix) = x := by simp [ix, w]
        have hy' : w (Fin.cast hsz iy) = y := by simp [iy, w]
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        apply hcov_coord.1
        by_contra hge
        push Not at hge
        have hle : w (Fin.cast hsz iy) ≤ w (Fin.cast hsz ix) := hw_mono.monotone hge
        rw [hx', hy'] at hle
        exact hxy.not_ge hle
      · intro x hx y hy
        let ix : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨x, hx⟩)
        let iy : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨y, hy⟩)
        have hx' : w (Fin.cast hsz ix) = x := by simp [ix, w]
        have hy' : w (Fin.cast hsz iy) = y := by simp [iy, w]
        rw [← hx', ← hy', hf_w ix, hf_w iy]
        have hex := RnCarlson313.exact_rows hc ix iy
        exact ⟨(hrel1 ix iy).symm.trans hex.1, (hrel2 ix iy).symm.trans hex.2⟩
    have hTU : T = U := hIso T f hiso_f hf_le
    have hfix : ∀ z ∈ U, f z = z := by
      intro z hz
      have hmono : StrictMonoOn f U := fun a ha b hb hab => hiso_f.2.1 a ha b hb hab
      have hstrict : ∀ k : ℕ, ∀ i : Fin (m + 1), i.val = k → f (w i) = w i := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro i hi
          have hmemT : f (w i) ∈ U := hTU ▸ Finset.mem_image_of_mem f (hw_mem i)
          let j : Fin (m + 1) := e.symm ⟨f (w i), hmemT⟩
          have hj_eq : w j = f (w i) := congrArg Subtype.val (e.apply_symm_apply ⟨f (w i), hmemT⟩)
          have hji : j ≤ i := by
            by_contra hgt
            push Not at hgt
            have : w i < f (w i) := hj_eq ▸ hw_mono hgt
            exact (hf_le (w i) (hw_mem i)).not_gt this
          rcases hji.lt_or_eq with hlt | hEq
          · have hfj : f (w j) = w j := ih j.val (by omega) j rfl
            have hlt_f : f (w j) < f (w i) := hmono (hw_mem j) (hw_mem i) (hw_mono hlt)
            rw [hfj, hj_eq] at hlt_f
            exact absurd hlt_f (lt_irrefl _)
          · rw [← hj_eq, hEq]
      let i : Fin (m + 1) := e.symm ⟨z, hz⟩
      have hz' : w i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      rw [← hz']
      exact hstrict i.val i rfl
    intro i
    rw [← hf_w i]
    exact hfix _ (hw_mem _)
  have hg_cov : covers RnCarlson313.rows 2 c (fun i => g (w (Fin.cast hsz i))) := by
    refine ⟨fun i j hij => hg_mono _ (hw_mem _) _ (hw_mem _) (hw_mono hij), ?_⟩
    intro r hr i j hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rcases (show i ≤ j from hrel).lt_or_eq with hlt | rfl
      · exact (hg_mono _ (hw_mem _) _ (hw_mem _) (hw_mono hlt)).le
      · exact le_rfl
    · exact hg1 _ (hw_mem _) _ (hw_mem _) ((hrel1 i j).mp hrel)
    · exact hg2 _ (hw_mem _) _ (hw_mem _) ((hrel2 i j).mp hrel)
  intro x hx
  let i : Fin (size c) := Fin.cast hsz.symm (e.symm ⟨x, hx⟩)
  have hx' : w (Fin.cast hsz i) = x := by simp [i, w]
  have hle := RnCarlson313.coord_le hc hg_cov i
  rw [hcoord_eq i, hx'] at hle
  exact hle

/-- **Lifting the `R_2` isominimal core into every `R_n` (`n ≥ 2`):**
For every `n ≥ 2` and every pure `presents (· ≤ n) false rows`, `Set.Iio coreBound ⊆ IsoCoreN rows n`. -/
theorem Iio_coreBound_subset_isoCoreN {rows : Rows} {n : ℕ} (hn : 2 ≤ n)
    (hR : presents (· ≤ n) false rows) :
    Set.Iio coreBound ⊆ IsoCoreN rows n := by
  have hn1 : 1 ≤ n := by omega
  have hcb_eq : coreBoundN 2 = coreBound := coreBoundN_two_eq_coreBound
  have hcb_le : coreBoundN 2 ≤ coreBoundN n := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact le_rfl
    · exact (coreBoundN_strictMono (by decide : 1 ≤ 2) hlt).le
  have hAgree : ∀ {y : O}, y ≤ coreBound → ∀ k, 1 ≤ k → k ≤ 2 → ∀ x,
      rows k x y ↔ RnWilken313.rows k x y := by
    intro y hy k hk1 hk2 x
    have hy' : y ≤ coreBoundN 2 := hcb_eq.symm ▸ hy
    have h1 := (all_row_coreAgreement_N hR hn1 (fun _ _ h => h) y
      (hy'.trans hcb_le) k (hk2.trans hn) x).2
    have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
      (fun _ _ h => h) y hy' k hk2 x).2
    exact h1.trans h2.symm
  have hUnm_wall : ∀ {H : O}, H ∈ unmarkedMaxima → HardWall rows H := by
    intro H hH
    obtain ⟨hHlt, hHC⟩ := mem_unmarkedMaxima_iff_carlsonHardWall.mp hH
    have hHW2 : HardWall RnWilken313.rows H := (carlsonHardWall_iff_wilken hHlt).mp hHC
    have hHW2_canon : HardWall (canon (· ≤ 2) false) H := by
      intro u hu y hy hr
      have hsucc_lt : H + 1 < coreBound := add_one_lt_coreBound hHlt
      have hr1 : canon (· ≤ 2) false 1 u (H + 1) :=
        Proofs.N61.rowOne_between (presents_canon (· ≤ 2) false) (by decide)
          (hu.trans (le_of_lt (lt_add_one H))) (Order.add_one_le_of_lt hy) hr
      have hr1_all := (all_row_coreAgreement_N (presents_canon (· ≤ 2) false) (by decide : 1 ≤ 2)
        (fun _ _ h => h) (H + 1) (hcb_eq.symm ▸ hsucc_lt.le) 1 (by decide) u).2.mp hr1
      have hr1_w := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
        (fun _ _ h => h) (H + 1) (hcb_eq.symm ▸ hsucc_lt.le) 1 (by decide) u).2.mpr hr1_all
      exact hHW2 u hu (H + 1) (lt_add_one H) hr1_w
    have hHcan2 : H ∈ canonicalRange 2 :=
      hardWallConverseN_two H (hcb_eq.symm ▸ hHlt) hHW2_canon
    have hHcanN : H ∈ canonicalRange n :=
      canonicalRange_subset_of_le (by decide : 1 ≤ 2) hn hHcan2
    have hHpos : H ∈ PosMinSet rows n := canonicalRange_subset_posMinSet hn1 hR hHcanN
    exact signedMinSet_subset_hardWall hR hn1 (posMinSet_subset_signedMinSet rows n hHpos)
  intro α hα
  obtain ⟨U, hαU, hIso⟩ := (isominimal_core_iff_lt α).mpr hα
  have hU_lt : ∀ x ∈ U, x < coreBound :=
    fun x hx => (isominimal_core_iff_lt x).mp ⟨U, hx, hIso⟩
  refine ⟨U, hαU, ?_⟩
  intro f hf
  by_cases hall : ∀ z ∈ U, coreBound ≤ f z
  · intro x hx
    exact (hU_lt x hx).le.trans (hall x hx)
  · push Not at hall
    let Ulow : Finset O := U.filter (fun z => f z < coreBound)
    have hUlow_ne : Ulow.Nonempty := by
      obtain ⟨z, hz, hfz⟩ := hall
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, hfz⟩⟩
    let M : O := (Ulow.image f).max' (hUlow_ne.image f)
    have hM_lt : M < coreBound := by
      refine (Finset.max'_lt_iff _ _).mpr fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hz).2
    obtain ⟨H, hH_unm, hMH⟩ := unmarkedMaxima_cofinal_coreBound (add_one_lt_coreBound hM_lt)
    have hM_lt_H : M < H := (lt_add_one M).trans_le hMH
    have hH_lt : H < coreBound := (mem_unmarkedMaxima_iff_carlsonHardWall.mp hH_unm).1
    have hH_wallR : HardWall rows H := hUnm_wall hH_unm
    have hH_wallW : HardWall RnWilken313.rows H :=
      (carlsonHardWall_iff_wilken hH_lt).mp (mem_unmarkedMaxima_iff_carlsonHardWall.mp hH_unm).2
    let g : O → O := fun z => if f z < coreBound then f z else H + z
    have hg_lt : ∀ z ∈ U, g z < coreBound := by
      intro z hz
      dsimp only [g]
      split_ifs with hlt
      · exact hlt
      · exact add_lt_coreBound_of_hardWall hH_unm (hU_lt z hz)
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := by
      intro x hx y hy hxy
      by_cases hfx : f x < coreBound <;> by_cases hfy : f y < coreBound
      · simp only [g, hfx, hfy, ↓reduceIte]
        exact hf.1 x hx y hy hxy
      · simp only [g, hfx, hfy, ↓reduceIte]
        have hfxM : f x ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem f
          (Finset.mem_filter.mpr ⟨hx, hfx⟩))
        exact (hfxM.trans_lt hM_lt_H).trans_le le_self_add
      · exact absurd ((hf.1 x hx y hy hxy).trans hfy) hfx
      · simp only [g, hfx, hfy, ↓reduceIte]
        exact (add_lt_add_iff_left H).mpr hxy
    have hg_row : ∀ k, 1 ≤ k → k ≤ 2 → ∀ x ∈ U, ∀ y ∈ U,
        RnWilken313.rows k x y → RnWilken313.rows k (g x) (g y) := by
      intro k hk1 hk2 x hx y hy hrW
      have hxy : x ≤ y := rows_le_of_presents RnWilken313.presents_rows hk2 hrW
      have hrR : rows k x y := (hAgree (hU_lt y hy).le k hk1 hk2 x).mpr hrW
      have hfrR : rows k (f x) (f y) := hf.2 x hx y hy k hk1 (hk2.trans hn) hrR
      by_cases hfx : f x < coreBound <;> by_cases hfy : f y < coreBound
      · simp only [g, hfx, hfy, ↓reduceIte]
        exact (hAgree hfy.le k hk1 hk2 (f x)).mp hfrR
      · have hfxM : f x ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem f
          (Finset.mem_filter.mpr ⟨hx, hfx⟩))
        have hfxH : f x ≤ H := (hfxM.trans_lt hM_lt_H).le
        have hHfy : H < f y := hH_lt.trans_le (le_of_not_gt hfy)
        exact absurd hfrR (hardWall_not_rows hR hn1 hH_wallR hk1 (hk2.trans hn) hfxH hHfy)
      · have hfx_le_fy : f x ≤ f y := (hf.le_iff hx hy).mpr hxy
        exact absurd (hfx_le_fy.trans_lt hfy) hfx
      · simp only [g, hfx, hfy, ↓reduceIte]
        exact (shift_iff_N RnWilken313.presents_rows (by decide : 1 ≤ 2) hH_wallW y x hxy k hk1 hk2).mpr hrW
    have hg_ge : ∀ x ∈ U, x ≤ g x :=
      carlson_isominimal_cov_ge_id ⟨α, hαU⟩ hIso hg_mono
        (fun x hx y hy h1 => (RnCoreConverse313.agreement _ _ (hg_lt y hy)).1.mp
          (hg_row 1 le_rfl (by decide) x hx y hy ((RnCoreConverse313.agreement _ _ (hU_lt y hy)).1.mpr h1)))
        (fun x hx y hy h2 => (RnCoreConverse313.agreement _ _ (hg_lt y hy)).2.mp
          (hg_row 2 (by decide) le_rfl x hx y hy ((RnCoreConverse313.agreement _ _ (hU_lt y hy)).2.mpr h2)))
    intro x hx
    by_cases hfx : f x < coreBound
    · have := hg_ge x hx
      simpa only [g, hfx, ↓reduceIte] using this
    · exact (hU_lt x hx).le.trans (le_of_not_gt hfx)

/-- For every `n ≥ 1`, the first proper row-`n` target `T` lies in `PosMinSet rows n`. -/
theorem first_proper_rowN_is_positive {rows : Rows} {n : ℕ} (hn : 1 ≤ n)
    {T a : O} (hT : RowTargetsAbove rows n T) (ha : a < T) (hr : rows n a T) :
    T ∈ PosMinSet rows n := by
  let D : PosDemand n 1 := fun i j r => decide (i.val = 0 ∧ j.val = 1 ∧ r.val = n - 1)
  let w : Fin 2 → O := fun i => if i.val = 0 then a else T
  have hw : StrictMono w := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt; have hh : i.val < j.val := hij
    change (if i.val = 0 then a else T) < (if j.val = 0 then a else T)
    rwa [if_pos (show i.val = 0 by omega), if_neg (show j.val ≠ 0 by omega)]
  refine ⟨1, D, ⟨w, ⟨hw, ?_⟩, by simp [w]⟩, ?_⟩
  · intro i j r hd
    simp only [D, decide_eq_true_eq] at hd
    have hrn : r.val + 1 = n := by omega
    change rows (r.val + 1) (if i.val = 0 then a else T) (if j.val = 0 then a else T)
    rwa [hrn, if_pos hd.1, if_neg (show j.val ≠ 0 by omega)]
  · intro v hv
    let rtop : Fin n := ⟨n - 1, by omega⟩
    have he := hv.2 (0 : Fin 2) (1 : Fin 2) rtop (by simp [D, rtop])
    have hrn : rtop.val + 1 = n := by simp [rtop]; omega
    rw [hrn] at he
    exact hT (v 0) (v 1) (hv.1 (by decide)) he

/-- **First proper row-`n` pair is `n`-isominimal (`first_proper_rowN_pair_isominimal`):**
For every `n ≥ 1`, if `T` is the least proper row-`n` target (`RowTargetsAbove rows n T`) and
`a₀ < T` is the least source with `rows n a₀ T`, then `0 < a₀`, `HardWall rows T`, and
`IsominimalN rows n {a₀, T}`. -/
theorem first_proper_rowN_pair_isominimal {rows : Rows} {n : ℕ} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows)
    {T a₀ : O} (hT : RowTargetsAbove rows n T) (ha : a₀ < T) (hr : rows n a₀ T)
    (hmin_a : ∀ a < a₀, ¬ rows n a T) :
    0 < a₀ ∧ HardWall rows T ∧ IsominimalN rows n ({a₀, T} : Finset O) := by
  have hTP : T ∈ PosMinSet rows n := first_proper_rowN_is_positive hn hT ha hr
  have hTW : HardWall rows T :=
    signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hTP)
  have hT0 : 0 < T := (zero_le : 0 ≤ a₀).trans_lt ha
  have ha0 : 0 < a₀ := by
    by_contra h0
    have hEq : a₀ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ a₀)
    subst hEq
    exact hardWall_not_rows hR hn (hardWall_zero_N hR hn) hn le_rfl le_rfl hT0 hr
  refine ⟨ha0, hTW, ?_⟩
  intro f hf
  have ha_mem : a₀ ∈ ({a₀, T} : Finset O) := Finset.mem_insert_self a₀ {T}
  have hT_mem : T ∈ ({a₀, T} : Finset O) := Finset.mem_insert_of_mem (Finset.mem_singleton_self T)
  have hflt : f a₀ < f T := hf.1 a₀ ha_mem T hT_mem ha
  have hfr : rows n (f a₀) (f T) := hf.2 a₀ ha_mem T hT_mem n hn le_rfl hr
  have hT_le : T ≤ f T := hT (f a₀) (f T) hflt hfr
  have ha_le : a₀ ≤ f a₀ := by
    rcases hT_le.lt_or_eq with hTlt | hTeq
    · by_contra hlt
      push Not at hlt
      exact hardWall_not_rows hR hn hTW hn le_rfl (hlt.trans ha).le hTlt hfr
    · by_contra hlt
      push Not at hlt
      exact hmin_a (f a₀) hlt (hTeq ▸ hfr)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxT
  · exact ha_le
  · rw [Finset.mem_singleton.mp hxT]
    exact hT_le

/-- Iterating hard-wall shift on `{a₀, T}` places every `T * (k + 1)` and `T * k + a₀` in
`IsoCoreN rows n`, witnessed by an `n`-isominimal finite set bounded above by `T * (k + 1)`. -/
theorem first_proper_rowN_mul_nat_mem_isoCoreN {rows : Rows} {n : ℕ} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false rows)
    {T a₀ : O} (hT : RowTargetsAbove rows n T) (ha : a₀ < T) (hr : rows n a₀ T)
    (hmin_a : ∀ a < a₀, ¬ rows n a T) :
    ∀ k : ℕ, ∃ V : Finset O,
      IsominimalN rows n V ∧
      T * ((k + 1 : ℕ) : O) ∈ V ∧
      T * (k : O) + a₀ ∈ V ∧
      ∀ v ∈ V, v ≤ T * ((k + 1 : ℕ) : O) := by
  obtain ⟨ha0, hTW, hPair⟩ := first_proper_rowN_pair_isominimal hn hR hT ha hr hmin_a
  have hT0 : 0 < T := ha0.trans ha
  have hPair_pos : ∀ u ∈ ({a₀, T} : Finset O), 0 < u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huT
    · exact ha0
    · rw [Finset.mem_singleton.mp huT]; exact hT0
  intro k
  induction k with
  | zero =>
    refine ⟨{a₀, T}, hPair, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro v hv
      simp only [zero_add, Nat.cast_one, mul_one]
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact ha.le
      · rw [Finset.mem_singleton.mp hvT]
  | succ k ih =>
    obtain ⟨V, hV, hTkV, _, hVle⟩ := ih
    let H : O := T * ((k + 1 : ℕ) : O)
    have hHW : HardWall rows H := hardWall_mul_nat hR hn hTW (k + 1)
    let V' : Finset O := V ∪ ({a₀, T} : Finset O).image (H + ·)
    have hV' : IsominimalN rows n V' :=
      isominimalN_shift_union_of_hardWall hR hn hHW hV hTkV hPair hPair_pos
    have hstep : H + T = T * ((k + 1 + 1 : ℕ) : O) := by
      dsimp only [H]
      conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine ⟨V', hV', ?_, ?_, ?_⟩
    · rw [← hstep]
      exact Finset.mem_union_right V (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self T)))
    · exact Finset.mem_union_right V (Finset.mem_image_of_mem _ (Finset.mem_insert_self a₀ {T}))
    · intro v hv
      rw [← hstep]
      rcases Finset.mem_union.mp hv with hvV | hvImg
      · exact (hVle v hvV).trans le_self_add
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvImg
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact (add_le_add_iff_left H).mpr ha.le
        · rw [Finset.mem_singleton.mp huT]

/-- Combined `WALLS3` concrete witness theorem: in pure `R_3`, `IsoCoreN R 3` contains all of
`Set.Iio coreBound` as well as `T * (k + 1)` and `T * k + a₀` for every `k : ℕ`. -/
theorem walls3_core_and_first_pair_witnesses {R : Rows} (hR : presents (· ≤ 3) false R)
    {T a₀ : O} (hT : RowTargetsAbove R 3 T) (ha : a₀ < T) (hr : R 3 a₀ T)
    (hmin_a : ∀ a < a₀, ¬ R 3 a T) :
    Set.Iio coreBound ⊆ IsoCoreN R 3 ∧
    ∀ k : ℕ, T * ((k + 1 : ℕ) : O) ∈ IsoCoreN R 3 ∧ T * (k : O) + a₀ ∈ IsoCoreN R 3 := by
  refine ⟨Iio_coreBound_subset_isoCoreN (by decide) hR, fun k => ?_⟩
  obtain ⟨V, hV, h1, h2, _⟩ :=
    first_proper_rowN_mul_nat_mem_isoCoreN (by decide) hR hT ha hr hmin_a k
  exact ⟨⟨V, h1, hV⟩, ⟨V, h2, hV⟩⟩

end ConcreteWitnesses

/-! ### 4. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

/-- `ω² = (ω + 1) · ω` is a limit of hard walls with `endpoint (ω²) = ω² + 2`,
illustrating `rowOne_mul_omega_succ` (`R₁(ω², ω² + 1)` holds, in fact up to `ω² + 2`),
while `ω² + 2` is a hard wall (`endpoint (ω² + 2) = ω² + 2`). -/
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide
theorem r1calc_omegaSqPlus2_wall : endpoint nOmegaSqPlus2.val = nOmegaSqPlus2.val := by decide

/-- `ω^ω` is a limit of hard walls with `endpoint (ω^ω) = ω^ω + ω + 1`,
while `ω^ω + ω + 1` is a hard wall. -/
theorem r1calc_omegaPowOmega_endpoint :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmegaPlus1.val := by decide
theorem r1calc_omegaPowOmegaPlus_wall :
    endpoint nOmegaPowOmegaPlusOmegaPlus1.val = nOmegaPowOmegaPlusOmegaPlus1.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3IsominimalCore

#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isominimalN_empty
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isominimalN_union
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isominimalN_eq_of_bij
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isominimalN_max_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isoCoreN_subset_Iio_coreBoundN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.hardWall_mem_posMinSet_of_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.hardWallConverseN_of_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.hardWallConverseN_of_downwardClosed_cofinal
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.isominimalN_shift_union_of_hardWall
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.rowOne_isLimitOfHardWalls_succ
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.rowOne_mul_omega_succ
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.leastNonPosWall_sup_rowOne_succ
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.leastNonPosWall_not_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.Iio_coreBound_subset_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.first_proper_rowN_is_positive
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.first_proper_rowN_pair_isominimal
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.first_proper_rowN_mul_nat_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.walls3_core_and_first_pair_witnesses
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.r1calc_omegaSq_endpoint
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.r1calc_omegaSqPlus2_wall
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.r1calc_omegaPowOmega_endpoint
#print axioms LogicUnity.CrossRepo.Walls3IsominimalCore.r1calc_omegaPowOmegaPlus_wall
