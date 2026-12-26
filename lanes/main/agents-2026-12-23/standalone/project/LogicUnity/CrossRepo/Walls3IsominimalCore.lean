-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3IsominimalCore; 72 of 963 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotWallsPositiveCode

/-! (Text of the whole file in the library; not everything it names is kept here.)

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

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open scoped Ordinal

abbrev O := Ordinal.{0}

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

end IsoCore

end LogicUnity.CrossRepo.Walls3IsominimalCore
