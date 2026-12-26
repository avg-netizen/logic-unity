-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3IsominimalCore; 88 of 963 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

/-! # Walls3IsominimalCore

7 of the 42 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3IsominimalCore:
`O`, `IsCoveringN`, `IsominimalN`, `IsoCoreN`, `IsCoveringN.mono`, `IsCoveringN.le_iff`,
`max_mem_posMinSet_of_topMinimal`.
-/

namespace LogicUnity.CrossRepo.Walls3IsominimalCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open scoped Ordinal

abbrev O := Ordinal.{0}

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
