-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination; 66 of 1281 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3PureBlockReduction

/-! # Walls3Complete3pt4ptElimination

3 of the 55 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination:
`rowTwo_of_cofinal_rowTwo`.
-/

namespace LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.R3FirstReduct

open LogicUnity.CrossRepo.R3FirstLaws

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_mul_omega_lt_third_source)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.Walls3PureBlockReduction

open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

open LogicUnity.CrossRepo.Walls3IsominimalCore

open scoped Ordinal

abbrev O := Ordinal.{0}

section GeneralLaws

/-- Helper: finite supremum of `a : Fin k → O` is strictly below `c` whenever `0 < c` and
`∀ i, a i < c`. -/
private lemma fin_tuple_lt_exists_bound {k : ℕ} {c : O} (hc : 0 < c)
    (a : Fin k → O) (ha : ∀ i, a i < c) : ∃ y < c, ∀ i, a i ≤ y := by
  refine ⟨Finset.univ.sup a, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  rw [Finset.sup_lt_iff hc]
  intro i _
  exact ha i

/-- **NEW Right-closure of `rows 2` under strictly cofinal `rows 2`-targets (`rowTwo_of_cofinal_rowTwo`):**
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
  | [] =>
    simp [sigma]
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
      let v' : ℕ → O := fun i => if h : i < k₁ then a ⟨i, h⟩ else v (i - k₁)
      have hv' : ∀ i < k₁ + n, v' i < x := by
        intro i hi
        by_cases h : i < k₁
        · simp [v', h, ha ⟨i, h⟩]
        · simp [v', h]
          exact hv (i - k₁) (by omega)
      have hscope' : p.inScope ([k₂].sum + (k₁ + n)) := by
        have heq : [k₂].sum + (k₁ + n) = [k₁, k₂].sum + n := by simp; omega
        rw [heq]; exact hscope
      have hZ : sigma rows (· ≤ lvl) false z p [k₂] v' :=
        ⟨b, fun j => (hby j).trans_lt hyz, hsat⟩
      have hX : sigma rows (· ≤ lvl) false x p [k₂] v' :=
        (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₂] (by simp) (k₁ + n) p hscope' v' hv').mpr hZ
      exact hnot hX
    · rintro ⟨a, ha, hnot⟩
      obtain ⟨y, hyc, hay⟩ := fin_tuple_lt_exists_bound hc0 a ha
      obtain ⟨z, hyz, hzc, h2xz⟩ := hcof y hyc
      have hZ : sigma rows (· ≤ lvl) false z p [k₁, k₂] v := by
        refine ⟨a, fun i => (hay i).trans_lt hyz, ?_⟩
        rintro ⟨b, hb, hsat⟩
        exact hnot ⟨b, fun j => (hb j).trans hzc, hsat⟩
      exact (((hR.2 2 (by decide) h2l x z).mp h2xz).2 [k₁, k₂] hblen n p hscope v hv).mpr hZ
  | _ :: _ :: _ :: _ =>
    simp at hblen

end GeneralLaws

end LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
