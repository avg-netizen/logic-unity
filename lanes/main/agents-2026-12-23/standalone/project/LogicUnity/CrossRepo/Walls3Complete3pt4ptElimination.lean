-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination; 66 of 1281 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore

/-! (Text of the whole file in the library; not everything it names is kept here.)

# WALLS3: Complete Unconditional Elimination of All 3-Point Signed Tables (`size ≥ 4`) and All 4-Point Pure-Block Signed Tables (`size ≥ 5`) at `IsLeastNonPosWall R 3 H₀`

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only;
compiles directly against the repository without inbox dependencies):

1. **Three new general pure-`R_n` / pure-`R_3` reflection & closure laws:**
   - `not_rowTwo_of_least_rowTarget_rowOne`: In pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`,
     `1 ≤ k ≤ lvl`), if `a < b < c`, `rows k a b`, `rows 1 b c`, and no `x ∈ (a, b)` satisfies
     `rows k a x ∧ rows 1 x c`, then `¬ rows 2 b c` (by `Σ_2`-reflection on `blocks = [1, 1]`).
   - `rowTwo_of_cofinal_rowTwo`: In pure `presents (· ≤ lvl) false rows` (`2 ≤ lvl`), `rows 2` is
     right-closed under strictly cofinal `rows 2`-targets: if `x < c` and
     `∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z`, then `rows 2 x c`.
   - `not_rowThree_of_least_rowTarget_rowTwo`: In pure `R_3`, if `a < b < c`, `R 3 a b`, `R 2 b c`,
     and no `x ∈ (a, b)` satisfies `R 3 a x ∧ R 2 x c`, then `¬ R 3 b c` (by `Σ_3`-reflection on
     `blocks = [1, 1, 1]` + `rowTwo_of_cofinal_rowTwo`).
2. **Unconditional elimination of all 4 previously surviving profiles** `(3,1,0)`, `(3,3,1)`,
   `(3,2,1)`, and `(3,3,2)` — without `IsSuccLimit H₀` and without an external `(a₀, T)` hypothesis —
   for both arbitrary 3-point signed minimal tables and 4-point pure-block signed minimal tables.
3. **Complete 64 → 0 elimination & unconditional size lower bounds:**
   - `no_threePoint_leastNonPosWall_three` & `leastNonPosWall_three_size_ge_four`:
     No 3-point signed minimal table can witness `IsLeastNonPosWall R 3 H₀`; every minimal signed
     table witnessing `IsLeastNonPosWall R 3 H₀` has `3 ≤ m'` (size ≥ 4).
   - `no_fourPoint_pureBlock_leastNonPosWall_three` & `leastNonPosWall_three_pureBlock_size_ge_five`:
     No 4-point pure-block signed minimal table starting at `prevWallSup R H₀` can witness
     `IsLeastNonPosWall R 3 H₀`; every such pure-block table has `4 ≤ m'` (size ≥ 5).
4. **`R1Calculator` `< ε₀` verification (`by decide`)** illustrating the `R_1` limit/betweenness
   properties used in the `Σ_2` reflection step.
-/

namespace LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.R3FirstLaws

open LogicUnity.CrossRepo.RnKappaIndex (Wall)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.Walls3IsominimalCore

open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Basic Pure-`R_n` Wrappers & General Reflection / Closure Laws -/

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
