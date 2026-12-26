-- Origin: logic-unity, module LogicUnity.CrossRepo.RnHardWall; 70 of 233 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import LogicUnity.CrossRepo.RnRow1Exactness
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-! # RnHardWall

5 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnHardWall:
`rows_refl_of_allowed`, `hardWall_of_valueIs`, `IsLimitOfHardWalls`.
-/

namespace LogicUnity.CrossRepo.RnHardWall

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnFiniteDiagramCap

open LogicUnity.CrossRepo.RnRow1Exactness (ext ext_val rel_zero_iff)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open Proofs.N61

variable {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}

theorem rows_refl_of_allowed (hR : presents allowed additive rows) {k : ℕ} (hk : 0 < k)
    (hA : allowed k) (a : Ord) : rows k a a :=
  (hR.2 k hk hA a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- A strictly increasing labelling of a nonempty `Fin m` attains its greatest value at the
last index. -/
theorem isGreatest_last {m : ℕ} (hm : 0 < m) {f : Fin m → Ord} (hf : StrictMono f) :
    IsGreatest (Set.range f) (f ⟨m - 1, by omega⟩) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hf.monotone (show i.val ≤ m - 1 by omega)

/-- Any positive cover by labels all strictly below `b` bounds the value strictly below `b`. -/
theorem value_lt_of_cover_lt {n c : ℕ} (hc : pattern n c) {V : Ord} (hV : valueIs rows n c V)
    {f : Fin (size c) → Ord} (hf : covers rows n c f) {b : Ord} (hb : ∀ i, f i < b) : V < b :=
  (hV.2 ⟨f, hf, isGreatest_last hc.1 hf.1⟩).trans_lt (hb _)

/-! ### 1. Universal hard wall -/

/-- **Universal hard wall.** The canonical value of every valid code is a hard wall. -/
theorem hardWall_of_valueIs (hR : presents allowed additive rows) (h1 : allowed 1) {n : ℕ}
    (hall : ∀ k, 1 ≤ k → k ≤ n → allowed k) {c : ℕ} (hc : pattern n c) {V : Ord}
    (hV : valueIs rows n c V) : HardWall rows V := by
  classical
  intro u hu y hy huy
  obtain ⟨μ, hμ, hμV⟩ := hV.1
  let v : ℕ → Ord := fun _ => 0
  let D : Matrix := andMatrix ((atomList n (size c)).map (signedLit rows allowed additive (ext μ)))
  have hm0 : 0 < (size c) := hc.1
  have hD : D.inScope ((size c) + 0) := by
    apply andMatrix_scope hm0
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact signedLit_scope _ _ _ _ (atomList_scope hq)
  have hassign : ∀ w : Fin (size c) → Ord, assign w v = ext w := by
    intro w; funext t; simp [assign, ext, v]
  have hμy : ∀ i, μ i < y := fun i => (hμV.2 ⟨i, rfl⟩).trans_lt hy
  have hself : D.eval rows allowed additive (assign μ v) := by
    rw [hassign]
    dsimp only [D]
    rw [andMatrix_eval]
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact (signedLit_eval _ _ _ _ _ q).2 Iff.rfl
  obtain ⟨ν, hνu, hDν⟩ :=
    (finite_diagram_iff hR Nat.one_pos h1 huy (size c) 0 D hD v (fun i hi => absurd hi (by omega))).2
      ⟨μ, hμy, hself⟩
  rw [hassign] at hDν
  have hagree : ∀ p ∈ atomList n (size c),
      (p.eval rows allowed additive (ext μ) ↔ p.eval rows allowed additive (ext ν)) := by
    intro p hp
    exact (signedLit_eval _ _ _ _ _ p).1
      ((andMatrix_eval _ _ _ _ _).1 hDν _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hle : ∀ x y : Fin (size c), (ν x ≤ ν y ↔ μ x ≤ μ y) := by
    intro x y
    have := hagree _ (mem_atomList_le (k := n) x.isLt y.isLt)
    simp only [Matrix.eval, ext_val] at this
    exact this.symm
  have hmono : StrictMono ν := by
    intro x y hxy
    exact not_le.1 ((hle y x).not.2 (not_le.2 (hμ.1 hxy)))
  have hcov : covers rows n c ν := by
    refine ⟨hmono, ?_⟩
    intro k hk x y hrel
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact (hR.1 _ _).2 (hmono.monotone ((rel_zero_iff c x y).1 hrel))
    · have hA := hall k hk1 hk
      have := hagree _ (mem_atomList_row (k := n) (r := k) hk x.isLt y.isLt)
      simp only [Matrix.eval, ext_val, hA, true_and] at this
      exact this.1 (hμ.2 k hk x y hrel)
  have hlt : V < u := value_lt_of_cover_lt hc hV hcov hνu
  exact (not_lt.2 hu) hlt

/-- `σ` is a strict limit of hard walls. -/
def IsLimitOfHardWalls (rows : Rows) (σ : Ord) : Prop :=
  0 < σ ∧ ∀ α < σ, ∃ H, α < H ∧ H < σ ∧ HardWall rows H

end LogicUnity.CrossRepo.RnHardWall
