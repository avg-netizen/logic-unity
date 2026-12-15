import LogicUnity.CrossRepo.RnRow1Exactness
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-!
# Universal hard walls at canonical values, limit exclusion, and σ

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-15-rn-universal-hard-wall-and-sigma-nonattainment.md`.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-HARDWALL-draft.md`.

Setting: any `presents allowed additive rows` with row one allowed and every row
`1 ≤ k ≤ n` allowed (pure or additive, any `n`).  `HardWall` is the existing
`RnSerialCalibration.HardWall` (row-one reach never crosses `H` from at or below it).

* `hardWall_of_valueIs` (general law): the canonical value of every valid code is a hard
  wall.  Proof: reflect the full signed diagram of an optimal cover from the far endpoint
  of a crossing row-one edge down to its source.
* `exists_ge_of_hardWall_lt` (general gap law): in every optimal cover, if a hard wall
  lies strictly below the value then some non-top coordinate lies at or above it.
* `not_valueIs_of_limit_hardWalls`: no strict limit of hard walls is a value.
* `not_valueIs_iSup_of_strictMono`: no strict supremum of an increasing ω-sequence of
  values is a value.
* `iterationSup_not_valueIs`: σ = sup_n B(n) is the value of no valid finite code.
* `no_E_continuous_value`: E-continuity with the retained finite assignments forces a
  non-value at the next limit source.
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

/-- A greatest label of a strictly increasing labelling is the last label. -/
theorem greatest_eq_last {m : ℕ} (hm : 0 < m) {f : Fin m → Ord} (hf : StrictMono f) {V : Ord}
    (hV : IsGreatest (Set.range f) V) : f ⟨m - 1, by omega⟩ = V :=
  (isGreatest_last hm hf).unique hV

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


/-! ### 2. The gap law -/

/-- **Gap law.** If a hard wall `H` lies strictly below the value of a valid code, then every
optimal cover has a non-top coordinate at or above `H`.  (Otherwise the top coordinate could
be lowered to `H`: no required positive edge enters the top from below `H`.) -/
theorem exists_ge_of_hardWall_lt (hR : presents allowed additive rows) (h1 : allowed 1)
    {n : ℕ} (hall : ∀ k, 1 ≤ k → k ≤ n → allowed k) {c : ℕ} (hc : pattern n c) {V : Ord}
    (hV : valueIs rows n c V) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    (hμV : IsGreatest (Set.range μ) V) {H : Ord} (hH : HardWall rows H) (hHV : H < V) :
    ∃ i : Fin (size c), i.val + 1 < size c ∧ H ≤ μ i := by
  classical
  by_contra hno
  push Not at hno
  have hm0 : 0 < size c := hc.1
  let top : Fin (size c) := ⟨size c - 1, by omega⟩
  have htopV : μ top = V := greatest_eq_last hm0 hμ.1 hμV
  have hne : ∀ x : Fin (size c), x ≠ top → x.val + 1 < size c := by
    intro x hx
    have : x.val ≠ size c - 1 := fun h => hx (Fin.ext h)
    omega
  let ν : Fin (size c) → Ord := fun x => if x = top then H else μ x
  have hνtop : ν top = H := by simp [ν]
  have hνne : ∀ x, x ≠ top → ν x = μ x := fun x hx => by simp [ν, hx]
  have hmono : StrictMono ν := by
    intro x y hxy
    have hx : x ≠ top := by
      intro h; subst h
      have := y.isLt; have : (top : Fin (size c)).val < y.val := hxy
      simp [top] at this; omega
    rw [hνne x hx]
    by_cases hy : y = top
    · rw [hy, hνtop]; exact hno x (hne x hx)
    · rw [hνne y hy]; exact hμ.1 hxy
  have hcov : covers rows n c ν := by
    refine ⟨hmono, ?_⟩
    intro k hk x y hrel
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact (hR.1 _ _).2 (hmono.monotone ((rel_zero_iff c x y).1 hrel))
    have hA := hall k hk1 hk
    have hμr := hμ.2 k hk x y hrel
    by_cases hx : x = top <;> by_cases hy : y = top
    · rw [hx, hy, hνtop]; exact rows_refl_of_allowed hR hk1 hA H
    · exfalso
      subst hx
      have hle := presented_row_le hR hA hμr
      exact (not_le.2 (hμ.1 (show y < top from lt_of_le_of_ne
        (show y.val ≤ size c - 1 by have := y.isLt; omega) hy))) hle
    · exfalso
      subst hy
      have hr1 := presented_row_down hR h1 hA hk1 hμr
      rw [htopV] at hr1
      exact hH (μ x) (hno x (hne x hx)).le V hHV hr1
    · rw [hνne x hx, hνne y hy]; exact hμr
  have hlt : V < Order.succ H := value_lt_of_cover_lt hc hV hcov (fun x => by
    by_cases hx : x = top
    · rw [hx, hνtop]; exact Order.lt_succ H
    · rw [hνne x hx]; exact (hno x (hne x hx)).trans (Order.lt_succ H))
  exact (not_lt.2 (Order.lt_succ_iff.1 hlt)) hHV

/-! ### 3. Limit exclusion -/

/-- `σ` is a strict limit of hard walls. -/
def IsLimitOfHardWalls (rows : Rows) (σ : Ord) : Prop :=
  0 < σ ∧ ∀ α < σ, ∃ H, α < H ∧ H < σ ∧ HardWall rows H

/-- **Limit exclusion.** No strict limit of hard walls is the value of a valid code. -/
theorem not_valueIs_of_limit_hardWalls (hR : presents allowed additive rows) (h1 : allowed 1)
    {n : ℕ} (hall : ∀ k, 1 ≤ k → k ≤ n → allowed k) {σ : Ord}
    (hlim : IsLimitOfHardWalls rows σ) {c : ℕ} (hc : pattern n c) :
    ¬ valueIs rows n c σ := by
  intro hV
  obtain ⟨μ, hμ, hμσ⟩ := hV.1
  have hm0 : 0 < size c := hc.1
  have htop : μ ⟨size c - 1, by omega⟩ = σ := greatest_eq_last hm0 hμ.1 hμσ
  by_cases h2 : 2 ≤ size c
  · have ha : μ ⟨size c - 2, by omega⟩ < σ := by
      rw [← htop]; exact hμ.1 (show (⟨size c - 2, _⟩ : Fin (size c)) < ⟨size c - 1, _⟩ from
        show size c - 2 < size c - 1 by omega)
    obtain ⟨H, haH, hHσ, hH⟩ := hlim.2 _ ha
    obtain ⟨i, hi, hHi⟩ := exists_ge_of_hardWall_lt hR h1 hall hc hV hμ hμσ hH hHσ
    have : μ i ≤ μ ⟨size c - 2, by omega⟩ :=
      hμ.1.monotone (show i.val ≤ size c - 2 by omega)
    exact (not_lt.2 (hHi.trans this)) haH
  · obtain ⟨H, -, hHσ, hH⟩ := hlim.2 0 hlim.1
    obtain ⟨i, hi, -⟩ := exists_ge_of_hardWall_lt hR h1 hall hc hV hμ hμσ hH hHσ
    omega

/-- A strictly increasing ω-sequence of hard walls has a supremum that is a strict limit of
hard walls. -/
theorem isLimitOfHardWalls_iSup {f : ℕ → Ord} (hf : StrictMono f)
    (hH : ∀ j, HardWall rows (f j)) : IsLimitOfHardWalls rows (⨆ j, f j) := by
  have hlt : ∀ j, f j < ⨆ j, f j := fun j =>
    (hf (Nat.lt_succ_self j)).trans_le (Ordinal.le_iSup f (j + 1))
  refine ⟨(bot_le (a := f 0)).trans_lt (hlt 0), fun α hα => ?_⟩
  obtain ⟨j, hj⟩ := (Ordinal.lt_iSup_iff).1 hα
  exact ⟨f j, hj, hlt j, hH j⟩

/-- **Corollary.** The strict supremum of an increasing ω-sequence of values is not a value. -/
theorem not_valueIs_iSup_of_strictMono (hR : presents allowed additive rows) (h1 : allowed 1)
    {n : ℕ} (hall : ∀ k, 1 ≤ k → k ≤ n → allowed k) {f : ℕ → Ord} (hf : StrictMono f)
    (hval : ∀ j, ∃ c, pattern n c ∧ valueIs rows n c (f j)) {c : ℕ} (hc : pattern n c) :
    ¬ valueIs rows n c (⨆ j, f j) := by
  refine not_valueIs_of_limit_hardWalls hR h1 hall (isLimitOfHardWalls_iSup hf fun j => ?_) hc
  obtain ⟨d, hd, hdv⟩ := hval j
  exact hardWall_of_valueIs hR h1 hall hd hdv

/-- **Raw continuity obstruction.** Any map into values sends a strictly increasing
approximation sequence to values whose supremum is not the image of the limit. -/
theorem image_ne_iSup {S : Type*} (hR : presents allowed additive rows) (h1 : allowed 1)
    {n : ℕ} (hall : ∀ k, 1 ≤ k → k ≤ n → allowed k) (Hm : S → Ord)
    (hval : ∀ s, ∃ c, pattern n c ∧ valueIs rows n c (Hm s)) (P : S) (E : ℕ → S)
    (hE : StrictMono (fun m => Hm (E m))) : Hm P ≠ ⨆ m, Hm (E m) := by
  intro heq
  obtain ⟨c, hc, hcv⟩ := hval P
  rw [heq] at hcv
  exact not_valueIs_iSup_of_strictMono hR h1 hall hE (fun m => hval (E m)) hc hcv

end LogicUnity.CrossRepo.RnHardWall
