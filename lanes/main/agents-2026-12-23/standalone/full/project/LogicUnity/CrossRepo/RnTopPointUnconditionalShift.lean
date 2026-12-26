-- Origin: logic-unity, module LogicUnity.CrossRepo.RnTopPointUnconditionalShift; 38 of 529 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-! # RnTopPointUnconditionalShift

9 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnTopPointUnconditional:
`OpenWall`, `IsoBelow`, `IsoBelow.symm`, `IsoBelow.row`, `OpenWall.not_rows`, `guard`, `ev_guard`,
`guard_scope`.
-/

namespace LogicUnity.CrossRepo.RnTopPointUnconditional

open Classical Ordinal OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)

open scoped Ordinal

variable {rows : Rows}

/-- No row-one edge enters `[X, ∞)` from strictly below `X`. -/
def OpenWall (rows : Rows) (X : Ord) : Prop := ∀ u < X, ∀ y, X ≤ y → ¬ rows 1 u y

/-- The offset map `X + a ↦ Y + a` is an isomorphism for rows one and two below `β`. -/
def IsoBelow (rows : Rows) (X Y β : Ord) : Prop :=
  ∀ a c, a ≤ c → c < β →
    (rows 1 (X + a) (X + c) ↔ rows 1 (Y + a) (Y + c)) ∧
      (rows 2 (X + a) (X + c) ↔ rows 2 (Y + a) (Y + c))

theorem IsoBelow.symm {X Y β : Ord} (h : IsoBelow rows X Y β) : IsoBelow rows Y X β :=
  fun a c hac hc => ⟨(h a c hac hc).1.symm, (h a c hac hc).2.symm⟩

theorem IsoBelow.row {X Y β : Ord} (h : IsoBelow rows X Y β) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {a c : Ord} (hac : a ≤ c) (hc : c < β) :
    rows k (X + a) (X + c) ↔ rows k (Y + a) (Y + c) := by
  rcases hk with rfl | rfl
  · exact (h a c hac hc).1
  · exact (h a c hac hc).2

theorem OpenWall.not_rows {X : Ord} (hX : OpenWall rows X) (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk0 : 0 < k) (hk2 : k ≤ 2) {u y : Ord} (hu : u < X) (hy : X ≤ y) :
    ¬ rows k u y := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hX u hu y hy
  · exact fun h => hX u hu y hy (rows2_rows1 hR h)

/-! ### 2. Guards -/

theorem ev_conjL_map {α : Type*} (f : α → Mx) (l : List α) (v : ℕ → Ord) :
    ev rows (conjL (l.map f)) v ↔ ∀ t ∈ l, ev rows (f t) v := by
  rw [ev_conjL]
  simp

/-- The guard `∀ t < m, slot s ≤ slot (b + t)`. -/
def guard (s b m : ℕ) : Mx := conjL ((List.range m).map fun t => Matrix.le s (b + t))

theorem ev_guard (s b m : ℕ) (v : ℕ → Ord) :
    ev rows (guard s b m) v ↔ ∀ t < m, v s ≤ v (b + t) := by
  rw [guard, ev_conjL_map]
  simp [ev, OriginalProblems.Patterns.Matrix.eval]

theorem guard_scope {N s b m : ℕ} (hN : 0 < N) (hs : s < N) (hb : b + m ≤ N) :
    (guard s b m).inScope N := by
  apply conjL_scope hN
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 ht
  exact ⟨hs, by omega⟩

end LogicUnity.CrossRepo.RnTopPointUnconditional
