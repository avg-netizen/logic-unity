import LogicUnity.Lanes.OpusC.Normalize
import LogicUnity.TrackC.ProofsTrim

/-!
# LogicUnity.Lanes.OpusC3.Dim2

Bookkeeping for dimension 2 (states `0 < 1 < 2`, `2` the homogenizing state):
the zero pattern of an upper triangular interpretation, and the reduction of `Reach` /
`CoReach` of the middle state to single letters.

* `reach_one_letter` — if the middle state is reachable, some letter has a positive
  `(0,1)` entry.
* `coReach_one_letter` — if it is co-reachable, some letter has a positive `(1,2)` entry.
* `normMarkers_row1`, `normMarkers_col1` — after `normMarkers`, row 1 of `◁` and column 1
  of `▷` vanish.
-/

namespace LogicUnity.Lanes.OpusC3

open LogicUnity.TrackC LogicUnity.Lanes.OpusC Matrix

theorem bot20 (I : MatrixInterp 2) (σ : Sym) : I.mat σ 2 0 = 0 := by
  have := I.bottom_row σ 0
  simpa using this

theorem bot21 (I : MatrixInterp 2) (σ : Sym) : I.mat σ 2 1 = 0 := by
  have := I.bottom_row σ 1
  simpa using this

theorem bot22 (I : MatrixInterp 2) (σ : Sym) : I.mat σ 2 2 = 1 := by
  have := I.bottom_row σ 2
  simpa using this

theorem tri10 (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (σ : Sym) : I.mat σ 1 0 = 0 :=
  hT σ 1 0 (by decide)

theorem evbot21 (I : MatrixInterp 2) (w : List Sym) : I.eval w 2 1 = 0 := by
  have := I.eval_bottom w 1
  simpa using this

theorem evbot22 (I : MatrixInterp 2) (w : List Sym) : I.eval w 2 2 = 1 := by
  have := I.eval_bottom w 2
  simpa using this

theorem eval10_zero (I : MatrixInterp 2) (hT : I.IsUpperTriangular) :
    ∀ w : List Sym, I.eval w 1 0 = 0
  | [] => by simp [MatrixInterp.eval]
  | σ :: w => by
    show (I.mat σ * I.eval w) 1 0 = 0
    have h20 : I.eval w 2 0 = 0 := by
      have := I.eval_bottom w 0
      simpa using this
    rw [Matrix.mul_apply, Fin.sum_univ_three, tri10 I hT, eval10_zero I hT w, h20]
    ring

theorem eval01_zero (I : MatrixInterp 2) (h : ∀ σ, I.mat σ 0 1 = 0) :
    ∀ w : List Sym, I.eval w 0 1 = 0
  | [] => by simp [MatrixInterp.eval]
  | σ :: w => by
    show (I.mat σ * I.eval w) 0 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, h σ, eval01_zero I h w, evbot21]
    ring

theorem eval12_zero (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (h : ∀ σ, I.mat σ 1 2 = 0) :
    ∀ w : List Sym, I.eval w 1 2 = 0
  | [] => by simp [MatrixInterp.eval]
  | σ :: w => by
    show (I.mat σ * I.eval w) 1 2 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, h σ, eval12_zero I hT h w, tri10 I hT]
    ring

theorem reach_one_letter (I : MatrixInterp 2) (h : Reach I 1) : ∃ σ, 0 < I.mat σ 0 1 := by
  by_contra hc
  push Not at hc
  have hz : ∀ σ, I.mat σ 0 1 = 0 := fun σ => le_antisymm (hc σ) (I.nonneg _ _ _)
  obtain ⟨w, hw⟩ := h
  rw [eval01_zero I hz w] at hw
  exact lt_irrefl _ hw

theorem coReach_one_letter (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (h : CoReach I 1) :
    ∃ σ, 0 < I.mat σ 1 2 := by
  by_contra hc
  push Not at hc
  have hz : ∀ σ, I.mat σ 1 2 = 0 := fun σ => le_antisymm (hc σ) (I.nonneg _ _ _)
  obtain ⟨w, hw⟩ := h
  have : I.eval w 1 (Fin.last 2) = 0 := eval12_zero I hT hz w
  rw [this] at hw
  exact lt_irrefl _ hw

theorem normMarkers_row1 (I : MatrixInterp 2) (j : Fin 3) : (normMarkers I).mat .lmark 1 j = 0 := by
  have hk : ¬ Kept (1 : Fin 3) := by simp [Kept]
  simp [normMarkers, normMat, hk]

theorem normMarkers_col1 (I : MatrixInterp 2) (i : Fin 3) : (normMarkers I).mat .rmark i 1 = 0 := by
  have hk : ¬ Kept (1 : Fin 3) := by simp [Kept]
  simp [normMarkers, normMat, hk]

theorem colZero_of_tri {d : ℕ} (I : MatrixInterp d) (hT : I.IsUpperTriangular) (σ : Sym) :
    ColZero (I.mat σ) := fun k hk => hT σ k 0 (Fin.pos_iff_ne_zero.mpr hk)

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.reach_one_letter
#print axioms LogicUnity.Lanes.OpusC3.coReach_one_letter
#print axioms LogicUnity.Lanes.OpusC3.normMarkers_row1
#print axioms LogicUnity.Lanes.OpusC3.normMarkers_col1
