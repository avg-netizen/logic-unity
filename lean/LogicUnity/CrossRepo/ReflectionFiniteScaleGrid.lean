import LogicUnity.CrossRepo.ReflectionFiniteScaleDerivatives
import LogicUnity.CrossRepo.ReflectionIndexedRoofGrid

/-! Arithmetic of every closed derived boundary grid. It supplies
the name arithmetic used once the corresponding native roof shape
has been proved. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGrid
open Ordinal Order FiniteScaleGeometry FiniteScaleDerivatives IndexedRoofGrid
open TransfiniteNames
abbrev O := Ordinal.{0}

noncomputable def grid (h : ℕ) (j : O) : O := width h*(2*j)

theorem grid_zero (h : ℕ) : grid h 0=0 := by simp [grid]

theorem grid_normal (h : ℕ) : IsNormal (grid h) := by
  have two : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  exact (isNormal_mul_right (width_pos h)).comp (isNormal_mul_right two)

theorem successor (h : ℕ) (j : O) : grid h (j+1)=high h j := by
  rw [grid,high,mul_add 2 j 1,mul_one]

theorem geometric_on_grid {h n : ℕ} {z : O} (roof : Geometric h n z) :
    ∃ j, grid h j=z := by
  obtain ⟨k,hk,_,i,rfl⟩ := roof
  rcases lt_or_eq_of_le hk with lt|rfl
  · obtain ⟨_,b,_,lim,_,eq⟩ := long_coordinates lt i
    have dvd : (ω:O)∣b := isSuccPrelimit_iff_omega0_dvd.mp lim.isSuccPrelimit
    have absorb : 2*b=b := Ordinal.mul_omega0_dvd
      (by exact_mod_cast (show (0:ℕ)<2 by decide))
      (by exact_mod_cast (natCast_lt_omega0 2)) dvd
    exact ⟨b,by rw [grid,absorb,←eq]⟩
  · exact ⟨i+1,successor _ _⟩

theorem geogrid_enum (h n : ℕ) (hn : h≤n) (a : O) :
    ∀ z≤grid h a, Closure (Geometric h n) z ↔ ∃ j≤a, grid h j=z := by
  apply IndexedRoofGrid.enum (grid_zero h) (grid_normal h)
    (c:=grid h a+1) (lt_add_one _)
  · intro j _
    exact ⟨h,le_rfl,hn,j,successor _ _⟩
  · intro z _ geom
    exact geometric_on_grid geom

theorem marker_index {h n : ℕ} (hn : h≤n) {a j : O} (ja : j≤a) (k : ℕ) :
    IndexLevel (Closure (Geometric h n)) k (grid h j) ↔ OrdinalSplitGame.unit k∣j :=
  level_on_index_for (grid_normal h).strictMono (geogrid_enum h n hn a) ja k

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGrid

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGrid.marker_index
