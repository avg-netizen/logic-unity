import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSourceThreshold

/-! Finite absorption markers protect every fixed power of omega
in a source block. The number of markers is linear in the
exponent, not in the size of the represented ordinal. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaSourceTower (a : O) (j : ℕ) : O :=
  a*ω^(j:O)

theorem omegaSourceTower_zero (a : O) : omegaSourceTower a 0=a := by
  simp [omegaSourceTower]

theorem omegaSourceTower_succ (a : O) (j : ℕ) :
    omegaSourceTower a (j+1)=omegaSourceTower a j*ω := by
  simp only [omegaSourceTower,Nat.cast_succ,opow_add,opow_one,mul_assoc]

theorem omegaSourceTower_absorbs (a : O) (j : ℕ) :
    omegaSourceTower a j+omegaSourceTower a (j+1)=omegaSourceTower a (j+1) :=
  Ordinal.add_eq_right_iff_mul_omega0_le.mpr (omegaSourceTower_succ a j).symm.le

noncomputable def omegaSourceTowerMarkers (a : O) (k : ℕ) : Finset O :=
  (Finset.range (k+1)).image (omegaSourceTower a)

theorem omegaSourceTower_mem {a : O} {j k : ℕ} (h : j≤k) :
    omegaSourceTower a j∈omegaSourceTowerMarkers a k :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

theorem omegaSourceTowerMarkers_le {a x : O} {k : ℕ}
    (h : x∈omegaSourceTowerMarkers a k) : x≤omegaSourceTower a k := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  have le : j≤k := by have := Finset.mem_range.mp hj; omega
  exact mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone (by exact_mod_cast le)) a

theorem protected_omega_source_tower {a : O} {S : Finset O} {f : O→O}
    (cp : AddCopy R 1 S f) (k : ℕ) (mark : omegaSourceTowerMarkers a k⊆S) :
    omegaSourceTower (f a) k≤f (omegaSourceTower a k) := by
  have go (j : ℕ) (jle : j≤k) : omegaSourceTower (f a) j≤f (omegaSourceTower a j) := by
    induction j with
    | zero=>simp only [omegaSourceTower_zero,le_refl]
    | succ j ih=>
      have A := mark (omegaSourceTower_mem (show j≤k by omega))
      have B := mark (omegaSourceTower_mem jle)
      have copy := cp.add _ A _ B _ B (omegaSourceTower_absorbs a j)
      rw [omegaSourceTower_succ]
      exact (mul_le_mul_left (ih (by omega)) ω).trans
        (Ordinal.add_eq_right_iff_mul_omega0_le.mp copy)
  exact go k le_rfl

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.protected_omega_source_tower
