import LogicUnity.CrossRepo.OriginalCubeBoundary

/-! A finite protected copy does not have to send a canonical power to a
power. Keeping every earlier partner and its endpoint forces a lower
bound, uniformly in the number of partners. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem epsilon_lt_nestedPower {a : O} (ea : (ω : O)^a=a) (i : ℕ) :
    a < nestedPower a i := by
  simpa only [nestedPower,opow_one] using
    (opow_lt_opow_iff_right (one_lt_omega0.trans (omega_lt_of_epsilon ea))).mpr
      (show (1:O) < ((i+2:ℕ):O) by exact_mod_cast (show 1 < i+2 by omega))

theorem epsilon_nestedPower_separated {a : O} (ea : (ω : O)^a=a)
    {i j : ℕ} (ij : i < j) :
    nestedPower a i+a < nestedPower a j := by
  have a1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  let b := nestedPower a i
  have ab : a < b := epsilon_lt_nestedPower ea i
  have a2 : (1:O)+1 ≤ a := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt a1
  calc
    b+a < b+b := (isNormal_add_right b).strictMono ab
    _ = b*(1+1) := by rw [mul_add,mul_one]
    _ ≤ b*a := mul_le_mul_right a2 b
    _ = a^(((i+2:ℕ):O)+1) := by rw [opow_add_one]; rfl
    _ ≤ nestedPower a j := by
      apply opow_le_opow_right (epsilon_pos ea)
      rw [←Nat.cast_one,←Nat.cast_add]
      exact_mod_cast (show (i+2)+1 ≤ j+2 by omega)

private theorem eps_of_copy_gamma {a : O} (ga : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq ga
  rw [←veblen_zero_apply]
  simpa only [ga] using veblen_veblen_of_lt ap (0:O)

noncomputable def nestedCopyMarkers (a : O) (d : ℕ) : Finset O := by
  classical
  exact (Finset.range (d+1)).image (nestedPower a) ∪
    (Finset.range (d+1)).image (fun i => nestedPower a i+a)

theorem nestedPower_mem_markers {a : O} {i d : ℕ} (id : i ≤ d) :
    nestedPower a i ∈ nestedCopyMarkers a d := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

theorem nestedEnd_mem_markers {a : O} {i d : ℕ} (id : i ≤ d) :
    nestedPower a i+a ∈ nestedCopyMarkers a d := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

theorem nestedCopyMarkers_le {a x : O} {d : ℕ} (ea : (ω : O)^a=a)
    (hx : x ∈ nestedCopyMarkers a d) : x ≤ nestedPower a d+a := by
  classical
  have le (i : ℕ) (id : i ≤ d) : nestedPower a i+a ≤ nestedPower a d+a := by
    rcases lt_or_eq_of_le id with lt|rfl
    · exact (epsilon_nestedPower_separated ea lt).le.trans le_self_add
    · rfl
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact le_self_add.trans (le i (by have := Finset.mem_range.mp hi; omega))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact le i (by have := Finset.mem_range.mp hi; omega)

/-- The copies of the marked partners form an actual nested diagram,
so original-presentation normalization lower-bounds them one by one. -/
theorem protected_nested_powers (hR : presents (· ≤ 1) true R)
    {a : O} {d : ℕ} {S : Finset O} {f : O→O}
    (ea : (ω : O)^a=a) (fa : a∈S) (positive : 0 < f a)
    (markers : nestedCopyMarkers a d ⊆ S)
    (cp : AddCopy R 1 S f) (reach : R 1 a (nestedPower a d+a)) :
    (ω : O)^(f a)=f a ∧ ∀ i ≤ d, nestedPower (f a) i ≤ f (nestedPower a i) := by
  have fp {i : ℕ} (hi : i≤d) := markers (nestedPower_mem_markers (a:=a) hi)
  have fe {i : ℕ} (hi : i≤d) := markers (nestedEnd_mem_markers (a:=a) hi)
  have e {i : ℕ} (hi : i≤d) : f (nestedPower a i)+f a=f (nestedPower a i+a) :=
    cp.add _ (fp hi) _ fa _ (fe hi) rfl
  let b (i : Fin (d+1)) := f (nestedPower a i)
  have hle (i : Fin (d+1)) : i.val ≤ d := by have := i.isLt; omega
  have g : NestedGadgetAt (R 1) d 0 0 (f a) b := by
    refine ⟨positive,?_,?_,?_,?_⟩
    · exact fun i => cp.mono fa (fp (hle i)) (epsilon_lt_nestedPower ea i)
    · intro i j hi
      change f (nestedPower a i)+f a < f (nestedPower a j)
      rw [e (hle i)]
      exact cp.mono (fe (hle i)) (fp (hle j)) (epsilon_nestedPower_separated ea hi)
    · intro i
      change R 1 (f (nestedPower a i)) (f (nestedPower a i)+f a)
      rw [e (hle i)]
      exact cp.row 1 le_rfl _ (fp (hle i)) _ (fe (hle i))
        ((presented_epsilon_power_row_iff hR ea i).mpr ⟨le_self_add,le_rfl⟩)
    · change R 1 (f a) (nestedTop (f a) (f (nestedPower a d)) 0 0)
      have h : nestedTop (f a) (f (nestedPower a d)) 0 0=f (nestedPower a d)+f a := by simp [nestedTop]
      rw [h,e (le_refl d)]
      exact cp.row 1 le_rfl _ fa _ (fe le_rfl) reach
  have n := presented_nested_normalization hR le_rfl g
  exact ⟨eps_of_copy_gamma n.1,fun i id => n.2.1 ⟨i,by omega⟩⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.protected_nested_powers
