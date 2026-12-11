import LogicUnity.CrossRepo.OriginalOmegaCoefficientHierarchy

/-! Finite outgoing sentinels for every finite successor of the
omega exponent, without assuming that the copied image is a power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def higherOmegaExponent (a : O) (n : ℕ) : O := a*(ω+(n:O))

noncomputable def higherOmegaPower (a : O) (n : ℕ) : O := a^(ω+(n:O))

theorem higherOmegaExponent_lower {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    a≤higherOmegaExponent a n :=
  (omegaExponent_lower ea).trans (mul_le_mul_right le_self_add a)

theorem higherOmegaExponent_inside (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) (n : ℕ) : higherOmegaExponent a n<nextEpsLevel hR a 0 := by
  have nex := (nextEpsLevel_isLeast hR a 0).1
  have P : IsPrincipal (·+·) (nextEpsLevel hR a 0) := nex.1 ▸ isPrincipal_add_omega0_opow _
  rw [higherOmegaExponent,mul_add]
  exact P (omegaExponent_inside hR ea) (finite_mul_inside_next hR a n)

theorem higherOmegaPower_as_pure {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    higherOmegaPower a n=(ω : O)^(higherOmegaExponent a n) := by
  rw [higherOmegaPower,higherOmegaExponent,opow_mul,ea]

theorem higherOmegaExponent_step {a : O} (n : ℕ) :
    higherOmegaExponent a (n+1)=higherOmegaExponent a n+a := by
  simp [higherOmegaExponent,Nat.cast_succ,←add_assoc,mul_add,add_assoc]

theorem higherOmegaPower_step {a : O} (n : ℕ) :
    higherOmegaPower a (n+1)=higherOmegaPower a n*a := by
  simp only [higherOmegaPower,Nat.cast_succ,←add_assoc,opow_add_one]

theorem higherOmegaPower_inside (hR : presents (·≤1) true R) {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    higherOmegaPower a n<nextEpsLevel hR a 0 := by
  rw [higherOmegaPower_as_pure ea]
  exact ((isNormal_opow one_lt_omega0).strictMono (higherOmegaExponent_inside hR ea n)).trans_eq
    (nextEpsLevel_isLeast hR a 0).1.1

theorem epsilon_lt_higherOmegaPower {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    a<higherOmegaPower a n := by
  apply (epsilon_lt_omega_power ea).trans_le
  exact (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone le_self_add

theorem higherOmegaPower_separated {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    higherOmegaPower a n+(a+1)<higherOmegaPower a (n+1) := by
  have a1 : a+1≤higherOmegaPower a n := by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (epsilon_lt_higherOmegaPower ea n)
  have ht : (1:O)+1<a := by
    have H := natCast_lt_omega0 2
    have H' : (1:O)+1<ω := by exact_mod_cast H
    exact H'.trans (omega_lt_of_epsilon ea)
  have hp : 0<higherOmegaPower a n := (epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea n)
  rw [higherOmegaPower_step]
  calc
    higherOmegaPower a n+(a+1)≤higherOmegaPower a n+higherOmegaPower a n :=
      add_le_add_right a1 _
    _ = higherOmegaPower a n*(1+1) := by rw [mul_add,mul_one]
    _ < higherOmegaPower a n*a := (isNormal_mul_right hp).strictMono ht

noncomputable def higherOmegaPowerEnd (a : O) (n : ℕ) : O :=
  higherOmegaPower a n+(if n=0 then a+1 else a)

theorem higherOmegaPower_exact_row (hR : presents (·≤1) true R)
    {a b : O} (ea : (ω : O)^a=a) (n : ℕ) :
    R 1 (higherOmegaPower a n) b ↔ higherOmegaPower a n≤b ∧ b≤higherOmegaPowerEnd a n := by
  cases n with
  | zero=>
    simpa only [higherOmegaPower,higherOmegaPowerEnd,Nat.cast_zero,add_zero,if_pos rfl,if_true]
      using original_omega_power_exact_row hR ea (b:=b)
  | succ n=>
    have f : higherOmegaPower a (n+1)=(ω : O)^(higherOmegaExponent a n+ω^a) := by
      rw [higherOmegaPower_as_pure ea,higherOmegaExponent_step,ea]
    have ins : (ω : O)^(higherOmegaExponent a n+ω^a)<nextEpsLevel hR a 0 :=
      f ▸ higherOmegaPower_inside hR ea (n+1)
    have H := rowOne_growth_endpoint hR ea (higherOmegaExponent_lower ea n) ins
    change RowOneExactCap R ((ω : O)^(higherOmegaExponent a n+ω^a))
      ((ω : O)^(higherOmegaExponent a n+ω^a)+a) at H
    rw [←f] at H
    refine ⟨fun r=>?_,fun r=>?_⟩
    · have le := (rowOne_iff_finiteCopy hR le_rfl ..).mp r |>.1
      exact ⟨le,(H.2 _ le).mp r⟩
    · exact (H.2 _ r.1).mpr (by simpa [higherOmegaPowerEnd] using r.2)

noncomputable def higherOmegaCopyMarkers (a : O) (n : ℕ) : Finset O := by
  classical
  exact (Finset.range (n+1)).image (higherOmegaPower a) ∪
    (Finset.range (n+1)).image (higherOmegaPowerEnd a)

theorem higherOmegaPower_mem_markers {a : O} {i n : ℕ} (le : i≤n) :
    higherOmegaPower a i∈higherOmegaCopyMarkers a n := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

theorem higherOmegaPowerEnd_mem_markers {a : O} {i n : ℕ} (le : i≤n) :
    higherOmegaPowerEnd a i∈higherOmegaCopyMarkers a n := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

theorem higherOmegaCopyMarkers_le {a x : O} {n : ℕ} (ea : (ω : O)^a=a)
    (hx : x∈higherOmegaCopyMarkers a n) : x≤higherOmegaPowerEnd a n := by
  classical
  have endLe (i : ℕ) : higherOmegaPower a i≤higherOmegaPowerEnd a i := le_self_add
  have pad (i : ℕ) : higherOmegaPowerEnd a i≤higherOmegaPower a i+(a+1) := by
    apply add_le_add_right
    split <;> simp [le_self_add]
  have monot : Monotone (higherOmegaPowerEnd a) := monotone_nat_of_le_succ (fun i=>
    (pad i).trans ((higherOmegaPower_separated ea i).le.trans (endLe (i+1))))
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (endLe i).trans (monot (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact monot (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- The finite markers force the copied powers all the way through
the chosen finite successor of the omega exponent. -/
theorem protected_higherOmegaPowers (hR : presents (·≤1) true R)
    {a : O} {S : Finset O} {f : O→O} (ea : (ω : O)^a=a) (ef : (ω : O)^(f a)=f a)
    (fa : a∈S) (fa1 : a+1∈S) (f1 : 1∈S) (keep : f 1=1)
    (cp : AddCopy R 1 S f) (n : ℕ) (mark : higherOmegaCopyMarkers a n⊆S) :
    higherOmegaPower (f a) n≤f (higherOmegaPower a n) := by
  induction n with
  | zero=>
    have m0 : higherOmegaPower a 0∈S := mark (higherOmegaPower_mem_markers le_rfl)
    have e0 : higherOmegaPowerEnd a 0∈S := mark (higherOmegaPowerEnd_mem_markers le_rfl)
    have A := cp.add a fa 1 f1 (a+1) fa1 rfl
    rw [keep] at A
    have E : f (higherOmegaPower a 0)+f (a+1)=f (higherOmegaPowerEnd a 0) :=
      cp.add _ m0 _ fa1 _ e0 (by simp [higherOmegaPowerEnd])
    have edge := cp.row 1 le_rfl _ m0 _ e0
      ((higherOmegaPower_exact_row hR ea 0).mpr ⟨le_self_add,le_rfl⟩)
    rw [←E,←A] at edge
    simpa only [higherOmegaPower,Nat.cast_zero,add_zero] using
      omega_power_sentinel_lower hR ef (cp.mono fa m0 (epsilon_lt_higherOmegaPower ea 0)) edge
  | succ n ih=>
    have small : higherOmegaCopyMarkers a n⊆higherOmegaCopyMarkers a (n+1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact higherOmegaPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Nat.le_succ n))
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact higherOmegaPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Nat.le_succ n))
    have low := ih (small.trans mark)
    have pp : higherOmegaPower a (n+1)∈S := mark (higherOmegaPower_mem_markers le_rfl)
    have old : higherOmegaPower a n∈S := mark (higherOmegaPower_mem_markers (Nat.le_succ n))
    have ep : higherOmegaPowerEnd a (n+1)∈S := mark (higherOmegaPowerEnd_mem_markers le_rfl)
    have E : f (higherOmegaPower a (n+1))+f a=f (higherOmegaPowerEnd a (n+1)) :=
      cp.add _ pp _ fa _ ep (by simp [higherOmegaPowerEnd])
    have edge := cp.row 1 le_rfl _ pp _ ep
      ((higherOmegaPower_exact_row hR ea (n+1)).mpr ⟨le_self_add,le_rfl⟩)
    rw [←E] at edge
    have order := low.trans_lt (cp.mono old pp (le_self_add.trans_lt (higherOmegaPower_separated ea n)))
    have eq : higherOmegaPower (f a) (n+1)=
        (ω : O)^(higherOmegaExponent (f a) n+ω^f a) := by
      rw [higherOmegaPower_as_pure ef,higherOmegaExponent_step,ef]
    rw [eq]
    have lo : (ω : O)^(higherOmegaExponent (f a) n)<f (higherOmegaPower a (n+1)) := by
      rwa [←higherOmegaPower_as_pure ef]
    exact rowOne_growth_forces_lower_bound hR ef (higherOmegaExponent_lower ef n)
      (epsilon_pos ef) (eq ▸ higherOmegaPower_inside hR ef (n+1)) lo le_rfl edge

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.higherOmegaPower_exact_row
#print axioms LogicUnity.CrossRepo.protected_higherOmegaPowers
