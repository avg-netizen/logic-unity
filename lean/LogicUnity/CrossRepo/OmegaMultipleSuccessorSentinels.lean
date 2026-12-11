import LogicUnity.CrossRepo.HigherOmegaPowerSentinels
import LogicUnity.CrossRepo.OmegaMultipleCopy

/-! Finite outgoing sentinels for every finite successor of a positive finite
multiple of the omega exponent, without assuming that the copied image is a power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def multipleSuccessorExponent (a : O) (k n : ℕ) : O := a*(ω*(k:O)+(n:O))

noncomputable def multipleSuccessorPower (a : O) (k n : ℕ) : O := a^(ω*(k:O)+(n:O))

@[simp] theorem multipleSuccessorPower_zero (a : O) (k : ℕ) :
    multipleSuccessorPower a k 0=omegaMultiplePower a k := by
  simp only [multipleSuccessorPower,omegaMultiplePower,Nat.cast_zero,add_zero]

theorem multipleSuccessorExponent_lower {a : O} (ea : (ω : O)^a=a) {k : ℕ} (kp : 0<k) (n : ℕ) :
    a≤multipleSuccessorExponent a k n := by
  have low : (ω:O)≤ω*(k:O) := by
    simpa only [mul_one] using mul_le_mul_right
      (show (1:O)≤(k:O) by exact_mod_cast kp) (ω:O)
  exact (omegaExponent_lower ea).trans (mul_le_mul_right (low.trans le_self_add) a)

theorem multipleSuccessorPower_as_pure {a : O} (ea : (ω : O)^a=a) (k n : ℕ) :
    multipleSuccessorPower a k n=(ω : O)^(multipleSuccessorExponent a k n) := by
  rw [multipleSuccessorPower,multipleSuccessorExponent,opow_mul,ea]

theorem multipleSuccessorExponent_step {a : O} (k n : ℕ) :
    multipleSuccessorExponent a k (n+1)=multipleSuccessorExponent a k n+a := by
  simp [multipleSuccessorExponent,Nat.cast_succ,←add_assoc,mul_add,add_assoc]

theorem multipleSuccessorPower_step {a : O} (k n : ℕ) :
    multipleSuccessorPower a k (n+1)=multipleSuccessorPower a k n*a := by
  simp only [multipleSuccessorPower,Nat.cast_succ,←add_assoc,opow_add_one]

theorem multipleSuccessorPower_lt_next {a : O} (ea : (ω : O)^a=a) (k n : ℕ) :
    multipleSuccessorPower a k n<omegaMultiplePower a (k+1) := by
  have H := (isNormal_add_right ((ω:O)*(k:O))).strictMono (natCast_lt_omega0 n)
  apply (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono
  simpa only [Nat.cast_succ,mul_add,mul_one] using H

theorem multipleSuccessorPower_inside (hR : presents (·≤1) true R) {a : O} (ea : (ω : O)^a=a) (k n : ℕ) :
    multipleSuccessorPower a k n<nextEpsLevel hR a 0 :=
  (multipleSuccessorPower_lt_next ea k n).trans (omegaMultiplePower_lt_epsilon ea
    (nextEpsLevel_isLeast hR a 0).1.1 (nextEpsLevel_isLeast hR a 0).1.2 (k+1))

theorem epsilon_lt_multipleSuccessorPower {a : O} (ea : (ω : O)^a=a) {k : ℕ} (kp : 0<k) (n : ℕ) :
    a<multipleSuccessorPower a k n :=
  (omegaMultiplePower_gt_source ea kp).trans_le
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone le_self_add)

theorem multipleSuccessorPower_separated {a : O} (ea : (ω : O)^a=a) {k : ℕ} (kp : 0<k) (n : ℕ) :
    multipleSuccessorPower a k n+(a+1)<multipleSuccessorPower a k (n+1) := by
  have a1 : a+1≤multipleSuccessorPower a k n := by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (epsilon_lt_multipleSuccessorPower ea kp n)
  have ht : (1:O)+1<a := by
    have H := natCast_lt_omega0 2
    have H' : (1:O)+1<ω := by exact_mod_cast H
    exact H'.trans (omega_lt_of_epsilon ea)
  have hp : 0<multipleSuccessorPower a k n := (epsilon_pos ea).trans (epsilon_lt_multipleSuccessorPower ea kp n)
  rw [multipleSuccessorPower_step]
  calc
    multipleSuccessorPower a k n+(a+1)≤multipleSuccessorPower a k n+multipleSuccessorPower a k n :=
      add_le_add_right a1 _
    _ = multipleSuccessorPower a k n*(1+1) := by rw [mul_add,mul_one]
    _ < multipleSuccessorPower a k n*a := (isNormal_mul_right hp).strictMono ht

noncomputable def multipleSuccessorPowerEnd (a : O) (k n : ℕ) : O :=
  multipleSuccessorPower a k n+(if n=0 then a+1 else a)

theorem multipleSuccessorPower_exact_row (hR : presents (·≤1) true R)
    {a b : O} (ea : (ω : O)^a=a) {k : ℕ} (kp : 0<k) (n : ℕ) :
    R 1 (multipleSuccessorPower a k n) b ↔ multipleSuccessorPower a k n≤b ∧ b≤multipleSuccessorPowerEnd a k n := by
  cases n with
  | zero=>
    simpa only [multipleSuccessorPower_zero,multipleSuccessorPowerEnd,if_pos rfl,if_true]
      using omegaMultiplePower_exact_row hR ea (b:=b) kp
  | succ n=>
    have f : multipleSuccessorPower a k (n+1)=(ω : O)^(multipleSuccessorExponent a k n+ω^a) := by
      rw [multipleSuccessorPower_as_pure ea,multipleSuccessorExponent_step,ea]
    have ins : (ω : O)^(multipleSuccessorExponent a k n+ω^a)<nextEpsLevel hR a 0 :=
      f ▸ multipleSuccessorPower_inside hR ea k (n+1)
    have H := rowOne_growth_endpoint hR ea (multipleSuccessorExponent_lower ea kp n) ins
    change RowOneExactCap R ((ω : O)^(multipleSuccessorExponent a k n+ω^a))
      ((ω : O)^(multipleSuccessorExponent a k n+ω^a)+a) at H
    rw [←f] at H
    refine ⟨fun r=>?_,fun r=>?_⟩
    · have le := (rowOne_iff_finiteCopy hR le_rfl ..).mp r |>.1
      exact ⟨le,(H.2 _ le).mp r⟩
    · exact (H.2 _ r.1).mpr (by simpa [multipleSuccessorPowerEnd] using r.2)

noncomputable def multipleSuccessorMarkers (a : O) (k n : ℕ) : Finset O := by
  classical
  exact (Finset.range (n+1)).image (multipleSuccessorPower a k) ∪
    (Finset.range (n+1)).image (multipleSuccessorPowerEnd a k)

theorem multipleSuccessorPower_mem_markers {a : O} {k i n : ℕ} (le : i≤n) :
    multipleSuccessorPower a k i∈multipleSuccessorMarkers a k n := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))

theorem multipleSuccessorPowerEnd_mem_markers {a : O} {k i n : ℕ} (le : i≤n) :
    multipleSuccessorPowerEnd a k i∈multipleSuccessorMarkers a k n := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))

theorem multipleSuccessorMarkers_le {a x : O} {k n : ℕ} (ea : (ω : O)^a=a) (kp : 0<k)
    (hx : x∈multipleSuccessorMarkers a k n) : x≤multipleSuccessorPowerEnd a k n := by
  classical
  have endLe (i : ℕ) : multipleSuccessorPower a k i≤multipleSuccessorPowerEnd a k i := le_self_add
  have pad (i : ℕ) : multipleSuccessorPowerEnd a k i≤multipleSuccessorPower a k i+(a+1) := by
    apply add_le_add_right
    split <;> simp [le_self_add]
  have monot : Monotone (multipleSuccessorPowerEnd a k) := monotone_nat_of_le_succ (fun i=>
    (pad i).trans ((multipleSuccessorPower_separated ea kp i).le.trans (endLe (i+1))))
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (endLe i).trans (monot (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact monot (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- The finite markers force the copied powers all the way through
the chosen finite successor of the omega exponent. -/
theorem protected_multipleSuccessorPowers (hR : presents (·≤1) true R)
    {a : O} {S : Finset O} {f : O→O} (ea : (ω : O)^a=a) (ef : (ω : O)^(f a)=f a)
    (fa : a∈S) (fa1 : a+1∈S) (f1 : 1∈S) (keep : f 1=1)
    (cp : AddCopy R 1 S f) {k : ℕ} (kp : 0<k) (n : ℕ)
    (seed : omegaMultipleMarkers a k⊆S) (mark : multipleSuccessorMarkers a k n⊆S) :
    multipleSuccessorPower (f a) k n≤f (multipleSuccessorPower a k n) := by
  induction n with
  | zero=>
    rw [multipleSuccessorPower_zero,multipleSuccessorPower_zero]
    exact protected_omegaMultiplePowers hR ea ef fa fa1 f1 keep cp k kp
      (fun i _ hi=>⟨seed (omegaMultiple_mem_markers hi).1,seed (omegaMultiple_mem_markers hi).2⟩)
  | succ n ih=>
    have small : multipleSuccessorMarkers a k n⊆multipleSuccessorMarkers a k (n+1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact multipleSuccessorPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Nat.le_succ n))
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact multipleSuccessorPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Nat.le_succ n))
    have low := ih (small.trans mark)
    have pp : multipleSuccessorPower a k (n+1)∈S := mark (multipleSuccessorPower_mem_markers le_rfl)
    have old : multipleSuccessorPower a k n∈S := mark (multipleSuccessorPower_mem_markers (Nat.le_succ n))
    have ep : multipleSuccessorPowerEnd a k (n+1)∈S := mark (multipleSuccessorPowerEnd_mem_markers le_rfl)
    have E : f (multipleSuccessorPower a k (n+1))+f a=f (multipleSuccessorPowerEnd a k (n+1)) :=
      cp.add _ pp _ fa _ ep (by simp [multipleSuccessorPowerEnd])
    have edge := cp.row 1 le_rfl _ pp _ ep
      ((multipleSuccessorPower_exact_row hR ea kp (n+1)).mpr ⟨le_self_add,le_rfl⟩)
    rw [←E] at edge
    have order := low.trans_lt (cp.mono old pp (le_self_add.trans_lt (multipleSuccessorPower_separated ea kp n)))
    have eq : multipleSuccessorPower (f a) k (n+1)=
        (ω : O)^(multipleSuccessorExponent (f a) k n+ω^f a) := by
      rw [multipleSuccessorPower_as_pure ef,multipleSuccessorExponent_step,ef]
    rw [eq]
    have lo : (ω : O)^(multipleSuccessorExponent (f a) k n)<f (multipleSuccessorPower a k (n+1)) := by
      rwa [←multipleSuccessorPower_as_pure ef]
    exact rowOne_growth_forces_lower_bound hR ef (multipleSuccessorExponent_lower ef kp n)
      (epsilon_pos ef) (eq ▸ multipleSuccessorPower_inside hR ef k (n+1)) lo le_rfl edge

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.multipleSuccessorPower_exact_row
#print axioms LogicUnity.CrossRepo.protected_multipleSuccessorPowers
