import LogicUnity.CrossRepo.OmegaMultipleSentinels

/-! A finite checked copy diagram protects every chosen finite
multiple of the omega exponent and its outgoing cap. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaMultipleEnd (a : O) (k : ℕ) : O := omegaMultiplePower a k+(a+1)

theorem omegaMultiplePower_strictMono {a : O} (ea : (ω:O)^a=a) :
    StrictMono (omegaMultiplePower a) := by
  intro i j ij
  unfold omegaMultiplePower
  apply (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono
  apply (isNormal_mul_right omega0_pos).strictMono
  exact_mod_cast ij

theorem protected_omegaMultiplePowers (hR : presents (·≤1) true R)
    {a : O} {S : Finset O} {f : O→O} (ea : (ω:O)^a=a) (ef : (ω:O)^(f a)=f a)
    (fa : a∈S) (fa1 : a+1∈S) (f1 : 1∈S) (keep : f 1=1)
    (cp : AddCopy R 1 S f) (k : ℕ) (pos : 0<k)
    (marks : ∀ i : ℕ, 0 < i → i≤k → omegaMultiplePower a i∈S ∧ omegaMultipleEnd a i∈S) :
    omegaMultiplePower (f a) k≤f (omegaMultiplePower a k) := by
  have A : f (a+1)=f a+1 := by
    rw [←cp.add a fa 1 f1 (a+1) fa1 rfl,keep]
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨mem,cap⟩ := marks (k+1) pos le_rfl
    have E : f (omegaMultiplePower a (k+1))+f (a+1)=f (omegaMultipleEnd a (k+1)) :=
      cp.add _ mem _ fa1 _ cap rfl
    have er := cp.row 1 le_rfl _ mem _ cap
      ((omegaMultiplePower_exact_row hR ea pos).mpr ⟨le_self_add,le_rfl⟩)
    rw [←E,A] at er
    rcases Nat.eq_zero_or_pos k with rfl|kp
    · have gt := cp.mono fa mem (omegaMultiplePower_gt_source ea pos)
      have lower := omega_power_sentinel_lower hR ef gt er
      simpa only [omegaMultiplePower,Nat.zero_add,Nat.cast_one,mul_one] using lower
    · have old := (marks k kp (Nat.le_succ _)).1
      have lt := (omegaMultiplePower_strictMono ea) (Nat.lt_succ_self k)
      have lower := ih kp (fun i ip ik=>marks i ip (ik.trans (Nat.le_succ _)))
      exact omegaMultiplePower_sentinel_step hR ef kp (lower.trans_lt (cp.mono old mem lt)) er

theorem omegaMultiplePower_one (a : O) : omegaMultiplePower a 1=a^ω := by
  simp only [omegaMultiplePower,Nat.cast_one,mul_one]

noncomputable def omegaMultipleMarkers (a : O) (k : ℕ) : Finset O := by
  classical
  exact (Finset.range (k+1)).image (omegaMultiplePower a) ∪
    (Finset.range (k+1)).image (omegaMultipleEnd a)

theorem omegaMultiple_mem_markers {a : O} {i k : ℕ} (le : i≤k) :
    omegaMultiplePower a i∈omegaMultipleMarkers a k ∧ omegaMultipleEnd a i∈omegaMultipleMarkers a k := by
  classical
  have m : i∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ m),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)⟩

theorem omegaMultipleMarkers_le {a x : O} {k : ℕ} (ea : (ω:O)^a=a)
    (hx : x∈omegaMultipleMarkers a k) : x≤omegaMultipleEnd a k := by
  classical
  rcases Finset.mem_union.mp hx with hi|hi
  · obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp hi
    exact ((omegaMultiplePower_strictMono ea).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hm))).trans
      le_self_add
  · obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp hi
    exact add_le_add_left ((omegaMultiplePower_strictMono ea).monotone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) _


end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.protected_omegaMultiplePowers
