import LogicUnity.CrossRepo.LineagesBudget

/-!
# Closed ordinal expressions for the positions and sizes of the enclosure levels
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

theorem finite_overhang (l : x ≤ y) (r : y ≤ x+x) : y * ω = x * ω := by
  refine le_antisymm ?_ (mul_le_mul_left l _)
  have t : x+x = x * (2 : Ord) := by
    rw [show (2 : Ord) = 1 + 1 by norm_num,mul_add,mul_one]
  have e : (2 : Ord)*ω = ω :=
    Ordinal.mul_omega0 (by norm_num : (0 : Ord) < 2) (Ordinal.natCast_lt_omega0 2)
  exact (mul_le_mul_left (r.trans_eq t) _).trans_eq (by rw [mul_assoc,e])

theorem span_small (b : Ord) (n : ℕ) : span b n < restartLimit b := by
  induction n with
  | zero =>
    rw [span,Nat.cast_zero,add_zero]
    exact (Order.lt_succ _).trans (width_lt _)
  | succ n ih =>
    rw [span_step]
    exact (restart_limit_isLimit b).succ_lt ih

theorem run_step (b : Ord) (n : ℕ) :
    restartLimit (level b (n+1)) = restartLimit (level b n) * ω := by
  let L := restartLimit (level b n)
  have u : span b (n+1) < L :=
    (span_small b _).trans_le ((run_mono b).monotone (Nat.zero_le n))
  apply finite_overhang (show L ≤ restartWidth (level b (n+1)) from
    le_self_add.trans (Order.le_succ _))
  rw [level,restartWidth,Order.succ_eq_add_one,add_assoc,← Order.succ_eq_add_one]
  exact add_le_add_right (Order.succ_le_iff.mpr u) _

theorem mass_step (n : ℕ) : mass (n+1) * ω = mass n * ω * ω := by
  rw [mass]
  apply finite_overhang (Order.le_succ _)
  have l : 0 < mass n * ω := mul_pos (mass_pos _) omega0_pos
  exact Order.succ_le_iff.mpr (lt_add_of_pos_right _ l)

theorem scaling {f : ℕ → Ord} (x : Ord) (e : f 0 = x * ω) (r : ∀ n, f (n+1) = f n * ω) :
    (⨆ n, f n) = x * ω ^ ω := by
  have V (n : ℕ) : f n = x * ω ^ (((n+1 : ℕ) : Ord)) := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      rw [r,ih,Nat.cast_succ (n+1),opow_add,opow_one,mul_assoc]
  have u : (⨆ n : ℕ, ((n+1 : ℕ) : Ord)) = ω := by
    simp_rw [Nat.add_comm _ 1,Nat.cast_add,Nat.cast_one]
    rw [iSup_add_natCast,one_add_omega0]
  simp_rw [V]
  rw [← Ordinal.mul_iSup,← (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,u]

theorem openBound_eq (b : Ord) : openBound b = restartWidth b * ω ^ ω :=
  scaling (f := fun n => restartLimit (level b n)) _ rfl (run_step b)

def unionMass := Order.succ DotBuchholzReference.O * ω ^ ω

theorem unionMass_eq : (⨆ n : ℕ, mass n * ω) = unionMass :=
  scaling (f := fun n => mass n * ω) _ rfl mass_step

#print axioms openBound_eq
#print axioms unionMass_eq

end
end LogicUnity.CrossRepo.Lineages
