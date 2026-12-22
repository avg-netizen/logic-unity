import LogicUnity.CrossRepo.LineagesFiniteBlocks

/-!
# Pinning sources at omega blocks by the number of live targets and the remaining finite fork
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

open private stage2_all Stage2.no_p3ChainFork Stage2.no_next_p3Chain
  no_p3ChainFork_below_Lw no_p3ChainFork_lt_mul_omega from
  LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq

theorem first_limit : L2 0 0 = coreBound * ω ^ ω := by simp [L2]

theorem omega_walls (k n : ℕ) : Walls (L2 k n) := by
  cases n with
  | succ n =>
    rw [← T2_mul_omega_eq_L2_succ k n]
    exact walls_mul (T2_pos _ _) (T2_shiftWall hQ _ _)
  | zero =>
    intro y l
    cases k with
    | zero =>
      rw [first_limit] at l ⊢
      obtain ⟨i,b⟩ := exists_T_gt_of_lt_omega_pow_omega l
      exact ⟨_,T_lt_mul_omega_pow_omega i,b.le,T_shiftWall hQ i⟩
    | succ k =>
      obtain ⟨i,b⟩ := exists_T2_gt_of_lt_next_k k l
      exact ⟨_,T2_lt_next_k k i,b.le,T2_shiftWall hQ k i⟩

theorem omega_limit (k n : ℕ) (l : x < L2 k n) (U : Far x) :
    ¬ P3ChainFork Q (k+1) n x := by
  cases n with
  | succ n =>
    rw [← T2_mul_omega_eq_L2_succ k n] at l
    exact no_p3ChainFork_lt_mul_omega hQ (T2_shiftWall hQ k n)
      (fun b => Stage2.no_p3ChainFork (stage2_all hQ k n) b) l (fun {_} => U _)
  | zero =>
    cases k with
    | zero =>
      rw [first_limit] at l
      exact no_p3ChainFork_below_Lw hQ l (fun {_} => U _)
    | succ k =>
      obtain ⟨m,b⟩ := exists_T2_gt_of_lt_next_k k l
      exact Stage2.no_next_p3Chain (stage2_all hQ k m) b.le (fun {_} => U _)

theorem limit_succ_le (k n i : ℕ) (h : i ≤ k) : M2 k n i + 1 ≤ T2 k n :=
  Order.add_one_le_iff.mpr (((M2_strictMono k n).monotone h).trans_lt (M2_lt_P2 k n n))

theorem omega_pin (k n : ℕ) : Pin (T2 k n) (L2 k n) := by
  refine pin_fork (omega_walls k n) (L2_lt_T2 k n).le (fun _ h => L2_rowOne_all hQ k n h)
    (fun _ l => omega_limit k n l)
    (fun i : Fin (k+1) => M2 k n i) (fun i => M2 k n i + 1)
    (fun j : Fin n => P2 k n (j.val+1)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i => ⟨L2_lt_M2 _ _ _,lt_add_one _,L2_rowTwo_M2 hQ _ _ i,M2_rowOne_succ hQ _ _ i⟩
  · intro i j l
    exact (M2_isSuccLimit k n j).isSuccPrelimit.succ_lt (M2_strictMono k n l)
  · exact fun i j l => P2_strictMono k n (Nat.succ_lt_succ l)
  · intro j
    have t : M2 k n k + 1 < P2 k n (j.val+1) :=
      P2_strictMono k n (Nat.succ_pos _)
    refine ⟨(L2_lt_M2 k n k).trans (M2_lt_P2 _ _ _),?_,L2_rowTwo_P2 hQ _ _ j⟩
    intro i
    exact (Order.succ_le_succ ((M2_strictMono k n).monotone
      (Nat.le_of_lt_succ i.isLt))).trans_lt t
  · exact fun i => limit_succ_le _ _ _ (Nat.le_of_lt_succ i.isLt)
  · exact fun j => (P2_strictMono k n).monotone j.isLt

#print axioms omega_limit
#print axioms omega_pin

end
end LogicUnity.CrossRepo.Lineages
