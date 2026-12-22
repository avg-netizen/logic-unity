import LogicUnity.CrossRepo.LineagesTargets

/-!
# Full signed initial interval through the supremum of the finite omega blocks, endpoint excluded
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

theorem fill_omega_row (k n : ℕ) (i : Fin (k+1)) (P : ∀ y ≤ Bbase2 k n i 0, Pin (T2 k n) y) :
    ∀ y ≤ M2 k n i + 1, Pin (T2 k n) y := by
  have X := omega_pin k n
  have B := limit_succ_le k n i (Nat.le_of_lt_succ i.isLt)
  have U := X.live (P _ le_rfl) (Bbase_before k n i 0) B
    (L2_rowTwo_M2 hQ k n i) (M2_rowOne_succ hQ k n i)
    (fun _ _ => M_least k n i)
  intro y s
  rcases s.eq_or_lt with e|e
  · subst y
    exact U.succ B
  rcases (Order.lt_add_one_iff.mp e).eq_or_lt with t|t
  · subst y
    exact U
  obtain ⟨m,l⟩ := exists_B2_gt_of_lt_M2 k n i t
  rw [← Bbase_succ] at l
  refine fill_row (n := m+1) X P ?_ ?_ ?_ ?_ ?_ y l.le
  · intro j _
    rw [Bbase_succ,Bbase2_add_coreBound]
  · exact fun j _ {_ _} a b e => B2_block_shift hQ k n i j a b e
  · exact fun j _ => (Bbase_before k n i j).le.trans U.le
  · intro j _
    rw [Bbase_succ]
    exact L2_rowTwo_B2 hQ k n i j
  · intro j _ z a r
    rw [Bbase_succ]
    exact B_least k n i j a r

theorem omega_filled_aux (k n : ℕ) (H : Before (L2 k n)) : Filled (T2 k n) := by
  have X := omega_pin k n
  have Z (j : ℕ) (l : j ≤ k) : ∀ y ≤ M2 k n j + 1, Pin (T2 k n) y := by
    induction j with
    | zero =>
      apply fill_omega_row k n ⟨0,Nat.lt_succ_of_le l⟩
      intro y b
      change y ≤ L2 k n at b
      rcases b.eq_or_lt with e|e
      · subst y
        exact X
      obtain ⟨d,p,V⟩ := H _ e
      exact V.weaken (p.le.trans X.le)
    | succ j ih =>
      apply fill_omega_row k n ⟨j+1,Nat.lt_succ_of_le l⟩
      simpa only [Bbase2] using ih (Nat.le_of_succ_le l)
  have A : ∀ y ≤ P2 k n 0, Pin (T2 k n) y := Z k le_rfl
  exact fill_row (n := n) (r := P2 k n) X A (fun j _ => P2_succ k n j)
    (fun j l {_ _} a b e => P2_block_shift hQ k n ⟨j,l⟩ a b e)
    (fun j l => (P2_strictMono k n).monotone l)
    (fun j l => L2_rowTwo_P2 hQ k n ⟨j,l⟩)
    (fun j _ _ => P_least k n j)

theorem omega_filled (k n : ℕ) : Filled (T2 k n) := by
  induction k generalizing n with
  | zero =>
    induction n with
    | zero =>
      apply omega_filled_aux
      rw [first_limit]
      exact finite_before
    | succ n ih =>
      apply omega_filled_aux
      rw [← T2_mul_omega_eq_L2_succ 0 n]
      exact ih.omega (T2_pos _ _) (T2_shiftWall hQ _ _)
  | succ k ih =>
    induction n with
    | zero =>
      apply omega_filled_aux
      intro y l
      obtain ⟨m,a⟩ := exists_T2_gt_of_lt_next_k k l
      exact ⟨_,T2_lt_next_k k m,ih m _ a.le⟩
    | succ n J =>
      apply omega_filled_aux
      rw [← T2_mul_omega_eq_L2_succ (k+1) n]
      exact J.omega (T2_pos _ _) (T2_shiftWall hQ _ _)

def horizon : Ord := coreBound * ω ^ (ω ^ (2 : Ord))

theorem horizon_before : Before horizon := by
  intro x l
  obtain ⟨k,r⟩ := exists_T2_gt_of_lt_omega_pow_omega_sq l
  exact ⟨_,T2_lt_omega_pow_omega_sq _ _,omega_filled k 0 _ r.le⟩

theorem horizon_subset (H : presents (· ≤ 3) false R) :
    Set.Iio horizon ⊆ sourceCore 3 false R := by
  obtain ⟨a,b,A⟩ := Proofs.Dec5.F.exists_firstStrictPair H
  have l : horizon < a := coreBound_mul_omega_pow_omega_sq_lt_third_source H A.1 A.2.1
  intro x s
  obtain ⟨d,e,P⟩ := horizon_before _ s
  exact (P.weaken (e.trans l).le).mem H A

theorem ii7_signed_interval :
    canonicalCore 3 false ∩ Set.Iio horizon = Set.Iio horizon :=
  Set.Subset.antisymm Set.inter_subset_right fun _ s =>
    ⟨horizon_subset (presents_canon _ _) s,s⟩

#print axioms omega_filled
#print axioms horizon_before
#print axioms horizon_subset
#print axioms ii7_signed_interval

end
end LogicUnity.CrossRepo.Lineages
