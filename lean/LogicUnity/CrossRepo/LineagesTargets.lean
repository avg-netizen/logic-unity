import LogicUnity.CrossRepo.LineagesLimitFork

/-!
# The next live target and adjacent targets at each omega block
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

theorem Pin.live (P : Pin d x) (U : Pin d u) (l : u < y) (b : y+1 ≤ d)
    (R : Q 2 x y) (S : Q 1 y (y+1))
    (N : ∀ z w, u < z → z < w → Q 2 x z → Q 1 z w → y ≤ z) : Pin d y := by
  obtain ⟨F,i,A,E⟩ := P
  obtain ⟨G,j,B,H⟩ := U
  let V := insert (y+1) (insert y (F ∪ G))
  have I : F ⊆ V :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have J : G ⊆ V :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have Y : y ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have Z : y+1 ∈ V := Finset.mem_insert_self _ _
  refine ⟨V,Y,?_,?_⟩
  · intro z r
    simp only [V,Finset.mem_insert,Finset.mem_union] at r
    rcases r with rfl|rfl|r|r
    · exact b
    · exact (lt_add_one _).le.trans b
    · exact A _ r
    · exact B _ r
  intro g T
  have a := T.mono _ (J j) _ Y l
  have r := T.two _ (I i) _ Y R
  rw [E g (T.sub I)] at r
  rw [H g (T.sub J)] at a
  exact le_antisymm (T.down _ Y)
    (N _ _ a (T.mono _ Y _ Z (lt_add_one _)) r (T.one _ Y _ Z S))

theorem Bbase_succ (k n i m : ℕ) : Bbase2 k n i (m+1) = B2 k n i m := by simp [Bbase2]

theorem Bbase_mono (k n i : ℕ) : StrictMono (Bbase2 k n i) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [Bbase_succ,← Bbase2_add_coreBound]
    simpa using (add_lt_add_iff_left (Bbase2 k n i m)).mpr coreBound_pos

theorem Bbase_before (k n i m : ℕ) : Bbase2 k n i m < M2 k n i :=
  (((Bbase_mono k n i) (Nat.lt_succ_self m)).trans_eq (Bbase_succ _ _ _ _)).trans (B2_lt_M2 _ _ _ _)

theorem M_earlier {i j : ℕ} (l : i < j) (k n m : ℕ) : M2 k n i < Bbase2 k n j m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : j ≠ 0)).ne'
  exact ((M2_strictMono k n).monotone (Nat.le_of_lt_succ l)).trans_lt
    (M2_lt_Bbase2_succ _ _ _ _)

theorem M_least (k n i : ℕ) (l : Bbase2 k n i 0 < z) (a : z < w)
    (r : Q 2 (L2 k n) z) (s : Q 1 z w) : M2 k n i ≤ z := by
  rcases (L2_rowTwo_targets_iff hQ k n ((L2_le_Bbase2 k n i 0).trans_lt l)).mp r with
    (⟨j,m,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩)
  · exact (B2_not_rowOne hQ k n j m a s).elim
  · exact (M2_strictMono k n).monotone
      (not_lt.mp fun t => l.not_ge (M_earlier t k n 0).le)
  · exact (P2_not_rowOne hQ k n j a s).elim

theorem B_least (k n : ℕ) (i : Fin (k+1)) (m : ℕ) (l : Bbase2 k n i m < z)
    (r : Q 2 (L2 k n) z) : B2 k n i m ≤ z := by
  rcases (L2_rowTwo_targets_iff hQ k n ((L2_le_Bbase2 k n i m).trans_lt l)).mp r with
    (⟨j,p,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩)
  · rcases lt_trichotomy j.val i.val with t|t|t
    · exact (l.not_ge ((B2_lt_M2 _ _ _ _).trans (M_earlier t k n m)).le).elim
    · rw [t] at l ⊢
      have e : m < p+1 := (Bbase_mono k n i).lt_iff_lt.mp (l.trans_eq (Bbase_succ _ _ _ _).symm)
      exact (B2_strictMono_m _ _ _).monotone (Nat.le_of_lt_succ e)
    exact (((B2_lt_M2 k n i m).trans (M_earlier t k n (p+1))).trans_eq
      (Bbase_succ _ _ _ _)).le
  · exact (B2_lt_M2 _ _ _ _).le.trans ((M2_strictMono k n).monotone
      (not_lt.mp fun t => l.not_ge (M_earlier t k n m).le))
  · exact ((B2_lt_M2 _ _ _ _).le.trans
      ((M2_strictMono k n).monotone (Nat.le_of_lt_succ i.isLt))).trans (M2_lt_P2 _ _ _).le

theorem P_least (k n j : ℕ) (l : P2 k n j < z) (r : Q 2 (L2 k n) z) :
    P2 k n (j+1) ≤ z := by
  have a := (M2_lt_P2 k n j).trans l
  rcases (L2_rowTwo_targets_iff hQ k n ((L2_lt_M2 k n k).trans a)).mp r with
    (⟨i,p,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (a.not_ge ((B2_lt_M2 _ _ _ _).le.trans
      ((M2_strictMono k n).monotone (Nat.le_of_lt_succ i.isLt)))).elim
  · exact (a.not_ge ((M2_strictMono k n).monotone (Nat.le_of_lt_succ i.isLt))).elim
  exact (P2_strictMono k n).monotone ((P2_strictMono k n).lt_iff_lt.mp l)

#print axioms Pin.live
#print axioms M_least
#print axioms B_least
#print axioms P_least

end
end LogicUnity.CrossRepo.Lineages
