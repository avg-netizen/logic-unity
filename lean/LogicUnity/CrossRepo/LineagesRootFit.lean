import LogicUnity.CrossRepo.LineagesDrop

/-!
# Exact fit in the rooted block, with both endpoints allowed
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

theorem insert_first (D : Rooted R L d)
    (P : pattern 3 c) (B : Light c) (W : FirstArenaFit R d (suffixCode 3 c 1)) :
    FirstArenaFit (tailRows R L) d c := by
  have H := D.H
  obtain ⟨f,F,U⟩ := insert_shift D W
  let h (i : Fin (size c)) (p : 0 < i.val) : Fin (size (suffixCode 3 c 1)) :=
    ⟨i.val-1,by rw [size_suffixCode]; have := i.isLt; omega⟩
  let g (i : Fin (size c)) := if e : 0 < i.val then f (h i e) else (0 : Ord)
  have T : StrictMono g := by
    intro i j l
    have r : i.val < j.val := l
    have u : 0 < j.val := by omega
    rw [show g j = f (h j u) from dif_pos u]
    unfold g
    split
    · apply F.1
      change i.val-1 < j.val-1
      omega
    · exact (U _).1
  have E (i : Fin (size c)) : g i ≤ d := by
    unfold g
    split
    · exact (U _).2
    exact zero_le
  refine ⟨g,⟨T,?_⟩,E⟩
  intro k j i v r
  have J : i.val ≤ v.val := pattern_index_le P i.isLt v.isLt _ j r
  rcases Nat.eq_zero_or_pos k with rfl|p
  · exact (H.1 _ _).mpr ((isNormal_add_right _).monotone (T.monotone J))
  rcases J.eq_or_lt with e|e
  · rw [Fin.ext e]
    exact row_reflexive H p j _
  have u : 0 < v.val := by omega
  by_cases l : 0 < i.val
  · rw [show g i = f (h i l) from dif_pos l,show g v = f (h v u) from dif_pos u]
    apply F.2 k j
    apply (rel_suffixCode j (lt_of_lt_of_eq (h i l).isLt (size_suffixCode ..))
      (lt_of_lt_of_eq (h v u).isLt (size_suffixCode ..))).mpr
    change rel c k (1+(i.val-1)) (1+(v.val-1))
    rwa [Nat.add_sub_of_le l,Nat.add_sub_of_le u]
  have q : i.val = 0 := by omega
  have Z : ¬ rel c 2 i.val v.val := q.symm ▸ B v.val v.isLt u
  have k1 : k = 1 := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h|rfl|rfl
    · exact h
    · exact (Z r).elim
    · exact (Z ((P.2 2 (by decide) _ i.isLt _ v.isLt _ v.isLt).2.1 r)).elim
  subst k
  unfold tailRows
  rw [show g i = 0 from dif_neg l,add_zero]
  exact rowOne_between H (by decide) le_self_add ((isNormal_add_right _).monotone (E v))
    (D.reach)

theorem rooted_iff (D : Rooted R L d)
    (P : pattern 3 c) :
    FirstArenaFit (tailRows R L) d c ↔
      FirstArenaFit R d c ∨
        Light c ∧ FirstArenaFit R d (suffixCode 3 c 1) := by
  refine ⟨drop_first D P,?_⟩
  rintro (w|⟨l,w⟩)
  · obtain ⟨f,F,U⟩ := insert_shift D w
    exact ⟨f,F,fun i => (U i).2⟩
  exact insert_first D P l w

theorem root_iff (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) :
    FirstArenaFit (tailRows R (restartLimit b)) (restartWidth b) c ↔
      FirstArenaFit R (restartWidth b) c ∨
        Light c ∧ FirstArenaFit R (restartWidth b) (suffixCode 3 c 1) := by
  exact rooted_iff ⟨H,one_before_width H A,reach_next H A,fun _ l =>
    restart_limit_no_strict_rowTwo H A l,restart_interior H A⟩ P

#print axioms insert_first
#print axioms root_iff

end
end LogicUnity.CrossRepo.Lineages
