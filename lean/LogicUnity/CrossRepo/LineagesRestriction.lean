import LogicUnity.CrossRepo.LineagesComparison
import LogicUnity.CrossRepo.RnGeneralKappaRecursion

/-!
# Exact stability of the signed pure cores below each lower unmarked horizon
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

theorem no_entry (p : 1 ≤ m) (H : presents (· ≤ n) false R) (s : m ≤ n) :
    ∀ x < coreBoundN m, ¬ R 1 x (coreBoundN m) := by
  intro x l e
  obtain ⟨i,b⟩ := Ordinal.lt_iSup_iff.mp (show x <
    ⨆ c : {c : ℕ // pattern m c}, canonicalValue m c.val from l)
  have A := (all_row_coreAgreement_N H p (fun _ _ b => b.trans s)
    _ le_rfl 1 p x).1.mp e
  exact canonical_hardWall_N p (presents_canon _ _) ⟨_,i.val,i.property,rfl⟩ x b.le
    _ (canonicalValue_lt_coreBoundN i.property) A

theorem upper_diag (p : 1 ≤ m) (H : presents (· ≤ n) false R) (s : m ≤ n)
    (u : m < k) (v : k ≤ n) (l : y ≤ coreBoundN m) :
    R k x y ↔ x = y := by
  constructor
  · intro e
    rcases (presented_row_le H v e).eq_or_lt with r|r
    · exact r
    exact (l.not_gt (no_proper_higher_row_le_coreBoundN H p (fun _ _ b => b.trans s)
      k u v x y r e)).elim
  · rintro rfl
    exact (H.2 _ (by omega) v _ _).2 ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem signed_agree (p : 1 ≤ m) (H : presents (· ≤ n) false R) (s : m ≤ n)
    {f g : Fin r → Ord} (F : StrictMono f) (G : StrictMono g)
    (b : ∀ i, f i < coreBoundN m) (l : g ≤ f) :
    signedDiagram R n false g = signedDiagram R n false f ↔
      signedDiagram (canon (· ≤ m) false) m false g =
        signedDiagram (canon (· ≤ m) false) m false f := by
  have E (k : ℕ) (v : k ≤ m) (i j : Fin r) :
      (R k (g i) (g j) ↔ R k (f i) (f j)) ↔
      (canon (· ≤ m) false k (g i) (g j) ↔ canon (· ≤ m) false k (f i) (f j)) := by
    have U := all_row_coreAgreement_N H p (fun _ _ t => t.trans s)
    rw [(U _ ((l j).trans (b j).le) _ v _).1,(U _ (b j).le _ v _).1]
  rw [signedDiagram_exact,signedDiagram_exact]
  constructor
  · rintro ⟨A,_⟩
    exact ⟨fun k i j => (E k (Nat.le_of_lt_succ k.isLt) i j).mp
      (A ⟨k,Nat.lt_succ_of_le ((Nat.le_of_lt_succ k.isLt).trans s)⟩ i j),by simp⟩
  · rintro ⟨A,_⟩
    refine ⟨?_,by simp⟩
    intro k i j
    by_cases t : k.val ≤ m
    · exact (E _ t i j).mpr (A ⟨k,Nat.lt_succ_of_le t⟩ i j)
    have U {x y : Ord} := upper_diag (x := x) (y := y) p H s (lt_of_not_ge t) (Nat.le_of_lt_succ k.isLt)
    exact (U ((l j).trans (b j).le)).trans (G.injective.eq_iff.trans
      (F.injective.eq_iff.symm.trans (U (b j).le).symm))

/-- All signed coordinates, including ones internal to a larger diagram. -/
theorem signed_stability (p : 1 ≤ m) (H : presents (· ≤ n) false R) (s : m ≤ n) :
    sourceCore n false R ∩ Set.Iio (coreBoundN m) =
      canonicalCore m false ∩ Set.Iio (coreBoundN m) := by
  unfold canonicalCore
  rw [pure_signed_core_cut H (p.trans s) (no_entry p H s),
      pure_signed_core_cut (presents_canon _ _) p (no_entry p (presents_canon _ _) le_rfl)]
  ext x
  constructor
  · rintro ⟨j,d,f,F,b,y⟩
    refine ⟨j,_,f,⟨⟨F.1.1,by simp,rfl⟩,?_⟩,b,y⟩
    intro g G l
    exact F.2 g ⟨G.1,by simp,((signed_agree p H s F.1.1 G.1 b l).mpr G.2.2).trans F.1.2.2⟩ l
  · rintro ⟨j,d,f,F,b,y⟩
    refine ⟨j,_,f,⟨⟨F.1.1,by simp,rfl⟩,?_⟩,b,y⟩
    intro g G l
    exact F.2 g ⟨G.1,by simp,((signed_agree p H s F.1.1 G.1 b l).mp G.2.2).trans F.1.2.2⟩ l

#print axioms no_entry
#print axioms signed_agree
#print axioms signed_stability

end
end LogicUnity.CrossRepo.Lineages
