import LogicUnity.CrossRepo.LineagesRestriction
import Proofs.N61.PureLimitGap
import LogicUnity.CrossRepo.RnPatternWQODichotomy

/-!
# From all-row minima to actual signed coordinates at every finite order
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

theorem value_in_core (p : 1 ≤ n) (v : x ∈ canonicalRange n) :
    x ∈ canonicalCore n false := by
  obtain ⟨c,P,rfl⟩ := v
  obtain ⟨f,F,G⟩ := (canonicalValue_spec P).1
  obtain ⟨j,h⟩ := G.1
  let S := canon (· ≤ n) false
  obtain ⟨g,M,D⟩ := exists_signed_minimal_below (R := S) (n := n) (additive := false)
    (d := signedDiagram S n false f) (f := f) ⟨F.1,by simp,rfl⟩
  have Y (i) : f i < coreBoundN n :=
    (G.2 (Set.mem_range_self i)).trans_lt (canonicalValue_lt_coreBoundN P)
  have T : covers (canon (fun _ => True) false) n c g := by
    refine ⟨M.1.1,?_⟩
    intro k a i l r
    have E := all_row_coreAgreement_N (presents_canon (fun _ => True) false) p (fun _ _ _ => trivial)
    have W := (signedDiagram_exact.mp M.1.2.2).1 ⟨k,Nat.lt_succ_of_le a⟩ i l
    exact (E _ ((D l).trans (Y l).le) k a _).1.mpr (W.mpr
      ((E _ (Y l).le k a _).1.mp (F.2 k a i l r)))
  have U : IsGreatest (Set.range g) (g j) := by
    refine ⟨Set.mem_range_self j,?_⟩
    rintro _ ⟨i,rfl⟩
    exact M.1.1.monotone (F.1.le_iff_le.mp ((G.2 (Set.mem_range_self i)).trans_eq h.symm))
  exact ⟨_,_,g,M,j,le_antisymm ((D j).trans_eq h) ((canonicalValue_spec P).2 ⟨g,T,U⟩)⟩

theorem signed_of_value (p : 1 ≤ m) (s : m ≤ n) (H : presents (· ≤ n) false R)
    (v : x ∈ canonicalRange m) : x ∈ sourceCore n false R := by
  rw [sourceCore_canonical H]
  exact value_in_core (p.trans s) (canonicalRange_subset_of_le p s v)

/-- A three-element full third-row chain cannot occur below the first restart limit. -/
def tripleCode := RnPatternWQODichotomy.encodePattern 3 3 (fun _ i j => decide (i ≤ j))

theorem triple_size : size tripleCode = 3 :=
  RnPatternWQODichotomy.encodePattern_size _ _ _

theorem triple_rel {k i j : ℕ} (a : k ≤ 3) (p : i < 3) (q : j < 3) :
    rel tripleCode k i j ↔ i ≤ j := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [tripleCode,RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem triple_pattern : pattern 3 tripleCode := by
  refine ⟨by rw [triple_size]; decide,?_⟩
  intro k a x i y j z l
  rw [triple_size] at i j l
  simp only [triple_rel a i i,triple_rel a i j,triple_rel a j l,triple_rel a i l,
    triple_rel (le_of_lt a) i j,triple_rel (le_of_lt a) j l]
  exact ⟨le_rfl,id,fun p q => p.trans q,fun p _ _ => p⟩

theorem triple_beyond (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    restartLimit b < canonicalValue 3 tripleCode := by
  have N : ¬ RestartSeparable tripleCode := by
    intro E
    have U : ProperTopEdge tripleCode 0 2 :=
      ⟨by decide,by rw [triple_size];decide,(triple_rel le_rfl (by decide) (by decide)).mpr (by decide)⟩
    have V : ProperTopEdge tripleCode 1 2 :=
      ⟨by decide,by rw [triple_size];decide,(triple_rel le_rfl (by decide) (by decide)).mpr (by decide)⟩
    exact Nat.zero_ne_one (E.2 _ _ _ U V)
  have L := le_of_not_gt (fun l => N (restart_separable_of_lt_limit H A triple_pattern l))
  rcases L.eq_or_lt with e|e
  · have J := canonical_hardWall_N (by decide : 1 ≤ 3) H
      ⟨_,tripleCode,triple_pattern,rfl⟩
    have V := restart_limit_reaches_omega H A
    exact (J _ e.le _ (e.symm.trans_lt (lt_add_of_pos_right _ omega0_pos)) V).elim
  exact e

theorem restart_below (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    restartLimit b < coreBoundN 3 :=
  (triple_beyond H A).trans (canonicalValue_lt_coreBoundN triple_pattern)

#print axioms value_in_core
#print axioms signed_of_value
#print axioms triple_beyond
#print axioms restart_below

end
end LogicUnity.CrossRepo.Lineages
