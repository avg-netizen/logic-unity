import LogicUnity.CrossRepo.LineagesLimitBlocks
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import Proofs.N61.PureRestartKeyCompare
import Proofs.N61.PureRestartCalibration
import Proofs.N61.PureBlockCore

/-!
# Original II-3 at the independent Buchholz ordinal and the first full order-three comparison range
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

/-- Independent answer to Lineages' original unmarked, all-row order-two question. -/
theorem ii3_two (θ : Ord) : ii3 2 (Or.inl rfl) θ ↔ θ = DotBuchholzReference.O := by
  rw [ii3_two_iff,show canonicalAnswer 2 = DotBuchholzReference.O from HeightChainUpper.answer_cut]

theorem ii3_two_Buchholz : ii3 2 (Or.inl rfl) DotBuchholzReference.O :=
  (ii3_two _).mpr rfl

theorem ii3_two_Wilken : ii3 2 (Or.inl rfl) (Wilken2021.oneInf Wilken2021.stdΩ) :=
  (ii3_two_iff _).mpr HeightChainUpper.answer.symm

theorem horizon_eq (n : ℕ) : valueHorizon n = coreBoundN n := by
  refine le_antisymm (Ordinal.iSup_le fun i => Order.succ_le_iff.mpr
    (canonicalValue_lt_coreBoundN i.property)) ?_
  exact Ordinal.iSup_le fun i => (value_lt_horizon i.property).le

theorem horizon_two : valueHorizon 2 = DotBuchholzReference.O :=
  (horizon_eq _).trans (coreBoundN_two_eq_coreBound.trans C_eq_O)

theorem two_signed_exact :
    coreDescription 2 false (sourceCore 2 false) (Set.Iio DotBuchholzReference.O)
      DotBuchholzReference.O := by
  rw [← C_eq_O]
  exact ⟨Q,hQ,signed_two,⟨OrderIso.refl _⟩⟩

/-- This is the same ordinal as the unmarked quotient. The actual images differ. -/
theorem image_proper : canonicalRange 2 ⊂ canonicalCore 2 false := by
  have E : canonicalCore 2 false = Set.Iio coreBound :=
    (sourceCore_canonical hQ).symm.trans signed_two
  rw [E,← RnCanonicalOrderTypeLaws.unmarkedMaxima_eq_canonicalRange]
  exact RnUnmarkedCore313.unmarkedMaxima_ssubset_core

theorem two_type : canonicalCoreType 2 false = DotBuchholzReference.O :=
  ((coreDescription_source_iff _ _ _ _).mp two_signed_exact).2.symm

def compare3 (p : ℕ × ℕ) : Bool := restartDirectCompare RnCarlson313.test p.1 p.2

theorem computable_compare3 : Computable compare3 :=
  computable_restartDirectCompare RnCarlson313.test_computable

theorem restart_type (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (restartLimit b) : Set Ord) ≃o
      Set.Iio (Order.succ DotBuchholzReference.O * ω)) := by
  have e : canonicalAnswer 2 = DotBuchholzReference.O := HeightChainUpper.answer_cut
  exact restart_range_order_type H A (firstStrictPair_horizon H A)
    ⟨e ▸ canonicalAnswer_iso 2⟩

/-- A total program on pairs. Either argument can be outside the range. -/
theorem compare3_spec (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    {c d : ℕ} (P : pattern 3 c) (T : pattern 3 d)
    (U : canonicalValue 3 c < restartLimit b ∨ canonicalValue 3 d < restartLimit b) :
    compare3 (c,d) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 d :=
  restartDirectCompare_spec H A (firstStrictPair_horizon H A)
    (fun _ _ p q => test_canonical p q) P T U

theorem first_full_range :
    ∃ a b, FirstStrictPair (canon (· ≤ 3) false) 3 a b ∧
      Primrec restartDirectBool ∧ Computable compare3 ∧
      (∀ c, pattern 3 c → (restartDirectBool c = true ↔ canonicalValue 3 c < restartLimit b)) ∧
      (∀ c d, pattern 3 c → pattern 3 d → (restartDirectBool c = true ∨ restartDirectBool d = true) →
        (compare3 (c,d) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 d)) ∧
      Nonempty ((canonicalRange 3 ∩ Set.Iio (restartLimit b) : Set Ord) ≃o
        Set.Iio (Order.succ DotBuchholzReference.O * ω)) := by
  have H := presents_canon (· ≤ 3) false
  obtain ⟨a,b,A⟩ := exists_firstStrictPair H
  have E := fun c (P : pattern 3 c) => restartDirectBool_value_spec H A (firstStrictPair_horizon H A) P
  exact ⟨a,b,A,primrec_restartDirectBool,computable_compare3,E,
    fun c d P T U => compare3_spec H A P T (U.imp (E c P).mp (E d T).mp),restart_type H A⟩

#print axioms ii3_two_Buchholz
#print axioms ii3_two_Wilken
#print axioms horizon_two
#print axioms two_signed_exact
#print axioms image_proper
#print axioms first_full_range

end
end LogicUnity.CrossRepo.Lineages
