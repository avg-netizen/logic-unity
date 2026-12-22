import LogicUnity.CrossRepo.LineagesTower
import LogicUnity.CrossRepo.LineagesCopies

/-!
# Exact order types of all initial runs of enclosures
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

def mass : ℕ → Ord
  | 0 => Order.succ DotBuchholzReference.O
  | n+1 => Order.succ (mass n * ω)

theorem mass_pos (n : ℕ) : 0 < mass n := by
  cases n <;> rw [mass] <;> exact zero_le.trans_lt (Order.lt_succ _)

theorem level_type (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    Nonempty (segment (level b n) ≃o Set.Iio (mass n)) := by
  induction n with
  | zero =>
    have e : segment b = {y | y ∈ canonicalRange 2 ∨ y = b} := by
      ext x
      constructor
      · rintro ⟨⟨c,P,rfl⟩,l⟩
        have f := (firstArenaFit_iff_value_le H P b).mpr l
        have w := firstArenaFit_value H A P f
        by_cases g : noStrictTop 3 c
        · refine Or.inl ⟨c,?_,(w.1 g).symm⟩
          exact ⟨P.1,fun k h => P.2 k (by omega)⟩
        exact Or.inr (w.2 g)
      · rintro (v|rfl)
        · exact ⟨canonicalRange_subset_of_le (by decide : 1 ≤ 2) (by decide) v,
            by obtain ⟨c,P,rfl⟩ := v
               exact ((value_lt_horizon P).trans_le (firstStrictPair_horizon H A)).le⟩
        exact ⟨level_mem H A 0,Set.mem_Iic.mpr le_rfl⟩
    have U : canonicalRange 2 ⊆ Set.Iio b := by
      rintro _ ⟨c,P,rfl⟩
      exact (value_lt_horizon P).trans_le (firstStrictPair_horizon H A)
    have g : canonicalAnswer 2 = DotBuchholzReference.O := HeightChainUpper.answer_cut
    rw [level,mass,← g]
    exact ⟨(OrderIso.setCongr _ _ e).trans (appendedTopOrderIso U (canonicalAnswer_iso 2))⟩
  | succ n ih =>
    let S := canonicalRange 3 ∩ Set.Iio (restartLimit (level b n))
    have U : S ⊆ Set.Iio (level b (n+1)) :=
      fun _ v => (Set.mem_Iio.mp v.2).trans_le le_self_add
    have e : segment (level b (n+1)) = {y | y ∈ S ∨ y = level b (n+1)} := by
      ext x
      constructor
      · rintro ⟨v,l⟩
        rcases lt_or_ge x (restartLimit (level b n)) with r|r
        · exact Or.inl ⟨v,r⟩
        exact Or.inr (le_antisymm l ((first_level H A n).2 ⟨v,r⟩))
      · rintro (v|rfl)
        · exact ⟨v.1,(Set.mem_Iio.mp (U v)).le⟩
        exact ⟨level_mem H A _,Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨j⟩ := scale_range (level_mem H A n) (mass_pos n) ih
    rw [mass]
    exact ⟨(OrderIso.setCongr _ _ e).trans (appendedTopOrderIso U j)⟩

theorem level_run_type (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (restartLimit (level b n)) : Set Ord) ≃o
      Set.Iio (mass n * ω)) :=
  scale_range (level_mem H A n) (mass_pos n) (level_type H A n)

#print axioms level_type
#print axioms level_run_type

end
end LogicUnity.CrossRepo.Lineages
