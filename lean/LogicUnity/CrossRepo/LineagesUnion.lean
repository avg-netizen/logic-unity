import LogicUnity.CrossRepo.LineagesVariable
import LogicUnity.CrossRepo.LineagesBudget

/-!
# Uniform effective comparison below the supremum of the finite enclosures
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
variable {N : ℕ} {α : Type} [Primcodable α]
set_option maxHeartbeats 1500000

theorem comp_openTest : Computable openTest :=
  variable_run.comp primrec_size.to_comp Computable.id

theorem comp_runCompare : Computable₂ runCompare := by
  let T := ℕ × (ℕ × ℕ)
  have n : Computable (fun q : T => q.1) := Computable.fst
  have c : Computable (fun q : T => q.2.1) := Computable.fst.comp Computable.snd
  have d : Computable (fun q : T => q.2.2) := Computable.snd.comp Computable.snd
  have f : Computable₂ (fun q : T => levelTest q.1) :=
    (variable_level.comp (n.comp Computable.fst) Computable.snd).to₂
  have t : Computable₂ (fun q : T => levelCompare q.1) :=
    (variable_compare.comp (n.comp Computable.fst) Computable.snd).to₂
  exact (Computable.cond (variable_run.comp n d) (pre_compare f t c d)
    (variable_run.comp n c)).to₂

theorem comp_openCompare : Computable openCompare :=
  comp_runCompare.comp (Primrec.nat_max.to_comp.comp
    (primrec_size.to_comp.comp Computable.fst) (primrec_size.to_comp.comp Computable.snd)) Computable.id

theorem union_comparison (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Computable openTest ∧ Computable openCompare ∧
      (∀ c, pattern 3 c → (openTest c = true ↔ canonicalValue 3 c < openBound b)) ∧
      (∀ c i, pattern 3 c → pattern 3 i → (openTest c = true ∨ openTest i = true) →
        (openCompare (c,i) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 i)) :=
  ⟨comp_openTest,comp_openCompare,fun _ P => open_test H A P,fun _ _ P Q v =>
    open_compare H A P Q (v.imp (open_test H A P).mp (open_test H A Q).mp)⟩

#print axioms comp_openTest
#print axioms comp_openCompare
#print axioms union_comparison

end
end LogicUnity.CrossRepo.Lineages
