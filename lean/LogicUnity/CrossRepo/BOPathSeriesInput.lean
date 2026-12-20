import LogicUnity.CrossRepo.BOPathSeriesTranslate

/-!
# The exact input order for one cut step

The first component of a selected address gives an effective tower
bound for the position of that address.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open Above (tape power)
open Alexander313.Carlson (coreBound)

def inputs := translated BOLiteralRankAlternatives.gainBody

theorem domain : Chain inputs (fun n => coreBound + power n) :=
  translated_chain Above.seed

abbrev prior := precedes inputs

instance admissible : IsWellOrder ℕ prior := domain.well

theorem prior_pr : PrimrecRel prior := domain.precedes_pr

theorem input_type : Ordinal.type prior = cutoff :=
  domain.exact_type.trans cutoff_sup

noncomputable abbrev startPos (i : ℕ) := Ordinal.typein prior i

theorem starts_iff : (∃ i, startPos i = a) ↔ a < cutoff := by
  rw [← cutoff_sup]
  simp only [startPos,domain.exact_pos]
  exact ⟨by rintro ⟨i,rfl⟩; exact domain.val_lt i,domain.onto⟩

def stage (n : ℕ) := (select inputs n).unpair.1

theorem stage_pr : Primrec stage := fst.comp (Primrec.unpair.comp domain.select_pr)

theorem stage_bound (n : ℕ) : startPos n ≤ coreBound + power (stage n) := by
  rw [startPos,domain.exact_pos]
  exact domain.bound (domain.rep n).1

theorem position_range : (∃ i, startPos i = a) ↔ ∃ j, height j = (ω : O)^a :=
  starts_iff.trans represented.symm


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.prior_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.input_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.starts_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.stage_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.stage_bound
#print axioms LogicUnity.CrossRepo.BOPath.Series.position_range
