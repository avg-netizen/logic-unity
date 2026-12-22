import LogicUnity.CrossRepo.LineagesCycles
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence

/-!
# Order-type multiplication for repetitions of any attained closed segment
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

def segment (p : Ord) : Set Ord := canonicalRange 3 ∩ Set.Iic p

theorem copies_mem (V : b ∈ canonicalRange 3) (n : ℕ) (W : x ∈ canonicalRange 3) :
    restartWidth b*(n : Ord)+x ∈ canonicalRange 3 := by
  induction n with
  | zero => simpa using W
  | succ n ih =>
    rw [successor_scale_mul,add_assoc]
    have D : restartWidth b ∈ canonicalRange 3 := by
      rw [restartWidth,Order.succ_eq_add_one]
      exact add_one_mem_canonicalRangeN V
    exact RnGeneralCarlsonRecurrence.canonicalRange_add_closed (by decide) D ih

theorem range_repeat (V : b ∈ canonicalRange 3) :
    (canonicalRange 3 ∩ Set.Iio (restartLimit b) : Set Ord) =
      RepeatedValues (restartWidth b) (segment b) := by
  ext x
  constructor
  · rintro ⟨⟨c,P,rfl⟩,l⟩
    obtain ⟨n,_,s,r,e,z⟩ := (cycle_of_mem h₃ V).location P l
    exact ⟨n,_,⟨⟨_,suffixCode_pattern P r,rfl⟩,z⟩,e⟩
  · rintro ⟨n,y,⟨r,t⟩,rfl⟩
    exact ⟨copies_mem V n r,(((isNormal_add_right _).strictMono
      (Order.lt_succ_iff.mpr (show y ≤ b from t))).trans_eq (block_end _ _)).trans
        (block_below_restart_limit b (n+1))⟩

theorem scale_range (V : b ∈ canonicalRange 3) (p : 0 < d)
    (E : Nonempty (segment b ≃o Set.Iio d)) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (restartLimit b) : Set Ord) ≃o Set.Iio (d*ω)) := by
  obtain ⟨e⟩ := E
  have l : 0 < restartWidth b := (zero_le : 0 ≤ b).trans_lt (Order.lt_succ _)
  have h : segment b ⊆ Set.Iio (restartWidth b) := fun _ v =>
    Order.lt_succ_iff.mpr (Set.mem_Iic.mp v.2)
  exact ⟨(OrderIso.setCongr _ _ (range_repeat V)).trans <|
    (repeatedValuesIso l _ h).symm.trans <|
    (Prod.Lex.prodLexCongr (OrderIso.refl ℕ) e).trans <|
    (repeatedValuesIso p _ (fun _ h => h)).trans <| OrderIso.setCongr _ _ (repeated_Iio_eq p)⟩

#print axioms copies_mem
#print axioms range_repeat
#print axioms scale_range

end
end LogicUnity.CrossRepo.Lineages
