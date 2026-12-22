import LogicUnity.CrossRepo.LineagesImage
import LogicUnity.CrossRepo.RnRootKExact

/-!
# Order-three signed decomposition at every higher finite order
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

abbrev S₃ := canon (· ≤ 3) false
theorem h₃ : presents (· ≤ 3) false S₃ := presents_canon _ _

theorem below_three (H : presents (· ≤ n) false R) (p : 3 ≤ n)
    (A : FirstStrictPair S₃ 3 a b) (l : x < restartLimit b) :
    x ∈ sourceCore n false R ↔ x ∈ sourceCore 3 false S₃ := by
  have s : x ∈ Set.Iio (coreBoundN 3) := l.trans (restart_below h₃ A)
  have E := Set.ext_iff.mp (signed_stability (by decide : 1 ≤ 3) H p) x
  exact ⟨fun u => (E.mp ⟨u,s⟩).1,fun u => (E.mpr ⟨u,s⟩).1⟩

theorem restart_core_iff (H : presents (· ≤ n) false R) (p : 3 ≤ n)
    (A : FirstStrictPair S₃ 3 a b) :
    (x ∈ sourceCore n false R ∧ x < restartLimit b) ↔
      ∃ (k : ℕ) (y : Ord), y ≤ b ∧ (y < coreBound ∨ y ∈ AnchoredCore₂ Q a b) ∧
        x = restartWidth b * (k : Ord) + y := by
  have B (y : Ord) (l : y ≤ b) :
      y ∈ sourceCore 3 false S₃ ↔ y < coreBound ∨ y ∈ AnchoredCore₂ Q a b := by
    have e := Set.ext_iff.mp (three_relative h₃ A) y
    exact ⟨fun u => e.mp ⟨u,l⟩,fun u => (e.mpr u).1⟩
  constructor
  · rintro ⟨v,l⟩
    obtain ⟨k,y,t,u,e⟩ := (restart_limit_core_exact h₃ A).mp ⟨(below_three H p A l).mp v,l⟩
    have r := Order.lt_succ_iff.mp (show y < Order.succ b from t)
    exact ⟨k,y,r,(B y r).mp u,e⟩
  · rintro ⟨k,y,t,u,e⟩
    have T := (restart_limit_core_exact h₃ A).mpr ⟨k,y,Order.lt_succ_iff.mpr t,(B y t).mpr u,e⟩
    exact ⟨(below_three H p A T.2).mpr T.1,T.2⟩

theorem horizon_width (A : FirstStrictPair S₃ 3 a b) : horizon < restartWidth b :=
  (coreBound_mul_omega_pow_omega_sq_lt_third_source h₃ A.1 A.2.1).trans
    (A.1.trans (Order.lt_succ b))

theorem repeated_signed (H : presents (· ≤ n) false R) (p : 3 ≤ n)
    (A : FirstStrictPair S₃ 3 a b) :
    RepeatedValues (restartWidth b) (Set.Iio horizon) ⊆
      (sourceCore n false R ∩ Set.Iio (restartLimit b)) := by
  rintro x ⟨k,y,l,e⟩
  have r := (Set.mem_Iio.mp l).trans (horizon_width A)
  have T := (restart_limit_core_exact h₃ A).mpr ⟨k,y,r,horizon_subset h₃ l,e⟩
  exact ⟨(below_three H p A T.2).mpr T.1,T.2⟩

theorem signed_all (H : presents (· ≤ n) false R) (p : 3 ≤ n) :
    Set.Iio horizon ⊆ sourceCore n false R := by
  obtain ⟨a,b,A⟩ := exists_firstStrictPair h₃
  intro x l
  exact (repeated_signed H p A (show x ∈ RepeatedValues (restartWidth b) (Set.Iio horizon)
    from ⟨0,x,l,by simp⟩)).1

theorem type_gt {S U : Set Ord} {θ : Ord} (e : S ≃o Set.Iio θ)
    (i : Set.Iio d ≃o U) (inc : U ⊆ S) (v : S) (bound : ∀ x ∈ U, x < v.val) :
    d < θ := by
  let f (x : Set.Iio d) : S := ⟨(i x).val,inc (i x).property⟩
  let g (x : Set.Iio d) : Set.Iio (e v).val :=
    ⟨(e (f x)).val,e.strictMono (show f x < v from bound _ (i x).property)⟩
  have h : StrictMono g := fun x y l => e.strictMono (show f x < f y from i.strictMono l)
  exact (RnRootK.le_of_strictMono_Iio g h).trans_lt (e v).property

theorem beyond_unmarked (p : 3 ≤ n) :
    Order.succ DotBuchholzReference.O * ω < canonicalAnswer n := by
  obtain ⟨a,b,A⟩ := exists_firstStrictPair h₃
  obtain ⟨i⟩ := restart_type h₃ A
  have inc := canonicalRange_subset_of_le (by decide : 1 ≤ 3) p
  exact type_gt (canonicalAnswer_iso n) i.symm (fun _ u => inc u.1)
    ⟨_,inc ⟨tripleCode,triple_pattern,rfl⟩⟩ (fun _ u =>
      (Set.mem_Iio.mp u.2).trans (triple_beyond h₃ A))

theorem beyond_signed (p : 3 ≤ n) : horizon * ω < canonicalCoreType n false := by
  obtain ⟨a,b,A⟩ := exists_firstStrictPair h₃
  have h : 0 < horizon := (T2_pos 0 0).trans (T2_lt_omega_pow_omega_sq _ _)
  let i := (OrderIso.setCongr _ _ (repeated_Iio_eq h).symm).trans <|
    (repeatedValuesIso h (Set.Iio horizon) (fun _ t => t)).symm.trans <|
      repeatedValuesIso (h.trans (horizon_width A)) _ (Set.Iio_subset_Iio
        (horizon_width A).le)
  obtain ⟨e⟩ := canonicalCore_orderIso n false
  have I := repeated_signed (presents_canon _ _) p A
  exact type_gt e i (fun _ u => (I u).1)
    ⟨_,signed_of_value (by decide : 1 ≤ 3) p (presents_canon _ _)
      ⟨tripleCode,triple_pattern,rfl⟩⟩
    (fun _ u => (Set.mem_Iio.mp (I u).2).trans (triple_beyond h₃ A))

#print axioms restart_core_iff
#print axioms repeated_signed
#print axioms signed_all
#print axioms beyond_unmarked
#print axioms beyond_signed

end
end LogicUnity.CrossRepo.Lineages
