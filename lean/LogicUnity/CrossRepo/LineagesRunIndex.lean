import LogicUnity.CrossRepo.LineagesScale

/-!
# Indexes of the enclosures and the precise size of the open image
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

theorem cut_iso {S : Set Ord} {θ u v : Ord} (e : S ≃o Set.Iio θ)
    (l : v ≤ θ) (p : ∀ x : S, x.val < u ↔ (e x).val < v) :
    Nonempty ((S ∩ Set.Iio u : Set Ord) ≃o Set.Iio v) := by
  let f (x : (S ∩ Set.Iio u : Set Ord)) : Set.Iio v :=
    ⟨(e ⟨x.val,x.property.1⟩).val,(p _).mp x.property.2⟩
  have M : StrictMono f := fun x y a =>
    e.strictMono (show (⟨x.val,x.property.1⟩ : S) < ⟨y.val,y.property.1⟩ from a)
  have U : Function.Surjective f := by
    intro y
    let z : Set.Iio θ := ⟨y.val,(Set.mem_Iio.mp y.property).trans_le l⟩
    have m : (e.symm z).val < u := (p _).mpr (by rw [e.apply_symm_apply]; exact y.property)
    exact ⟨⟨(e.symm z).val,(e.symm z).property,m⟩,
      Subtype.ext (congrArg (fun r : Set.Iio θ => r.val) (e.apply_symm_apply z))⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨M.injective,U⟩,fun {_ _} => M.le_iff_le⟩⟩

theorem level_cut (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ)
    (x : canonicalRange 3) :
    x.val < restartLimit (level b n) ↔ x.val < level b (n+1) :=
  ⟨fun l => l.trans_le le_self_add,fun l => lt_of_not_ge fun u =>
    l.not_ge ((first_level H A n).2 ⟨x.property,u⟩)⟩

theorem level_index (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    (canonicalAnswer_iso 3 ⟨level b (n+1),level_mem H A _⟩).val = mass n * ω := by
  let e := canonicalAnswer_iso 3
  let v : canonicalRange 3 := ⟨level b (n+1),level_mem H A _⟩
  have p (x : canonicalRange 3) :
      x.val < restartLimit (level b n) ↔ (e x).val < (e v).val :=
    (level_cut H A n x).trans (e.lt_iff_lt (x := x) (y := v)).symm
  obtain ⟨j⟩ := cut_iso e (Set.mem_Iio.mp (e v).property).le p
  obtain ⟨i⟩ := level_run_type H A n
  let g := j.symm.trans i
  exact le_antisymm (RnRootK.le_of_strictMono_Iio g g.strictMono)
    (RnRootK.le_of_strictMono_Iio g.symm g.symm.strictMono)

theorem full_run_type (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (openBound b) : Set Ord) ≃o
      Set.Iio unionMass) := by
  let e := canonicalAnswer_iso 3
  let v (n : ℕ) : canonicalRange 3 := ⟨level b (n+1),level_mem H A _⟩
  have E (n : ℕ) : mass n * ω = (e (v n)).val := (level_index H A n).symm
  rw [← unionMass_eq]
  apply cut_iso e
  · exact Ordinal.iSup_le fun i => (E i).trans_le (Set.mem_Iio.mp (e (v i)).property).le
  intro x
  rw [openBound,Ordinal.lt_iSup_iff,Ordinal.lt_iSup_iff]
  apply exists_congr
  intro i
  rw [level_cut H A i x,E i]
  exact (e.lt_iff_lt (x := x) (y := v i)).symm

theorem calibrated_run (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (restartWidth b * ω ^ ω) : Set Ord) ≃o
      Set.Iio (Order.succ DotBuchholzReference.O * ω ^ ω)) := by
  rw [← openBound_eq]
  exact full_run_type H A

#print axioms level_index
#print axioms full_run_type
#print axioms calibrated_run

end
end LogicUnity.CrossRepo.Lineages
