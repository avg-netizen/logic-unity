import LogicUnity.CrossRepo.LineagesRootFit

/-!
# An exact primitive recursive test for the new four-point value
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

def lightBool (c : ℕ) : Bool :=
  forallB (size c) (fun j => (j == 0) || !rawRowBit c 2 0 j)

theorem light_spec : lightBool c = true ↔ Light c := by
  simp only [lightBool,forallB_spec,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · intro h j b p
    exact (h j b).resolve_left p.ne'
  intro h j b
  exact (Nat.eq_zero_or_pos j).imp id (h j b)

theorem light_primrec : Primrec lightBool := by
  apply primrec_forallB primrec_size
  exact (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))
    (Primrec.not.comp (primrec_rawRowBit.comp (Primrec.fst.pair
      ((Primrec.const 2).pair ((Primrec.const 0).pair Primrec.snd)))))).to₂

def rootBool (c : ℕ) : Bool := widthBool c ||
  (lightBool c && ((size c == 1) || widthBool (suffixCode 3 c 1)))

theorem root_primrec : Primrec rootBool :=
  Primrec.or.comp width_primrec (Primrec.and.comp light_primrec
    (Primrec.or.comp (Primrec.beq.comp primrec_size (Primrec.const 1))
      (width_primrec.comp ((primrec_suffixCode 3).comp Primrec.id (Primrec.const 1)))))

theorem root_fit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    FirstFitSpec (tailRows R (restartLimit b)) (restartWidth b) rootBool := by
  intro c P
  simp only [rootBool,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,light_spec,
    root_iff H A P,width_fit H A _ P]
  apply or_congr_right
  apply and_congr_right
  intro _
  rcases (show 1 ≤ size c from P.1).eq_or_lt with e|e
  · exact iff_of_true (Or.inl e.symm) ⟨_,emptyCodeCover (by rw [size_suffixCode,e.symm]),
      fun _ => zero_le⟩
  exact (or_iff_right e.ne').trans (width_fit H A _ (suffixCode_pattern P e))

def nextBool := cutBool restartDirectBool rootBool

theorem next_primrec : Primrec nextBool := primrec_cutBool primrec_restartDirectBool root_primrec

theorem next_spec (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (P : pattern 3 c) :
    nextBool c = true ↔ canonicalValue 3 c ≤ nextPoint b :=
  cut_spec H (fun _ l => no_positive_cross_restart_limit H A l le_rfl Nat.one_pos (by decide))
    (fun _ p => restartDirectBool_value_spec H A (firstStrictPair_horizon H A) p) (root_fit H A) P

theorem next_fit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    FirstFitSpec R (nextPoint b) nextBool :=
  fun _ P => (next_spec H A P).trans (firstArenaFit_iff_value_le H P _).symm

theorem new_value_spec (P : pattern 3 c) :
    (nextBool c && !restartDirectBool c) = true ↔
      canonicalValue 3 c = canonicalValue 3 enclosed := by
  obtain ⟨a,b,A⟩ := exists_firstStrictPair h₃
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,next_spec h₃ A P,
    restartDirectBool_value_spec h₃ A (firstStrictPair_horizon h₃ A) P,not_lt,enclosed_value h₃ A]
  exact ⟨fun h => le_antisymm h.1 (no_value_before_next h₃ A h.2 ⟨_,P,rfl⟩),
    fun h => ⟨h.le,(show restartLimit b ≤ nextPoint b from le_self_add).trans h.ge⟩⟩

#print axioms next_primrec
#print axioms next_spec
#print axioms new_value_spec

end
end LogicUnity.CrossRepo.Lineages
