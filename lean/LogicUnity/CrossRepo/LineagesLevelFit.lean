import LogicUnity.CrossRepo.LineagesTower
import LogicUnity.CrossRepo.LineagesNextTest
import LogicUnity.CrossRepo.LineagesRead

/-!
# Exact recognition at every finite enclosure level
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

def spanTest : ℕ → ℕ → Bool
  | 0 => firstArenaBool
  | n+1 => cutBool (spanTest n) (fun c => size c == 1)

theorem span_primrec (n : ℕ) : Primrec (spanTest n) := by
  induction n with
  | zero => exact primrec_firstArenaBool
  | succ n ih => exact primrec_cutBool ih (Primrec.beq.comp primrec_size (Primrec.const 1))

theorem span_mem (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    span b n ∈ canonicalRange 3 := by
  induction n with
  | zero => simpa [span,level] using level_mem H A 0
  | succ n ih =>
    rw [span_step,Order.succ_eq_add_one]
    exact add_one_mem_canonicalRangeN ih

theorem span_fit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    FirstFitSpec R (span b n) (spanTest n) := by
  induction n with
  | zero =>
    intro c P
    simpa only [span,Nat.cast_zero,add_zero,spanTest] using
      firstArenaBool_spec H A (firstStrictPair_horizon H A) P
  | succ n ih =>
    intro c P
    have B := (cycle_of_mem H (span_mem H A n)).cut
    have F (c) (P : pattern 3 c) : spanTest n c = true ↔
        canonicalValue 3 c < restartWidth (span b n) :=
      (ih _ P).trans ((firstArenaFit_iff_value_le H P _).trans Order.lt_succ_iff.symm)
    rw [spanTest,cut_spec H B F (zero_fit H _) P,add_zero,span_step,
      firstArenaFit_iff_value_le H P]

def addRoot (f : ℕ → Bool) (c : ℕ) : Bool :=
  f c || (lightBool c && ((size c == 1) || f (suffixCode 3 c 1)))

theorem addRoot_primrec {f : ℕ → Bool} (p : Primrec f) : Primrec (addRoot f) :=
  Primrec.or.comp p (Primrec.and.comp light_primrec
    (Primrec.or.comp (Primrec.beq.comp primrec_size (Primrec.const 1))
      (p.comp ((primrec_suffixCode 3).comp Primrec.id (Primrec.const 1)))))

theorem addRoot_fit {f : ℕ → Bool} (D : Rooted R L d) (B : FirstFitSpec R d f) :
    FirstFitSpec (tailRows R L) d (addRoot f) := by
  intro c P
  simp only [addRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,light_spec,
    rooted_iff D P,B _ P]
  apply or_congr_right
  apply and_congr_right
  intro _
  rcases (show 1 ≤ size c from P.1).eq_or_lt with e|e
  · exact iff_of_true (Or.inl e.symm) ⟨_,emptyCodeCover (by rw [size_suffixCode,e.symm]),
      fun _ => zero_le⟩
  exact (or_iff_right e.ne').trans (B _ (suffixCode_pattern P e))

theorem level_rooted (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    Rooted R (restartLimit (level b n)) (span b (n+1)) := by
  refine ⟨H,?_,level_reach H A (n+1),fun _ l => (level_cycle H A n).limit_stop l,?_⟩
  · rw [span,← add_assoc,absorb_one H A]
  exact Star.through ((fan_level_and_star H A (n+1)).2) H A

def levelTest : ℕ → ℕ → Bool
  | 0 => firstArenaBool
  | n+1 => cutBool (restartBelowLimit (levelTest n)) (addRoot (spanTest (n+1)))

theorem level_fit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    FirstFitSpec R (level b n) (levelTest n) := by
  induction n with
  | zero => exact fun _ P => firstArenaBool_spec H A (firstStrictPair_horizon H A) P
  | succ n ih =>
    have J := level_cycle H A n
    intro c P
    rw [levelTest,cut_spec H J.limit_cut (fun _ p => J.recognizes ih p)
      (addRoot_fit (level_rooted H A n) (span_fit H A _)) P,firstArenaFit_iff_value_le H P]
    rfl

#print axioms span_fit
#print axioms addRoot_fit
#print axioms level_rooted
#print axioms level_fit

end
end LogicUnity.CrossRepo.Lineages
