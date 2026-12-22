import LogicUnity.CrossRepo.LineagesLevelFit
import LogicUnity.CrossRepo.LineagesMeasure

/-!
# Effective comparison through every finite enclosure and its full run of copies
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

theorem computable_cut {f g : ℕ → Bool} (F : Computable f) (G : Computable g) :
    Computable (cutBool f g) := by
  unfold cutBool
  apply computable_existsB (Primrec.succ.comp primrec_size).to_comp
  have l : Primrec (fun z : ℕ × ℕ => intervalCode 3 z.1 0 z.2) :=
    (primrec_intervalCode 3).comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp primrec_safeCutBool.to_comp
      (Primrec.or.to_comp.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to_comp
        (F.comp l.to_comp)))
    (Primrec.or.to_comp.comp (Primrec.beq.comp Primrec.snd (primrec_size.comp Primrec.fst)).to_comp
      (G.comp (primrec_suffixCode 3).to_comp))).to₂

theorem computable_level (n : ℕ) : Computable (levelTest n) := by
  induction n with
  | zero => exact primrec_firstArenaBool.to_comp
  | succ n ih =>
    exact computable_cut (computable_restartBelowLimit ih)
      (addRoot_primrec (span_primrec _)).to_comp

def levelCompare : ℕ → (ℕ × ℕ) → Bool
  | 0 => compare3
  | n+1 => fun p =>
    bif restartBelowLimit (levelTest n) p.2 then
      cycleCompare (levelTest n) (levelCompare n) p.1 p.2
    else levelTest (n+1) p.1

theorem computable_compare (n : ℕ) : Computable (levelCompare n) := by
  induction n with
  | zero => exact computable_compare3
  | succ n ih =>
    exact Computable.cond ((computable_restartBelowLimit (computable_level n)).comp Computable.snd)
      (computable_cycleCompare (computable_level n) ih)
      ((computable_level (n+1)).comp Computable.fst)

theorem level_read (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    Reads (restartWidth (level b n)) (levelCompare n) := by
  induction n with
  | zero =>
    intro c i P Q l
    have u : restartWidth b < restartLimit b := by
      simpa only [Nat.cast_one,mul_one] using block_below_restart_limit b 1
    exact compare3_spec H A P Q (Or.inr (l.trans u))
  | succ n ih =>
    intro c i P Q l
    have J := level_cycle H A n
    have B := level_fit H A n
    have W := J.recognizes B Q
    simp only [levelCompare]
    by_cases v : canonicalValue 3 i < restartLimit (level b n)
    · rw [W.mpr v]
      exact J.read B ih c i P Q v
    have e : canonicalValue 3 i = level b (n+1) :=
      le_antisymm (Order.lt_succ_iff.mp l)
        ((first_level H A n).2 ⟨⟨i,Q,rfl⟩,le_of_not_gt v⟩)
    have f := Bool.eq_false_iff.mpr (mt W.mp v)
    rw [f,e]
    exact (level_fit H A (n+1) c P).trans (firstArenaFit_iff_value_le H P _)

def runTest (n : ℕ) := restartBelowLimit (levelTest n)

def runCompare (n : ℕ) (p : ℕ × ℕ) : Bool :=
  bif runTest n p.2 then cycleCompare (levelTest n) (levelCompare n) p.1 p.2
  else runTest n p.1

theorem computable_run (n : ℕ) : Computable (runTest n) ∧ Computable (runCompare n) := by
  have T := computable_restartBelowLimit (computable_level n)
  exact ⟨T,Computable.cond (T.comp Computable.snd)
    (computable_cycleCompare (computable_level n) (computable_compare n)) (T.comp Computable.fst)⟩

theorem run_test (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ)
    (P : pattern 3 c) :
    runTest n c = true ↔ canonicalValue 3 c < restartLimit (level b n) :=
  (level_cycle H A n).recognizes (level_fit H A n) P

theorem run_compare (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ)
    (P : pattern 3 c) (Q : pattern 3 i)
    (V : canonicalValue 3 c < restartLimit (level b n) ∨
      canonicalValue 3 i < restartLimit (level b n)) :
    runCompare n (c,i) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 i := by
  simp only [runCompare]
  by_cases l : canonicalValue 3 i < restartLimit (level b n)
  · rw [(run_test H A n Q).mpr l]
    exact (level_cycle H A n).read (level_fit H A n) (level_read H A n) c i P Q l
  have u := V.resolve_right l
  rw [Bool.eq_false_iff.mpr (mt (run_test H A n Q).mp l)]
  exact iff_of_true ((run_test H A n P).mpr u) (u.le.trans (le_of_not_gt l))

#print axioms computable_run
#print axioms level_read
#print axioms run_test
#print axioms run_compare

end
end LogicUnity.CrossRepo.Lineages
