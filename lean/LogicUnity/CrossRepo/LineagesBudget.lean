import LogicUnity.CrossRepo.LineagesShort

/-!
# One enclosure level per vertex suffices for the whole open union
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

theorem width_lt (b : Ord) : restartWidth b < restartLimit b := by
  simpa only [Nat.cast_one,mul_one] using block_below_restart_limit b 1

theorem Cycle.glue (J : Cycle R b) (P : pattern 3 c) (u : s ≤ size c)
    (Z : SafePatternCut c s)
    (F : 0 < s → canonicalValue 3 (intervalCode 3 c 0 s) < restartLimit b)
    (G : s < size c → canonicalValue 3 (suffixCode 3 c s) < restartLimit b) :
    canonicalValue 3 c < restartLimit b := by
  rcases u.eq_or_lt with rfl|r
  · simpa only [canonicalValue_full_interval P] using F P.1
  obtain ⟨m,h⟩ := finite_block_above (G r)
  obtain ⟨n,v⟩ : ∃ n : ℕ, 0 < s →
      canonicalValue 3 (intervalCode 3 c 0 s) < restartWidth b * (n : Ord) := by
    rcases Nat.eq_zero_or_pos s with rfl|p
    · exact ⟨0,fun g => (Nat.lt_irrefl _ g).elim⟩
    obtain ⟨n,q⟩ := finite_block_above (F p)
    exact ⟨n,fun _ => q⟩
  have T := (J.benchmark P n (δ := canonicalValue 3 (suffixCode 3 c s))).mpr
    ⟨s,u,Z,v,fun _ => le_rfl⟩
  have B := T.trans_lt ((isNormal_add_right _).strictMono h)
  rw [← mul_add,← Nat.cast_add] at B
  exact B.trans (block_below_restart_limit _ _)

theorem short_closed (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (l : size c ≤ n) (v : canonicalValue 3 c ≤ level b (n+1)) :
    canonicalValue 3 c < restartLimit (level b n) := by
  have J := level_cycle H A n
  rw [level,split_at_cut H J.limit_cut P] at v
  obtain ⟨s,u,Z,F,G⟩ := v
  apply J.glue P u Z F
  intro r
  have W := short_root H A (suffixCode_pattern P r)
    (by rw [size_suffixCode];omega : size (suffixCode 3 c s) ≤ n) (G r)
  exact (firstArenaFit_iff_value_le H (suffixCode_pattern P r) _).mp W |>.trans_lt
    ((Order.lt_succ _).trans (width_lt _))

theorem short_open (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (l : size c ≤ n) (v : canonicalValue 3 c < restartLimit (level b (n+1))) :
    canonicalValue 3 c < restartLimit (level b n) := by
  have J := level_cycle H A n
  have K := level_cycle H A (n+1)
  obtain ⟨m,w⟩ := finite_block_above v
  clear v
  induction m generalizing c with
  | zero => simp at w
  | succ m ih =>
    rw [restart_successor_cut,Order.lt_succ_iff,K.benchmark P m] at w
    obtain ⟨s,u,Z,F,G⟩ := w
    refine J.glue P u Z (fun h => ?_) (fun r => ?_)
    · exact ih (intervalCode_pattern P h (by omega : 0+s ≤ size c))
        (by rw [intervalCode_size];omega) (F h)
    exact short_closed H A (suffixCode_pattern P r) (by rw [size_suffixCode];omega) (G r)

def openBound (b : Ord) : Ord := ⨆ n : ℕ, restartLimit (level b n)

theorem level_lt_run (b : Ord) (n : ℕ) : level b n < restartLimit (level b n) :=
  (Order.lt_succ _).trans (width_lt _)

theorem run_mono (b : Ord) : StrictMono (fun n => restartLimit (level b n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (show restartLimit (level b n) ≤ level b (n+1) from le_self_add).trans_lt
    (level_lt_run b (n+1))

theorem open_budget (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (l : size c ≤ n) :
    canonicalValue 3 c < openBound b ↔ canonicalValue 3 c < restartLimit (level b n) := by
  constructor
  · intro v
    obtain ⟨m,w⟩ := Ordinal.lt_iSup_iff.mp v
    induction m with
    | zero => exact w.trans_le ((run_mono b).monotone (Nat.zero_le _))
    | succ m ih =>
      rcases le_or_gt n m with h|h
      · exact ih (short_open H A P (l.trans h) w)
      exact w.trans_le ((run_mono b).monotone h)
  exact fun v => v.trans_le (Ordinal.le_iSup (fun i => restartLimit (level b i)) n)

def openTest (c : ℕ) := runTest (size c) c

def openCompare (p : ℕ × ℕ) := runCompare (max (size p.1) (size p.2)) p

theorem open_test (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) :
    openTest c = true ↔ canonicalValue 3 c < openBound b :=
  (run_test H A _ P).trans (open_budget H A P le_rfl).symm

theorem open_compare (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (Q : pattern 3 i)
    (V : canonicalValue 3 c < openBound b ∨ canonicalValue 3 i < openBound b) :
    openCompare (c,i) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 i :=
  run_compare H A _ P Q (V.imp (open_budget H A P (le_max_left _ _)).mp
    (open_budget H A Q (le_max_right _ _)).mp)

#print axioms short_closed
#print axioms short_open
#print axioms open_budget
#print axioms open_test
#print axioms open_compare

end
end LogicUnity.CrossRepo.Lineages
