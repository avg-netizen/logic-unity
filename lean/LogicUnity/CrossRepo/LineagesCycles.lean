import LogicUnity.CrossRepo.LineagesSplit

/-!
# A size bound for repetitions at any attained hard wall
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

structure Cycle (R : Rows) (b : Ord) : Prop where
  H : presents (· ≤ 3) false R
  cut : Cut R (restartWidth b)

theorem cycle_of_mem (H : presents (· ≤ 3) false R) (v : b ∈ canonicalRange 3) :
    Cycle R b :=
  ⟨H,fun _ s => canonical_hardWall_N (by decide : 1 ≤ 3) H ⟨_,v⟩ _
    (Order.lt_succ_iff.mp s) _ (Order.lt_succ b)⟩

namespace Cycle

variable (T : Cycle R b)
include T

theorem shift (n : ℕ) :
    ∀ k ≤ 3, ∀ x y, tailRows R (restartWidth b * (n : Ord)) k x y ↔ R k x y := by
  induction n with
  | zero => simp [tailRows]
  | succ n ih =>
    intro k u x y
    unfold tailRows
    rw [successor_scale_mul,add_assoc,add_assoc]
    exact (shift_cut T.H T.cut k u _ _).trans (ih k u _ _)

theorem blocked (n : ℕ) : Cut R (restartWidth b * (n : Ord)) := by
  induction n with
  | zero => intro x l; simp at l
  | succ n ih =>
    rw [successor_scale_mul]
    intro x l h
    by_cases s : x < restartWidth b
    · exact T.cut x s (rowOne_between T.H (by decide) s.le le_self_add h)
    have e := Ordinal.add_sub_cancel_of_le (le_of_not_gt s)
    have j := (add_lt_add_iff_left (restartWidth b)).mp (show
      restartWidth b + (x - restartWidth b) < _ from e.trans_lt l)
    rw [← e] at h
    exact ih _ j ((shift_cut T.H T.cut 1 (by decide) _ _).mp h)

theorem benchmark (P : pattern 3 c) (n : ℕ) {δ : Ord} :
    canonicalValue 3 c ≤ restartWidth b*(n : Ord)+δ ↔
      ∃ s ≤ size c, SafePatternCut c s ∧
        (0 < s → canonicalValue 3 (intervalCode 3 c 0 s) < restartWidth b*(n : Ord)) ∧
        (s < size c → canonicalValue 3 (suffixCode 3 c s) ≤ δ) :=
  split_shift T.H (T.blocked n) (T.shift n) P δ

/-- Empty blocks can be omitted. Peel the last block and use the same cut on
the shortened packing, with the prefix using at most one block per vertex. -/
theorem compress (n : ℕ) (P : pattern 3 c)
    (l : canonicalValue 3 c < restartWidth b*(n : Ord)) :
    canonicalValue 3 c < restartWidth b*(size c : Ord) := by
  induction n generalizing c with
  | zero => simp at l
  | succ n ih =>
    rw [restart_successor_cut,Order.lt_succ_iff,T.benchmark P n] at l
    obtain ⟨s,u,Z,F,G⟩ := l
    rcases u.eq_or_lt with rfl|r
    · have y := F P.1
      rw [canonicalValue_full_interval P] at y
      exact ih P y
    have E : canonicalValue 3 c < restartWidth b*((s+1 : ℕ) : Ord) := by
      rw [restart_successor_cut,Order.lt_succ_iff,T.benchmark P s]
      refine ⟨s,u,Z,fun h => ?_,G⟩
      have W := ih (intervalCode_pattern P h (by omega : 0+s ≤ size c)) (F h)
      rwa [intervalCode_size] at W
    exact E.trans_le (mul_le_mul_right (Nat.cast_le.mpr (Nat.succ_le_of_lt r)) _)

theorem budget (P : pattern 3 c) :
    canonicalValue 3 c < restartLimit b ↔ canonicalValue 3 c < restartWidth b*(size c : Ord) := by
  refine ⟨fun v => ?_,fun v => v.trans (block_below_restart_limit b _)⟩
  obtain ⟨n,l⟩ := finite_block_above v
  exact T.compress n P l

theorem location (P : pattern 3 c) (v : canonicalValue 3 c < restartLimit b) :
    ∃ n < size c, ∃ s < size c,
      canonicalValue 3 c = restartWidth b*(n : Ord) + canonicalValue 3 (suffixCode 3 c s) ∧
      canonicalValue 3 (suffixCode 3 c s) ≤ b := by
  obtain ⟨n,y,l,e⟩ := finite_block_contains v
  have p : n < size c := by
    by_contra! r
    exact ((T.budget P).mp v).not_ge ((mul_le_mul_right (Nat.cast_le.mpr r) _).trans
      ((show restartWidth b*(n : Ord) ≤ _ from le_self_add).trans_eq e.symm))
  obtain ⟨s,u,Z,F,G⟩ := (T.benchmark P n).mp e.le
  rcases u.eq_or_lt with rfl|r
  · have w := F P.1
    rw [canonicalValue_full_interval P,e] at w
    exact (w.not_ge le_self_add).elim
  exact ⟨n,p,s,r,le_antisymm ((T.benchmark P n).mpr ⟨s,u,Z,F,fun _ => le_rfl⟩)
    (((isNormal_add_right _).monotone (G r)).trans_eq e.symm),
    (G r).trans (Order.lt_succ_iff.mp l)⟩

end Cycle

#print axioms cycle_of_mem
#print axioms Cycle.benchmark
#print axioms Cycle.compress
#print axioms Cycle.budget
#print axioms Cycle.location

end
end LogicUnity.CrossRepo.Lineages
