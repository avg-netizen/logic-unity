import LogicUnity.CrossRepo.LineagesLong

/-!
# All finite enclosure minima and their first-row reach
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

def level (b : Ord) : ℕ → Ord
  | 0 => b
  | n+1 => restartLimit (level b n) + span b (n+1)

def rootAt (b : Ord) : ℕ → Ord
  | 0 => coreBound
  | n+1 => restartLimit (level b n)

theorem level_eq (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    rootAt b n + span b n = level b n := by
  cases n with
  | zero =>
    simp only [rootAt,span,Nat.cast_zero,add_zero,level]
    exact le_antisymm ((add_le_add_left (Order.le_succ coreBound) _).trans_eq
       (absorb_core H A).2) le_add_self
  | succ n => rfl

theorem fan_level_and_star (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    canonicalValue 3 (fanCode n) = level b n ∧
      Star R (rootAt b n) (restartWidth (level b n)) := by
  induction n with
  | zero =>
    refine ⟨le_antisymm ?_ ?_,core_star H A⟩
    · apply fan_le H
      exact ⟨coreBound,a,b,R3CoreAgreement.coreBound_lt_third_source H A.1 A.2.1,A.1,A.2.1,
        by simp [level],(core_star H A).reach _
          ((R3CoreAgreement.coreBound_lt_third_source H A.1 A.2.1).trans A.1) (Order.lt_succ b)⟩
    · obtain ⟨_,y,v,_,u,e,l,_⟩ := fan_realized H 0
      exact (A.2.2 _ _ u e).2.trans (le_self_add.trans l)
  | succ n ih =>
    have C := cycle_of_mem H (show level b n ∈ canonicalRange 3 from
      ⟨_,fan_pattern,ih.1⟩)
    have w : rootAt b n + span b (n+1) = restartWidth (level b n) := by
      rw [span_step,Order.succ_eq_add_one,← add_assoc,level_eq H A]
      exact (Order.succ_eq_add_one _).symm
    have E := C.star ih.2 w.le
    refine ⟨le_antisymm (fan_le H (E.witness H A)) ?_,E⟩
    obtain ⟨x,y,v,l,u,e,h,r⟩ := fan_realized H (n+1)
    have L := C.past (n := n) (fun _ W => ih.1.ge.trans (fan_le H W)) l u e h r
    have M := L.trans (presented_row_le H (by decide : 1 ≤ 3) r)
    exact le_of_not_gt (fun Q =>
      canonical_hardWall_N (by decide : 1 ≤ 3) H ⟨_,_,fan_pattern,rfl⟩ _ M _ Q (C.root ih.2 w.le))

theorem fan_value (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    canonicalValue 3 (fanCode n) = level b n :=
  (fan_level_and_star H A n).1

theorem level_mem (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    level b n ∈ canonicalRange 3 := ⟨_,fan_pattern,fan_value H A n⟩

theorem level_cycle (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    Cycle R (level b n) := cycle_of_mem H (level_mem H A n)

theorem level_reach (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    R 1 (rootAt b n) (level b n) := by
  have l : rootAt b n < level b n := by
    exact (lt_add_of_pos_right _ (show 0 < span b n from
      ((zero_le : 0 ≤ a).trans_lt A.1).trans_le le_self_add)).trans_eq (level_eq H A n)
  exact (fan_level_and_star H A n).2.reach _ l (Order.lt_succ _)

theorem first_level (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) :
    IsLeast (canonicalRange 3 ∩ Set.Ici (restartLimit (level b n)) : Set Ord) (level b (n+1)) := by
  refine ⟨⟨level_mem H A _,show restartLimit (level b n) ≤ level b (n+1) from le_self_add⟩,?_⟩
  rintro v ⟨p,r⟩
  exact le_of_not_gt (fun l => canonical_hardWall_N (by decide : 1 ≤ 3) H
    ⟨v,p⟩ _ r _ l (level_reach H A (n+1)))

theorem level_one (b : Ord) : level b 1 = nextPoint b := by
  rw [level,level,span,Nat.cast_one,nextPoint,restartWidth,Order.succ_eq_add_one]

#print axioms fan_value
#print axioms level_cycle
#print axioms level_reach
#print axioms first_level
#print axioms level_one

end
end LogicUnity.CrossRepo.Lineages
