import LogicUnity.CrossRepo.BOPathPositionBounds
import LogicUnity.CrossRepo.BOPathSeriesTiers

/-!
# The moving position gives a nested chain with cut bounds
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
open Above.Product RawTransientClosure
open Alexander313.Carlson (coreBound)
open Ordinal
variable {U V : Pat} {T : ℕ → Pat} {F : O → O}
open CarlsonRankedBetaCalculus

def alongAxis (U : Pat) (T : ℕ → Pat) := repeatTape U (movePosition T (slot U))
noncomputable def axisStage (F : O → O) (x : O) (n : ℕ) :=
  (Decreasing.ascend (firstLevel F))^[n] x

theorem axis_chain (s : Jumps T F) (h : Block U x) (e : (ω:O)^x=x) (l : 0<U.length) :
    Chain (alongAxis U T) (axisStage F x) :=
  repeat_chain (s.toSegment.movePosition.pos (slot_gt l)) (s.axis_copies h e l)

theorem axis_next (F : O → O) (x : O) (n : ℕ) : axisStage F x (n+1)=
    nextOf (firstLevel F (axisStage F x n)) (axisStage F x n) :=
  Function.iterate_succ_apply' ..

theorem axis_strict (v : Order.IsNormal F) (e : EpsilonRange F) (x : O) :
    StrictMono (axisStage F x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [axis_next]
  exact (next_spec (level_normal v e _ _) _).1.1

theorem axis_sup (v : Order.IsNormal F) (e : EpsilonRange F) (x : O) :
    (⨆ n,axisStage F x n)=nextOf (largeOn F) x :=
  (dyadic_subseq (axis_strict v e x).monotone).symm.trans
    ((by_position v e).ascend_sup (fun _=>e.atLevel v _ _) _)

theorem axis_stages (v : Order.IsNormal F) (e : EpsilonRange F) (x : O) :
    ClosedStages (axisStage F x) := by
  intro n a b p q
  have s := axis_strict v e x
  let c := axisStage F x (n+1)
  have r : a<c := p.trans_lt (s (Nat.lt_succ_self _))
  have w : axisStage F x (n+2) ∈ Set.range (veblen c) := by
    apply dominates v e c
    have f : axisStage F x (n+2) ∈ Set.range (firstLevel F c) := by
      rw [axis_next]
      exact (next_spec (level_normal v e _ _) _).1.2
    rw [←TransfiniteVeblenCodeFinite.sec_zero_eq v (e.pos 0)]
    exact ⟨_,prior_fixed v e (zero_le.trans_lt r) f (s (Nat.lt_succ_self (n+1)))⟩
  exact ((isNormal_veblen a).monotone q).trans_eq
    ((mem_range_veblen (zero_le.trans_lt r).ne').mp w a r)

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_next
#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_strict
#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_sup
#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_stages
