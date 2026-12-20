import LogicUnity.CrossRepo.BOPathIndexMove

/-!
# Dyadic repetition reaches the next fixed point of the diagonal
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)


noncomputable def line (F : O → O) (x : O) := veblenWith F x 0

theorem EpsilonRange.line (e : EpsilonRange F) (v : IsNormal F) : EpsilonRange (Product.line F) :=
  fun x=> e.level v x 0

theorem line_normal (v : IsNormal F) (e : EpsilonRange F) : IsNormal (line F) :=
  isNormal_veblenWith_zero v (e.pos 0)

theorem line_range (v : IsNormal F) (x : O) : line F x ∈ Set.range F :=
  veblenWith_mem_range v

theorem step_range (v : IsNormal F) (x : O) : diagonalStep F x ∈ Set.range F := by
  rw [diagonalStep]
  split <;>exact veblenWith_mem_range v

theorem step_ge (v : IsNormal F) (x : O) : line F x ≤ diagonalStep F x := by
  rw [diagonalStep,line]
  split
  · exact (isNormal_veblenWith v _).monotone zero_le
  exact le_rfl

theorem step_under (v : IsNormal F) (e : EpsilonRange F) (p : x<y) (q : line F y=y) :
    diagonalStep F x < y := by
  have r := veblenWith_veblenWith_of_lt v p 0
  unfold line at q
  rw [q] at r
  have l : 1 < y := one_lt_omega0.trans_le (epsilon_ge (by
    simpa only [q] using e.level v y 0))
  rw [diagonalStep]
  split
  · exact ((isNormal_veblenWith v _).strictMono l).trans_eq r
  exact ((isNormal_veblenWith v _).strictMono (zero_lt_one.trans l)).trans_eq r

noncomputable def orbit (F : O → O) (x : O) (n : ℕ) := (diagonalStep F)^[n] x

theorem orbit_next (F : O → O) (x : O) (n : ℕ) :
    orbit F x (n+1) = diagonalStep F (orbit F x n) := Function.iterate_succ_apply' ..

theorem orbit_strict (v : IsNormal F) (e : EpsilonRange F) (x : O) : StrictMono (orbit F x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [orbit_next]
  exact diagonal_lt v e _

theorem orbit_deriv (v : IsNormal F) (e : EpsilonRange F) (x : O) :
    (⨆ m : ℕ,orbit F (deriv (line F) x) (2^(m+1)))=deriv (line F) (x+1) := by
  have h := line_normal v e
  rw [dyadic_subseq (orbit_strict v e _).monotone]
  have small (n : ℕ) : orbit F (deriv (line F) x) n < deriv (line F) (x+1) := by
    induction n with
    | zero => exact (isNormal_deriv _).strictMono (lt_add_one x)
    | succ n ih =>
      rw [orbit_next]
      exact step_under v e ih (deriv_fp h _)
  refine le_antisymm (Ordinal.iSup_le fun i=>(small i).le) ?_
  rw [deriv_add_one]
  apply nfp_le_fp h.monotone
  · rw [←Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (((orbit_strict v e (deriv (line F) x)) (by decide : 0<1)).trans_le
      (Ordinal.le_iSup _ 1))
  rw [h.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun i=>le_trans ?_ (Ordinal.le_iSup _ (i+1))
  rw [orbit_next]
  exact step_ge v _


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.line
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.line_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.line_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.step_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.step_ge
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.step_under
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.orbit_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.orbit_strict
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.orbit_deriv
