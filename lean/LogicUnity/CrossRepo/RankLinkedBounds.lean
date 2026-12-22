import LogicUnity.CrossRepo.RankLinkedLarge

/-!
# The large diagonal at the linked, stable and unrestricted suprema

These are the same iterates used for the unconditional forest bounds.
The self-indexed conclusions at linked widths have no display or rank
existence hypothesis.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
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


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open FiniteArityVeblen (Sec)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

noncomputable def hierarchy (α : O) := RoadRankC.iter α fun x : O => ε_ x

theorem linked_iter (h : 6 ≤ n) : linkedSup n ∈ Set.range (hierarchy (linkedSup n)) := by
  rw [hierarchy,←itr_large]
  exact large_works.linked_range h eps_kernel (wide_large h) (wide_eps h)

theorem linked_iter_closed (h : 6 ≤ n) (l : α < linkedSup n) (a : z < linkedSup n) :
    nextOf (hierarchy α) z < linkedSup n := by
  rw [hierarchy,←itr_large]
  exact large_works.closed h eps_kernel (wide_large h) (wide_eps h) l a

theorem narrow_iter (h : 6 ≤ n) (r : LinkedRankedAt n) :
    narrowSup n ∈ Set.range (hierarchy (narrowSup n)) := by
  rw [narrow_eq h r]
  exact linked_iter h

theorem narrow_iter_closed (h : 6 ≤ n) (r : LinkedRankedAt n)
    (l : α < narrowSup n) (a : z < narrowSup n) :
    nextOf (hierarchy α) z < narrowSup n := by
  rw [narrow_eq h r] at *
  exact linked_iter_closed h l a

theorem stable_iter (r : LinkedRanked) : stableSup ∈ Set.range (hierarchy stableSup) := by
  rw [hierarchy,←itr_large]
  exact large_works.stable_range r eps_kernel (wide_large (n:=6) le_rfl) (wide_eps le_rfl)

theorem stable_iter_closed (r : LinkedRanked) (l : α < stableSup) (a : z < stableSup) :
    nextOf (hierarchy α) z < stableSup := by
  obtain ⟨m,d,q⟩ := stable_width r (max_lt l a) 6
  obtain ⟨u,v⟩ := max_lt_iff.mp q
  exact (linked_iter_closed d u v).trans_le (csSup_le' (upper m))

theorem all_iter_iff (r : LinkedRanked) :
    allRankSup ∈ Set.range (hierarchy allRankSup) ↔ allRankSup = stableSup := by
  rw [hierarchy,←itr_large]
  exact large_works.all_iff r eps_kernel (wide_large (n:=6) le_rfl) (wide_eps le_rfl)

theorem available_iter (t : BOPath.Interval.Bare.Available) (h : 6 ≤ n) :
    narrowSup n ∈ Set.range (hierarchy (narrowSup n)) ∧
    stableSup ∈ Set.range (hierarchy stableSup) ∧
    (allRankSup ∈ Set.range (hierarchy allRankSup) ↔ allRankSup = stableSup) :=
  ⟨narrow_iter h ((available_linked t).at n),stable_iter (available_linked t),
    all_iter_iff (available_linked t)⟩

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.linked_iter
#print axioms LogicUnity.CrossRepo.RankLinked.linked_iter_closed
#print axioms LogicUnity.CrossRepo.RankLinked.narrow_iter
#print axioms LogicUnity.CrossRepo.RankLinked.narrow_iter_closed
#print axioms LogicUnity.CrossRepo.RankLinked.stable_iter
#print axioms LogicUnity.CrossRepo.RankLinked.stable_iter_closed
#print axioms LogicUnity.CrossRepo.RankLinked.all_iter_iff
#print axioms LogicUnity.CrossRepo.RankLinked.available_iter
