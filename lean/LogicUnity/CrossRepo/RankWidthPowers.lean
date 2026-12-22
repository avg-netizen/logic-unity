import LogicUnity.CrossRepo.RankWidthAmplify

/-!
# Rank lower bounds for width-five marker strings

Rank existence is used only to pass from an inequality about an
individual string to a bound on the width-five supremum.
-/

namespace LogicUnity.CrossRepo.RankWidth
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
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}
variable {w : O}

theorem Marked.pin_valid (h : Marked P p) (v : Valid P) :
    Valid (P++[pin p (P.length+1)]) := by
  have := h.bounds
  apply valid_snoc v
  refine ⟨?_,by simp [pin],by simp [pin,fromEnd],by simp [pin,fromEnd],
    by simp [pin,StepAllowed]⟩
  simp [Increasing,pin,List.pairwise_cons];omega

theorem Marked.pin_stable (h : Marked P p) (s : Stable P) :
    Stable (P++[pin p (P.length+1)]) := by
  have := h.bounds
  intro E r m a
  rcases List.mem_append.mp m with k|k
  · simpa only [List.append_assoc] using s ([pin p (P.length+1)]++E) r k a
  obtain rfl := List.mem_singleton.mp k
  apply triv_of_predecessor (r:=pin p (P.length+1)) (show 3<p by omega)
  rw [List.append_assoc]
  exact (h.pred _).trans_le (by decide : 2 ≤ 3)

structure Small (P : Pat) : Prop where
  valid : Valid P
  stable : Stable P
  width : Width 5 P

theorem front_small : Small front :=
  ⟨front_valid,stable_of_local (by decide),by unfold Width;decide⟩

theorem Small.pin (s : Small P) (h : Marked P p) : Small (P++[pin p (P.length+1)]) := by
  refine ⟨h.pin_valid s.valid,h.pin_stable s.stable,?_⟩
  intro r m
  rcases List.mem_append.mp m with k|k
  · exact s.width r k
  obtain rfl := List.mem_singleton.mp k
  exact le_rfl

theorem pinned_small (k : ℕ) : Small (stem++pinned [] k) := by
  induction k with
  | zero => exact front_small
  | succ k ih =>
    rw [pinned,←List.append_assoc]
    exact ih.pin (show Marked _ (slot []) from ⟨[],_,rfl,rfl,(pinned_weight [] k).mark⟩)

theorem pinned_lower (k : ℕ) (q : HasRankRaw (stem++pinned [] k) y) :
    1+(ε₀:O)^(k:O) ≤ y := by
  have v := pinned_small k
  exact (pinned_weight [] k).here
    (a:=1) ⟨leaf_solid.ok,leaf_solid.st,leaf_solid.rank⟩ ⟨v.valid,v.stable,q⟩

def RankedFive : Prop := ∀ ⦃P⦄,Small P → RawMacroLeaves.Ranked P

theorem powers_le (r : RankedFive) : (ε₀:O)^(ω:O) ≤ narrowSup 5 := by
  have n := isNormal_opow (one_lt_omega0.trans (omega0_lt_epsilon 0))
  have z : (ε₀:O)^(ω:O) = ⨆ k : ℕ, (ε₀:O)^(k:O) := by
    rw [←n.map_iSup bddAbove_of_small,iSup_natCast]
  rw [z]
  apply Ordinal.iSup_le
  intro k
  have s := pinned_small k
  obtain ⟨x,h⟩ := r s
  have a : x ≤ narrowSup 5 := le_csSup ⟨_,narrow_upper 5⟩ ⟨_,s.valid,s.stable,s.width,h⟩
  exact (le_add_self.trans (pinned_lower k h)).trans a

theorem five_of_linked (r : LinkedRankedAt 6) : RankedFive :=
  fun _ s => ranked_of_linked le_rfl r s.valid s.stable (width_mono (by decide) s.width)

theorem available_powers (t : BOPath.Interval.Bare.Available) :
    (ε₀:O)^(ω:O) ≤ narrowSup 5 :=
  powers_le (five_of_linked ((available_linked t).at 6))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Marked.pin_valid
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.pin_stable
#print axioms LogicUnity.CrossRepo.RankWidth.front_small
#print axioms LogicUnity.CrossRepo.RankWidth.Small.pin
#print axioms LogicUnity.CrossRepo.RankWidth.pinned_small
#print axioms LogicUnity.CrossRepo.RankWidth.pinned_lower
#print axioms LogicUnity.CrossRepo.RankWidth.powers_le
#print axioms LogicUnity.CrossRepo.RankWidth.five_of_linked
#print axioms LogicUnity.CrossRepo.RankWidth.available_powers
