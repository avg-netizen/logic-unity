import LogicUnity.CrossRepo.RankLinkedSupremum

/-!
# From fixed width to the stable supremum

The linked suprema exhaust the stable supremum under linked rank
existence. Any supported normal function of bounded width fixes it.
For the unrestricted supremum, a fixed point is equivalent to equality
with the stable supremum.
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

theorem width_mono (l : m ≤ n) (w : Width m W) : Width n W :=
  fun r i => (w r i).trans l

theorem linked_mono : Monotone linkedSup := by
  intro i j l
  apply csSup_le'
  rintro a ⟨W,t,w⟩
  exact le_linkedSup ⟨_,t,width_mono l w⟩

theorem stable_width (r : LinkedRanked) (p : x < stableSup) (m : ℕ) :
    ∃ n, m ≤ n ∧ x < linkedSup n := by
  rw [stableSup_eq r] at p
  obtain ⟨a,⟨W,l,v,s,t⟩,e⟩ := exists_lt_of_lt_csSup' p
  have w := (BOPath.Projection.basic_profile v).width
  refine ⟨m+((stem++W).length+2),by omega,e.trans_le (le_linkedSup ⟨W,⟨l,v,s,t⟩,?_⟩)⟩
  intro y i
  exact (w y (List.mem_append_right _ i)).trans (by omega)

theorem stable_eq (r : LinkedRanked) : stableSup = ⨆ n, linkedSup n := by
  apply le_antisymm
  · by_contra! e
    obtain ⟨n,_,p⟩ := stable_width r e 6
    exact p.not_ge (Ordinal.le_iSup linkedSup n)
  exact Ordinal.iSup_le fun n => csSup_le' (upper n)

theorem Kernel.stable_fixed (r : LinkedRanked) (s : Kernel T F) (wT : Wide n T) :
    F stableSup = stableSup := by
  refine le_antisymm ?_ s.normal.strictMono.le_apply
  rw [stable_eq r,s.normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro i
  let m := i+n+6
  have e := s.fixed (n:=m) (by unfold m;omega)
    (fun j t q => (wT j t q).trans (by unfold m;omega))
  exact ((s.normal.monotone (linked_mono (show i≤m by unfold m;omega))).trans_eq e).trans
    (Ordinal.le_iSup linkedSup m)

theorem Kernel.collapse (s : Kernel T F) (e : F allRankSup = allRankSup) :
    allRankSup = stableSup := by
  have p := s.eps allRankSup
  rw [e] at p
  apply BOPath.Interval.collapse
  exact p ▸ isPrincipal_add_omega0_opow allRankSup

theorem Kernel.fixed_iff (r : LinkedRanked) (s : Kernel T F) (wT : Wide n T) :
    F allRankSup = allRankSup ↔ allRankSup = stableSup :=
  ⟨s.collapse,fun e => by rw [e];exact s.stable_fixed r wT⟩

theorem stable_epsilon (r : LinkedRanked) : ε_ stableSup = stableSup :=
  eps_kernel.stable_fixed r (wide_eps (n:=6) le_rfl)

theorem epsilon_iff (r : LinkedRanked) :
    ε_ allRankSup = allRankSup ↔ allRankSup = stableSup :=
  eps_kernel.fixed_iff r (wide_eps (n:=6) le_rfl)

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.width_mono
#print axioms LogicUnity.CrossRepo.RankLinked.linked_mono
#print axioms LogicUnity.CrossRepo.RankLinked.stable_width
#print axioms LogicUnity.CrossRepo.RankLinked.stable_eq
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.stable_fixed
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.collapse
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.fixed_iff
#print axioms LogicUnity.CrossRepo.RankLinked.stable_epsilon
#print axioms LogicUnity.CrossRepo.RankLinked.epsilon_iff
