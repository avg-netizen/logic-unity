import LogicUnity.CrossRepo.RankLinkedMovement

/-!
# The linked supremum belongs to the diagonal range at its own index

Every smaller index and every finite iterate fixes the supremum.
This follows from cofinally many represented indices of epsilon rank,
so no representation of an arbitrary ordinal below the cut is needed.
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

theorem move_width (p : WideOp n Φ) (t : Wide n T) (w : Width n W) :
    Wide n ((mvOp Φ W (itr Φ α)).op T) := by
  intro j r m
  rw [op_eq] at m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact t _ r m
    · exact p _ _ r m
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp m
  simpa only [mapRow,List.length_map] using w s e

theorem Works.fixed_below_linked (h : 6 ≤ n) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) (l : α < linkedSup n) (i : ℕ) :
    (itr Φ α)^[i] G (linkedSup n) = linkedSup n := by
  obtain ⟨e,⟨W,v,w⟩,lt,ep⟩ := below_eps h l
  have u : itr Φ e G (linkedSup n) = linkedSup n :=
    ((s.move_eps v ep).jumps k).fixed h (move_width p t w)
  exact (mem_itr s k (ne_of_gt (zero_le.trans_lt lt))).mp ⟨_,u⟩ α lt i

theorem Works.linked_range (h : 6 ≤ n) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) :
    linkedSup n ∈ Set.range (itr Φ (linkedSup n) G) := by
  have a := lt_linkedSup h (core_mem h)
  exact (mem_itr s k (ne_of_gt (zero_le.trans_lt a))).mpr
    fun _ l i => s.fixed_below_linked h k p t l i

theorem Works.closed (h : 6 ≤ n) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) (l : α < linkedSup n) (a : z < linkedSup n) :
    nextOf (itr Φ α G) z < linkedSup n := by
  obtain ⟨e,⟨W,v,w⟩,lt,ep⟩ := below_eps h l
  have u : itr Φ e G (linkedSup n) = linkedSup n :=
    ((s.move_eps v ep).jumps k).fixed h (move_width p t w)
  exact (next_strict s k lt z).trans_le ((next_spec (itr_normal s k e) z).2 ⟨a,_,u⟩)

theorem Works.fixed_below_stable (r : LinkedRanked) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) (l : α < stableSup) (i : ℕ) :
    (itr Φ α)^[i] G stableSup = stableSup := by
  obtain ⟨m,d,q⟩ := stable_width r l (n+6)
  obtain ⟨e,⟨W,v,w⟩,lt,ep⟩ := below_eps (by omega) q
  have u : itr Φ e G stableSup = stableSup :=
    ((s.move_eps v ep).jumps k).stable_fixed r
      (move_width (fun j q y b => (p j q y b).trans (show n ≤ m by omega))
        (fun j y b => (t j y b).trans (show n ≤ m by omega)) w)
  exact (mem_itr s k (ne_of_gt (zero_le.trans_lt lt))).mp ⟨_,u⟩ α lt i

theorem Works.stable_range (r : LinkedRanked) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) : stableSup ∈ Set.range (itr Φ stableSup G) := by
  have a := (lt_linkedSup (n:=6) le_rfl (core_mem le_rfl)).trans_le
    (show linkedSup 6 ≤ stableSup from csSup_le' (upper 6))
  exact (mem_itr s k (ne_of_gt (zero_le.trans_lt a))).mpr
    fun _ l i => s.fixed_below_stable r k p t l i

theorem Works.all_iff (r : LinkedRanked) (s : Works Φ) (k : Kernel T G)
    (p : WideOp n Φ) (t : Wide n T) :
    allRankSup ∈ Set.range (itr Φ allRankSup G) ↔ allRankSup = stableSup := by
  constructor
  · rintro ⟨x,e⟩
    apply k.collapse
    exact (congrArg G e.symm).trans ((itr_base s k _ x).trans e)
  intro q
  rw [q]
  exact s.stable_range r k p t

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.move_width
#print axioms LogicUnity.CrossRepo.RankLinked.Works.fixed_below_linked
#print axioms LogicUnity.CrossRepo.RankLinked.Works.linked_range
#print axioms LogicUnity.CrossRepo.RankLinked.Works.closed
#print axioms LogicUnity.CrossRepo.RankLinked.Works.fixed_below_stable
#print axioms LogicUnity.CrossRepo.RankLinked.Works.stable_range
#print axioms LogicUnity.CrossRepo.RankLinked.Works.all_iff
