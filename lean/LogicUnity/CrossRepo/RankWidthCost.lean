import LogicUnity.CrossRepo.RankWidthSeed

/-!
# Lower bounds over a stable prefix with a marked successor

A placed suffix already has the rank of its prefix. When its own
rank is greater than one we ask for the entire ordinal sum. A marked
successor guarantees one extra unit even in the remaining case.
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

structure AtRank (P : Pat) (a : O) : Prop where
  valid : Valid P
  stable : Stable P
  rank : HasRankRaw P a

theorem AtRank.child (h : AtRank P a) (e : rawStep P m=some Q) (r : HasRankRaw Q b) :
    AtRank Q b := ⟨raw_call_valid h.valid e,raw_stable h.valid h.stable ⟨_,e⟩,r⟩

theorem AtRank.prefix (h : AtRank (P++D) a) (l : 2≤P.length) :
    ∃ x, AtRank P x ∧ x≤a := by
  have t := complete_prefix_reached h.valid h.stable ⟨_,h.rank⟩ l (by simp)
  rw [List.take_left] at t
  obtain ⟨x,b,r⟩ := rank_below_reaches h.rank t
  exact ⟨_,⟨Projection.valid_path h.valid t,Projection.stable_path h.valid h.stable t,r⟩,b⟩

theorem AtRank.le (h : AtRank P a) (k : AtRank (P++D) b) (l : 2≤P.length) : a ≤ b := by
  obtain ⟨x,g,c⟩ := k.prefix l
  exact (hasRankRaw_unique h.rank g.rank).trans_le c

theorem AtRank.strict (h : AtRank (stem++U) a)
    (k : AtRank (stem++(U++nodeRow 0 (slot U)::D)) b) : a < b := by
  rw [←List.append_assoc,show nodeRow 0 (slot U)::D=[nodeRow 0 (slot U)]++D by rfl,
    ←List.append_assoc] at k
  obtain ⟨c,p,u⟩ := k.prefix (by simp;omega)
  have t : Raw.case (stem++U++[nodeRow 0 (slot U)])=.successor :=
    ClaudeRank2Linked.case_succ p.valid (by simp;omega)
  have q : HasRankRaw (stem++U++[nodeRow 0 (slot U)]) (a+1) :=
    .succ t (by rw [List.dropLast_concat];exact h.rank)
  exact (lt_add_one a).trans_le ((hasRankRaw_unique q p.rank).trans_le u)

structure Gain (a b y : O) : Prop where
  le : a≤y
  add : 1<b → a+b≤y

theorem Gain.above (g : Gain a b y) (k : x<a) : x+b≤y := by
  rcases lt_or_ge 1 b with h|h
  · exact (add_le_add k.le le_rfl).trans (g.add h)
  exact (add_le_add le_rfl h).trans ((Order.add_one_le_of_lt k).trans g.le)

theorem Gain.limit {g : ℕ → O} (k : ∀ i, Gain a (f i) (g i)) :
    Gain a (⨆ i,f i) (⨆ i,g i) := by
  refine ⟨(k 0).le.trans (Ordinal.le_iSup g 0),?_⟩
  intro l
  obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.mp l
  rw [Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  rcases lt_or_ge 1 (f i) with p|p
  · exact (k i).add p |>.trans (Ordinal.le_iSup g i)
  exact (add_le_add le_rfl (p.trans h.le)).trans ((k j).add h |>.trans (Ordinal.le_iSup g j))

def Mark (Q D : Pat) := ∃ S, D = nodeRow 0 (slot Q)::S

def raise (Q D V : Pat) := Product.lay (slot Q-3) (Q++D) V

def Adds (V : Pat) (b : O) : Prop :=
  ∀ ⦃Q D a y⦄, Mark Q D → AtRank (stem++(Q++D)) a → AtRank (raise Q D V) y → Gain a b y

theorem Mark.pos (h : Mark Q D) : 0<D.length := by
  obtain ⟨_,rfl⟩ := h
  simp

theorem Mark.jump_eq (h : Mark Q D) : jump (slot Q-3) (Q++D).length 3 = slot Q := by
  have v := h.pos
  rw [jump,if_pos rfl,slot_eq,List.length_append]
  omega

theorem Mark.strict (h : Mark Q D) (u : AtRank (stem++Q) a)
    (k : AtRank (stem++(Q++D)) b) : a<b := by
  obtain ⟨_,rfl⟩ := h
  exact u.strict k

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.child
#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.prefix
#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.le
#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.strict
#print axioms LogicUnity.CrossRepo.RankWidth.Gain.above
#print axioms LogicUnity.CrossRepo.RankWidth.Gain.limit
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.pos
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.jump_eq
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.strict
