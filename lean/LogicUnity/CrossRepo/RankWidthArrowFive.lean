import LogicUnity.CrossRepo.RankWidthArrowPin

/-!
# Stable width five realizes arbitrary finite action depths

Each link in the chain uses one fresh root and one pin pointing at
the preceding root.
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
variable {S : ℕ → ℕ → Pat} {g : O}
variable {L B₁ : ℕ → ℕ → Pat}

theorem Marked.more (m : Marked P p) (D : Pat) : Marked (P++D) p := by
  obtain ⟨Q,B,rfl,rfl,⟨A,rfl⟩⟩ := m
  exact ⟨Q,nodeRow 0 (slot Q)::(A++D),by simp [List.append_assoc],rfl,⟨_,rfl⟩⟩

theorem Small.root (s : Small P) (h : stem <+: P) :
    Small (P++[nodeRow 0 (P.length+1)]) := by
  have l : 3 ≤ P.length := h.length_le
  constructor
  · apply valid_snoc s.valid
    refine ⟨?_,by simp [nodeRow],by simp [nodeRow,fromEnd],by simp [nodeRow,fromEnd],
      by simp [nodeRow,StepAllowed]⟩
    simp [Increasing,nodeRow,List.pairwise_cons];omega
  · intro D r m a
    rcases List.mem_append.mp m with k|k
    · simpa only [List.append_assoc] using s.stable ([nodeRow 0 (P.length+1)]++D) r k a
    obtain rfl := List.mem_singleton.mp k
    change inserted _ 1 2 = []
    rw [←inserted_prefix leaf_solid.ok ((h.trans (List.prefix_append ..)).trans
      (List.prefix_append ..)) (by decide : 2≤stem.length)]
    decide
  intro r m
  rcases List.mem_append.mp m with k|k
  · exact s.width _ k
  obtain rfl := List.mem_singleton.mp k
  exact le_rfl

def KeepsFive (S : ℕ → ℕ → Pat) :=
  ∀ ⦃Q p⦄, Marked (stem++Q) p → Small (stem++Q) →
    Small (stem++(Q++S p (slot Q)))

theorem start_keeps : KeepsFive start := by
  intro Q p h s
  rw [←List.append_assoc,start]
  have v := (s.root h.begins).pin (h.more _)
  simpa only [List.append_assoc,slot,List.length_append,List.length_singleton,List.singleton_append,Nat.add_assoc] using v

theorem KeepsFive.chain (a : KeepsFive S) (s : Template S) (b : KeepsFive L) :
    KeepsFive (RankWidth.chain S L) := by
  intro Q p h u
  have m : Mark Q (S p (slot Q)) := s.head h.bounds.1 (Nat.lt_succ_of_le h.bounds.2)
  have mark : Marked (stem++(Q++S p (slot Q))) (slot Q) := ⟨_,_,rfl,rfl,m⟩
  rw [RankWidth.chain,←List.append_assoc Q,←slot_add]
  exact b mark (a h u)

theorem tower_keeps (k : ℕ) : KeepsFive (tower k) := by
  induction k with
  | zero => exact start_keeps
  | succ k ih => exact start_keeps.chain start_template ih

def towerTape (k : ℕ) := stem++([nodeRow 0 4]++tower k 4 5)

theorem tower_small (k : ℕ) : Small (towerTape k) :=
  tower_keeps k (Q:=[nodeRow 0 4]) (p:=4) ⟨[],_,rfl,rfl,(initial_weight []).mark⟩ front_small

theorem tower_len (k : ℕ) (p j : ℕ) : (tower k p j).length = 2*(k+1) := by
  induction k generalizing p j with
  | zero => rfl
  | succ k ih => simp [tower,chain,start,ih];omega

theorem tower_size (k : ℕ) : (towerTape k).length=6+2*k := by
  simp only [towerTape,List.length_append,List.length_singleton,Product.stem_len,tower_len];omega

theorem tower_lower (k : ℕ) (r : HasRankRaw (towerTape k) y) : 1+value k≤y := by
  have t : Scales (tower k) (value k) := tower_arrow k 0
  have s := tower_small k
  have a := t (initial_weight [])
  rw [one_mul] at a
  exact a.here nil_at (y:=y) ⟨s.valid,s.stable,r⟩

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Marked.more
#print axioms LogicUnity.CrossRepo.RankWidth.Small.root
#print axioms LogicUnity.CrossRepo.RankWidth.start_keeps
#print axioms LogicUnity.CrossRepo.RankWidth.KeepsFive.chain
#print axioms LogicUnity.CrossRepo.RankWidth.tower_keeps
#print axioms LogicUnity.CrossRepo.RankWidth.tower_small
#print axioms LogicUnity.CrossRepo.RankWidth.tower_len
#print axioms LogicUnity.CrossRepo.RankWidth.tower_size
#print axioms LogicUnity.CrossRepo.RankWidth.tower_lower
