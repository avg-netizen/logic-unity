import LogicUnity.CrossRepo.RankWidthProject

/-!
# A marker pointing to any later successor

A successor at address p has predecessor two. This gives exactly
one insertion at the copied row and no insertion at its final face.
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

def pin (p i : ℕ) : Row×ℕ := ([2,3,p,i,i+1],2)
def rawFace (p i : ℕ) : Row×ℕ := ([0,1,p,i,i+1],2)
def highFace (p i : ℕ) : Row×ℕ := ([0,1,2,p,i,i+1,i+2],3)
def tap (p i : ℕ) : Row×ℕ := ([p,i,i+1,i+2],1)
def stop (p i : ℕ) : Row×ℕ := ([p,i,i+1,i+2,i+3],2)

def Marked (P : Pat) (p : ℕ) := ∃ Q D, P=stem++(Q++D) ∧ p=slot Q ∧ Mark Q D

theorem Marked.bounds (h : Marked P p) : 4 ≤ p ∧ p ≤ P.length := by
  obtain ⟨Q,D,rfl,rfl,m⟩ := h
  have := m.pos
  rw [slot_eq]
  simp only [List.length_append,Product.stem_len]
  omega

theorem Marked.begins (h : Marked P p) : stem <+: P := by
  obtain ⟨Q,D,rfl,_⟩ := h
  exact List.prefix_append ..

theorem Marked.pred (h : Marked P p) (D : Pat) : predecessor (P++D) p = 2 := by
  obtain ⟨Q,W,rfl,rfl,⟨Y,rfl⟩⟩ := h
  rw [←List.append_assoc stem, List.append_assoc (stem++Q),predecessor,slot,
    Nat.add_sub_cancel,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem Marked.one_insert (h : Marked P p) (D : Pat) : inserted (P++D) 1 p = [2] := by
  have g := h.bounds.1
  have r : predecessor (P++D) 2 = 1 := by
    obtain ⟨V,rfl⟩ := h.begins
    rfl
  unfold inserted
  rw [chain_head _ (by omega : 1 < p),h.pred]
  have eq : p-1=((p-3)+1)+1 := by omega
  rw [eq,chainXs,if_pos (by decide : 1<2)]
  change ((p::2::chainXs (P++D) 1 (p-3+1) (predecessor (P++D) 2)).drop 1).dropLast = [2]
  rw [r,chainXs,if_neg (lt_irrefl _)]
  rfl

theorem Marked.normalize (h : Marked P p) :
    Normalizes (P++[rawFace p (P.length+1)])
      (P++[nodeRow p (P.length+1),highFace p (P.length+1)]) := by
  apply normalize_last (by simp [rawFace,suitable])
  let r := rawFace p (P.length+1)
  have e : (P++[r])[P.length]?=some r := by simp
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  change comp (P++[r]) _ (inserted (P++[r]) 1 p)=_
  rw [h.one_insert]
  have eq : comp (P++[r]) (P.length+1) [2]=splice (P++[r]) P.length r [2] := by
    simpa only [show ([2] : Row).insertionSort (·≤·)=[2] from rfl] using
      (splice_relation P.length e (T:=[2]) (by simp))
  rw [eq]
  have d : (P++[r]).drop (P.length+1)=[] := by
    rw [show P.length+1=(P++[r]).length by simp,List.drop_length]
  unfold splice
  rw [d,List.take_left,List.map_nil,List.append_nil]
  have := h.bounds
  simp [compBlock,completedCore,r,rawFace,highFace,nodeRow,show p≠0 by omega,
    List.range'_succ,Nat.add_assoc]

theorem Marked.stable (h : Marked P p) (s : Stable P) :
    Stable (P++[nodeRow p (P.length+1),highFace p (P.length+1)]) := by
  have := h.bounds
  let t := nodeRow p (P.length+1)
  have b : Stable (P++[t]) :=
    stable_append_unsuitable s (by simp [t,nodeRow,show p≠0 by omega,suitable])
  change Stable (P++([t]++[highFace p (P.length+1)]))
  rw [←List.append_assoc]
  intro D r m a
  rcases List.mem_append.mp m with k|k
  · simpa only [List.append_assoc] using b ([highFace p (P.length+1)]++D) r k a
  obtain rfl := List.mem_singleton.mp k
  apply triv_of_predecessor (r:=highFace p (P.length+1)) (show 2<p by omega)
  simp only [List.append_assoc,highFace,gapLo,gapHi,List.getD_cons_succ]
  exact (h.pred _).le

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Marked.bounds
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.begins
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.pred
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.one_insert
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.normalize
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.stable
