import LogicUnity.CrossRepo.RankWidthArrow

/-!
# Replication at all levels

At a successor level one copy acts on the entire previously written
instruction. Multiplying the exponent k times gives the kth power.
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

theorem Arrow.pull (s : Template S) (u : Projects S L) (v : Arrow n L g) : Arrow n S g := by
  have a := Arrow.limit (n:=n) (f:=fun _=>g) (T:=fun _=>L) s (fun _=>u) (fun _=>v)
  simpa using a

theorem Template.congr {S L : ℕ → ℕ → Pat} (l : Template L)
    (e : ∀ ⦃p j⦄, 4≤p → p<j → S p j=L p j) : Template S := by
  constructor
  · intro p j a b
    rw [e a b]
    exact l.head a b
  intro p j a b c h k d
  rw [e a b,l.shift a b h k,e (p:=sh c d p) (by unfold sh;split_ifs <;>omega)
    (by unfold sh;split_ifs <;>omega : sh c d p < j+d)]

def bundle (S : ℕ → ℕ → Pat) (k : ℕ) (p j : ℕ) :=
  RawTransientClosure.copies j (S p j) k

theorem chain_empty (L S : ℕ → ℕ → Pat) : chain L (bundle S 0) = L := by
  funext p j
  simp [chain,bundle,RawTransientClosure.copies]

theorem chain_succ (s : Template S) (l : Template L) (k : ℕ) (h : 4≤p) (d : p<j) :
    chain L (bundle S (k+1)) p j = chain (chain L (bundle S k)) S p j := by
  have a := l.len h d
  let i := j+(L p j).length
  have hi : j < i := Nat.lt_add_of_pos_right a
  have z := s.shift (p:=j) (by omega) hi (by omega : 4 ≤ i) le_rfl ((S j i).length*k)
  rw [sh,if_pos hi] at z
  simp only [chain,bundle,RawTransientClosure.copies,List.length_append,copies_len,
    List.append_assoc,←Nat.add_assoc]
  exact congrArg (fun t=>L p j++(RawTransientClosure.copies i (S j i) k++t)) z

theorem Template.bundle_chain (l : Template L) (s : Template S) (k : ℕ) :
    Template (RankWidth.chain L (bundle S k)) := by
  induction k with
  | zero => rw [chain_empty];exact l
  | succ k ih => exact (ih.chain s).congr (fun _ _ h d=>chain_succ s l k h d)

theorem pos_power (h : 1<g) (k : ℕ) : 0 < g^(k:O) := opow_pos _ h.pos

theorem Arrow.copies (s : Template S) (pos : 1<g) (u : Arrow n S g) (k : ℕ) :
    Arrow n (bundle S k) (g^(k:O)) := by
  cases n with
  | zero =>
    change Scales _ _
    intro Q D w h
    exact s.copies u h k
  | succ n =>
    intro L b l hb r
    induction k with
    | zero => rw [chain_empty,Nat.cast_zero,opow_zero,opow_one];exact r
    | succ k ih =>
      rw [Nat.cast_succ,opow_add_one,opow_mul]
      refine Arrow.pull (l.bundle_chain s _) (.eq (fun _ _ h d=>chain_succ s l k h d)) ?_
      exact u (l.bundle_chain s _) (one_lt_opow.mpr ⟨hb,(pos_power pos k).ne'⟩) ih

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.pull
#print axioms LogicUnity.CrossRepo.RankWidth.Template.congr
#print axioms LogicUnity.CrossRepo.RankWidth.chain_empty
#print axioms LogicUnity.CrossRepo.RankWidth.chain_succ
#print axioms LogicUnity.CrossRepo.RankWidth.Template.bundle_chain
#print axioms LogicUnity.CrossRepo.RankWidth.pos_power
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.copies
