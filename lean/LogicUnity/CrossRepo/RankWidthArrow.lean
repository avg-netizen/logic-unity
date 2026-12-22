import LogicUnity.CrossRepo.RankWidthScalePin

/-!
# All finite levels of the multiplier action

An instruction at level zero scales a uniform weight. At the next level
it acts on an instruction of the preceding level by exponentiation.
Projection of ranked prefixes respects every level.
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

def chain (L S : ℕ → ℕ → Pat) (p j : ℕ) : Pat :=
  L p j ++ S j (j+(L p j).length)

theorem Template.len (s : Template S) (h : 4≤p) (k : p<j) : 0<(S p j).length := by
  obtain ⟨_,w⟩ := s.head h k
  rw [w];simp

theorem Template.chain (l : Template L) (s : Template S) : Template (RankWidth.chain L S) := by
  constructor
  · intro p j h k
    obtain ⟨_,u⟩ := l.head h k
    unfold RankWidth.chain
    rw [u]
    exact ⟨_,rfl⟩
  intro p j h k c e a d
  have eq := l.shift h k e a d
  have sz : (L (sh c d p) (j+d)).length = (L p j).length := by rw [←eq,lift_len]
  have := l.len h k
  unfold RankWidth.chain
  rw [lift_append,eq,sz,s.shift (by omega : 4 ≤ j)
    (by omega : j < j+(L p j).length) e (by omega : c ≤ j+(L p j).length),
    show sh c d j=j+d by rw [sh,if_neg (by omega)],Nat.add_right_comm j (L p j).length d]

def Arrow : ℕ → (ℕ → ℕ → Pat) → O → Prop
  | 0, S, g => Scales S g
  | n+1, S, g => ∀ ⦃L b⦄, Template L → 1<b → Arrow n L b → Arrow n (chain L S) (b^g)

def Projects (S L : ℕ → ℕ → Pat) :=
  ∀ ⦃p U y⦄, 4≤p → p<slot U → AtRank (stem++(U++S p (slot U))) y →
    ∃ z, AtRank (stem++(U++L p (slot U))) z ∧ z≤y

theorem Projects.eq (h : ∀ ⦃p j⦄, 4≤p → p<j → S p j=L p j) : Projects S L := by
  intro p U y e f x
  rw [h e f] at x
  exact ⟨_,x,le_rfl⟩

theorem Projects.chain (u : Projects S L) (h : Template B₁) :
    Projects (RankWidth.chain B₁ S) (RankWidth.chain B₁ L) := by
  intro p U y e f x
  have := h.len e f
  have b := slot_lo U
  unfold RankWidth.chain at x ⊢
  rw [←List.append_assoc U,←slot_add] at x ⊢
  exact u b (by rw [slot_add];omega) x

theorem Arrow.limit {T : ℕ → ℕ → ℕ → Pat} {n : ℕ}
    (s : Template S) (u : ∀ k, Projects S (T k)) (r : ∀ k, Arrow n (T k) (f k)) :
    Arrow n S (⨆ k,f k) := by
  induction n generalizing S T f with
  | zero =>
    change Scales S _
    apply s.scales
    intro Q D w a y h x z
    rw [Ordinal.mul_iSup,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro k
    have c : Scales (T k) (f k) := r k
    obtain ⟨_,q,b⟩ := u k (slot_lo Q) h.mark.gap z
    rw [List.append_assoc Q] at q
    exact ((c h).here x q).trans b
  | succ n ih =>
    intro L b h p a
    rw [(isNormal_opow p).map_iSup bddAbove_of_small]
    exact ih (T:=fun k=>chain L (T k)) (h.chain s) (fun k=>(u k).chain h) (fun k=>r k h p a)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Template.len
#print axioms LogicUnity.CrossRepo.RankWidth.Template.chain
#print axioms LogicUnity.CrossRepo.RankWidth.Projects.eq
#print axioms LogicUnity.CrossRepo.RankWidth.Projects.chain
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.limit
