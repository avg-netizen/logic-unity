import LogicUnity.CrossRepo.RankWidthPowers

/-!
# Actions on uniform weights

An instruction at j can point backward to an earlier marker p. A shift can
move both addresses or just the instruction. A scale acts on the weight
of the entire block starting at p.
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

structure Template (S : ℕ → ℕ → Pat) : Prop where
  head : ∀ ⦃p j⦄, 4 ≤ p → p < j → ∃ Y, S p j = nodeRow 0 j :: Y
  shift : ∀ ⦃p j⦄, 4 ≤ p → p < j → ∀ ⦃c⦄, 4 ≤ c → c ≤ j → ∀ d,
    liftAt c d (S p j) = S (sh c d p) (j+d)

def Scales (S : ℕ → ℕ → Pat) (g : O) :=
  ∀ ⦃Q D w⦄, Weight Q D w → Weight Q (D ++ S (slot Q) (slot (Q++D))) (w*g)

def Acts (S : ℕ → ℕ → Pat) (g : O) :=
  ∀ ⦃Q D w a y⦄, Weight Q D w → AtRank (stem++Q) a →
    AtRank (stem++(Q++D++S (slot Q) (slot (Q++D)))) y → a+w*g≤y

theorem slot_lo (Q : Pat) : 4 ≤ slot Q := by rw [slot_eq];omega

theorem Mark.gap (h : Mark Q D) : slot Q < slot (Q++D) := by
  rw [slot_add];exact Nat.lt_add_of_pos_right h.pos

theorem Template.mark (s : Template S) (h : Mark Q D) :
    Mark (Q++D) (S (slot Q) (slot (Q++D))) := s.head (slot_lo _) h.gap

theorem Template.scales (s : Template S) (r : Acts S g) : Scales S g := by
  intro Q D w h
  constructor
  · obtain ⟨_,rfl⟩ := h.mark
    exact ⟨_,rfl⟩
  intro R d a y e x z
  have g₁ := h.mark.gap
  have e₁ : slot (R++liftAt (slot Q) d D)=slot (Q++D)+d := by
    rw [slot_add,slot_add,lift_len,e];omega
  rw [lift_append,s.shift (slot_lo _) g₁ (slot_lo _) g₁.le,
    sh,if_neg (lt_irrefl _),←e,←e₁,←List.append_assoc R] at z
  exact r (h.transport e) x z

def writeAt (S : ℕ → ℕ → Pat) (V : Pat) (p j : ℕ) :=
  Product.placed (S p) V j

theorem Template.write (s : Template S) (V : Pat) : Template (writeAt S V) := by
  constructor
  · intro p j h l
    obtain ⟨Y,u⟩ := s.head h l
    unfold writeAt Product.placed
    rw [u]
    exact ⟨_,rfl⟩
  intro p j h l c e a d
  have eq := s.shift h l e a d
  have sz : (S (sh c d p) (j+d)).length=(S p j).length := by rw [←eq,lift_len]
  have pos : 0 < (S p j).length := by obtain ⟨Y,u⟩ := s.head h l;rw [u];simp
  simp only [writeAt,Product.placed,lift_append,eq,sz]
  congr 1
  simp only [liftAt,relabel,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,jump,sh]
  split_ifs <;>omega

theorem write_eq (S : ℕ → ℕ → Pat) (Q V : Pat) (p : ℕ) :
    writeAt S V p (slot Q) = piece Q (S p (slot Q)) V := by
  simp [writeAt,Product.placed,piece,slot_eq]

def Raises (S : ℕ → ℕ → Pat) (g : O) (V : Pat) (b : O) :=
  ∀ ⦃Q D w a y⦄, Weight Q D w → AtRank (stem++Q) a →
    AtRank (raise (Q++D) (S (slot Q) (slot (Q++D))) V) y → a+w*g^b≤y

theorem Raises.writes (r : Raises S g V b) (s : Template S) :
    Scales (writeAt S V) (g^b) := by
  apply (s.write V).scales
  intro Q D w a y h x z
  apply r h x
  rwa [piece_eq,List.append_assoc,←write_eq]

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.slot_lo
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.gap
#print axioms LogicUnity.CrossRepo.RankWidth.Template.mark
#print axioms LogicUnity.CrossRepo.RankWidth.Template.scales
#print axioms LogicUnity.CrossRepo.RankWidth.Template.write
#print axioms LogicUnity.CrossRepo.RankWidth.write_eq
#print axioms LogicUnity.CrossRepo.RankWidth.Raises.writes
