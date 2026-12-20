import LogicUnity.CrossRepo.JointPinsFullLimitPad

/-!
Naturality of the ordered padding

An order embedding acts on the real part and fixes the common tail.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)

def leftEmb (X : Type) [LinearOrder X] : X ↪o X ⊕ₗ ℕ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)

def augment (e : X ↪o Y) : X ⊕ₗ ℕ ↪o Y ⊕ₗ ℕ :=
  OrderEmbedding.ofStrictMono (fun v => toLex (Sum.map e id (ofLex v))) (by
    rintro (x|x) (y|y) l
    · exact Sum.Lex.inl_lt_inl_iff.mpr (e.strictMono (Sum.Lex.inl_lt_inl_iff.mp l))
    · exact Sum.Lex.inl_lt_inr _ _
    · exact False.elim ((Sum.Lex.inl_lt_inr y x).asymm l)
    exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp l))

theorem aug_left (e : X ↪o Y) : compEmb (augment e) (leftEmb X) = compEmb (leftEmb Y) e :=
  rfl

theorem aug_pad (e : X ↪o Y) (F : Finset X) (i : ℕ) :
    augment e (pad F i) = pad (F.map e.toEmbedding) i := by
  rcases lt_or_ge i F.card with l|l
  · obtain ⟨a,m,rfl⟩ := exists_pos l
    rw [pad_at m,←pos_map e F a,pad_at (show e a ∈ F.map e.toEmbedding from
      Finset.mem_map.mpr ⟨a,m,rfl⟩)]
    rfl
  have q : ¬ i < (F.map e.toEmbedding).card := by rw [Finset.card_map];exact l.not_gt
  rw [pad,pad,dif_neg l.not_gt,dif_neg q,Finset.card_map]
  rfl

theorem aug_embed (e : X ↪o Y) (F : Finset X) :
    compEmb (augment e) (embed F) = embed (F.map e.toEmbedding) :=
  DFunLike.ext _ _ (aug_pad e F)

theorem map_range (F : Finset X) :
    (Finset.range F.card).map (embed F).toEmbedding = F.map (leftEmb X).toEmbedding := by
  ext v
  rw [Finset.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨i,l,rfl⟩
    obtain ⟨a,m,rfl⟩ := exists_pos (Finset.mem_range.mp l)
    exact ⟨a,m,(pad_at m).symm⟩
  rintro ⟨a,m,rfl⟩
  exact ⟨_,Finset.mem_range.mpr (pos_lt m),pad_at m⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.aug_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.aug_pad
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.aug_embed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.map_range
