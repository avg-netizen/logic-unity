import LogicUnity.CrossRepo.JointPinsCardinalUnaryTransport

/-!
# A simultaneous obstruction already for the two order actions

On a cofinal set below the second seed the action of K applied to J
has images cofinal below the fourth seed. This leaves no room for
the image of the second seed itself. Only the chosen unary parameters
and their shifts by J are required.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {A : Atlas M H} {C : Atlas.Code A}
variable {X Y D Z T : Set (IterUlt M)} {w : ℕ → IterUlt M} {S : Set ℕ}
local notation "O" => AnySlot.zero M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)


variable {B₀ : EmbeddingAlgebra.{u,v} X} {z₀ : B₀.A}

def Two (F X : Set I) (B : EmbeddingAlgebra X) (J K : B.A) : Prop :=
  F ⊆ X ∧ (∀ x : X, x.val ∈ F → (B.act J x).val = up M x.val) ∧
    ∀ x : X, x.val ∈ F → (B.act K x).val = kShift M x.val

theorem two (v : Expansion.Bare F X B₀ z₀) :
    Two F X B₀ (uWord B₀ z₀ 0) (uWord B₀ z₀ 1) :=
  ⟨v.subset,fun x m => (v.moves 0 x m).trans (congrFun (PairSlots.old_zero M) _),
    fun x m => (v.moves 1 x m).trans (congrFun (PairSlots.old_one M) _)⟩

theorem blocks (A : Set (Set.Iio (s 1))) (h : IsCofinal A)
    (b : s 1 ∈ F) (r : ∀ x ∈ A, x.val ∈ F) (d : ∀ x ∈ insert (s 1) (Subtype.val '' A), up M x ∈ F)
    {J K : B₀.A} (w : Two F X B₀ J K) : False := by
  let R := B₀.app K J
  let y : X := ⟨_,w.1 b⟩
  have image (x : X) (m : x.val ∈ F) (l : x.val ∈ insert (s 1) (Subtype.val '' A)) :
      (B₀.act R (B₀.act K x)).val = kShift M (up M x.val) := by
    unfold R
    rw [B₀.act_app,w.2.2 _ ((w.2.1 x m).symm ▸ d _ l),w.2.1 x m]
  have a : y < B₀.act K y := by
    change s 1 < (B₀.act K y).val
    rw [w.2.2 _ b,kShift,shift_seed]
    exact seed_strictMono M (show 1 < 2 by decide)
  have t : (B₀.act R y).val < s 3 := by
    apply (show (B₀.act R y).val < (B₀.act R (B₀.act K y)).val from B₀.act_strictMono R a).trans_eq
    rw [image y b (.inl rfl),up,kShift]
    change shift M _ skipSecond_strict (shift M _ succ_strict (s 1)) = _
    rw [shift_seed,shift_seed]
    rfl
  obtain ⟨g,e,_⟩ := unaryAt_cofinal_below_nextSeed M 2 t
  obtain ⟨x,m,j⟩ := h ⟨unaryAt M 0 g,unaryAt_lt_nextSeed M _ _⟩
  let p : X := ⟨_,w.1 (r x m)⟩
  have u : B₀.act K p < y := by
    change (B₀.act K p).val < s 1
    rw [w.2.2 _ (r x m),←PairSlots.old_one,PairSlots.omit_low x.property]
    exact x.property
  have l : (B₀.act R (B₀.act K p)).val < (B₀.act R y).val := B₀.act_strictMono R u
  rw [image p (r x m) (.inr ⟨x,m,rfl⟩)] at l
  have q := (shift_strictMono M _ skipSecond_strict).monotone
    ((shift_strictMono M _ succ_strict).monotone (show unaryAt M 0 g ≤ p.val from j))
  rw [shift_unaryAt,shift_unaryAt] at q
  exact e.asymm (q.trans_lt l)
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.blocks
