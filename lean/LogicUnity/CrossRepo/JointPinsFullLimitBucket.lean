import LogicUnity.CrossRepo.JointPinsFullLimitRoom

/-!
A finite lift for any allowed set of essential positions

Each position is placed in the block of the first available real
coordinate weakly above it. The last block is always available.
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
variable {B : Finset X} {F₀ R : Finset (Room Y)} {c c' : Room Y} {u₀ : X}

def options (e : X ↪o Y) (B : Finset X) (v : Room Y) :=
  (insert ⊤ (B.image (fun a : X => (a : WithTop X)))).filter (fun p => v ≤ fence (e.withTopMap p))

theorem has_top (e : X ↪o Y) (B : Finset X) (v : Room Y) : (options e B v).Nonempty :=
  ⟨⊤,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,top_fence v⟩⟩

def bucket (e : X ↪o Y) (B : Finset X) (v : Room Y) :=
  (options e B v).min' (has_top e B v)

theorem upper (e : X ↪o Y) (B : Finset X) (v : Room Y) :
    v ≤ fence (e.withTopMap (bucket e B v)) :=
  (Finset.mem_filter.mp (Finset.min'_mem (options e B v) (has_top e B v))).2

theorem bucket_mono (e : X ↪o Y) (B : Finset X) : Monotone (bucket e B) := by
  intro v w l
  have m : bucket e B w ∈ options e B w := Finset.min'_mem _ _
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp m).1,l.trans (upper e B w)⟩)

theorem bucket_pin (e : X ↪o Y) (h : u₀ ∈ B) :
    bucket e B (pinAt Y (e u₀)) = ↑u₀ := by
  apply le_antisymm
  · refine Finset.min'_le (options e B (pinAt Y (e u₀))) (↑u₀) ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h,rfl⟩),le_rfl⟩
  exact e.withTopMap.le_iff_le.mp (fence_le.mp (upper e B (pinAt Y (e u₀))))

def recoverable (e : X ↪o Y) (B : Finset X) (R : Finset (Room Y)) :=
  ∀ v ∈ R, ∃ a ∈ B, pinAt Y (e a) = v

theorem bucket_strict (h : recoverable e B R) (m : c ∈ R) (l : c < c') :
    bucket e B c < bucket e B c' := by
  obtain ⟨a,t,rfl⟩ := h _ m
  rw [bucket_pin e t]
  have r := l.trans_le (upper e B c')
  exact lt_of_not_ge fun w => r.not_ge (fence_le.mpr (e.withTopMap.monotone w))

def assign (e : X ↪o Y) (B : Finset X) (R F₀ : Finset (Room Y)) (a : F₀) : Room X :=
  toLex (bucket e B a, if a.val ∈ R then ⊤ else ↑(pos F₀ a))

theorem assign_mono (h : recoverable e B R) (F₀ : Finset (Room Y)) :
    StrictMono (assign e B R F₀) := by
  intro a b l
  apply Prod.Lex.lt_iff'.mpr
  refine ⟨bucket_mono e B l.le,fun eq => ?_⟩
  change (if a.val ∈ R then (⊤ : WithTop ℕ) else ↑(pos F₀ a)) <
    (if b.val ∈ R then (⊤ : WithTop ℕ) else ↑(pos F₀ b))
  have r : a.val ∉ R := fun m => (bucket_strict h m l).ne eq
  rw [if_neg r]
  split
  · exact WithTop.coe_lt_top _
  exact WithTop.coe_lt_coe.mpr (pos_less a.property l)

def alloc (h : recoverable e B R) (F₀ : Finset (Room Y)) : F₀ ↪o Room X :=
  OrderEmbedding.ofStrictMono _ (assign_mono h F₀)

theorem assigned (h : recoverable e B R) (a : F₀) (m : a.val ∈ R) :
    ∃ x, alloc h F₀ a = pinAt X x ∧ pinAt Y (e x) = a.val := by
  obtain ⟨x,t,g⟩ := h _ m
  refine ⟨x,?_,g⟩
  change toLex (bucket e B a.val, if a.val ∈ R then (⊤ : WithTop ℕ) else ↑(pos F₀ a)) = _
  rw [if_pos m,←g,bucket_pin e t]
  rfl

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bucket_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bucket_pin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bucket_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.assign_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.assigned
