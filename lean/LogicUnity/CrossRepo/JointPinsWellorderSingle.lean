import LogicUnity.CrossRepo.JointPinsWellorderInterior

/-!
# Only the open interval between the empty names 1 and 2 is needed

Suppose that single critical interval is well ordered over X + ω.
The proof uses no well-foundedness elsewhere. The full slot order
over X embeds into the given interval. Consequently the all-orders
test can be restricted to these intervals.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


local notation "D₀" => (initial L)
local notation "j₀" => (root L)
local notation "CP" => (Position (D:=D₀) j₀ X)
local notation "SP" => (Position (D:=Dₛ) zₛ X)
local notation "CPut" => (Diagram.put (levels (D:=D₀) j₀ X))
local notation "SPut" => (Diagram.put (levels (D:=Dₛ) zₛ X))
variable {i n : ℕ} {t : LTerm} {x : X}

def bandsFor (y : Interior L X) : Set (SecondBand L X) :=
  {c | Labelled L y.val c.val}

variable (room : CanAppend X)
include room

theorem bands_exist (y : Interior L X) : (bandsFor L y).Nonempty := by
  obtain ⟨c,h⟩ := label_exists L room y.prop
  exact ⟨⟨c,h.inside L⟩,h⟩

section
variable [WellFoundedLT (SecondBand L X)]

noncomputable def bandRank (room : CanAppend X) (y : Interior L X) : SecondBand L X :=
  wellFounded_lt.min _ (bands_exist L room y)

theorem bandRank_strict : StrictMono (bandRank L room) := by
  intro y z l
  have h : Labelled L z.val (bandRank L room z).val :=
    wellFounded_lt.min_mem (bandsFor L z) (bands_exist L room z)
  obtain ⟨b,hb,d⟩ := label_smaller L room h l
  have w : (⟨b,hb.inside L⟩ : SecondBand L X) ∈ bandsFor L y := hb
  exact lt_of_le_of_lt (wellFounded_lt.min_le w) d

noncomputable def bandOfInterior (room : CanAppend X) : Interior L X ↪o SecondBand L X :=
  OrderEmbedding.ofStrictMono _ (bandRank_strict L room)
end

omit room

noncomputable def bandOfSlots (X : Type) [LinearOrder X]
    [WellFoundedLT (SecondBand L (X ⊕ₗ ℕ))] :
    Position (D:=Dₛ) zₛ X ↪o SecondBand L (X ⊕ₗ ℕ) :=
  (into_interior L X).trans (bandOfInterior L (append_tail X))

theorem slots_from_band (h : WellFoundedLT (SecondBand L (X ⊕ₗ ℕ))) :
    WellFounded (Less (D:=Dₛ) zₛ (X:=X)) := by
  let e := bandOfSlots L X
  refine (precise (X:=X) (D:=Dₛ) zₛ).mp ⟨?_⟩
  exact Subrelation.wf (fun {_ _} t => e.strictMono t) (InvImage.wf e wellFounded_lt)

theorem empty_addresses (X : Type) [LinearOrder X] :
    SecondBand L X = Set.Ioo
      ((levels (D:=D₀) j₀ X).put ∅ 1)
      ((levels (D:=D₀) j₀ X).put ∅ 2) := by
  open AppMovingJumpValuation in
    rw [SecondBand,gate,gate,(sigAt_iff L _ _).mp sigAt_u1,(sigAt_iff L _ _).mp sigAt_u2]

def SingleTest :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X],
    WellFoundedLT (SecondBand L (X ⊕ₗ ℕ))

theorem single_iff :
    SingleTest L ↔ CountableTest (D:=D₀) j₀ := by
  refine ⟨fun h => both L (fun X _ _ _ => slots_from_band L (h X)),?_⟩
  intro h X _ _ _
  haveI : WellFoundedLT (X ⊕ₗ ℕ) :=
    ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  haveI : WellFoundedLT (Position (D:=D₀) j₀ (X ⊕ₗ ℕ)) :=
    (precise _).mpr (from_countable _ h _)
  infer_instance

theorem single_iff_tables :
    SingleTest L ↔ CountableTest (D:=Dₛ) zₛ := (single_iff L).trans (tests_equal L)

theorem critical_single : Critical ↔ ∃ L : Leveled, SingleTest L :=
  exists_congr fun L => (single_iff L).symm

theorem omega_from_band (h : WellFoundedLT (SecondBand L (ℕ ⊕ₗ ℕ))) :
    AppMovingSameCapSubsumes.SameCapBlock L :=
  (first_slots L).mp (slots_from_band L h)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.bandOfSlots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.slots_from_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.empty_addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.single_iff_tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.omega_from_band
