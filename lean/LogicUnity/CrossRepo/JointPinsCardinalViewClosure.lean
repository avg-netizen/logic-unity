import LogicUnity.CrossRepo.JointPinsCardinalViewCorrespond

/-!
# The two closures correspond bijectively

The closure on the rank side can be described using a whole
bounded cut at a time. No elementary-map or movement hypothesis
is needed in its definition.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v w

namespace Ground
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Rank
open ZFSet Ordinal Order Horizon
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "A" => universeAlgebra ho
local notation "B" => Horizon.algebra (horizon ho)
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}

namespace Completion
open RealizeDyadicSlots RealizeDyadicApplication Filter
variable (z : (universeAlgebra ho).A)
local notation "γ" => gamma B z.val
local notation "P" => position z.val z.prop
local notation "W" => applied z.val
variable {L : Leveled} {s t : LTerm} {p q n m : ℕ}
variable {e r' : ℕ → LTerm} {f g : ℕ → ℕ} {F G : Space o → Space o}

def Approximable (F : Space o → Space o) := ∀ n, ∃ t : LTerm, Same z n F (W t).val

theorem rank_iff (L : Leveled) : Approximable z F ↔ ∃ f, Represents z L f F := by
  constructor
  · intro h
    choose e u using h
    have t : OnObjects z e F := by
      intro x
      obtain ⟨n,w⟩ := region z x
      exact (eventually_ge_atTop n).mono fun k l => u k x
        (raise w ((RealizeAbstractTables.strict B z.val).monotone l))
    obtain ⟨f,k⟩ := converges_of_objects z L t
    exact ⟨f,e,k,t⟩
  rintro ⟨f,e,h,t⟩ n
  obtain ⟨k,w⟩ := ((uniform_iff z L).mpr t n).exists
  exact ⟨e k,w⟩

theorem closed_iff : RealizeClosedShifts.Closed L f ↔ ∃ F, Represents z L f F := by
  constructor
  · rintro ⟨e,t⟩
    obtain ⟨F,u⟩ := limit z t
    exact ⟨F,e,t,objects z u⟩
  rintro ⟨F,e,t,_⟩
  exact ⟨e,t⟩

noncomputable def extend (t : RealizeClosedShifts.Closed L f) : Space o → Space o :=
  ((closed_iff z).mp t).choose

theorem represents (t : RealizeClosedShifts.Closed L f) : Represents z L f (extend z t) :=
  ((closed_iff z).mp t).choose_spec

theorem elementary (t : RealizeClosedShifts.Closed L f) : Strong (extend z t) := by
  obtain ⟨e,_,u⟩ := represents z t
  exact strong z u

theorem faithful (t : RealizeClosedShifts.Closed L f) (u : RealizeClosedShifts.Closed L g) :
    extend z t = extend z u ↔ f = g := by
  constructor
  · intro h
    exact same_slots z (represents z t) (h.symm ▸ represents z u)
  rintro rfl
  rfl

theorem extends_word (L : Leveled) (t : LTerm) :
    extend z (RealizeClosedShifts.word L t) = (W t).val :=
  same_objects z (represents z _) ⟨fun _ => t,fun _ => Eventually.of_forall fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => rfl⟩

theorem onto (L : Leveled) :
    Approximable z F ↔ ∃ f, ∃ t : RealizeClosedShifts.Closed L f, extend z t = F := by
  rw [rank_iff z L]
  constructor
  · rintro ⟨f,q⟩
    have t := (closed_iff z).mpr ⟨F,q⟩
    exact ⟨f,t,same_objects z (represents z t) q⟩
  rintro ⟨f,t,rfl⟩
  exact ⟨f,represents z t⟩

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.rank_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.closed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.represents
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.extends_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.onto
