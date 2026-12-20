import LogicUnity.CrossRepo.JointPinsCardinalViewLimit

/-!
# Pointwise convergence of rank terms and slot terms coincide

Reading the moving levels of slots from a rank limit gives back
the limiting slot map, independently of approximants. Conversely
the slot map determines the values of every object.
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

def Represents (L : Leveled) (f : ℕ → ℕ) (F : Space o → Space o) :=
  ∃ e, Converges L e f ∧ OnObjects z e F

theorem point_word (L : Leveled) (t : LTerm) (p : ℕ) :
    (W t).val (V (P p)) = V (P (RealizeDyadicSlots.move L t p)) := by
  rw [position_move]
  exact (Horizon.point_index (W t) _).symm

theorem level_injective : Function.Injective (fun p => V (P p)) :=
  (levels o).injective.comp (position_strict z.val z.prop).injective

theorem converges_of_objects (L : Leveled) (h : OnObjects z e F) :
    ∃ f, Converges L e f := by
  choose j d using fun p => (h (V (P p))).exists
  refine ⟨fun p => RealizeDyadicSlots.move L (e (j p)) p, fun p => ?_⟩
  filter_upwards [h (V (P p))] with k w
  apply level_injective z
  exact (point_word z L _ _).symm.trans
    ((d p).symm.trans (w.trans (point_word z L _ _)))

theorem uniform_iff (L : Leveled) : Uniform z e F ↔ OnObjects z e F := by
  refine ⟨objects z,fun h => ?_⟩
  obtain ⟨f,r⟩ := converges_of_objects z L h
  obtain ⟨G,b⟩ := limit z r
  rw [unique z h (objects z b)]
  exact b

theorem read (h : Represents z L f F) (p : ℕ) :
    F (V (P p)) = V (P (f p)) := by
  obtain ⟨e,t,u⟩ := h
  obtain ⟨k,r,v⟩ := ((t p).and (u (V (P p)))).exists
  rw [v,r,point_word z L]

theorem same_slots (p : Represents z L f F) (q : Represents z L g F) : f = g :=
  funext fun i => level_injective z ((read z p i).symm.trans (read z q i))

theorem same_cut (p : Represents z L f F) (q : Represents z L g G)
    (m : f (mark n .gen) = g (mark n .gen)) : Same z n F G := by
  obtain ⟨e,t,u⟩ := p
  obtain ⟨r,s,v⟩ := q
  obtain ⟨i,w,b⟩ := ((t (mark n .gen)).and ((uniform_iff z L).mpr u n)).exists
  obtain ⟨j,k,d⟩ := ((s (mark n .gen)).and ((uniform_iff z L).mpr v n)).exists
  intro x l
  exact (b x l).trans ((cut_of_last z (w.symm.trans (m.trans k)) x l).trans (d x l).symm)

theorem same_objects (p : Represents z L f F) (q : Represents z L f G) : F = G := by
  funext x
  obtain ⟨n,w⟩ := region z x
  exact same_cut z p q rfl _ w

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.point_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.level_injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.converges_of_objects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.uniform_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.same_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.same_cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.same_objects
