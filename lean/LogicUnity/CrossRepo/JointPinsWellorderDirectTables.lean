import LogicUnity.CrossRepo.JointPinsWellorderDirectSlots
import LogicUnity.CrossRepo.JointPinsWellorderDirectRoots
import LogicUnity.CrossRepo.JointPinsWellorderDirectUnion

/-!
# The completed table algebra acts faithfully at all supports
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open AppDyadicCritical RealizeAbstractTables RealizeLaverLists
open RealizeClosedShifts
open CardinalGap.Ground.Segment.Rank
variable (L : Leveled)
local notation "P" => position (Subtype.val z) (Subtype.prop z)
local notation "Sys" => RealizeClosedShifts.system L
local notation "Ops" => RealizeClosedShifts.compositions L
local notation "Gen" => gen L
local notation "Slots" => Stages.levels («D»:=Sys) Gen
local notation "Actives" => Stages.arrows («D»:=Sys) Gen
local notation "S" => Position («D»:=Sys) Gen
local notation "T" => Stages.Arrow («D»:=Sys) Gen

theorem active_application (u v : T X) :
    active z L (Stages.app («D»:=Sys) Gen u v) =
      application z (active z L u) (active z L v) := by
  obtain ⟨F,a,b,rfl,rfl⟩ := (Actives X).together (Actives X) u v
  rw [Stages.app_put,active_put,active_put,active_put,application_put,Completion.application]

theorem active_composition (u v : T X) :
    active z L (Stages.comp («D»:=Sys) Gen (RealizeQiUniversality.laws L) u v) =
      compose z (active z L u) (active z L v) := by
  obtain ⟨F,a,b,rfl,rfl⟩ := (Actives X).together (Actives X) u v
  rw [Stages.comp_put,active_put,active_put,active_put,compose_put,Completion.composition]

theorem active_gen (F : Finset X) : active z L ((Actives X).put F Gen) = rootAt z F := by
  rw [active_put,Completion.generator]
  rfl

theorem table_agrees [WellFoundedLT (Height z X)] [WellFoundedLT (S X)] :
    Agrees (Stages.composition X («D»:=Sys) Gen (RealizeQiUniversality.laws L))
      (Stages.factor («D»:=Sys) Gen) (composition X z) (rootAt z) (active z L) (slot z L) where
  generators := active_gen z L
  app := active_application z L
  comp := active_composition z L
  crit := active_crit z L
  act := active_act z L
  inj := active_injective z L
  mono := slot_strict z L

/-- The test on the completed calculus uses just the indicated
suborder of internal levels, even for an ill-founded membership limit. -/
theorem slot_test (X : Type) [LinearOrder X] :
    WellFounded (@Limit.Less X _ Sys Gen) ↔
      WellFoundedLT (Set.range (slot z L (X:=X))) := by
  rw [← Stages.precise]
  let e : S X ≃o Set.range (slot z L (X:=X)) :=
    { toEquiv := Equiv.ofInjective _ (slot_strict z L).injective
      map_rel_iff' := (slot_strict z L).le_iff_le }
  constructor
  · intro h
    exact e.symm.strictMono.wellFoundedLT
  intro h
  exact e.strictMono.wellFoundedLT

variable {z}
theorem active_realization (h : Sound z X) :
    letI : WellFoundedLT (Height z X) := (sound_height z X).mp h
    letI : WellFoundedLT (S X) := (precise _).mpr (h.comparisons L).2
    Agrees (Stages.composition X («D»:=Sys) Gen (RealizeQiUniversality.laws L))
      (Stages.factor («D»:=Sys) Gen) (composition X z) (rootAt z) (active z L) (slot z L) := by
  letI : WellFoundedLT (Height z X) := (sound_height z X).mp h
  letI : WellFoundedLT (S X) := (precise _).mpr (h.comparisons L).2
  exact table_agrees z L

theorem table_union (h : Sound z X) (u v : T X) :
    h.graph (active z L (Stages.app («D»:=Sys) Gen u v)) =
      ZFSet.sUnion (ZFSet.range fun i : Height z X =>
        (h.mover (active z L u) (node h.model (Direct.cut z (active z L v) i))).val) := by
  rw [active_application,h.union]

#print axioms active_application
#print axioms active_composition
#print axioms active_gen
#print axioms table_agrees
#print axioms slot_test
#print axioms active_realization
#print axioms table_union

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
