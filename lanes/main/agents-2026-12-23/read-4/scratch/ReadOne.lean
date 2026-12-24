import LogicUnity.CrossRepo.RoadRecoverOne
/-! read-4, first part: the case of one point in my own words, derived from `RoadRecoverOne`. -/
namespace LogicUnity.CrossRepo.RoadRecover.Read4
open LogicUnity.TrackA ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon AppRibbonCopy RealizeLaverLists LaverFBridge RealizeQiSource RealizeAbstractTables
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- The program w, run with the generator z, fixes the ordinal x. -/
def Fixes (z : (universeAlgebra ho).A) (w : Code) (x : Set.Iio o) : Prop :=
  (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w) x = x

/-- A mover is a function on V_o that preserves all visible relations and moves something. -/
example (z : (universeAlgebra ho).A) : Strong z.val.val ∧ MovesObject (asEmbedding ho z) := ⟨z.prop,asEmbedding_moves ho z⟩

/-- **My statement.** For every point x of the one rank there is a point x' of the other, such that for ALL programs at once: w fixes x under z iff w fixes x' under z'. The points may differ. -/
def OnePoint (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A) : Prop :=
  ∀ x : Set.Iio o, ∃ x' : Set.Iio o', ∀ w : Code, Fixes z w x ↔ Fixes z' w x'

theorem mine (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A) : OnePoint z z' := by
  intro x
  let P : Pattern Unit := ⟨fun _ _ => False,fun w _ _ => Fixes z w x⟩
  have h : Observes (universeComp ho) z Set.univ P := ⟨fun _ => x,fun _ _ => iff_of_false (lt_irrefl _) id,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨y,_,k⟩ := (one_invariant z z' Set.univ P).mp h
  exact ⟨y (),fun w => (k w trivial () ()).symm⟩

/-- Back: my statement in both directions gives the theorem on patterns, for every set of programs. -/
theorem back {z : (universeAlgebra ho).A} {z' : (universeAlgebra ho').A} (h : OnePoint z z') (h' : OnePoint z' z) (W : Set Code) (P : Pattern Unit) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P := by
  constructor
  · rintro ⟨x,a,b⟩
    obtain ⟨y,k⟩ := h (x ())
    exact ⟨fun _ => y,fun _ _ => (iff_of_false (lt_irrefl _) (lt_irrefl _)).trans (a () ()),fun w hw _ _ => (k w).symm.trans (b w hw () ())⟩
  · rintro ⟨x,a,b⟩
    obtain ⟨y,k⟩ := h' (x ())
    exact ⟨fun _ => y,fun _ _ => (iff_of_false (lt_irrefl _) (lt_irrefl _)).trans (a () ()),fun w hw _ _ => (k w).symm.trans (b w hw () ())⟩

/-- Every program is itself a mover, so it fixes exactly the points below its critical point. -/
theorem below (z : (universeAlgebra ho).A) (w : Code) (x : Set.Iio o) :
    Fixes z w x ↔ x < (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w) := fixed_iff _ x

/-- Not empty of content: some program is moved at some point and fixed at another. -/
theorem both (z : (universeAlgebra ho).A) : (∃ x, Fixes z Code.gen x) ∧ ∃ x, ¬ Fixes z Code.gen x := by
  obtain ⟨⟨P,⟨x,_,k⟩,p⟩,⟨Q,⟨y,_,l⟩,q⟩⟩ := one_both z
  exact ⟨⟨x (),(k _ rfl () ()).mpr p⟩,⟨y (),fun h => q ((l _ rfl () ()).mp h)⟩⟩

/-- Empty case: if no mover of the rank exists, there is nothing to say; the theorem does not give one. The rank 0 has none. -/
theorem none_at_zero (h0 : IsSuccPrelimit (0 : Ordinal.{u})) : IsEmpty (universeAlgebra h0).A :=
  ⟨fun z => not_lt_zero (Set.mem_Iio.mp ((universeAlgebra h0).crit z).prop)⟩
end LogicUnity.CrossRepo.RoadRecover.Read4
#print axioms LogicUnity.CrossRepo.RoadRecover.Read4.mine
#print axioms LogicUnity.CrossRepo.RoadRecover.Read4.back
#print axioms LogicUnity.CrossRepo.RoadRecover.Read4.both
