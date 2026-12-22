import LogicUnity.CrossRepo.JointPinsWellorderDirectAction
import LogicUnity.CrossRepo.JointPinsCardinalViewComposition

/-!
# The complete dyadic slots and their arrows inside the membership iteration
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

theorem slot_ok : (Slots X).Unary (fun F i => (ordinals z X).put F (P i)) :=
  (points («D»:=Sys) Gen).unary_compatible (heights z) X (P) (slot_step z L)

noncomputable def slot : S X → Height z X := (slot_ok z L).desc

theorem slot_put (F : Finset X) (i : ℕ) :
    slot z L ((Slots X).put F i) = (ordinals z X).put F (P i) :=
  (slot_ok z L).put _ _

theorem slot_strict : StrictMono (slot z L (X:=X)) := by
  intro x y h
  obtain ⟨F,i,j,rfl,rfl⟩ := (Slots X).together (Slots X) x y
  rw [slot_put,slot_put,put_lt]
  exact position_strict z.val z.prop ((Stages.level_strict _ F).lt_iff_lt.mp h)

theorem slot_cofinal (x : Height z X) (F : Finset X) : ∃ n, x < slot z L ((Slots X).put F n) := by
  obtain ⟨G,d,rfl⟩ := (ordinals z X).full x
  let K := G ∪ F
  let i := (ordinals z X).send G K d
  obtain ⟨n,h⟩ := Completion.high_object z (V i)
  refine ⟨n,?_⟩
  rw [slot_put,← (ordinals z X).move (show G ⊆ K from Finset.subset_union_left),
    ← (ordinals z X).move (show F ⊆ K from Finset.subset_union_right),put_lt]
  exact (((H).ordinal i _).mp h).trans_le (dominates z F K _)

theorem active_ok : (Actives X).Unary (fun F u => (B X).put F (Completion.arrow z u)) := by
  apply (maps («D»:=Sys) Gen).unary_compatible (jumps)
  intro i a
  change Completion.arrow z ((Sys).app (uWord Sys Gen i) a) =
    (A).app (D i) (Completion.arrow z a)
  rw [Completion.application,← u_eval,Completion.term_lift,u_eval]

noncomputable def active : T X → Move z X := (active_ok z L).desc

theorem active_put (F : Finset X) (u : Active L) :
    active z L ((Actives X).put F u) = (B X).put F (Completion.arrow z u) :=
  (active_ok z L).put _ _

theorem rank_cancel : (B X).Cancel := by
  apply Insertion.cancel
  intro i u v t
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply (asEmbedding ho (D i)).injective
  exact ((represented (D i).val u.val).intertwine x).symm.trans
    ((congrArg (fun w : R => w.val.val ((D i).val.val x)) t).trans
      ((represented (D i).val v.val).intertwine x))

theorem active_injective : Function.Injective (active z L (X:=X)) := by
  intro x y h
  obtain ⟨F,u,v,rfl,rfl⟩ := (Actives X).together (Actives X) x y
  rw [active_put,active_put] at h
  exact congrArg _ (Completion.arrow_injective z ((B X).injective (rank_cancel z) F h))

theorem active_crit (u : T X) : slot z L (Stages.crit («D»:=Sys) Gen u) =
    critical z (active z L u) := by
  obtain ⟨F,a,rfl⟩ := (Actives X).full u
  rw [Stages.crit_put,slot_put,active_put,critical_put,Completion.arrow_crit]
  rfl

theorem active_act (u : T X) (x : S X) :
    slot z L (Stages.act («D»:=Sys) Gen u x) = onLevels z (active z L u) (slot z L x) := by
  obtain ⟨F,a,i,rfl,rfl⟩ := (Actives X).together (Slots X) u x
  rw [Stages.act_put,slot_put,slot_put,active_put,onLevels_put,Completion.arrow_act]
  rfl

#print axioms slot_put
#print axioms slot_strict
#print axioms slot_cofinal
#print axioms active_put
#print axioms rank_cancel
#print axioms active_injective
#print axioms active_crit
#print axioms active_act

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
