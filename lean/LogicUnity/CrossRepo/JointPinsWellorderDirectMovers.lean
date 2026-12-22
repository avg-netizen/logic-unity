import LogicUnity.CrossRepo.JointPinsWellorderDirectGraphs

/-!
# All moving rank maps at the finite-support limit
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

abbrev Move (X : Type) [LinearOrder X] := (B X).Total

theorem application_ok : (B X).Compatible (B X)
    (fun F u v => (B X).put F ((A).app u v)) :=
  (jumps).binary_compatible (jumps) (jumps) X (A).app (fun _ _ _ => ((A).ld _ _ _).symm)

theorem compose_ok : (B X).Compatible (B X)
    (fun F u v => (B X).put F ((C).comp u v)) :=
  (jumps).binary_compatible (jumps) (jumps) X (C).comp
    (fun _ _ _ => ((universeLaws ho).right _ _ _).symm)

theorem action_ok : (B X).Compatible (system z X)
    (fun F u x => place z F (u.val.val x)) :=
  (jumps).binary_compatible (objects z) (objects z) X (fun u x => u.val.val x)
    (fun i u x => (represented (D i).val u.val).intertwine x)

theorem critical_ok : (B X).Unary
    (fun F u => (ordinals z X).put F ((A).crit u)) :=
  (jumps).unary_compatible (heights z) X (A).crit (fun _ _ => (A).crit_app _ _)

theorem index_ok : (B X).Compatible (ordinals z X)
    (fun F u i => (ordinals z X).put F ((A).act u i)) :=
  (jumps).binary_compatible (heights z) (heights z) X (A).act
    (fun _ _ _ => (A).act_app _ _ _)

noncomputable def application : Move z X → Move z X → Move z X := (application_ok z).desc
noncomputable def compose : Move z X → Move z X → Move z X := (compose_ok z).desc
noncomputable def action : Move z X → Stage z X → Stage z X := (action_ok z).desc
noncomputable def critical : Move z X → Height z X := (critical_ok z).desc
noncomputable def onLevels : Move z X → Height z X → Height z X := (index_ok z).desc

theorem application_put (F : Finset X) (u v : R) :
    application z ((B X).put F u) ((B X).put F v) = (B X).put F ((A).app u v) :=
  (application_ok z).put F u v

theorem compose_put (F : Finset X) (u v : R) :
    compose z ((B X).put F u) ((B X).put F v) = (B X).put F ((C).comp u v) :=
  (compose_ok z).put F u v

theorem action_place (F : Finset X) (u : R) (x : Space o) :
    action z ((B X).put F u) (place z F x) = place z F (u.val.val x) :=
  (action_ok z).put F u x

theorem critical_put (F : Finset X) (u : R) :
    critical z ((B X).put F u) = (ordinals z X).put F ((A).crit u) :=
  (critical_ok z).put F u

theorem onLevels_put (F : Finset X) (u : R) (i : O) :
    onLevels z ((B X).put F u) ((ordinals z X).put F i) = (ordinals z X).put F ((A).act u i) :=
  (index_ok z).put F u i

theorem action_injective : Function.Injective (action z (X:=X)) := by
  intro u v e
  obtain ⟨F,a,b,rfl,rfl⟩ := (B X).together (B X) u v
  apply congrArg
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have t := congrFun e (place z F x)
  rw [action_place,action_place] at t
  exact (place z F).injective t

#print axioms application_put
#print axioms compose_put
#print axioms action_place
#print axioms critical_put
#print axioms onLevels_put
#print axioms action_injective

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
