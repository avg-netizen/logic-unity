import LogicUnity.CrossRepo.JointPinsWellorderDirectMovers

/-!
# Faithful elementary action on the membership limit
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

theorem action_later {F G : Finset X} (h : F ⊆ G) (u : R) (x : Space o) :
    action z ((B X).put F u) (place z G x) =
      place z G (((B X).send F G u).val.val x) := by
  rw [← (B X).move h u,action_place]

theorem action_copy (u : Move z X) (F : Finset X) :
    ∃ e : Space o ↪ₑ[membership] Stage z X, ∀ x, action z u (place z F x) = e x := by
  obtain ⟨G,v,rfl⟩ := (B X).full u
  let K := G ∪ F
  let w := (B X).send G K v
  refine ⟨(place z K).comp ((asEmbedding ho w).comp (send z F K)),?_⟩
  intro x
  rw [← place_move z (show F ⊆ K from Finset.subset_union_right) x,
    action_later z (show G ⊆ K from Finset.subset_union_left)]
  rfl

noncomputable def elementary (u : Move z X) : Stage z X ↪ₑ[membership] Stage z X := by
  choose f h using action_copy z u
  exact ⟨action z u, fun _ => check_on_copies z _ f h⟩

theorem elementary_apply (u : Move z X) (x : Stage z X) :
    elementary z u x = action z u x := rfl

theorem action_compose (u v : Move z X) (x : Stage z X) :
    action z (compose z u v) x = action z u (action z v x) := by
  obtain ⟨F,a,b,c,rfl,rfl,t⟩ := (B X).three (B X) (system z X) u v x
  rw [← t,← place_eq,compose_put,action_place,action_place,action_place]
  rfl

theorem action_app (u v : Move z X) (x : Stage z X) :
    action z (application z u v) (action z u x) = action z u (action z v x) := by
  obtain ⟨F,a,b,c,rfl,rfl,t⟩ := (B X).three (B X) (system z X) u v x
  rw [← t,← place_eq,application_put,action_place,action_place,action_place,action_place]
  exact congrArg (place z F) ((represented a.val b.val).intertwine c)

theorem action_point (u : Move z X) (i : Height z X) :
    action z u (point z i) = point z (onLevels z u i) := by
  obtain ⟨F,a,d,rfl,rfl⟩ := (B X).together (ordinals z X) u i
  rw [point_put,onLevels_put,point_put,action_place]
  exact congrArg (place z F) (point_index a.val d).symm

theorem action_height (u : Move z X) (x : Stage z X) :
    height z (action z u x) = onLevels z u (height z x) := by
  obtain ⟨F,a,y,rfl,t⟩ := (B X).together (system z X) u x
  rw [← t,← place_eq,action_place,height_place,height_place,onLevels_put]
  exact congrArg _ (move_rank (asEmbedding ho a) y _ (point_index a.val _).symm ho)

theorem action_below (u : Move z X) (x : Stage z X) (l : height z x < critical z u) :
    action z u x = x := by
  obtain ⟨F,a,y,rfl,t⟩ := (B X).together (system z X) u x
  rw [← t,← place_eq,height_place,critical_put,put_lt] at l
  rw [← t,← place_eq,action_place]
  exact congrArg (place z F) (Strong.below_obj (a:=a.val) a.prop (ht_lt.mp l))

theorem action_critical (u : Move z X) :
    critical z u < onLevels z u (critical z u) := by
  obtain ⟨F,a,rfl⟩ := (B X).full u
  rw [critical_put,onLevels_put,put_lt]
  exact (A).crit_lt a

theorem action_moves (u : Move z X) :
    action z u (point z (critical z u)) ≠ point z (critical z u) := by
  rw [action_point,(retract z).injective.ne_iff]
  exact (action_critical z u).ne'

#print axioms action_later
#print axioms action_copy
#print axioms elementary
#print axioms action_compose
#print axioms action_app
#print axioms action_point
#print axioms action_height
#print axioms action_below
#print axioms action_critical
#print axioms action_moves

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
