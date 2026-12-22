import LogicUnity.CrossRepo.JointPinsWellorderDirectHeight

/-!
# Well-foundedness is exactly the finite-support test on all levels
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

def Precedes (x y : Height z X) := Mem (point z x) (point z y)

theorem precedes_put (F : Finset X) (i j : O) :
    Precedes z ((ordinals z X).put F i) ((ordinals z X).put F j) ↔ i < j := by
  rw [Precedes,point_put,point_put,← map_mem]
  exact (H).ordinal i j

instance ordered (X : Type) [LinearOrder X] :
    IsStrictTotalOrder (Height z X) (Precedes z) where
  irrefl x := by
    obtain ⟨F,i,rfl⟩ := (ordinals z X).full x
    exact fun h => lt_irrefl _ ((precedes_put z F i i).mp h)
  trans x y w := by
    obtain ⟨F,i,j,k,rfl,rfl,rfl⟩ := (ordinals z X).three (ordinals z X) (ordinals z X) x y w
    rw [precedes_put,precedes_put,precedes_put]
    exact lt_trans
  trichotomous x y := by
    obtain ⟨F,i,j,rfl,rfl⟩ := (ordinals z X).together (ordinals z X) x y
    rw [precedes_put,precedes_put]
    exact fun h t => congrArg _ (le_antisymm (le_of_not_gt t) (le_of_not_gt h))

noncomputable instance linear (X : Type) [LinearOrder X] : LinearOrder (Height z X) := by
  classical
  exact linearOrderOfSTO (Precedes z)

theorem put_lt (F : Finset X) (i j : O) :
    (ordinals z X).put F i < (ordinals z X).put F j ↔ i < j := precedes_put z F i j

theorem ht_strict {x y : Stage z X} (e : Mem x y) : height z x < height z y := by
  obtain ⟨F,u,v,rfl,rfl⟩ := place_two z x y
  rw [height_place,height_place,put_lt]
  exact ZFSet.rank_lt_of_mem ((map_mem _ _ _).mpr e : Mem u v)

theorem level_at {x : Stage z X} : Level ho x ↔ ∃ i, point z i = x := by
  constructor
  · obtain ⟨F,u,rfl⟩ := place_full z x
    intro l
    obtain ⟨i,rfl⟩ := (level_space ho _).mp ((map_level ho (place z F) u).mpr l)
    exact ⟨_,point_put z F i⟩
  rintro ⟨y,rfl⟩
  obtain ⟨F,i,rfl⟩ := (ordinals z X).full y
  rw [point_put]
  exact (map_level ho (place z F) _).mp (level_point ho _)

theorem rank_lt_level (x : Stage z X) (i : Height z X) :
    height z x < i ↔ Mem x (point z i) := by
  obtain ⟨F,u,j,rfl,rfl⟩ := (system z X).together (ordinals z X) x i
  rw [← place_eq,height_place,put_lt,point_put,← map_mem,ht_lt]

def Sound (X : Type) [LinearOrder X] := WellFounded (@Mem (Stage z X) _)

theorem sound_height (X : Type) [LinearOrder X] :
    Sound z X ↔ WellFoundedLT (Height z X) := by
  constructor
  · exact fun h => ⟨InvImage.wf (point z) h⟩
  intro h
  exact Subrelation.wf (fun {_ _} m => ht_strict z m) (InvImage.wf (height z) wellFounded_lt)

/-- Compare two raw names after inserting the missing positions of the union. -/
def Less (p q : Finset X × Set.Iio o) :=
  (ordinals z X).send p.1 (p.1 ∪ q.1) p.2 < (ordinals z X).send q.1 (p.1 ∪ q.1) q.2

theorem less_iff (p q : Finset X × Set.Iio o) :
    Less z p q ↔ (ordinals z X).put p.1 p.2 < (ordinals z X).put q.1 q.2 := by
  rw [Less,← put_lt z (p.1 ∪ q.1),(ordinals z X).move Finset.subset_union_left,
    (ordinals z X).move Finset.subset_union_right]

theorem exact_test (X : Type) [LinearOrder X] :
    Sound z X ↔ WellFounded (Less z (X:=X)) := by
  rw [sound_height]
  constructor
  · intro h
    exact Subrelation.wf (fun {p q} => (less_iff z p q).mp)
      (InvImage.wf (fun p : Finset X × Set.Iio o => (ordinals z X).put p.1 p.2) wellFounded_lt)
  intro h
  choose F d u using (ordinals z X).full
  refine ⟨Subrelation.wf ?_ (InvImage.wf (fun x => (F x,d x)) h)⟩
  intro x y l
  apply (less_iff z _ _).mpr
  change (ordinals z X).put (F x) (d x) < (ordinals z X).put (F y) (d y)
  rwa [u,u]

#print axioms precedes_put
#print axioms ordered
#print axioms put_lt
#print axioms ht_strict
#print axioms level_at
#print axioms rank_lt_level
#print axioms sound_height
#print axioms less_iff
#print axioms exact_test

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
