import LogicUnity.CrossRepo.JointPinsWellorderDirectRank

/-!
# Every rank level and every object rank commute with insertion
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

noncomputable def ht (x : Space o) : O := ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩

theorem ht_point (i : O) : ht (V i) = i := Subtype.ext (ZFSet.rank_vonNeumann _)

theorem ht_lt {x : Space o} {i : O} : ht x < i ↔ Mem x (V i) := rank_lt.symm

theorem move_rank (e : RankEmbedding o) (x : Space o) (j : O)
    (q : e (V (ht x)) = V j) (ho : IsSuccPrelimit o) : ht (e x) = j := by
  have t : Shared
      (fun c : Fin 2 → Space o => ∀ a, Level ho a → (Mem (c 0) a ↔ Mem (c 1) a))
      (fun c : Fin 2 → Space o => ∀ a, Level ho a → (Mem (c 0) a ↔ Mem (c 1) a)) := by
    apply Shared.all
    exact Shared.imp (Shared.level ho _) (Shared.iff (Shared.member _ _) (Shared.member _ _))
  have r : ∀ a, Level ho a → (Mem x a ↔ Mem (V (ht x)) a) := by
    intro a l
    obtain ⟨i,rfl⟩ := (level_space ho _).mp l
    exact ht_lt.symm.trans ((horizon ho).ordinal ..).symm
  have s : ∀ a, Level ho a → (Mem (e x) a ↔ Mem (e (V (ht x))) a) :=
    (t.transfer e ![x,V (ht x)]).mp r
  rw [q] at s
  have v : ∀ i, ht (e x) < i ↔ j < i :=
    fun i => ht_lt.trans ((s _ (level_point ho i)).trans ((horizon ho).ordinal ..))
  exact le_antisymm (le_of_not_gt fun l => lt_irrefl _ ((v _).mpr l))
    (le_of_not_gt fun l => lt_irrefl _ ((v _).mp l))

noncomputable def heights : Insertion (Set.Iio o) where
  jump i := Horizon.index (D i).val
  diamond {i j} h p := by
    apply (show Function.Injective (levels o) from Function.LeftInverse.injective ht_point)
    change (H).point _ = (H).point _
    rw [point_index,point_index,point_index,point_index]
    exact congrFun (Reindex.commute z h).symm _

theorem jump_ht (i : ℕ) (x : Space o) :
    ht ((objects z).jump i x) = (heights z).jump i (ht x) :=
  move_rank (Strong.embedding (D i).prop) x _ (point_index (D i).val _).symm ho

theorem jump_point (i : ℕ) (d : O) :
    V ((heights z).jump i d) = (objects z).jump i (V d) :=
  point_index (D i).val d

noncomputable abbrev ordinals (X : Type) [LinearOrder X] := (heights z).diagram X
abbrev Height (X : Type) [LinearOrder X] := (ordinals z X).Total

theorem send_ht (F G : Finset X) (x : Space o) :
    (ordinals z X).send F G (ht x) = ht (send z F G x) :=
  (objects z).unary (heights z) ht (jump_ht z) F G x

theorem send_point (F G : Finset X) (i : O) :
    send z F G (V i) = V ((ordinals z X).send F G i) :=
  (heights z).unary (objects z) (V) (jump_point z) F G i

noncomputable def height : Stage z X → Height z X :=
  ((objects z).unary_compatible (heights z) X ht (jump_ht z)).desc

noncomputable def point : Height z X → Stage z X :=
  ((heights z).unary_compatible (objects z) X (V) (jump_point z)).desc

theorem height_place (F : Finset X) (x : Space o) :
    height z (place z F x) = (ordinals z X).put F (ht x) :=
  ((objects z).unary_compatible (heights z) X ht (jump_ht z)).put F x

theorem point_put (F : Finset X) (i : O) :
    point z ((ordinals z X).put F i) = place z F (V i) :=
  ((heights z).unary_compatible (objects z) X (V) (jump_point z)).put F i

theorem retract : Function.LeftInverse (height z (X:=X)) (point z) := by
  intro h
  obtain ⟨F,i,rfl⟩ := (ordinals z X).full h
  rw [point_put,height_place,ht_point]

#print axioms ht_point
#print axioms move_rank
#print axioms heights
#print axioms jump_ht
#print axioms send_ht
#print axioms send_point
#print axioms height_place
#print axioms point_put
#print axioms retract

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
