import LogicUnity.CrossRepo.JointPinsWellorderDemandStrict
import LogicUnity.CrossRepo.JointPinsWellorderDirectAlgebra

/-!
# Intrinsic finite demand profiles on all levels of the membership limit
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
noncomputable def zeroAt : O := ⟨0,(kappa_pos z 0).trans (κ 0).prop⟩
local notation "origin" => zeroAt z

noncomputable def profile (F : Finset X) (a : O) (c : X) : O :=
  if c ∈ F then demand z a (pos F c) else origin

theorem profile_fresh (v : x ∉ F) (a : O) :
    profile z (insert x F) ((U) (pos F x) a) = profile z F a := by
  funext c
  by_cases t : c = x
  · subst c
    rw [profile,if_pos (Finset.mem_insert_self ..),pos_left le_rfl,demand_hole,
      profile,if_neg v]
    rfl
  by_cases h : c ∈ F
  · rw [profile,if_pos (Finset.mem_insert_of_mem h),new_pos v h,demand_skip,profile,if_pos h]
  rw [profile,if_neg (by simp [t,h]),profile,if_neg h]

theorem profile_word (l : Insertions F G w) (a : O) :
    profile z G (routeAt w a) = profile z F a := by
  induction l with
  | nil => rfl
  | next _ v ih => exact (profile_fresh z v _).trans ih

theorem put_word (l : Insertions F G w) (a : O) :
    (R).put G (routeAt w a) = (R).put F a := by
  induction l with
  | nil => rfl
  | next _ v ih => exact (Stages.jump_put (heights z) v _).trans ih

theorem send_word (l : Insertions F G w) (a : O) :
    (R).send F G a = routeAt w a :=
  (level_strict z G).injective (((R).move l.sub a).trans (put_word z l a).symm)

theorem profile_ok : (R).Unary (profile z) := by
  intro F G l a
  obtain ⟨w,t⟩ := insertions_exist l
  rw [send_word z t,profile_word z t]

noncomputable def need : Height z X → X → O := (profile_ok z).desc

theorem need_put (F : Finset X) (a : O) :
    need z ((R).put F a) = profile z F a := (profile_ok z).put F a

theorem need_inside (a : O) (m : c ∈ F) :
    need z ((R).put F a) c = demand z a (pos F c) := by
  rw [need_put,profile,if_pos m]

theorem need_outside (a : O) (m : c ∉ F) :
    need z ((R).put F a) c = origin := by rw [need_put,profile,if_neg m]

theorem need_finite (a : Height z X) : {c | need z a c ≠ origin}.Finite := by
  obtain ⟨F,i,rfl⟩ := (R).full a
  exact F.finite_toSet.subset (fun c h => Classical.byContradiction fun u => h (need_outside z i u))

theorem need_iff (ρ : X → O) (F : Finset X) (a : O) :
    need z ((R).put F a) ≤ ρ ↔ FitsAt z ρ F a := by
  refine ⟨fun h c l => (need_inside z a l).symm.trans_le (h c),?_⟩
  intro h c
  by_cases m : c ∈ F
  · exact (need_inside z a m).trans_le (h _ m)
  rw [need_outside z a m]
  exact show (0 : Ordinal) ≤ (ρ c).val from bot_le

#print axioms profile_fresh
#print axioms profile_word
#print axioms put_word
#print axioms send_word
#print axioms profile_ok
#print axioms need_put
#print axioms need_inside
#print axioms need_outside
#print axioms need_finite
#print axioms need_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
