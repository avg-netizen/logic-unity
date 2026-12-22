import LogicUnity.CrossRepo.JointPinsWellorderDirectAction
import LogicUnity.CrossRepo.JointPinsWellorderDirectEdges

/-!
# Evaluation of a code at points from larger supports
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

def Represents (i : Height z X) (r : Stage z X) (u : Move z X) :=
  ∀ x y, Edge r x y ↔ Mem x (point z i) ∧ action z u x = y

def Codes (d : Set.Iio o) (r : Space o) (u : Self ho) :=
  ∀ x y, Edge r x y ↔ Mem x (V d) ∧ u.val.val x = y

theorem codes_graph (u : R) (d : O) : Codes d (graphAt u.val d) u :=
  fun _ _ => edge_space.trans (graphAt_iff _ _)

theorem codes_read {u : Self ho} {d : Set.Iio o} {r : Space o} (h : Codes d r u) :
    (H).Represents d r u.val.val := by
  intro x t
  exact read_eq (edge_space.mp ((h x _).mpr ⟨t,rfl⟩))
    (fun _ e => ((h x _).mp (edge_space.mpr e)).2.symm)

def Valid (ho : IsSuccPrelimit o) (d r : M) :=
  ∀ x y, Edge r x y ↔ Mem x d ∧ RawValue ho r x y

theorem map_valid (ho : IsSuccPrelimit o) (f : M ↪ₑ[membership] N) (d r : M) :
    Valid ho d r ↔ Valid ho (f d) (f r) := by
  have t : Shared (fun c : Fin 2 → M => Valid ho (c 0) (c 1))
      (fun c : Fin 2 → N => Valid ho (c 0) (c 1)) := by
    unfold Valid
    apply Shared.all
    apply Shared.all
    exact Shared.iff (Shared.edge _ _ _)
      (Shared.conj (Shared.member _ _) (Shared.raw ho _ _ _))
  exact t.transfer f ![d,r]

theorem codes_valid {u : Self ho} {d : Set.Iio o} {r : Space o} (h : Codes d r u) :
    Valid ho (V d) r := by
  intro x y
  rw [h,raw_space]
  exact and_congr_right fun t => by rw [show read r x = u.val.val x from codes_read h x t]

theorem read_place {u : Self ho} {d : Set.Iio o} {r : Space o}
    (h : (H).Represents d r u.val.val) (F : Finset X) (x y : Stage z X)
    (t : Mem x (place z F (V d))) :
    RawValue ho (place z F r) x y ↔ action z ((B X).put F u) x = y := by
  obtain ⟨G,a,b,rfl,rfl⟩ := place_two z x y
  let K := F ∪ G
  have i : F ⊆ K := Finset.subset_union_left
  have j : G ⊆ K := Finset.subset_union_right
  rw [← place_move z j a,← place_move z i,← map_mem,send_point] at t
  rw [← place_move z j a,← place_move z j b,← place_move z i,← map_raw,raw_space,
    action_later z i,(place z K).injective.eq_iff]
  rw [show read (send z F K r) (send z G K a) =
    ((B X).send F K u).val.val (send z G K a) from send_code z (u:=u) h F K _ t]

theorem represents_iff (F : Finset X) (u : R) (d : O) (r : Space o) :
    Represents z ((ordinals z X).put F d) (place z F r) ((B X).put F u) ↔ Codes d r u := by
  constructor
  · intro h x y
    have t := h (place z F x) (place z F y)
    rwa [point_put,← map_edge,← map_mem,action_place,(place z F).injective.eq_iff] at t
  intro h x y
  have t := (map_valid ho (place z F) _ _).mp (codes_valid h)
  rw [point_put,t x y]
  exact and_congr_right fun m => read_place z (u:=u) (codes_read h) F x y m

theorem has_graph (i : Height z X) (u : Move z X) : ∃ r, Represents z i r u := by
  obtain ⟨F,d,a,rfl,rfl⟩ := (ordinals z X).together (B X) i u
  exact ⟨_,(represents_iff z _ _ _ _).mpr (codes_graph a d)⟩

#print axioms codes_graph
#print axioms codes_read
#print axioms map_valid
#print axioms codes_valid
#print axioms read_place
#print axioms represents_iff
#print axioms has_graph

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
