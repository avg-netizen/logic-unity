import LogicUnity.CrossRepo.JointPinsWellorderDirectNoGraph

/-!
# Every bounded part of an earlier action is realized by supported movers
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
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "full" => X ⊕ₗ ℕ

theorem lift_ok (n : ℕ) : (B X).Unary
    (fun F a => (B (X ⊕ₗ ℕ)).put (endSupport F n) a) := by
  intro F G l a
  dsimp only
  rw [← end_send (jumps) F G n]
  exact (B (X ⊕ₗ ℕ)).move (end_mono l n) _

noncomputable def tailMove (n : ℕ) : Move z X → Move z (X ⊕ₗ ℕ) := (lift_ok z n).desc

theorem tailMove_put (n : ℕ) (F : Finset X) (a : R) :
    tailMove z n ((B X).put F a) = (B (X ⊕ₗ ℕ)).put (endSupport F n) a :=
  (lift_ok z n).put _ _

theorem tailMove_action (n : ℕ) (u : Move z X) (x : Stage z X) :
    action z (tailMove z n u) (tailMap z n x) = tailMap z n (action z u x) := by
  obtain ⟨F,a,b,rfl,h⟩ := (B X).together (system z X) u x
  rw [← h,← place_eq,tailMove_put,tail_place,action_place,action_place,tail_place]

theorem tailMove_app (n : ℕ) (u v : Move z X) :
    tailMove z n (application z u v) = application z (tailMove z n u) (tailMove z n v) := by
  obtain ⟨F,a,b,rfl,rfl⟩ := (B X).together (B X) u v
  rw [application_put,tailMove_put,tailMove_put,tailMove_put,application_put]

theorem tailMove_comp (n : ℕ) (u v : Move z X) :
    tailMove z n (compose z u v) = compose z (tailMove z n u) (tailMove z n v) := by
  obtain ⟨F,a,b,rfl,rfl⟩ := (B X).together (B X) u v
  rw [compose_put,tailMove_put,tailMove_put,tailMove_put,compose_put]

theorem eventually_action (u : Move z X) (d : Height z X) :
    ∃ n, ∀ m, n ≤ m → ∀ x, height z x < d →
      action z (tailMove z m u) (block z x) = block z (action z u x) := by
  obtain ⟨n,t⟩ := unbounded z (onLevels z u d)
  refine ⟨n,fun m l x h => ?_⟩
  have v := t.trans_le ((threshold_strict z).monotone l)
  rw [block_eq z x ((h.trans_le (weakly_above z u d)).trans v),tailMove_action,
    block_eq z (action z u x) (n:=m) (by rw [action_height];exact (onLevels_monotone z u h).trans v)]

theorem local_graph (u : Move z X) (d : Height z X) :
    ∃ r : Stage z (X ⊕ₗ ℕ), ∀ x y, Edge r (block z x) (block z y) ↔
      height z x < d ∧ action z u x = y := by
  obtain ⟨r,h⟩ := has_graph z d u
  refine ⟨block z r,fun x y => ?_⟩
  exact (map_edge (blockLeg z) r x y).symm.trans ((h x y).trans
    (and_congr_left' (rank_lt_level z x d).symm))

#print axioms lift_ok
#print axioms tailMove_put
#print axioms tailMove_action
#print axioms tailMove_app
#print axioms tailMove_comp
#print axioms eventually_action
#print axioms local_graph

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
