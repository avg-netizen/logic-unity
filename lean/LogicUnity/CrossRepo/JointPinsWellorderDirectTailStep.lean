import LogicUnity.CrossRepo.JointPinsWellorderDirectTail
import LogicUnity.CrossRepo.JointPinsWellorderDirectBelow
import LogicUnity.CrossRepo.JointPinsWellorderDirectAction

/-!
# The finite tail maps before a block of length omega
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
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}
open RealizeAbstractRestriction
local notation "Y₀" => X ⊕ₗ ℕ

theorem end_send {P : Type*} (s : Insertion P) (F G : Finset X) (n : ℕ) (p : P) :
    (s.diagram (X ⊕ₗ ℕ)).send (endSupport F n) (endSupport G n) p =
      (s.diagram X).send F G p := by
  induction n with
  | zero => exact s.send_map (leftEmb X) F G p
  | succ n ih =>
    exact (defer (F:=endSupport F n) s (tip_high G n) p).trans ih

theorem leg_move (n : ℕ) (F G : Finset X) (l : F ⊆ G) (x : Space o) :
    place z (endSupport G n) (send z F G x) = place z (endSupport F n) x := by
  have t := place_move z (end_mono l n) x
  have e : send z (endSupport F n) (endSupport G n) x = send z F G x :=
    end_send (objects z) _ _ _ _
  rwa [e] at t

noncomputable def tailMap (n : ℕ) : Stage z X ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) :=
  lift z (fun F => place z (endSupport F n)) (leg_move z n)

theorem tail_place (n : ℕ) (F : Finset X) (x : Space o) :
    tailMap z n (place z F x) = place z (endSupport F n) x := lift_place z _ (leg_move z n) _ _

theorem tail_onto (x : Stage z (X ⊕ₗ ℕ)) : ∃ n y, tailMap z n y = x := by
  obtain ⟨G,a,rfl⟩ := place_full z x
  obtain ⟨F,n,h⟩ := tail_full G
  exact ⟨n,place z F (send z G (endSupport F n) a),by rw [tail_place,place_move z h]⟩

theorem tail_start (x : Stage z X) : tailMap z 0 x = push z (leftEmb X) x := by
  obtain ⟨F,u,rfl⟩ := place_full z x
  rw [tail_place,push_place]
  rfl

theorem tail_step (n : ℕ) (x : Stage z X) :
    tailMap z (n+1) (action z ((movers z X).put ∅ (D n)) x) = tailMap z n x := by
  obtain ⟨F,u,rfl⟩ := place_full z x
  rw [action_later z (Finset.empty_subset F),send_shift,tail_place,tail_place,endSupport]
  have h := tip_high F n
  have e := place_move z (Finset.subset_insert (tip X n) (endSupport F n)) u
  have t := fresh_send z (max_fresh h) u
  rw [max_pos h,end_card] at t
  exact (congrArg (place z (insert (tip X n) (endSupport F n))) t.symm).trans e

theorem tail_crit (n : ℕ) :
    critical z ((movers z X).put ∅ (D n)) = threshold z X n := by
  rw [critical_put,crit_uWord]
  rfl

theorem tail_below (n : ℕ) (x : Stage z X) :
    height z (tailMap z n x) < threshold z (X ⊕ₗ ℕ) 0 ↔ height z x < threshold z X n := by
  obtain ⟨F,u,rfl⟩ := place_full z x
  rw [tail_place,height_place,below_threshold,end_card,height_place,← threshold_at z F n,put_lt]

theorem tail_fixed (x : Stage z X) (t : height z x < threshold z X n) :
    tailMap z (n+1) x = tailMap z n x := by
  have e := tail_step z n x
  rw [action_below z _ x (by rw [tail_crit]; exact t)] at e
  exact e

#print axioms end_send
#print axioms leg_move
#print axioms tail_place
#print axioms tail_onto
#print axioms tail_start
#print axioms tail_step
#print axioms tail_crit
#print axioms tail_below
#print axioms tail_fixed

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
