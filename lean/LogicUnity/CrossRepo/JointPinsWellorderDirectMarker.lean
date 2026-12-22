import LogicUnity.CrossRepo.JointPinsWellorderDirectGate

/-!
# The earlier thresholds and the objects below them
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

noncomputable def marker (a : X) : Height z X := (Shift).put {a} (κ 0)

theorem marker_at (h : a ∈ F) :
    (Shift).put F (κ (pos F a)) = marker z a := by
  obtain ⟨G,rfl⟩ : ∃ G : Finset X, F = insert a G := ⟨F,(Finset.insert_eq_of_mem h).symm⟩
  clear h
  induction G using Finset.induction_on with
  | empty => rw [pos_left le_rfl]; simp [pos,marker]
  | insert b F fresh ih =>
    by_cases v : a = b
    · subst b
      rw [Finset.insert_idem]
      exact ih
    rw [Finset.insert_comm]
    have u : a ∈ insert a F := Finset.mem_insert_self ..
    have fresh' : b ∉ insert a F := by simp [Ne.symm v,fresh]
    have t := Stages.jump_put (heights z) fresh' (κ (pos (insert a F) a))
    change (Shift).put _ ((A).act (D (pos (insert a F) b)) _) = _ at t
    rw [orbit_shift] at t
    rcases lt_or_gt_of_ne v with l|l
    · rw [if_pos (pos_less u l)] at t
      rw [pos_left l.le]
      exact t.trans ih
    rw [if_neg (pos_mono (insert a F) l.le).not_gt] at t
    rw [pos_right fresh' l]
    exact t.trans ih

theorem marker_strict : StrictMono (marker z (X:=X)) := by
  intro a b l
  let F : Finset X := {a,b}
  have p : a ∈ F := by simp [F]
  have q : b ∈ F := by simp [F]
  rw [← marker_at z p,← marker_at z q,put_lt]
  exact kappa_strictMono A z (pos_less p l)

theorem marker_before (a : X) : marker z a < threshold z X 0 := by
  rw [marker,below_threshold,Finset.card_singleton]
  exact kappa_strictMono A z (by decide)

theorem marker_cofinal [Nonempty X] [NoMaxOrder X] (x : Height z X)
    (h : x < threshold z X 0) : ∃ a, x < marker z a := by
  obtain ⟨F,d,rfl⟩ := (Shift).full x
  obtain ⟨a,t⟩ := after F
  rw [below_threshold] at h
  refine ⟨a,?_⟩
  rw [← marker_at z (Finset.mem_insert_self a F),pos_left le_rfl,
    ← (Shift).move (Finset.subset_insert a F) d,put_lt,fresh_level z (max_fresh t),
    max_pos t,(A).crit_fix _ _ (by rw [crit_uWord];exact h)]
  exact h

theorem below_marker (a : X) (F : Finset X) (d : O) :
    (Shift).put F d < marker z a ↔ d < κ (pos F a) := by
  by_cases h : a ∈ F
  · rw [← marker_at z h,put_lt]
  rw [← marker_at z (Finset.mem_insert_self a F),pos_left le_rfl,
    ← (Shift).move (Finset.subset_insert a F) d,put_lt,fresh_level z h]
  constructor
  · exact fun l => ((A).act_strictMono _).le_apply.trans_lt l
  intro t
  rw [(A).crit_fix _ _ (by rw [crit_uWord];exact t)]
  exact t

#print axioms below_marker
#print axioms marker_at
#print axioms marker_strict
#print axioms marker_before
#print axioms marker_cofinal

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
