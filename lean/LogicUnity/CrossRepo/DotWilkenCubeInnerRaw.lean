import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalComplete
import LogicUnity.CrossRepo.DotWilkenHeightRelativeCycle

/-! Raw relative geometry past one cube: the grid restarts at the genuine wall a³+2a. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerRaw
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 rel1_trans rel1_between admissible_epsilon rel1_le)
open RnKappaIndex (Wall Min1 IsLh)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open HeightStopsTerminalCaps (nextEps lt_nextEps nextEps_isEps)
open DotWilkenAckermannEndpointRaw (ackExp raw_ack_cube)
open DotWilkenAckermannEndpointExact (raw_ack_aligned)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenFinitePlanesWall (logend_one_add)
noncomputable section
set_option maxHeartbeats 3800000

theorem cube_crest_lt_next {a : O} (E : IsEps a) :
    a*ackExp a<nextEps a := by
  have T := lt_nextEps a
  have N := nextEps_isEps a
  exact (epsMult₁₉ N).1 T ((epsMult₁₉ N).1 T T)

theorem cube_root_min {a : O} (E : IsEps a) : Min1 (rel1 a) (a*ackExp a) := by
  have A := addIndec_of_eps E
  obtain ⟨K,_⟩ := has_below_nextEps A (NativeMuFirstLevel.nextEps_spec a) (cube_crest_lt_next E)
  rw [←(raw_ack_cube E).1]
  exact relKappa_min1 K

theorem cube_restart_wall {a : O} (E : IsEps a) :
    Wall (rel1 a) (a*(ackExp a+2)) := by
  let x := a*ackExp a
  let b := a*(ackExp a+2)
  have A := (one_lt_of_eps E).pos
  have M := cube_root_min E
  have C := (raw_ack_aligned E).2
  intro y Y z Z R
  by_cases S : y<x
  · exact M y S (rel1_between S.le (C.1 |> rel1_le |>.trans Z.le) R)
  have B := rel1_between (le_of_not_gt S) Y C.1
  exact Z.not_ge (C.2 (rel1_trans A B R))

theorem logend_two_add (d : O) : logend (2+d)=logend d := by
  rw [←show (1:O)+1=2 by norm_num,add_assoc,logend_one_add,logend_one_add]

theorem cube_raw_tail {a d : O} (E : IsEps a) (D0 : 2≤d) (D : d<a) :
    IsLh (rel1 a) (a*(ackExp a+d)) (a*(ackExp a+d)+logend d) := by
  let b := a*(ackExp a+2)
  have Ap := (one_lt_of_eps E).pos
  obtain ⟨u,U⟩ := exists_add_of_le D0
  have Ua : u<a := le_add_self.trans_lt (U.symm.trans_lt D)
  have Q : a*(ackExp a+d)=b+a*u := by rw [U,←add_assoc,mul_add]
  have Log : logend d=logend u := by rw [U,logend_two_add]
  rw [Q,Log,add_assoc]
  apply relative_grid_restart_lh Ap (dvd_mul_right _ _) (cube_restart_wall E)
  rcases eq_zero_or_pos u with rfl|P
  · rw [mul_zero,show logend (0:O)=0 by simp [logend],add_zero]
    exact rel_isLh_zero Ap
  · obtain ⟨k,j,V⟩ := exact_last_power P
    rw [logend_eq_of_last_power V]
    exact (relative_cell_classifier (NativeMuFirstLevel.eps_limit E Ap)
      (Ua.trans_eq E.symm) P k j V).2

theorem cube_raw_tail_min {a d : O} (E : IsEps a) (D0 : 2<d) (D : d<a) :
    Min1 (rel1 a) (a*(ackExp a+d)) := by
  let b := a*(ackExp a+2)
  have Ap := (one_lt_of_eps E).pos
  obtain ⟨u,U⟩ := exists_add_of_le D0.le
  have Ua : u<a := le_add_self.trans_lt (U.symm.trans_lt D)
  have P : 0<u := by
    apply pos_iff_ne_zero.2
    intro V
    rw [V,add_zero] at U
    exact D0.ne' U
  have Q : a*(ackExp a+d)=b+a*u := by rw [U,←add_assoc,mul_add]
  rw [Q]
  apply (relative_grid_restart_min1 Ap (dvd_mul_right _ _) (cube_restart_wall E) (mul_pos Ap P)).2
  exact (relative_cell_classifier_eps E Ua P).choose_spec.2.2

#print axioms cube_restart_wall
#print axioms cube_raw_tail
#print axioms cube_raw_tail_min
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerRaw

