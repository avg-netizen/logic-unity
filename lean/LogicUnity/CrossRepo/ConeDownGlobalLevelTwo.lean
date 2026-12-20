import LogicUnity.CrossRepo.ConeDownGlobalTower

/-!
# CONE Down at level two

The global family diagonal supplies the initial strength of the level-two
tree. Self-application and the pending comparison reach the cap. The resulting
level-one operator reflects along its dyadic orbit. Reading the rank in the
original multi-stage test gives `TopBridge 2 2` and hence `L 2 < H 5`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobal

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownLaneSTower (dyadic_bill_cofinal capN_two_eq_nfp)
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)

theorem strong_seed {t : O} {T : T₂} (h : Strong t T) :
    Strong (bill t t) (seedK 2 T) := by
  intro m
  apply (stage m).project (h (m + 1) le_rfl (all_any _) (h m))
  rintro w _ _ rfl
  exact ⟨_, ⟨T, rfl, T, rfl, rfl⟩, (stage m).refl w _⟩

theorem strong_tower {t : O} {T : T₂} (h : Strong t T) :
    Strong (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK 2) .z T) := by
  let f : O → O := fun u => bill u u
  have it (j : ℕ) : Strong (f^[j] t) ((seedK 2)^[j] T) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact strong_seed ih
  intro m
  have sub (n : ℕ) : PartK 0 (stage m).r (stage m).R
      (one (nodeF (seedK 2) .z T)) 0 (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, it (2 ^ (n + 1)) m, ?_⟩
    rintro w _ _ rfl
    refine ⟨_, rfl, ?_⟩
    rw [stage_rel]
    exact fun _ => Path.lim (dy (seedK 2) T) n
  refine (stage m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal t hz
  exact ⟨0, pa, _, hn, sub n⟩

theorem strong_pending_two : Strong (capN 2) (pendingK 2 0 .z) := by
  rw [capN_two_eq_nfp]
  intro m
  apply (stage m).project (strong_tower start m)
  rintro w _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stage_rel]
  exact fun x => pending_zero_path (k := 2) (push (reply w) x) .z

theorem cap_bill : bill 0 (capN 2) = capN 2 := by simp [bill, capN_E 2]

theorem ground_pending_one : Ground 0 (capN 2) (one (pendingK 1 1)) := by
  have d : bodies.R 0 (bill 0 (capN 2))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z))) :=
    strong_pending_two 0 le_rfl (by rintro _ rfl; exact mu_ext) bodies_mu
  have e : ground.R 0 (bill 0 (bill 0 (capN 2)))
      (pair bodyOp (one (pendingK 1 0))
        (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z)))) :=
    d le_rfl (by rintro _ rfl; exact pending_inc) pending_zero_ground
  rw [cap_bill, cap_bill] at e
  apply ground.project e
  rintro w _ _ rfl
  exact ⟨_, ⟨pendingK 1 0, rfl, _, ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, rfl⟩, ground.refl w _⟩

theorem pending_succ_path (n : ℕ) (h : Inc (pendingK 1 n)) (w : T₀) (x : T₁) :
    Path (reply w) (nodeF (pendingK 1 n) .z x) (pendingK 1 (n + 1) x) := by
  rw [pendingK_succ]
  exact ((canonical_bounds (reply w)).f _ (h w) x x).trans
    (read_path (mu_ext w) (pendingK 2 n .z) (h w) x)

theorem pending_one_inc : Inc (pendingK 1 1) := by
  intro w x
  exact (pending_inc w x).trans
    ((nodeF_path (pending_inc w) x).trans (pending_succ_path 0 pending_inc w x))

theorem first_orbit_input :
    Rated 0 (ΩN 1) (orbitAt (one (pendingK 1 1)) (one .z) 1) := by
  apply rated_project rated_seed_zero
  rintro w _ _ ⟨_, rfl, _, rfl, rfl⟩
  refine ⟨_, rfl, ?_⟩
  exact ((nodeF_path (incr_seed (reply w)) .z).trans (pending_zero_path (reply w) .z)).trans
    ((nodeF_path (pending_inc w) .z).trans (pending_succ_path 0 pending_inc w .z))

theorem rated_pending_one_orbit :
    Rated 0 (psiN 2 1 (capN 2)) (one (nodeF (pendingK 1 1) .z .z)) := by
  apply rated_project (rated_orbit ground_pending_one le_rfl input_one first_orbit_input)
  rintro w _ _ rfl
  exact ⟨_, ⟨pendingK 1 1, rfl, .z, rfl, rfl⟩, .refl _⟩

theorem rated_pending_two :
    Rated 0 (psiN 2 1 (capN 2)) (one (pendingK 1 2 .z)) := by
  apply rated_project rated_pending_one_orbit
  rintro w _ _ rfl
  exact ⟨_, rfl, pending_succ_path 1 pending_one_inc w .z⟩

theorem topBridge_two : TopBridge 2 2 le_rfl := rated_multi rated_pending_two

/-- Level two of the downward height comparison. -/
theorem level_two : L 2 < H 5 := by
  have h := topBridge_level (N := 2) (n := 2) le_rfl topBridge_two
  rw [show (2 : ℕ) + 3 = 5 by rfl] at h
  exact h

theorem level_two_gain : L 2 < fundamentalGain 5 :=
  (lt_height_iff_lt_gain 2 5).mp level_two

#print axioms strong_pending_two
#print axioms ground_pending_one
#print axioms rated_pending_one_orbit
#print axioms topBridge_two
#print axioms level_two
#print axioms level_two_gain

end LogicUnity.CrossRepo.ConeDownGlobal
