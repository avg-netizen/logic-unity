import LogicUnity.CrossRepo.JointPinsWellorderSize

/-!
# Initial segments below singleton critical points

Every predecessor has a representative supported strictly below the
singleton coordinate. This is true already on the comparison order,
without any well-foundedness hypothesis.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

namespace Size
variable (z)

noncomputable def singlePoint (x : X) : Position z X := (levels z X).put {x} (kappa D z 0)

theorem point_on (h : x ∈ F) :
    singlePoint z x = (levels z X).put F (kappa D z (pos F x)) := by
  have v := (levels z X).move (Finset.singleton_subset_iff.mpr h) (kappa D z 0)
  have t := grow_single z x F
  rw [Finset.insert_eq_of_mem h] at t
  have u : (levels z X).send {x} F (kappa D z 0) = kappa D z (pos F x) :=
    congrArg Prod.snd t
  rw [u] at v
  exact v.symm

theorem points_increasing : StrictMono (singlePoint (X:=X) z) := by
  intro x y h
  let F : Finset X := {x,y}
  have u : x ∈ F := by simp [F]
  have v : y ∈ F := by simp [F]
  rw [point_on z u,point_on z v]
  exact level_strict z F (kappa_strictMono D z (pos_less u h))

theorem before_tip (u : ∀ y ∈ F, y < x) (n : ℕ) :
    (levels z X).put (insert x F) n < singlePoint z x ↔ n < kappa D z F.card := by
  rw [point_on z (Finset.mem_insert_self x F),pos_left le_rfl,max_pos u,
    (level_strict z _).lt_iff_lt]

theorem remove_tip (u : ∀ y ∈ F, y < x) {n : ℕ} (v : n < kappa D z F.card) :
    (levels z X).put (insert x F) n = (levels z X).put F n := by
  have h := jump_put (points z) (max_fresh u) n
  change (levels z X).put _ (step z _ _) = _ at h
  rwa [max_pos u,fixed z v] at h

theorem earlier_points {a : Position z X} (h : a < singlePoint z x) :
    a ∈ ShiftIteration.earlier z x := by
  obtain ⟨F,n,rfl⟩ := (levels z X).full a
  induction F using Finset.induction_on_max with
  | empty => exact ⟨∅,n,by simp,rfl⟩
  | insert y F u ih =>
    rcases lt_or_ge y x with l|l
    · refine ⟨insert y F,n,?_,rfl⟩
      intro t v
      rcases Finset.mem_insert.mp v with rfl|v
      · exact l
      exact (u _ v).trans l
    have b := (before_tip z u n).mp (h.trans_le ((points_increasing z).monotone l))
    rw [remove_tip z u b] at h ⊢
    exact ih h

theorem cofinal_points {a : Position z X} (room : CanAppend X)
    (h : a < (levels z X).put ∅ (kappa D z 0)) :
    ∃ x, a < singlePoint z x := by
  obtain ⟨F,n,rfl⟩ := (levels z X).full a
  obtain ⟨x,w⟩ := room F
  rw [←axis_at z F 0,Nat.add_zero,(level_strict z _).lt_iff_lt] at h
  refine ⟨x,?_⟩
  rw [←remove_tip z w h,before_tip z w]
  exact h

end Size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.points_increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.earlier_points
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.cofinal_points
