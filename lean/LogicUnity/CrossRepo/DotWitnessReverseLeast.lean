import LogicUnity.CrossRepo.RealizeCompletionConverse
import LogicUnity.CrossRepo.RealizeTapePointwise

namespace LogicUnity.CrossRepo.DotWitnessReverseLeast

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion RoadmapFront

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {H : Leveled} {P : Pat} {k : ℕ} {xs ys : List ℕ}

theorem least_is_only_front (X : Least P xs) (M : ys ∈ front H P) : xs = ys := by
  exact ((exact_front H).mp M).2 _ X.1 (X.2 _ ((exact_front H).mp M).1)

theorem least_in_front (H : Leveled) (X : Least P xs) : xs ∈ front H P :=
  (exact_front H).mpr ⟨X.1,fun y Y L => RealizeCompletion.antisymm L (X.2 y Y)⟩

/-- A least completed chart automatically projects to the least chart,
whether or not that chart was known in advance. -/
theorem target_least_projects_least (H : Leveled) (s : Step P k) (Z : Least (target P k) ys) :
    Least P (project P k ys) := by
  refine ⟨s.projected H Z.1,?_⟩
  intro x X
  have V := s.chosen_ok H X
  have L := Z.2 _ (s.lift X V)
  have Q := (s.compare Z.1.length (s.lift X V).length).mp L
  simpa only [s.project_splice X.length] using Q.1

theorem descends_of_target_least (s : Step P k) (Z : Least (target P k) ys) :
    Descends H P k := by
  intro y Y
  rw [←least_is_only_front Z Y]
  exact least_in_front H (target_least_projects_least (H := H) s Z)

/-- In a one-request step with a least source, a universal reverse
projection theorem is exactly existence of a least completed chart.
Thus a pointwise nonleast completion, not just a bad solver choice,
would refute reverse projection on such a source. -/
theorem descends_iff_target_has_least (s : Step P k) (X : Least P xs)
    (One : (ask P k).length = 1) :
    Descends H P k ↔ ∃ z, Least (target P k) z := by
  refine ⟨?_,fun ⟨z,Z⟩ => descends_of_target_least s Z⟩
  intro D
  classical
  have F := s.chosen_ok H X.1
  have E : ∃ a, s.Feasible H xs [a] := by
    obtain ⟨a,A⟩ := List.length_eq_one_iff.mp (F.len.trans One)
    exact ⟨a,A ▸ F⟩
  let a := Nat.find E
  have F₀ : s.Feasible H xs [a] := Nat.find_spec E
  refine ⟨splice P k xs [a],s.lift X.1 F₀,?_⟩
  intro z Z
  have Old := s.projected H Z
  have Act := s.observed H Z
  obtain ⟨y,M,L,v,G,Le⟩ := (s.descends_iff H).mp D _ Old _ Act
  have Eq := least_is_only_front X M
  subst y
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (G.len.trans One)
  have AB : a ≤ b := Nat.find_min' E G
  have OneB : [a] ⊑ [b] := List.Forall₂.cons AB List.Forall₂.nil
  apply (s.compare (s.lift X.1 F₀).length Z.length).mpr
  rw [s.project_splice X.1.length,s.replies_splice _ F₀.len]
  exact ⟨L,transitive OneB Le⟩

/-- In a dominance box with a least admitted source only its reply
fiber needs testing. This permits a fixed-owner, larger-roof test
without enumerating every strict old dominator. -/
theorem failure_from_least_in_box (s : Step P k) (X : Admitted P xs)
    {z us : List ℕ} (Z : Admitted P z)
    (LeastBox : ∀ y, Admitted P y → y ⊑ xs → z ⊑ y)
    (F : s.Feasible H xs us) (Obstruction : ∀ v, s.Feasible H z v → ¬ v ⊑ us) :
    ¬ Descends H P k := by
  intro R
  obtain ⟨y,M,L,v,G,Le⟩ := (s.descends_iff H).mp R _ X _ F
  have Y := (exact_front H).mp M
  have Same : z = y := Y.2 _ Z (LeastBox y Y.1 L)
  exact Obstruction v (Same.symm ▸ G) Le

#print axioms target_least_projects_least
#print axioms descends_of_target_least
#print axioms descends_iff_target_has_least
#print axioms failure_from_least_in_box

end LogicUnity.CrossRepo.DotWitnessReverseLeast
