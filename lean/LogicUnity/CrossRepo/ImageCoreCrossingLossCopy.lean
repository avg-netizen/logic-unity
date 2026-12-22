import LogicUnity.CrossRepo.ImageCoreCrossingMovingStage
import LogicUnity.CrossRepo.ImageCoreCrossingInterpolation
import LogicUnity.CrossRepo.ImageCoreCofinalLiftVariationHeads

/-!
# Signed copies reproduce a limiting failure as an arbitrarily late interior loss
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- One finitely witnessed lower bound, valid with no parameters
and no assumption on how high the other images go. -/
theorem RecurringFailure.guard (v : RecurringFailure S xs l) (h : t < S) :
    ∃ F, S ∈ F ∧ (∀ x ∈ xs, x ∈ F) ∧
      ∀ f, Copy O F f → ∃ y, t < y ∧ y < f S ∧ Fact (xs.map f ++ [y]) l ∧
        ¬Fact (xs.map f ++ [f S]) l := by
  obtain ⟨r,m,G,i,j⟩ := guarded_below reg h
  obtain ⟨z,k,u,w⟩ := v.1 {r} (by simpa)
  let H := insert S (insert z (G ∪ xs.toFinset))
  have s : G ⊆ H := by intro _ l;simp [H,l]
  have q (x) (l : x ∈ xs) : x ∈ H := by simp [H,l]
  have a : S ∈ H := by simp [H]
  have b : z ∈ H := by simp [H]
  refine ⟨H,a,q,?_⟩
  intro f c
  have e (x) (o : x ∈ H) :
      Fact (xs ++ [x]) l ↔ Fact (xs.map f ++ [f x]) l := by
    have d := c.2.2 (xs ++ [x]) l (fun _ h => (List.mem_append.mp h).elim (q _)
      (fun v => (List.mem_singleton.mp v).symm ▸ o))
    rwa [List.map_append,List.map_singleton] at d
  exact ⟨f z,(j _ (copy_mono_subset c s)).trans_lt
    (c.1 _ (s i) _ b (u _ (Finset.mem_singleton_self _))),c.1 _ b _ a k,
    (e _ b).mp w,fun h => v.2 ((e _ a).mpr h)⟩

include reg in
theorem RecurringFailure.lower (v : RecurringFailure d xs l) (c : Cut q)
    (lo : ∀ x ∈ xs, x < q) (qy : q ≤ y) (yd : y < d) : Fact (xs ++ [y]) l := by
  obtain ⟨z,_,k,h⟩ := v.1 {y} (by simpa)
  exact c.descend reg qy (k _ (Finset.mem_singleton_self _)).le lo h

/-- If just one proper label is fixed below the cut, every proper
image is below that cut, even without any bound on the images. -/
theorem RecurringFailure.confined (v : RecurringFailure S xs l) (c : Cut q)
    (i : p ∈ xs) (pq : p < q) (pa : p < a) :
    ∃ F, (∀ x ∈ xs, x ∈ F) ∧ ∀ f, Copy a F f → ∀ x ∈ xs, f x < q := by
  obtain ⟨y,_,t⟩ := v.1.first
  let F := (xs ++ [y]).toFinset
  have e (x) (j : x ∈ xs) : x ∈ F :=
    List.mem_toFinset.mpr (List.mem_append_left _ j)
  refine ⟨F,e,?_⟩
  intro f k
  have w := (k.2.2 (xs ++ [y]) l (fun _ j => List.mem_toFinset.mpr j)).mp t
  rw [List.map_append,List.map_singleton] at w
  have l₀ := v.long
  have m := c w (by simp;omega)
    ⟨f p,List.mem_append_left _ (List.mem_map_of_mem i),(k.2.1 _ (e _ i) pa).trans_lt pq⟩
  rw [List.dropLast_concat] at m
  exact fun _ j => m _ (List.mem_map_of_mem j)

theorem RecurringFailure.late (v : RecurringFailure S xs l) (c : Cut q)
    (i : p ∈ xs) (pq : p < q) (pa : p < a) (l₀ : q < S)
    (u : Covers a S) (h : t < S) (F : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧ (∀ x ∈ xs, x < a → f x = x) ∧
      ∃ z, t < z ∧ z < S ∧ Vanishes q z (xs.map f) l := by
  obtain ⟨G,m,w⟩ := v.confined reg c i pq pa
  obtain ⟨A,j,_,t'⟩ := v.guard reg (max_lt l₀ h)
  obtain ⟨f,k,r⟩ := u (F ∪ G ∪ A)
  have sf : F ⊆ F ∪ G ∪ A := Finset.subset_union_left.trans Finset.subset_union_left
  have sg : G ⊆ F ∪ G ∪ A := Finset.subset_union_right.trans Finset.subset_union_left
  have s : A ⊆ F ∪ G ∪ A := Finset.subset_union_right
  obtain ⟨y,b,g,e,n⟩ := t' _ (copy_lower_parameter (copy_mono_subset k s) (botI_le reg _))
  obtain ⟨qy,ty⟩ := max_lt_iff.mp b
  have lo (x) (hx : x ∈ xs.map f) : x < q := by
    obtain ⟨x,o,rfl⟩ := List.mem_map.mp hx
    exact w _ (copy_mono_subset k sg) _ o
  obtain ⟨z,yz,zs,t⟩ := first_vanish reg c lo qy.le g.le e n
  exact ⟨_,copy_mono_subset k sf,fun _ o => r _ (sf o),
    fun _ o => k.2.1 _ (sg (m _ o)),_,ty.trans yz,zs.trans_lt (r _ (s j)),t⟩

#print axioms RecurringFailure.guard
#print axioms RecurringFailure.lower
#print axioms RecurringFailure.confined
#print axioms RecurringFailure.late

end LogicUnity.CrossRepo.ImageCoreCofinalLift
