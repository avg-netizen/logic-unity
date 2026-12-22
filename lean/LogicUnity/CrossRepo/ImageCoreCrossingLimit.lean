import LogicUnity.CrossRepo.ImageCoreCrossingLower

/-!
# The least roof of a first crossing is already the limit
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

namespace CrossingZone
variable (J : CrossingZone reg r b q d)
include J

/-- Compress the terminal part of a response. Proper arguments stay fixed. -/
theorem compress (C : ClearBelow r d z) (T0 : ∀ a ∈ F, a < d)
    (X : x < d) (k : PosCopy x F f) (M : ∀ a ∈ F, f a < z)
    (L : ∀ a ∈ F, a < q → f a < d) :
    ∃ g, PosCopy x F g ∧ (∀ a ∈ F, g a < d) ∧ ∀ a ∈ F, f a < d → g a = f a := by
  obtain ⟨g,m,o,w,u⟩ := J.cross.supply.compress reg J.cross.past k.1
  refine ⟨g,⟨m,?_,?_⟩,o,w⟩
  · intro a i l
    have e := k.2.1 _ i l
    exact (w _ i (e.trans_lt (l.trans X))).trans e
  intro zs n sub h
  rcases lt_or_ge zs.length (n+2) with l|l
  · exact (fact_iff_shape_of_len_lt (by simpa using l)).mpr
      ((shape_map_iff_of_strictMonoOn m sub).mp (fact_shape h))
  have ne : zs ≠ [] := by rintro rfl; simp at l
  obtain ⟨xs,t,rfl⟩ : ∃ xs t, zs = xs ++ [t] :=
    ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  have len : n < xs.length := by simp at l;omega
  have i : t ∈ F := sub _ (by simp)
  have e := J.proper_lt reg h len (T0 _ i)
  have lt (a) (j : a ∈ xs) := L _ (sub _ (List.mem_append_left _ j)) (e _ j)
  have eq := List.map_congr_left (f:=g) (g:=f)
    (fun _ j => w _ (sub _ (List.mem_append_left _ j)) (lt _ j))
  have V := k.2.2 _ _ sub h
  rw [List.map_append,List.map_singleton] at V
  rw [List.map_append,eq,List.map_singleton]
  rcases lt_or_ge (f t) d with j|j
  · rwa [w _ i j]
  apply J.cross.lower_terminal reg C _ V (by simpa using len) j (M _ i) (u _ i j) (o _ i)
  intro a k
  obtain ⟨v,s,rfl⟩ := List.mem_map.mp k
  exact lt _ s

theorem to_limit (C : ClearBelow r d z) (bx : b < x) (yq : y < q)
    (dz : d ≤ z) (h : Fact [x,y,z] 1) : Fact [x,y,d] 1 := by
  classical
  obtain ⟨xy,yz⟩ := triple_shape h
  have yd := yq.trans (J.right_lt reg)
  have xd := xy.trans yd
  refine (triple_iff xy yd).mpr ?_
  intro F i l
  obtain ⟨A,o,k⟩ := J.protect reg C (t := q) le_rfl
  let S := insert b (insert q (A ∪ F))
  have I : F ⊆ S := fun _ i => by simp [S,i]
  have B : A ⊆ S := fun _ i => by simp [S,i]
  have jq : q ∈ S := by simp [S]
  have jb : b ∈ S := by simp [S]
  have m (s) (e : s ∈ S) : s < z := by
    apply lt_of_lt_of_le _ dz
    simp only [S,Finset.mem_insert,Finset.mem_union] at e
    rcases e with rfl|rfl|e|e
    exacts [J.base_lt reg,J.right_lt reg,(o _ e).trans_lt (J.right_lt reg),l _ e]
  obtain ⟨f,Q,u,V⟩ := (triple_iff xy yz).mp h S (I i) m
  have a := k f (posCopy_mono_param bx.le (posCopy_mono_subset Q B))
    (Q.2.1 _ jb bx) (fun _ j => V _ (B j))
  obtain ⟨g,R,W,U⟩ := J.compress reg C l xd (posCopy_mono_subset Q I)
    (fun _ j => V _ (I j)) (fun _ j t => (Q.1 _ (I j) _ jq t).trans a)
  exact ⟨g,R,(U _ i (u.trans_lt xd)).trans u,W⟩

end CrossingZone

#print axioms CrossingZone.compress
#print axioms CrossingZone.to_limit

end LogicUnity.CrossRepo.ImageCoreCofinalLift
