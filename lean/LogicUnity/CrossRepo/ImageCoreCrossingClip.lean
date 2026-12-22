import LogicUnity.CrossRepo.ImageCoreCrossingTest
import LogicUnity.CrossRepo.ImageCoreCofinalLiftFloorTransfer

/-!
# Shortening the terminal part of a positive response
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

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

def trimOutput (p : Ω) (f : Ω → Ω) (x : Ω) : Ω :=
  if x < p then f x else min x (f x)

omit [WellFoundedLT Ω] in
theorem trimOutput.low (h : x < p) : trimOutput p f x = f x := if_pos h

omit [WellFoundedLT Ω] in
theorem trimOutput.lt (s : ∀ x ∈ F, x < p → f x < p)
    (m : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) :
    ∀ x ∈ F, ∀ y ∈ F, x < y → trimOutput p f x < trimOutput p f y := by
  intro a i b j k
  have u := m _ i _ j k
  rcases lt_or_ge b p with q|q
  · rwa [low q,low (k.trans q)]
  unfold trimOutput
  rw [if_neg q.not_gt]
  split
  · next h => exact lt_min ((s _ i h).trans_le q) u
  exact lt_min ((min_le_left _ _).trans_lt k) ((min_le_right _ _).trans_lt u)

theorem TailStart.trim (B : TailStart reg p d) (C : Cut d)
    (pv : p ≤ v) (vd : v ≤ d) (k : PosCopy a F f) (lo : ∀ x ∈ F, x < v)
    (hi : ∀ x ∈ F, f x ≤ d) (s : ∀ x ∈ F, x < p → f x < p)
    (ih : ∀ x, p ≤ x → x < v → DescendsTo (botI reg) p d x) :
    PosCopy a F (trimOutput p f) ∧ ∀ x ∈ F, trimOutput p f x < v := by
  have m := trimOutput.lt s k.1
  refine ⟨⟨m,?_,?_⟩,?_⟩
  · intro x i l
    simp [trimOutput,k.2.1 x i l]
  · intro zs n sub h
    rcases lt_or_ge zs.length (n+2) with l|l
    · exact (fact_iff_shape_of_len_lt (by simpa using l)).mpr
        ((shape_map_iff_of_strictMonoOn m sub).mp (fact_shape h))
    have ne : zs ≠ [] := by rintro rfl; simp at l
    obtain ⟨xs,t,rfl⟩ : ∃ xs t, zs = xs ++ [t] :=
      ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
    have len : n < xs.length := by simp at l;omega
    have i : t ∈ F := sub _ (by simp)
    have e := B.proper reg C h len (fun _ j =>
      (lo _ (sub _ (List.mem_append_left _ j))).trans_le vd)
    have eq := List.map_congr_left (f:=trimOutput p f) (g:=f)
      (fun _ j => trimOutput.low (e _ j))
    have W := k.2.2 _ _ sub h
    rw [List.map_append,List.map_singleton] at W
    rw [List.map_append,eq,List.map_singleton]
    rcases lt_or_ge t p with u|u
    · rwa [trimOutput.low u]
    rw [trimOutput,if_neg u.not_gt]
    rcases le_total (f t) t with j|j
    · rwa [min_eq_right j]
    rw [min_eq_left j]
    apply ih _ u (lo _ i) _ j (hi _ i) _ _ _ W
    intro a k
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp k
    exact ⟨botI_le reg _,s _ (sub _ (List.mem_append_left _ g)) (e _ g)⟩
  intro x i
  unfold trimOutput
  split
  · next j => exact (s _ i j).trans_le pv
  exact (min_le_left _ _).trans_lt (lo _ i)

#print axioms trimOutput.lt
#print axioms TailStart.trim

end LogicUnity.CrossRepo.ImageCoreCofinalLift
