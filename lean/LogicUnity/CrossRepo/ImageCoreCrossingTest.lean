import LogicUnity.CrossRepo.ImageCoreCrossingTight

/-!
# One finite support keeps every requested proper argument below the cutoff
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

namespace TailStart
variable (B : TailStart reg p d)
include B

theorem protect (C : Cut d) (F : Finset Ω) :
    ∃ A : Finset Ω, (∀ t ∈ A, t ≤ p) ∧
      ∀ (f : Ω → Ω) (G : Finset Ω), A ⊆ G → F ⊆ G →
        PosCopy (botI reg) G f → (∀ t ∈ G, f t < d) →
          ∀ t ∈ F, t < p → f t < p := by
  classical
  let L := F.filter (· < p)
  by_cases k : L.Nonempty
  · obtain ⟨t,h,l,xs,m,n,V⟩ := B.dense _ (Finset.mem_filter.mp (L.max'_mem k)).2
    let Z := xs ++ [t] ++ [stepUp reg t]
    have w := cov_step reg t
    have up : stepUp reg t ≤ p := le_of_not_gt (w.2 l)
    refine ⟨Z.toFinset,?_,?_⟩
    · intro a i
      rcases List.mem_append.mp (List.mem_toFinset.mp i) with j|j
      · exact (before_last V a j).le.trans up
      exact (List.mem_singleton.mp j).le.trans up
    intro f G s e Q u a i j
    have kZ : ∀ a ∈ Z, a ∈ G := fun _ m => s (List.mem_toFinset.mpr m)
    have it : t ∈ G := kZ _ (by simp [Z])
    have r := Q.2.2 Z m kZ V
    dsimp only [Z] at r
    rw [List.map_append,List.map_singleton] at r
    have lt (a) (i : a ∈ (xs ++ [t]).map f) : a < d := by
      obtain ⟨b,j,rfl⟩ := List.mem_map.mp i
      exact u _ (kZ _ (List.mem_append_left _ j))
    have d' := B.proper reg C r (by simp;omega) lt (f t)
      (List.mem_map_of_mem (by simp))
    have at' : a ≤ t := (L.le_max' _ (Finset.mem_filter.mpr ⟨i,j⟩)).trans h
    exact at'.eq_or_lt.elim (fun r => (congrArg f r).trans_lt d')
      (fun h => (Q.1 _ (e i) _ it h).trans d')
  exact ⟨∅,by simp,fun _ _ _ _ _ _ a i l =>
    (k ⟨a,Finset.mem_filter.mpr ⟨i,l⟩⟩).elim⟩

theorem bound (h : ∀ t, q ≤ t → t < d → Cut t) : p ≤ q := by
  by_contra! e
  obtain ⟨t,g,k,xs,l,n,w⟩ := B.dense q e
  have v : Cut t := h t g (k.trans_le B.le)
  have m : xs.length ≠ 0 := by have := (fact_shape w).2.1;omega
  have s : xs[0] < t :=
    (List.pairwise_append.mp (List.pairwise_append.mp (fact_shape w).1).1).2.2 _
      (List.getElem_mem _) _ (by simp)
  exact lt_irrefl t (v w (by simp;omega) ⟨_,List.mem_append_left _
      (List.mem_append_left _ (List.getElem_mem _)),s⟩ t (by simp))

end TailStart

#print axioms TailStart.protect
#print axioms TailStart.bound

end LogicUnity.CrossRepo.ImageCoreCofinalLift
