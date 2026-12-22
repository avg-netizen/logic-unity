import LogicUnity.CrossRepo.ImageCoreExchangeRounds

/-!
# Bounded reflection tests on the original row

All right vertices are taken to their specified left vertices.
The number of upper labels in a test is unrestricted.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}

open ExchangeWindows
variable {N D : ℕ}

variable {P : Finset Ω}

def ReflectionTests (P : Finset Ω) (N : ℕ) (p q d : Ω) (U V : List Ω) : Prop :=
  ∀ G : Finset Ω, (∀ z ∈ G, z < d) → (∀ z ∈ G, z < p → z ∈ P) →
    (extraLow P q V G).card ≤ N →
    ∃ h, V.map h = U ∧ PosCopy p G h ∧ ∀ z ∈ G, h z < d

theorem reflect_right (first : U.head? = some p) (sz : W.length = U.length)
    (h : Fact (U ++ W ++ [d]) U.length) (low : ∀ z ∈ G, z < d) :
    ∃ k, W.map k = U ∧ PosCopy p G k ∧ ∀ z ∈ G, k z < d := by
  have pw := (List.pairwise_append.mp (fact_shape h).1).1
  have r := (fact_unfold (c:=d) List.getLast?_concat h).1.2.1
  rw [List.dropLast_concat] at r
  have lo : ∀ z ∈ G ∪ W.toFinset, z < d := by
    intro z i
    rcases Finset.mem_union.mp i with j|j
    · exact low _ j
    exact before_last h _ (List.mem_append_right _ (List.mem_toFinset.mp j))
  obtain ⟨k,b,mono,fx,pin,pr⟩ := bounded_refl (before_last h) r lo
  have sub : G ⊆ G ∪ W.toFinset := Finset.subset_union_left
  refine ⟨k,?_,⟨fun _ i _ j => mono _ (sub i) _ (sub j),?_,
    fun _ _ m t => pr _ _ t (fun _ i => sub (m _ i))⟩,fun _ i => b _ (sub i)⟩
  · apply List.ext_getElem (by simp [sz])
    intro i hi j
    rw [List.getElem_map]
    apply pin i
    · rw [List.getElem?_append_left j,List.getElem?_eq_getElem j]
    · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega)]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
  intro x i xp
  apply fx _ (sub i)
  intro y j
  have e := List.mem_of_head? first
  have k : (U ++ W).head? = some p :=
    (List.head?_append_of_ne_nil _ (List.ne_nil_of_mem e)).trans first
  obtain ⟨i₀,t,rfl⟩ := List.mem_iff_getElem.mp j
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at k
  exact (xp.trans_eq (Option.some.inj k).symm).trans_le (low_of_at pw t (Nat.zero_le i₀) le_rfl)

theorem BudgetFit.reflect (t : BudgetFit P N p q d V W)
    (first : U.head? = some p) (sz : W.length = U.length)
    (h : Fact (U ++ W ++ [d]) U.length) :
    ReflectionTests P N p q d U V := by
  intro G low parms size
  obtain ⟨g,e,w,v,_⟩ := t G low parms size
  have sub (z) (i : z ∈ G) := Finset.mem_image_of_mem g i
  have lm (z) (i : z ∈ G.image g) : z < d := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact v y j
  obtain ⟨k,z,u,b⟩ := reflect_right first sz h lm
  refine ⟨k ∘ g,by rw [←List.map_map,e,z],⟨fun _ i _ j a =>
    u.1 _ (sub _ i) _ (sub _ j) (w.1 _ i _ j a),?_,?_⟩,fun _ i => b _ (sub _ i)⟩
  · intro x i j
    have r := w.2.1 x i j
    exact (u.2.1 _ (sub _ i) (r.trans_lt j)).trans r
  intro ys l m r
  rw [←List.map_map]
  apply u.2.2 _ _ _ (w.2.2 _ _ m r)
  intro y i
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
  exact sub _ (m _ j)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reflect_right
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BudgetFit.reflect
