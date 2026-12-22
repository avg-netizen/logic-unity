import LogicUnity.CrossRepo.ImageCoreExchangeRelabel

/-!
# Bounded tests with arbitrary fresh low labels

P is a finite pool of allowed lower parameters. A test may use any
finite number of high labels. Among the remaining labels only those
outside the pool and the listed vertices count against the budget.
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

def extraLow (P : Finset Ω) (q : Ω) (V : List Ω) (G : Finset Ω) :=
  G.filter fun z => z < q ∧ z ∉ P ∧ z ∉ V

def BudgetFit (P : Finset Ω) (N : ℕ) (p q d : Ω) (V W : List Ω) : Prop :=
  ∀ G : Finset Ω, (∀ z ∈ G, z < d) → (∀ z ∈ G, z < p → z ∈ P) →
    (extraLow P q V G).card ≤ N →
    ∃ h, V.map h = W ∧ PosCopy p G h ∧ (∀ z ∈ G, h z < d) ∧
      (∀ z, q ≤ z → h z = z) ∧ (∀ z ∈ G, z < q → h z < q)

def enlarge (P : Finset Ω) (q : Ω) (N : ℕ) (V : List Ω) : Set (List Ω) :=
  {X | ∃ E : List Ω, Sized q N E ∧ X = P.toList ++ (V ++ E)}

omit [WellFoundedLT Ω] in
theorem enlarge.size (lo : ∀ z ∈ P, z < q) (v : Sized q n V) (k : U ∈ enlarge P q N V) :
    Sized q (P.card + (n + N)) U := by
  obtain ⟨E,e,rfl⟩ := k
  refine ⟨by simp [v.1,e.1],fun z i => ?_⟩
  rcases List.mem_append.mp i with a|a
  · exact lo _ (Finset.mem_toList.mp a)
  exact (List.mem_append.mp a).elim (v.2 _) (e.2 _)

omit [WellFoundedLT Ω] in
theorem enlarge.test (pq : p < q) (k : (extraLow P q V G).card ≤ N) :
    ∃ U ∈ enlarge P q N V, ∀ z ∈ G, z < q → z ∈ U := by
  let K := extraLow P q V G
  let E := K.toList ++ List.replicate (N-K.card) p
  have m : Sized q N E := by
    change K.card ≤ N at k
    refine ⟨by simp [E];omega,fun z i => ?_⟩
    rcases List.mem_append.mp i with j|j
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp j)).2.1
    exact (List.eq_of_mem_replicate j).trans_lt pq
  refine ⟨_,⟨E,m,rfl⟩,fun z i j => ?_⟩
  by_cases a : z ∈ P
  · exact List.mem_append_left _ (Finset.mem_toList.mpr a)
  apply List.mem_append_right
  by_cases b : z ∈ V
  · exact List.mem_append_left _ b
  exact List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr
    (Finset.mem_filter.mpr ⟨i,j,a,b⟩)))

omit [WellFoundedLT Ω] [LinearOrder Ω] in
theorem fixed_of_list (h : V.map f = V) (i : z ∈ V) : f z = z := by
  obtain ⟨j,k,rfl⟩ := List.mem_iff_getElem.mp i
  have e := congrArg (fun l : List Ω => l[j]?) h
  simpa [List.getElem?_map,List.getElem?_eq_getElem k] using e

omit [WellFoundedLT Ω] in
theorem enlarge.align {L : List Ω} (x : U ∈ enlarge P q N V) (y : L ∈ enlarge P q N W)
    (k : U.map h = L) : V.map h = W ∧ ∀ z ∈ P, h z = z := by
  obtain ⟨E,e,rfl⟩ := x
  obtain ⟨A,a,rfl⟩ := y
  rw [List.map_append,List.map_append] at k
  exact ⟨List.append_inj_left' (List.append_inj_right k (by simp)) (by simp [e.1,a.1]),
    fun _ i => fixed_of_list (List.append_inj_left k (by simp)) (Finset.mem_toList.mpr i)⟩

variable (reg : Reg Ω)

include reg in
theorem regular_budget (c : Cut q) (pq : p < q) (qd : q ≤ d) (lo : ∀ z ∈ P, z < q)
    (N n : ℕ) : Regular (fun V W => Sized q n V → BudgetFit P N p q d V W) := by
  apply ((regular_tables q d (P.card+(n+N))).forward (enlarge P q N)).weaken
  intro V W r v G low fixed count
  obtain ⟨U,i,s⟩ := enlarge.test pq count
  obtain ⟨L,j,t⟩ := r _ i
  have a := enlarge.size lo v i
  obtain ⟨e,f⟩ := enlarge.align i j (t.aligned a)
  obtain ⟨u,b⟩ := t.copy a reg c qd low s (fun z k h => f _ (fixed z k h))
  exact ⟨_,e,u,b,(fun _ l => relabel.high l),fun _ j k => t.lower a (s _ j k)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.enlarge.size
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.enlarge.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.fixed_of_list
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.enlarge.align
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.regular_budget
