import LogicUnity.CrossRepo.ImageCoreCofinalLiftGapCaps

/-!
# Testing signed copies using only the finite gaps in a target

If an ordered placement matches all signs after discarding its
infinite-gap rows, one can lower its points to obtain an actual
signed copy. The new points satisfy one global width bound. All
terminal signs over lower parameters survive the lowering.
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


structure FiniteTarget (reg : Reg Ω) (G : Finset Ω) (f : Ω → Ω) : Prop where
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y
  row : ∀ zs l, (∀ x ∈ zs, x ∈ G) → (Fact zs l ↔ FiniteFact reg (zs.map f) l)

variable {reg : Reg Ω}

theorem FiniteTarget.lower (t : FiniteTarget reg G f) (high : ∀ x ∈ G, a ≤ x)
    (below : ∀ x ∈ F, ∀ y ∈ G, x < f y) :
    ∃ n g, Copy a G g ∧ (∀ y ∈ G, g y ≤ f y ∧ Cap reg n (g y)) ∧
      (∀ x ∈ F, ∀ y ∈ G, x < g y) ∧
      ∀ y ∈ G, ∀ xs l, (∀ x ∈ xs, x ∈ F) →
        (Fact (xs ++ [g y]) l ↔ Fact (xs ++ [f y]) l) := by
  have up (x) (j : x ∈ F) (z) (i : z ∈ G.image f) : x < z := by
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp i
    exact below _ j _ k
  obtain ⟨n,B,i,Q,q,v,m⟩ := guarded_slices reg _ _ up
  have mem (y) (j : y ∈ G) := Finset.mem_image_of_mem f j
  refine ⟨n,q ∘ f,⟨fun _ j _ k u => v.strict (mem _ j) (mem _ k) (t.strict _ j _ k u),
    fun _ j u => (u.not_ge (high _ j)).elim,?_⟩,
    fun _ j => ⟨v.le (mem _ j),v.cap _⟩,?_,?_⟩
  · intro zs l sub
    have sub' (x) (j : x ∈ zs.map f) : x ∈ G.image f := by
      obtain ⟨z,k,rfl⟩ := List.mem_map.mp j
      exact mem _ (sub _ k)
    rw [← List.map_map,v.row sub']
    exact t.row _ _ sub
  · intro x j y k
    exact (m _ j _ (mem _ k)).trans_le ((run_ge reg _ _).trans_eq (v.eq _).symm)
  · exact fun _ j _ _ => v.terminal (mem _ j) (fun _ k => m _ k _ (mem _ j))

theorem finiteTarget_of_copy (c : Copy a G f) (e : FiniteDiagram reg (G.image f)) :
    FiniteTarget reg G f := by
  refine ⟨c.1,?_⟩
  intro zs l sub
  have sub' (x) (j : x ∈ zs.map f) : x ∈ G.image f := by
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp j
    exact Finset.mem_image_of_mem _ (sub _ k)
  exact ⟨fun h => e.row sub' ((c.2.2 _ _ sub).mp h),
    fun h => (c.2.2 _ _ sub).mpr h.1⟩

theorem finiteTarget_iff (reg : Reg Ω) (high : ∀ x ∈ G, a ≤ x) (low : ∀ x ∈ F, x ≤ b) :
    (∃ f, FiniteTarget reg G f ∧ ∀ x ∈ G, b < f x ∧ f x < d ∧ Tests F d (f x)) ↔
      ∃ n g, Copy a G g ∧ ∀ x ∈ G, b < g x ∧ g x < d ∧ Tests F d (g x) ∧
        Cap reg n (g x) := by
  constructor
  · rintro ⟨f,t,e⟩
    have l (x) (j : x ∈ insert b F) : x ≤ b :=
      (Finset.mem_insert.mp j).elim Eq.le (low _)
    obtain ⟨n,g,c,w,u,r⟩ := t.lower high (F:=insert b F)
      (fun _ j _ k => (l _ j).trans_lt (e _ k).1)
    refine ⟨n,g,c,fun _ j => ⟨u _ (Finset.mem_insert_self _ _) _ j,
      (w _ j).1.trans_lt (e _ j).2.1,?_,(w _ j).2⟩⟩
    intro xs l h
    exact ⟨h.1,(r _ j _ _ (fun _ k => Finset.mem_insert_of_mem (h.1 _ k))).mpr
      ((e _ j).2.2 _ _ h).2⟩
  rintro ⟨n,g,c,w⟩
  have e : FiniteDiagram reg (G.image g) := by
    apply finiteDiagram_of_cap (n:=n)
    intro z j
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp j
    exact (w _ i).2.2.2
  exact ⟨g,finiteTarget_of_copy c e,fun _ i =>
    ⟨(w _ i).1,(w _ i).2.1,(w _ i).2.2.1⟩⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem clear_of_finiteTarget (s : Screen F b) (v : b < D)
    (high : ∀ x ∈ G, D ≤ x) (t : FiniteTarget reg G f)
    (u : ∀ x ∈ G, b < f x ∧ f x < D ∧ Tests F D (f x)) :
    ∃ h, PosCopy D (F ∪ G) h ∧ Copy D G h ∧
      (∀ x ∈ G, b < h x ∧ h x < D) ∧ Clear D (G.image h) := by
  obtain ⟨n,g,c,w⟩ := (finiteTarget_iff reg high (fun _ i => (s _ i).1)).mp ⟨_,t,u⟩
  refine clear_of_tests reg s v high c (fun _ i => ⟨(w _ i).1,(w _ i).2.1⟩)
    (fun _ i => (w _ i).2.2.1) ?_
  intro x i y _ h
  obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp i
  apply (w _ j).2.2.2.no_limit _ _ h
  intro r l
  obtain ⟨_,a,e⟩ := leastPosCoreI_isLimit reg l.1
  exact l.2 a e


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FiniteTarget.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finiteTarget_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.clear_of_finiteTarget

