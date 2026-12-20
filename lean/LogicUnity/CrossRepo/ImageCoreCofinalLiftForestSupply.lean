import LogicUnity.CrossRepo.ImageCoreCofinalLiftForests

/-!
# A sparse exact forest in every guarded tail

First reserve one anchor and two chain points per vertex. The
confined realization keeps its anchor, even after simultaneous
sparsification, so all prescribed terminal requirements pass to every
vertex and its successor.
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

variable {P : Ω → Ω → Prop}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem reserve_supply (G : Finset Ω) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ a f u v, b < a ∧ Tests F D a ∧ Reserve a a D G f u v := by
  classical
  let M := 2 * G.card + 3
  let A := (Finset.range M).image (run reg D)
  obtain ⟨g,s⟩ := supply reg A low bd
  let i (x) := run reg D (2 * place G x + 1)
  let j (x) := run reg D (2 * place G x + 2)
  have mem (n) (u : n < M) : run reg D n ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr u)
  have start : D ∈ A := mem 0 (by unfold M; omega)
  have im (x) : i x ∈ A := mem _ (by unfold M; have := place_le G x; omega)
  have jm (x) : j x ∈ A := mem _ (by unfold M; have := place_le G x; omega)
  have first (x) : D < i x := run_strict reg D (show 0 < 2 * place G x + 1 by omega)
  have ev (x) : i x < j x := run_strict reg D (Nat.lt_succ_self _)
  have sep (x) (u : x ∈ G) (y) (l : x < y) : j x < i y :=
    run_strict reg D (by have := place_strict u l; omega)
  refine ⟨g D,g ∘ i,g ∘ j,stepUp reg ∘ g ∘ j,s.low _ start,(s.test _ start).1,
    fun x _ => s.strict _ start _ (im _) (first x),fun x _ => s.chain _ start _ (im _) (first x),
    fun x u y _ l => s.chain _ (im _) _ (im _) ((ev x).trans (sep _ u _ l)),
    fun x _ => (s.chain _ (im _) _ (jm _) (ev x)).at_succ (cov_step reg _),
    fun x _ => s.upper _ (jm x),?_⟩
  intro x u y _ l
  have h := s.strict _ (jm _) _ (im _) (sep _ u _ l)
  have w : stepUp reg (g (j x)) ≤ g (i y) := le_of_not_gt fun t => (cov_step reg _).2 h t
  exact w.lt_of_ne fun e => s.active _ (im y) _ (e ▸ cov_step reg _)

theorem Cluster.sparsify (k : Cluster a a d G P f) :
    ∃ g, Cluster a a d G P g ∧ ∀ x ∈ G, Sparse (g x) := by
  classical
  obtain ⟨r,s⟩ := exact_sparse {a} (G.image f)
  let g := r ∘ f
  have mem (x) (i : x ∈ G) := Finset.mem_image_of_mem f i
  have above (x) (i : x ∈ G) : a < g x :=
    s.above _ (mem _ i) _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)) (k.above _ i)
  refine ⟨g,⟨above,?_,?_,fun _ i _ j u => s.strict _ (mem _ i) _ (mem _ j) (k.strict _ i _ j u),
    fun _ i _ j u => (s.pin _ (mem _ i) _ (mem _ j)).trans (k.rel _ i _ j u)⟩,
    fun _ i => s.sparse _ (mem _ i)⟩
  · intro x i
    rcases s.below _ (mem _ i) with e|e
    · rw [show g x = f x from e]
      exact k.pins _ i
    exact (k.pins _ i).tree e (above _ i)
  intro x i
  obtain ⟨u,h,w⟩ := k.active _ i
  refine ⟨u,h,?_⟩
  rcases s.below _ (mem _ i) with e|e
  · rw [show g x = f x from e]
    exact w
  exact e.trans w

structure ForestSupply (F G : Finset Ω) (b d : Ω) (P : Ω → Ω → Prop) (g : Ω → Ω) : Prop where
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y
  sparse : ∀ x ∈ G, Sparse (g x)
  active : ∀ x ∈ G, ∀ y, ¬ y ⋖ g x
  rel : ∀ x ∈ G, ∀ y ∈ G, x < y → (Pin (g x) (g y) ↔ P x y)
  low : ∀ x ∈ G, b < g x
  upper : ∀ x ∈ G, stepUp reg (g x) < d
  test : ∀ x ∈ G, Tests F d (g x) ∧ Tests F d (stepUp reg (g x))

theorem Forest.supply (m : Forest G P) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ g, ForestSupply reg F G b D P g := by
  obtain ⟨a,f,u,v,ba,t,r⟩ := reserve_supply reg G low bd
  obtain ⟨p,k⟩ := m.realize reg r
  obtain ⟨g,o,s⟩ := k.sparsify
  refine ⟨g,o.strict,s,?_,o.rel,fun _ i => ba.trans (o.above _ i),?_,?_⟩
  · intro x i
    obtain ⟨_,_,p⟩ := o.active _ i
    exact p.no_prev
  · intro x i
    obtain ⟨_,d,p⟩ := o.active _ i
    exact (le_of_not_gt fun t => (cov_step reg _).2 p.lt t).trans_lt d
  intro x i
  obtain ⟨_,_,p⟩ := o.active _ i
  have h : Tests F D (g x) := fun ys l j => ⟨j.1,lift_fact (o.pins _ i).reach (t ys l j).2⟩
  have w := p.reach.trim (cov_step reg _).1.le (le_of_not_gt fun t => (cov_step reg _).2 p.lt t)
  exact ⟨h,fun ys l j => ⟨j.1,lift_fact w (h ys l j).2⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reserve_supply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cluster.sparsify
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forest.supply

