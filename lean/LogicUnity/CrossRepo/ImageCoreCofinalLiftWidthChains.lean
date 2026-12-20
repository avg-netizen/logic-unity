import LogicUnity.CrossRepo.ImageCoreCofinalLiftFiniteTargets

/-!
# Finite chains with prescribed width below the positive core

A finite run of offsets witnesses a width by positive facts and
strict inequalities alone. Thus one can lower an entire chain of
arbitrary finite width, including witnesses of outgoing edges between
each vertex and its successor.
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


variable {reg : Reg Ω}

theorem Width.map (t : Width reg n a b) (p : PosCopy d G f) (j : a ∈ G)
    (u : ∀ i ≤ n+1, run reg b i ∈ G) : Width reg n (f a) (f b) := by
  have k := p.2.2 [a,b,run reg b (n+1)] 1
    (by simp [j,show b ∈ G from u 0 (by omega),u _ le_rfl]) t.row
  refine ⟨_,?_,k⟩
  have e := run_le_of_map reg (a:=b) (n:=n+1) (f:=f) (r:=f b)
    (fun i h => p.1 _ (u _ h.le) _ (u _ h) (run_cov reg b i).1) le_rfl
  exact (run_cov reg _ _).1.trans_le e

noncomputable def runs (reg : Reg Ω) (G : Finset Ω) (n : ℕ) : Finset Ω :=
  G.biUnion (fun x => (Finset.range (n+1)).image (run reg x))

theorem mem_runs : z ∈ runs reg G n ↔ ∃ x ∈ G, ∃ i ≤ n, run reg x i = z := by
  simp [runs]

theorem runs_mem (reg : Reg Ω) (h : x ∈ G) (e : m ≤ n) :
    run reg x m ∈ runs reg G n := mem_runs.mpr ⟨_,h,_,e,rfl⟩

theorem subset_runs (reg : Reg Ω) (G : Finset Ω) (n : ℕ) : G ⊆ runs reg G n :=
  fun _ i => runs_mem reg i (Nat.zero_le n)

/-- Separate outgoing witnesses give each selected vertex a following
point before the next one, even when the vertex is a leaf. -/
structure WidthStock (reg : Reg Ω) (F G : Finset Ω) (a b d : Ω) (n : ℕ)
    (P : Ω → Ω → Prop) (f u : Ω → Ω) : Prop where
  above : b < a
  roots : ∀ x ∈ G, Width reg n a (f x)
  edge : ∀ x ∈ G, ∀ y ∈ G, P x y → Width reg n (f x) (f y)
  out : ∀ x ∈ G, Width reg n (f x) (u x)
  sep : ∀ x ∈ G, ∀ y ∈ G, x < y → u x < f y
  upper : ∀ x ∈ G, u x < d
  tests : ∀ x ∈ G, Tests F d (f x)

variable {P : Ω → Ω → Prop} {u : Ω → Ω}

theorem WidthStock.strict (t : WidthStock reg F G a b d n P f u)
    (j : x ∈ G) (k : y ∈ G) (l : x < y) : f x < f y :=
  (t.out _ j).lt.trans (t.sep _ j _ k l)

theorem WidthStock.top (t : WidthStock reg F G a b d n P f u) (j : x ∈ G) : f x < d :=
  (t.out _ j).lt.trans (t.upper _ j)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem width_chain (n m : ℕ) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ g : ℕ → Ω, (∀ i < m, Inside F b D (g i)) ∧
      ∀ i j, i < j → j < m → Width reg n (g i) (g j) := by
  obtain ⟨p,e,_,t⟩ := shifted_cores reg ℕ (Iio_leastPosCoreI_countable reg)
  let q i := p i 0
  have mono : StrictMono q := fun _ _ h => (t _ _ h).lt 0
  let G := (Finset.range m).image q
  have mem (i) (v : i < m) : q i ∈ G := Finset.mem_image_of_mem _ (Finset.mem_range.mpr v)
  have hi (x) (v : x ∈ runs reg G (n+1)) : D ≤ x := by
    obtain ⟨z,w,j,_,rfl⟩ := mem_runs.mp v
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp w
    exact (e.le.trans (mono.monotone (Nat.zero_le i))).trans (run_ge reg _ _)
  obtain ⟨f,h,u,w⟩ := screened_positive reg low hi bd
  have sub (i) (j : i < m) := subset_runs reg _ (n+1) (mem _ j)
  refine ⟨f ∘ q,fun i j => ⟨(u _ (sub i j)).1,(u _ (sub i j)).2,w _ (sub i j)⟩,?_⟩
  intro i j ij jm
  have v : Width reg n (q i) (q j) := by
    rw [width_iff,show q j = p j 0 from rfl,← ((t i j ij).nat reg (n+1)).2]
    exact (t i j ij).triple (show (0 : ℕ) < n+1 by omega)
  exact v.map h (sub _ (ij.trans jm)) (fun _ l => runs_mem reg (mem _ jm) l)

theorem Forest.stock (t : Forest G P) (n : ℕ) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ a f u, WidthStock reg F G a b D n P f u := by
  let m := 2 * G.card + 3
  let i x := 2 * place G x + 1
  have v (x) : i x + 1 < m := by unfold i m;have := place_le G x; omega
  have j (x) : i x < m := (Nat.lt_succ_self _).trans (v _)
  have across (x) (w : x ∈ G) (y) (h : x < y) : i x + 1 < i y := by
    unfold i;have := place_strict w h; omega
  obtain ⟨g,r,k⟩ := width_chain reg n m low bd
  refine ⟨g 0,g ∘ i,fun x => g (i x + 1),(r _ (by unfold m; omega)).1,
    fun _ _ => k _ _ (by unfold i; omega) (j _),?_,
    fun _ _ => k _ _ (Nat.lt_succ_self _) (v _),
    fun _ h _ _ e => (k _ _ (across _ h _ e) (j _)).lt,fun _ _ => (r _ (v _)).2.1,
    fun _ _ => (r _ (j _)).2.2⟩
  exact fun _ h _ z e => k _ _ ((Nat.lt_succ_self _).trans (across _ h _ (t.lt _ h _ z e))) (j _)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.map
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.width_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forest.stock
