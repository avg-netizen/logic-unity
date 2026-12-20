import LogicUnity.CrossRepo.ImageCoreCofinalLiftFiniteGap

/-!
# Slicing with fixed lower parameters

All parameters below the input can be kept strictly below the
translated segments. For each selected point the translation and
its inverse preserve every terminal sign over those parameters,
including signs of rows with an infinite upper gap.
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

variable {reg : Reg Ω} {i : Ω → ℕ} {B Q : Ω → Ω}

theorem guarded_slices (reg : Reg Ω) (G F : Finset Ω)
    (below : ∀ x ∈ F, ∀ y ∈ G, x < y) :
    ∃ n B i Q f, SliceMap reg G n B i Q f ∧ ∀ x ∈ F, ∀ y ∈ G, x < Q (B y) := by
  obtain ⟨n,B,i,t⟩ := segments reg G
  let A := G.image (fun y => run reg y (n+1))
  choose Q h using (fun x => cap_approx reg x n G (F ∪ A))
  refine ⟨n,B,i,Q,fun x => run reg (Q (B x)) (i x),⟨t,?_,fun _ => rfl⟩,?_⟩
  · intro x
    exact ⟨(h _).cap,(h _).move,(h _).fixed,
      fun _ j => (h _).above _ (Finset.mem_union_right _ j),(h _).width,(h _).reach⟩
  exact fun _ j _ k =>
    (h _).above _ (Finset.mem_union_left _ j) (below _ j _ (t.mem _ k))

theorem SliceMap.terminal (v : SliceMap reg G n B i Q f) (j : y ∈ G)
    (low : ∀ x ∈ F, x < Q (B y)) (sub : ∀ x ∈ xs, x ∈ F) :
    Fact (xs ++ [f y]) l ↔ Fact (xs ++ [y]) l := by
  obtain ⟨g,k,w⟩ := v.focus _ low
  have i' (x) (u : x ∈ F) :
      x ∈ F ∪ (G.filter (fun t => B t = B y)).image f := Finset.mem_union_left _ u
  have mem (x) (u : x ∈ xs ++ [f y]) :
      x ∈ F ∪ (G.filter (fun t => B t = B y)).image f := by
    rcases List.mem_append.mp u with m|m
    · exact i' _ (sub _ m)
    rw [List.mem_singleton.mp m]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨j,rfl⟩))
  have eq : xs.map g = xs :=
    (List.map_congr_left (g:=id) (fun _ h => k.2.1 _ (i' _ (sub _ h))
      (low _ (sub _ h)))).trans (List.map_id _)
  rw [k.2.2 _ _ mem,List.map_append,eq,List.map_singleton,w _ j rfl]

theorem SliceMap.tests (v : SliceMap reg G n B i Q f) (j : y ∈ G)
    (low : ∀ x ∈ F, x < Q (B y)) : Tests F d (f y) ↔ Tests F d y := by
  exact ⟨fun k _ _ h => ⟨h.1,(v.terminal j low h.1).mp (k _ _ h).2⟩,
    fun k _ _ h => ⟨h.1,(v.terminal j low h.1).mpr (k _ _ h).2⟩⟩

/-- The cap can be imposed without touching the start of an upper
interval whenever that start is sparse. -/
theorem slices_start (reg : Reg Ω) (G : Finset Ω) (s : Sparse d)
    (high : ∀ x ∈ G, d ≤ x) :
    ∃ n f, f d = d ∧ (∀ x ∈ G, d ≤ f x ∧ f x ≤ x ∧ Cap reg n (f x)) ∧
      (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
      ∀ zs l, (∀ x ∈ zs, x ∈ G) → (Fact (zs.map f) l ↔ FiniteFact reg zs l) := by
  obtain ⟨m,B,i,Q,f,t⟩ := slices reg (insert d G)
  have j : d ∈ insert d G := Finset.mem_insert_self _ _
  have sub := Finset.subset_insert d G
  have c : Cap reg m d := fun _ w => sparse_cap s reg _ (w.mono (by omega))
  have eq := t.fixed_start j (fun _ i => (Finset.mem_insert.mp i).elim Eq.ge (high _)) c
  exact ⟨m,f,eq,fun _ i => ⟨eq.ge.trans (t.mono j (sub i) (high _ i)),
    t.le (sub i),t.cap _⟩,fun _ i _ k => t.strict (sub i) (sub k),
    fun _ _ h => t.row (fun _ j => sub (h _ j))⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.guarded_slices
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.slices_start

