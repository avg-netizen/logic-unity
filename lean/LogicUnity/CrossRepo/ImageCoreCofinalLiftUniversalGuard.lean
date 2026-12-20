import LogicUnity.CrossRepo.ImageCoreCofinalLiftTableTraces

/-!
# A single finite guard for every terminal diagram of bounded size

The labels in H need not be bounded and can be chosen after
the guard. Only the cardinality bound enters the construction.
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


def GuardAll (x : Ω) (n : ℕ) (F : Finset Ω) :=
  (∀ t ∈ F, t < x) ∧ ∀ H A : Finset Ω, H.card ≤ n → A ⊆ H →
    ∀ f, Trace x H A F f → Echo x H A

theorem GuardAll.expand (k : GuardAll x n F) (s : F ⊆ L)
    (v : ∀ t ∈ L, t < x) : GuardAll x n L :=
  ⟨v,fun H A i j _ t => k.2 H A i j _ (t.restrict s)⟩

theorem table_guard (x : Ω) (q : SmallTable (Fin n)) :
    ∃ L : Finset Ω, (∀ t ∈ L, t < x) ∧ ∀ H A : Finset Ω, Describes q H A →
      ∀ f, Trace x H A L f → Echo x H A := by
  by_cases k : ∃ H A : Finset Ω, Describes q H A
  · obtain ⟨H,A,j⟩ := k
    obtain ⟨L,b,u⟩ := trace_guard x H
    refine ⟨L,b,?_⟩
    intro H' A' h f t
    obtain ⟨g,v⟩ := j.test h
    exact (j.echo h).mp (u _ j.1 _ (v.trace j.1 t))
  exact ⟨∅,by simp,fun H A h => (k ⟨H,A,h⟩).elim⟩

theorem cardinal_guard (x : Ω) (n : ℕ) :
    ∃ L : Finset Ω, (∀ t ∈ L, t < x) ∧ ∀ H A : Finset Ω, H.card = n → A ⊆ H →
      ∀ f, Trace x H A L f → Echo x H A := by
  classical
  choose W w using (fun q : SmallTable (Fin n) => table_guard x q)
  refine ⟨Finset.univ.biUnion W,?_,?_⟩
  · intro t i
    obtain ⟨q,_,j⟩ := Finset.mem_biUnion.mp i
    exact (w q).1 t j
  intro H A k s f t
  have ex : ∃ q : SmallTable (Fin n), Describes q H A := by
    subst n; exact describes s
  obtain ⟨q,h⟩ := ex
  exact (w q).2 H A h _ (t.restrict (fun _ j =>
    Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,j⟩))

theorem universal_guard (x : Ω) (n : ℕ) : ∃ F : Finset Ω, GuardAll x n F := by
  choose W w using cardinal_guard x
  refine ⟨(Finset.range (n+1)).biUnion W,?_,?_⟩
  · intro t i
    obtain ⟨m,_,j⟩ := Finset.mem_biUnion.mp i
    exact (w m).1 t j
  intro H A k s f t
  exact (w H.card).2 H A rfl s _ (t.restrict (fun _ j =>
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le k),j⟩))

theorem GuardAll.iff (k : GuardAll x n F) (u : H.card ≤ n) (s : A ⊆ H) :
    Echo x H A ↔ ∃ f, Trace x H A F f := by
  exact ⟨fun h => h F k.1,fun ⟨_,t⟩ => k.2 H A u s _ t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.universal_guard
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.GuardAll.iff

