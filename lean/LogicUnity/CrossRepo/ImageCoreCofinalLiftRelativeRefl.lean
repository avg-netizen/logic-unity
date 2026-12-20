import LogicUnity.CrossRepo.ImageCoreCofinalLiftGuardedLoss

/-!
# Finite reflection tests within a cut interval

When every point below the roof is reached, the left endpoint
supplies all missing lower tests. A failed reflection then has
a finite witness in the closed-open interval itself.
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


def Challenge (d c : Ω) (G : Finset Ω) :=
  d ∈ G ∧ ∀ x ∈ G, d ≤ x ∧ x < c

structure Solved (d c : Ω) (xs : List Ω) (l : ℕ) (G : Finset Ω) (m : Ω → Ω) : Prop where
  positive : PosCopy d G m
  inside : ∀ x ∈ G, d ≤ m x ∧ m x < c
  fixed : ∀ x ∈ G, (∀ z ∈ xs, x < z) → m x = x
  shifts : ∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ G → m b = a

theorem solve_challenge (lim : ∀ x ∈ xs, d < x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l) (v : Challenge d c G) :
    ∃ m, Solved d c xs l G m := by
  obtain ⟨m,b,r,t,p,h⟩ := bounded_refl (fun _ i => (lim _ i).2) u (fun _ i => (v.2 _ i).2)
  have eq := t d v.1 (fun _ i => (lim _ i).1)
  refine ⟨m,⟨r,fun _ i e => (e.not_ge (v.2 _ i).1).elim,fun _ _ j k => h _ _ k j⟩,?_,t,p⟩
  intro x i
  refine ⟨?_,b _ i⟩
  rcases (v.2 _ i).1.eq_or_lt with rfl|j
  exacts [eq.ge,(eq.symm.trans_lt (r _ v.1 _ i j)).le]

theorem relative_refl (s : Cut d) (reach : OpenReach d c) (dc : d < c)
    (lim : ∀ x ∈ xs, d < x ∧ x < c) :
    Refl (BelowR Fact c) xs c l ↔ ∀ G, Challenge d c G → ∃ m, Solved d c xs l G m := by
  refine ⟨fun h _ v => solve_challenge lim h v,?_⟩
  intro all F bound
  let L := F.filter (· < d)
  let H := insert d (F.filter (d ≤ ·))
  have low (x) (i : x ∈ L) := (Finset.mem_filter.mp i).2
  have add (x) (i : x ∈ F) (t : d ≤ x) : x ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,t⟩)
  have sub : F ⊆ L ∪ H := by
    intro x i
    rcases lt_or_ge x d with a|a
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,a⟩),Finset.mem_union_right _ (add _ i a)]
  have hi (x) (i : x ∈ H) : d ≤ x ∧ x < c := by
    rcases Finset.mem_insert.mp i with rfl|j
    exacts [⟨le_rfl,dc⟩,⟨(Finset.mem_filter.mp j).2,bound _ (Finset.mem_filter.mp j).1⟩]
  obtain ⟨m,j,b,t,p⟩ := all H ⟨Finset.mem_insert_self ..,hi⟩
  let k := fun x => if x < d then x else m x
  have r (x) (i : x ∈ H) : ∀ zs n, TerminalType L x zs n → TerminalType L (m x) zs n := by
    rw [Cut.lower_type s low reach (hi _ i).1 (hi _ i).2,
      Cut.lower_type s low reach (b _ i).1 (b _ i).2]
    exact fun _ _ => id
  have a : PosCopy d F k := posCopy_mono_subset
    (Cut.paste s low (fun _ i => (hi _ i).1)
      (fun _ i _ h => (low _ i).trans_le (b _ h).1) j r) sub
  have out (x) (i : x ∈ F) : k x < c := by
    unfold k
    split
    · exact bound _ i
    exact (b x (add _ i (le_of_not_gt (by assumption)))).2
  refine ⟨k,a.1,?_,?_,?_⟩
  · intro x i z
    unfold k
    split
    · rfl
    exact t _ (add _ i (le_of_not_gt (by assumption))) z
  · intro i x y a h u
    have he := (lim y (List.mem_of_getElem? h)).1.le
    rw [show k y = m y from if_neg he.not_gt]
    exact p _ _ _ a h (add _ u he)
  intro ys n t onF
  refine ⟨a.2.2 _ _ onF t.1,?_⟩
  intro y h
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
  exact out _ (onF _ i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.solve_challenge
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.relative_refl

