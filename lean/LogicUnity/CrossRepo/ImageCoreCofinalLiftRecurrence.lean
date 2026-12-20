import LogicUnity.CrossRepo.ImageCoreCofinalLiftRecords

/-!
# Simultaneous recurrence and the only possible new signs

At an active point, every positive terminal test can be retained
while lowering the point. One can also avoid all new terminal signs
on any prescribed finite set except for rows that recur together
with every finite positive test. Every such spurious row is suitable
for completion. Its basic and pointer clauses hold at the original
point, and the head admits an escaping completion request.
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


def Returns (p : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < p) →
    ∃ y < p, (∀ x ∈ F, x < y) ∧ Tests F p y ∧ Fact (xs ++ [y]) l

theorem Returns.recurs (v : Returns p xs l) : Recurs p xs l := by
  intro F low
  obtain ⟨y,e,a,_,h⟩ := v _ low
  exact ⟨y,e,a,h⟩

theorem Active.returns (v : Active p) (h : Fact (xs ++ [p]) l) : Returns p xs l := by
  intro F low
  have u (x) (i : x ∈ F ∪ xs.toFinset) : x < p :=
    (Finset.mem_union.mp i).elim (low _) (fun j => before_last h _ (List.mem_toFinset.mp j))
  obtain ⟨y,m,t,k⟩ := v.lower u
  have sf : F ⊆ F ∪ xs.toFinset := Finset.subset_union_left
  exact ⟨y,m,fun _ i => t _ (sf i),k.subset sf,
    (k _ _ ⟨fun _ i => Finset.mem_union_right _ (List.mem_toFinset.mpr i),h⟩).2⟩

theorem escape_of_nonclosed (v : x < p) (t : ¬ClosedHead p x) : EscapeAt p x := by
  have n : ¬ StableAnswers p x := fun h => t h.closed
  unfold StableAnswers at n
  push Not at n
  obtain ⟨xs,l,j,r,s,us,e,h⟩ := n
  exact ⟨xs,l,us,j,r,s,e,escaping v (by simpa using s.1) (by
    rintro ⟨ys,b,u⟩
    exact h ys b u)⟩

theorem Active.escape_iff (v : Active p) (b : x < p) : EscapeAt p x ↔ ¬ ClosedHead p x := by
  refine ⟨?_,escape_of_nonclosed b⟩
  rintro ⟨xs,l,us,e,r,s,t,k⟩ h
  obtain ⟨ys,a,m⟩ := (fact_unfold (c:=p) (by simp) (h _ _ e r)).2 s _ t
  have len : xs.length = 2*l := by simpa using s.1
  rw [final_eq len] at m
  exact k.unstable len a (v.returns m).recurs

/-- The discrepancy is in the completion clause even when pointer
and reflection tests of unbounded finite size are allowed. -/
structure LostCompletion (p : Ω) (xs : List Ω) (l : ℕ) : Prop where
  returns : Returns p xs l
  absent : ¬Fact (xs ++ [p]) l
  suitable : Suitable (xs ++ [p]) l
  basic : Basic (BelowR Fact p) p (xs ++ [p]) l
  escapes : ∀ x, xs.head? = some x → EscapeAt p x

theorem Returns.lost (v : Returns p xs l) (n : ¬Fact (xs ++ [p]) l) :
    LostCompletion p xs l := by
  have r := v.recurs
  refine ⟨v,n,of_not_not (fun u => n (r.nonsuitable u)),r.basic,?_⟩
  exact fun _ i => escape_of_nonclosed (r.below _ (List.mem_of_mem_head? i))
    (fun h => n (h _ _ i r))

/-- Gather simultaneous obstructions to all non-returning tests over F. -/
theorem return_guard (p : Ω) (F : Finset Ω) :
    ∃ L : Finset Ω, (∀ x ∈ L, x < p) ∧ ∀ y < p, (∀ x ∈ L, x < y) → Tests L p y →
      ∀ xs l, (∀ x ∈ xs, x ∈ F) → Fact (xs ++ [y]) l → Returns p xs l := by
  classical
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have separate (i : List Ω × ℕ) :
      ∃ G : Finset Ω, (∀ x ∈ G, x < p) ∧ ∀ y < p, (∀ x ∈ G, x < y) → Tests G p y →
        Fact (i.1 ++ [y]) i.2 → Returns p i.1 i.2 := by
    by_cases b : Returns p i.1 i.2
    · exact ⟨∅,by simp,fun _ _ _ _ _ => b⟩
    unfold Returns at b
    push Not at b
    obtain ⟨G,l,v⟩ := b
    exact ⟨G,l,fun _ u m t h => (v _ u m t h).elim⟩
  choose W w using separate
  refine ⟨T.biUnion W,?_,?_⟩
  · intro x i
    obtain ⟨j,_,m⟩ := Finset.mem_biUnion.mp i
    exact (w j).1 _ m
  intro y u m t zs n sub v
  have sh := fact_shape v
  have sel := sorted_test (List.pairwise_append.mp sh.1).1 sub
  have b := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
  rw [Finset.length_sort] at b
  have ln : n < F.card+1 := by
    have h := sh.2.2
    simp only [List.length_append,List.length_singleton] at h
    omega
  have i : (zs,n) ∈ T := Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr ln⟩
  have sw : W (zs,n) ⊆ T.biUnion W := fun _ j => Finset.mem_biUnion.mpr ⟨_,i,j⟩
  exact (w (zs,n)).2 y u (fun _ j => m _ (sw j)) (t.subset sw) v

theorem Active.approx (v : Active p) (low : ∀ x ∈ F, x < p) :
    ∃ y < p, (∀ x ∈ F, x < y) ∧ Tests F p y ∧
      ∀ xs l, (∀ x ∈ xs, x ∈ F) → Fact (xs ++ [y]) l →
        Fact (xs ++ [p]) l ∨ LostCompletion p xs l := by
  obtain ⟨L,b,t⟩ := return_guard p F
  have sf : F ⊆ F ∪ L := Finset.subset_union_left
  have sl : L ⊆ F ∪ L := Finset.subset_union_right
  have lim (x) (i : x ∈ F ∪ L) := (Finset.mem_union.mp i).elim (low _) (b _)
  obtain ⟨y,l,u,k⟩ := v.lower lim
  refine ⟨y,l,fun _ i => u _ (sf i),k.subset sf,fun xs n sub h => ?_⟩
  exact or_iff_not_imp_left.mpr
    (t y l (fun _ i => u _ (sl i)) (k.subset sl) xs n sub h).lost

theorem Fresh.loss (j : Fresh p F) (v : Active p) :
    ∃ xs l, (∀ x ∈ xs, x ∈ F) ∧ LostCompletion p xs l := by
  obtain ⟨y,b,u,t,w⟩ := v.approx j.1
  by_contra n
  apply j.2 _ b u
  funext xs l
  apply propext
  exact ⟨t _ _,fun h => ⟨h.1,(w _ _ h.1 h.2).resolve_right
    (fun k => n ⟨xs,l,h.1,k⟩)⟩⟩

theorem Fresh.four (j : Fresh p F) (v : Active p) : 4 ≤ F.card := by
  obtain ⟨xs,l,t,r⟩ := j.loss v
  have sel := sorted_test (List.pairwise_append.mp r.basic.1.1).1 t
  have b := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
  rw [Finset.length_sort] at b
  have h := r.suitable.1
  have m := r.suitable.2
  simp only [List.length_append,List.length_singleton] at h
  omega

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Active.escape_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Active.approx
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fresh.loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fresh.four

