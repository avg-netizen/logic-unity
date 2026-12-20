import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminalHeads

/-!
# All terminal variation on a finite support

After passing a single bound, the only positive tests still needed
are truths at the core that fail arbitrarily late. The only negative
tests still needed are false rows with cofinally many earlier truths.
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


def RecurringFailure (d : Ω) (xs : List Ω) (l : ℕ) :=
  Recurs d xs l ∧ ¬Fact (xs ++ [d]) l

def Varies (d : Ω) (xs : List Ω) (l : ℕ) :=
  Holes d xs l ∨ RecurringFailure d xs l

theorem eventually_fixed (pd : p < d) (v : ¬Varies d xs l) :
    ∃ b < d, ∀ y, b < y → y < d → (Fact (xs ++ [y]) l ↔ Fact (xs ++ [d]) l) := by
  by_cases h : Fact (xs ++ [d]) l
  · have n : ¬∀ b < d, ∃ y < d, b < y ∧ ¬Fact (xs ++ [y]) l :=
      fun k => v (.inl ⟨h,k⟩)
    push Not at n
    obtain ⟨b,x,t⟩ := n
    exact ⟨b,x,fun _ l j => iff_of_true (t _ j l) h⟩
  obtain ⟨b,x,t⟩ := absent (xs:=xs) (l:=l) pd (fun r => v (.inr ⟨r,h⟩))
  exact ⟨b,x,fun _ l j => iff_of_false (t _ l j) h⟩

theorem eventually_fixed_on (F : Finset Ω) (pd : p < d) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d → ∀ xs l, (∀ x ∈ xs, x ∈ F) →
      ¬Varies d xs l → (Fact (xs ++ [y]) l ↔ Fact (xs ++ [d]) l) := by
  classical
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  let P (i : List Ω × ℕ) (y : Ω) := ¬Varies d i.1 i.2 →
    (Fact (i.1 ++ [y]) i.2 ↔ Fact (i.1 ++ [d]) i.2)
  have stable (i : List Ω × ℕ) (_ : i ∈ T) : ∃ b < d, ∀ y, b < y → y < d → P i y := by
    by_cases u : Varies d i.1 i.2
    · exact ⟨_,pd,fun _ _ _ k => (k u).elim⟩
    obtain ⟨b,t,v⟩ := eventually_fixed pd u
    exact ⟨b,t,fun _ e j _ => v _ e j⟩
  obtain ⟨b,t,r,k⟩ := finite_tail T pd P stable
  refine ⟨_,t,r,?_⟩
  intro y j e xs l h u
  have member {z} (v : Fact (xs ++ [z]) l) : (xs,l) ∈ T := by
    have sh := fact_shape v
    have sel := sorted_test (List.pairwise_append.mp sh.1).1 h
    have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
    rw [Finset.length_sort] at z
    have ln : l < F.card+1 := by
      have q := sh.2.2
      simp only [List.length_append,List.length_singleton] at q
      omega
    exact Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr ln⟩
  exact ⟨fun w => (k _ j e _ (member w) u).mp w,fun w => (k _ j e _ (member w) u).mpr w⟩

theorem holes_tail (F : Finset Ω) (pd : p < d) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d →
      ((∀ xs l, (∀ x ∈ xs, x ∈ F) → Holes d xs l → Fact (xs ++ [y]) l) ↔ Tests F d y) := by
  obtain ⟨b,t,r,k⟩ := eventually_fixed_on F pd
  refine ⟨_,t,r,?_⟩
  intro y j e
  refine ⟨?_,fun m xs l h w => (m xs l ⟨h,w.1⟩).2⟩
  intro m xs l h
  refine ⟨h.1,?_⟩
  by_cases s : Holes d xs l
  · exact m _ _ h.1 s
  exact (k _ j e xs l h.1 (fun w => (w.resolve_left s).2 h.2)).mpr h.2

theorem varies_tail (F : Finset Ω) (pd : p < d) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d →
      ((∀ xs l, (∀ x ∈ xs, x ∈ F) → Varies d xs l →
        (Fact (xs ++ [y]) l ↔ Fact (xs ++ [d]) l)) ↔ TerminalType F y = TerminalType F d) := by
  obtain ⟨b,t,r,k⟩ := eventually_fixed_on F pd
  refine ⟨_,t,r,?_⟩
  intro y j e
  constructor
  · intro m
    funext xs l
    apply propext
    apply and_congr_right
    intro low
    by_cases s : Varies d xs l
    · exact m _ _ low s
    exact k _ j e _ _ low s
  intro w xs l h _
  exact ⟨fun v => (show TerminalType F d xs l from w ▸
    (show TerminalType F y xs l from ⟨h,v⟩)).2,
    fun v => (show TerminalType F y xs l from w.symm ▸
      (show TerminalType F d xs l from ⟨h,v⟩)).2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.eventually_fixed_on
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.holes_tail
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.varies_tail

