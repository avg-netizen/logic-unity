import LogicUnity.CrossRepo.ImageCoreBoundedEscape

/-!
# A uniform bound on possible new terminal facts

The low set is fixed. No restriction is put on list length or
stride. Only suitable requests with escaping answers can prevent
the eventual negative inclusion on this set.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


local notation "D" => leastPosCoreI reg

def ReflectsType (F : Finset Ω) (y d : Ω) :=
  ∀ xs l, (∀ x ∈ xs, x ∈ F) → Fact (xs ++ [y]) l → Fact (xs ++ [d]) l

theorem tail_of_closed (v : p < d)
    (u : ∀ x ∈ F, ClosedHead d x) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d → ReflectsType F y d := by
  classical
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  let A (z : List Ω × ℕ) (y : Ω) := Fact (z.1 ++ [y]) z.2 → Fact (z.1 ++ [d]) z.2
  have k : ∀ i ∈ T, ∃ b < d, ∀ y, b < y → y < d → A i y := by
    rintro ⟨xs,l⟩ h
    by_cases r : Recurs d xs l
    · obtain ⟨j,_⟩ := Finset.mem_product.mp h
      have f : Fact (xs ++ [d]) l := by
        cases xs with
        | nil => exact r.nonsuitable (by simp [Suitable];omega)
        | cons x zs =>
          have z : x ∈ F := (Finset.mem_sort _).mp
            ((List.mem_sublists.mp (List.mem_toFinset.mp j)).subset List.mem_cons_self)
          exact u x z _ _ rfl r
      exact ⟨p,v,fun _ _ _ _ => f⟩
    obtain ⟨b,s,g⟩ := absent v r
    exact ⟨b,s,fun y i j w => (g y i j w).elim⟩
  obtain ⟨b,s,j,w⟩ := finite_tail T v A k
  refine ⟨b,s,j,?_⟩
  intro y t e xs l g h
  have z := fact_shape h
  have m := sorted_test (List.pairwise_append.mp z.1).1 g
  have r := (List.mem_sublists.mp (List.mem_toFinset.mp m)).length_le
  rw [Finset.length_sort] at r
  have l' : l < F.card+1 := by
    have := z.2.2
    simp only [List.length_append,List.length_singleton] at this
    omega
  exact w y t e (xs,l) (Finset.mem_product.mpr ⟨m,Finset.mem_range.mpr l'⟩) h

theorem no_escape_tail (k : PosCoreI d) (v : p < d)
    (low : ∀ x ∈ F, x < d) (t : ∀ x ∈ F, ¬EscapeAt d x) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d → ReflectsType F y d :=
  tail_of_closed v (fun x i =>
    of_not_not (fun h => t x i ((escape_iff k (low _ i)).mpr h)))

theorem tail_closed (k : ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
    ∃ b < d, ∀ y, b < y → y < d → ReflectsType F y d) : ClosedHead d p := by
  intro xs l _ r
  obtain ⟨b,t,g⟩ := k xs.toFinset (fun _ s => r.below _ (List.mem_toFinset.mp s))
  obtain ⟨y,i,j,h⟩ := r.above t
  exact g y j i _ _ (fun _ s => List.mem_toFinset.mpr s) h

theorem uniform_iff (k : PosCoreI d) (v : p < d) :
    (∀ x < d, ¬EscapeAt d x) ↔ ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
      ∃ b < d, ∀ y, b < y → y < d → ReflectsType F y d := by
  constructor
  · intro h F low
    obtain ⟨b,t,_,g⟩ := no_escape_tail k v low (fun _ i => h _ (low _ i))
    exact ⟨b,t,g⟩
  exact fun h _ s r => (escape_iff k s).mp r (tail_closed h)


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.tail_of_closed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.no_escape_tail
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.tail_closed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.uniform_iff
