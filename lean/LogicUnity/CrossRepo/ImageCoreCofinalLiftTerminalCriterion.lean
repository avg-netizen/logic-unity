import LogicUnity.CrossRepo.ImageCoreCofinalLiftPinTraces

/-!
# A local terminal criterion for a pin

The pin into a given pivot is decided by the family of finite
tests inside the closed interval up to that pivot. For each test
all labels except the pivot are lowered. Its true final rows must
hold at the left endpoint with exactly those lowered labels.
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


theorem Pin.echo (t : Pin d y) (high : ∀ x ∈ H, d ≤ x ∧ x ≤ y) :
    Echo d H (H.erase y) := by
  refine AtPin.echo (z:=y) (f:=id) ⟨t,?_,fun _ _ _ _ => id,?_,?_⟩
  · intro x i
    obtain ⟨n,j⟩ := Finset.mem_erase.mp i
    exact ⟨(high _ j).1,(high _ j).2.lt_of_ne n⟩
  · intro xs n _ u
    rwa [List.map_id]
  intro xs n _ x i j u
  have eq : x = y := of_not_not fun h => j (Finset.mem_erase.mpr ⟨h,i⟩)
  rwa [List.map_id,← eq]

def TopTest (d : Ω) (H : Finset Ω) (y : Ω) :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
    ∃ h, PosCopy d H h ∧ h y = d ∧ (∀ x ∈ H, ∀ u ∈ F, u < h x) ∧
      ∀ x ∈ H, Tests F d (h x)

theorem Echo.top_test (v : Echo d H (H.erase y)) (_dy : d ≤ y)
    (high : ∀ x ∈ H, d ≤ x ∧ x ≤ y) : TopTest d H y := by
  intro F low
  obtain ⟨f,k⟩ := v F low
  let h := fun x => if x = y then d else f x
  have hy : h y = d := if_pos rfl
  have equ (x) (i : x ∈ H.erase y) : h x = f x := if_neg (Finset.mem_erase.mp i).1
  have below (x) (i : x ∈ H) (l : x < y) : x ∈ H.erase y := Finset.mem_erase.mpr ⟨l.ne,i⟩
  refine ⟨h,⟨?_,fun x i l => (l.not_ge (high _ i).1).elim,?_⟩,hy,?_,?_⟩
  · intro x i z j t
    have a := below _ i (t.trans_le (high _ j).2)
    rw [equ _ a]
    rcases (high _ j).2.lt_or_eq with r|rfl
    · have b := below _ j r
      rw [equ _ b]
      exact k.strict _ a _ b t
    rw [hy]; exact k.low _ a
  · intro xs n sub u
    by_cases t : y ∈ xs
    · have ne : xs ≠ [] := by rintro rfl; simp at t
      have e : xs.getLast ne = y := by
        apply le_antisymm (high _ (sub _ (List.getLast_mem ne))).2
        rw [← List.dropLast_append_getLast ne] at t
        rcases List.mem_append.mp t with i|i
        · exact (before_last (d:=xs.getLast ne) (xs:=xs.dropLast) (l:=n)
            (by rwa [List.dropLast_append_getLast ne]) _ i).le
        exact (List.mem_singleton.mp i).le
      have w : Fact (xs.dropLast ++ [y]) n := by rw [← e,List.dropLast_append_getLast ne]; exact u
      have lim (x) (i : x ∈ xs.dropLast) := below _ (sub _ (List.mem_of_mem_dropLast i))
        (before_last w _ i)
      have a : xs.dropLast.map h = xs.dropLast.map f :=
        List.map_congr_left (fun _ i => equ _ (lim _ i))
      rw [← List.dropLast_append_getLast ne,List.map_append,List.map_singleton,e,hy,a]
      exact k.endrow _ _ lim _ (sub _ t) (Finset.notMem_erase _ _) w
    have a (x) (i : x ∈ xs) := Finset.mem_erase.mpr
      ⟨show x ≠ y from fun j => t (j ▸ i),sub _ i⟩
    rw [List.map_congr_left (g:=f) (fun _ i => equ _ (a _ i))]
    exact k.positive _ _ a u
  · intro x i
    rcases (high _ i).2.lt_or_eq with l|rfl
    · rw [equ _ (below _ i l)]
      exact k.high _ (below _ i l)
    rw [hy]; exact low
  intro x i
  rcases (high _ i).2.lt_or_eq with l|rfl
  · rw [equ _ (below _ i l)]
    exact k.test _ (below _ i l)
  rw [hy]; exact fun _ _ => id

theorem pin_of_top_tests (reg : Reg Ω) (s : Stopped d) (dy : d < y) (t : Reach d y)
    (u : ∀ H : Finset Ω, y ∈ H → (∀ x ∈ H, d ≤ x ∧ x ≤ y) → TopTest d H y) : Pin d y := by
  apply (pin_iff reg s dy).mpr
  intro F G l i h
  obtain ⟨f,k,j,b,e⟩ := u _ i h F l
  refine ⟨f,k,j,fun _ i _ m => b _ m _ i,?_⟩
  intro x a
  rw [low_type s l t (h _ a).1 (h _ a).2]
  exact e _ a

theorem pin_iff_echo (reg : Reg Ω) (s : Stopped d) (dy : d < y) (t : Reach d y) :
    Pin d y ↔ ∀ H : Finset Ω, y ∈ H → (∀ x ∈ H, d ≤ x ∧ x ≤ y) → Echo d H (H.erase y) :=
  ⟨fun k _ _ h => k.echo h,fun u =>
    pin_of_top_tests reg s dy t (fun _ i h => (u _ i h).top_test dy.le h)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.echo
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Echo.top_test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_of_top_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_iff_echo

