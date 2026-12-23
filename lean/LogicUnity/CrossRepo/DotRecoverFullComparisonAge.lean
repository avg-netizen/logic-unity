import LogicUnity.CrossRepo.DotRecoverFullOnePointReduction
import Mathlib.Data.Fintype.Pi
namespace LogicUnity.CrossRepo.DotRecoverFullComparisonAge
open Function DotRecoverFullStrictSuperposition
variable {K I : Type} {α β : Type*} [LinearOrder α] [LinearOrder β]
variable (f : K→α→α) (g : K→β→β)

/-- Transfer of every finite list of forward-code comparisons
preserves graph equality by testing both strict orientations. -/
def AllComparisons (W : List (Comparison K I)) (x : I→α) (y : I→β) : Prop :=
  (∀ e∈W, Weak f x e↔Weak g y e) ∧ ∀ e∈W,Strict f x e↔Strict g y e

def flip (w : Comparison K I) : Comparison K I := ⟨w.right,w.j,w.left,w.i⟩

noncomputable def orient (x : I→α) (w : Comparison K I) : Comparison K I := by
  classical exact if Weak f x w then w else flip w

theorem orient_weak (x : I→α) (w : Comparison K I) : Weak f x (orient f x w) := by
  classical unfold orient
  split
  · assumption
  · exact le_of_not_ge (by assumption)

noncomputable def weakList (x : I→α) (V : List (Comparison K I)) : List (Comparison K I) :=
  (V++V.map flip).map (orient f x)

noncomputable def strictList (x : I→α) (V : List (Comparison K I)) : List (Comparison K I) := by
  classical exact (weakList f x V).filter (fun w=>decide (Strict f x w))

theorem strict_subset (x : I→α) (V : List (Comparison K I)) :
    ∀ e∈strictList f x V,e∈weakList f x V := by
  classical intro e E
  exact (List.mem_filter.mp E).1

theorem weak_holds (x : I→α) (V : List (Comparison K I)) :
    ∀ e∈weakList f x V,Weak f x e := by
  intro e E
  obtain ⟨w,_,rfl⟩:=List.mem_map.mp E
  exact orient_weak f x w

theorem strict_holds (x : I→α) (V : List (Comparison K I)) :
    ∀ e∈strictList f x V,Strict f x e := by
  classical intro e E
  unfold strictList at E
  have H := (List.mem_filter.mp E).2
  simpa only [decide_eq_true_eq] using H

theorem orient_mem (x : I→α) (V : List (Comparison K I)) {e : Comparison K I} (E : e∈V) :
    orient f x e∈weakList f x V :=
  List.mem_map.mpr ⟨e,List.mem_append_left _ E,rfl⟩
theorem flip_mem (x : I→α) (V : List (Comparison K I)) {e : Comparison K I} (E : e∈V) :
    orient f x (flip e)∈weakList f x V :=
  List.mem_map.mpr ⟨flip e,List.mem_append_right _ (List.mem_map_of_mem E),rfl⟩
theorem strict_mem (x : I→α) (V : List (Comparison K I)) {e : Comparison K I}
    (E : e∈weakList f x V) (L : Strict f x e) :
    e∈strictList f x V := by
  classical exact List.mem_filter.mpr ⟨E,decide_eq_true L⟩

theorem comparison_of_constraints (x : I→α) (y : I→β) (V : List (Comparison K I))
    (W : ∀ e∈weakList f x V,Weak g y e) (L : ∀ e∈strictList f x V,Strict g y e) :
    AllComparisons f g V x y := by
  classical
  have H (e : Comparison K I) (E : orient f x e∈weakList f x V) :
      Weak f x e↔Weak g y e := by
    by_cases P : Weak f x e
    · have Q : orient f x e=e := by simp [orient,P]
      exact iff_of_true P (W _ (Q▸E))
    · have Q : orient f x e=flip e := by simp [orient,P]
      have S : Strict f x (flip e) := lt_of_not_ge P
      have T := L _ (strict_mem f x V (Q▸E) S)
      exact iff_of_false P (not_le_of_gt T)
  refine ⟨fun e E=>H e (orient_mem f x V E),fun e E=>?_⟩
  have Q := not_congr (H (flip e) (flip_mem f x V E))
  simpa only [Weak,Strict,flip,not_le] using Q
  -- strict iff not reverse weak, both sides
#print axioms strict_subset
#print axioms comparison_of_constraints
end LogicUnity.CrossRepo.DotRecoverFullComparisonAge
