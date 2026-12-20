import LogicUnity.CrossRepo.JointPinsFullCriticalReflect

/-!
# Reflection for all critical rows, including the six-point clause
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}
open SubtleReflection (Refl)
local notation "Ft" => SubtleOmega.Fact
local notation "Form" => ReflectionCompletion.ShapedFacts.Shape
variable {xs ys : List X} {c : X} {l : ℕ}

variable {z} (L : Leveled) (d : Logical (B:=B) z)
    (a : Marked (B:=B) z xs) (b : xs.Pairwise (· < ·)) (pos : 0 < l)
    (fit : l < xs.length) (top : xs.getLast? = some c)
include L d a b pos fit top

theorem refl :
    Refl (BelowR Ft c) xs.dropLast c l := by
  have ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have t := top
  rw [List.getLast?_eq_some_getLast ne,Option.some.injEq,List.getLast_eq_getElem] at t
  have below : xs[xs.length-1-l] < c :=
    (List.pairwise_iff_getElem.mp b _ _ (by omega) (by omega) (by omega)).trans_eq t
  intro F low
  obtain ⟨s,o,f,h,u,v⟩ := reflect_signed L d a b fit F low top
  refine ⟨s,fun x hx y hy r => (o x hx y hy).mpr r,?_,?_,?_⟩
  · intro y hy sm
    apply f _ hy
    have q : 0 < xs.dropLast.length := by rw [List.length_dropLast];omega
    have m := sm _ (List.getElem_mem q)
    rwa [List.getElem_dropLast] at m
  · intro i x y ex ey hy
    obtain ⟨b₁,e₁⟩ := List.getElem?_eq_some_iff.mp ex
    obtain ⟨b₂,e₂⟩ := List.getElem?_eq_some_iff.mp ey
    rw [List.getElem_dropLast] at e₁ e₂
    rw [←e₁,←e₂]
    exact h i (by rw [List.length_dropLast] at b₂;omega) (e₂.symm ▸ hy)
  intro ys m s₀ sub
  refine ⟨(v _ _ sub).mpr s₀.1,fun q e => ?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact (u _ (sub _ hx)).trans below

theorem basic : Basic (BelowR Ft c) c xs l := by
  refine ⟨⟨b,pos,fit⟩,refl L d a b pos fit top,?_⟩
  intro _ len
  have w : (xs.drop 3).Pairwise (· < ·) := b.sublist (List.drop_sublist ..)
  have s : 1 < (xs.drop 3).length := by rw [List.length_drop,len];decide
  have m : Marked (B:=B) z (xs.drop 3) := fun x e => a x (List.mem_of_mem_drop e)
  have t : (xs.drop 3).getLast? = some c := by
    rw [List.getLast?_drop,if_neg (by omega),top]
  exact ⟨⟨w,by decide,s⟩,refl L d m w (by decide) s t⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.refl
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.basic
