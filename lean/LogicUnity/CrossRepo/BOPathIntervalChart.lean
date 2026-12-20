import LogicUnity.CrossRepo.BOPathIntervalHull
import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-!
# Coordinates of a countable closed suborder
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


namespace Restriction
variable {X : Set O} {F : Finset O} {f g : O → O}

variable (E : X ≃o Set.Iio a)

noncomputable def enter (x : O) : O := by
  classical
  exact if m : x∈X then (E ⟨x,m⟩).val else 0

noncomputable def read (y : O) : O :=
  if h : y<a then (E.symm ⟨y,h⟩).val else 0

theorem coord (h : x∈X) : enter E x < a := by
  rw [enter,dif_pos h]
  exact (E ⟨x,h⟩).property

theorem mem (h : x<a) : read E x∈X := by
  simpa only [read,dif_pos h] using (E.symm ⟨x,h⟩).property

theorem coord_back (h : x∈X) : read E (enter E x)=x := by
  rw [read,dif_pos (coord E h)]
  simp [enter,h]

theorem back_coord (h : x<a) : enter E (read E x)=x := by
  rw [enter,dif_pos (mem E h)]
  simp [read,h]

theorem coord_lt (p : x∈X) (q : y∈X) : enter E x < enter E y ↔ x<y := by
  rw [enter,enter,dif_pos p,dif_pos q]
  exact E.lt_iff_lt

theorem read_lt (p : x<a) (q : y<a) : read E x < read E y ↔ x<y := by
  rw [read,read,dif_pos p,dif_pos q]
  exact E.symm.lt_iff_lt

theorem coords_back (v : ∀ x∈xs,x∈X) : (xs.map (enter E)).map (read E)=xs := by
  rw [List.map_map]
  exact (List.map_congr_left (g:=id) fun x h=>coord_back E (v x h)).trans (List.map_id _)

def Data (T : ImageSys O) (xs : List O) (l : ℕ) :=
  (∀ x∈xs,x<a) ∧ T.Fact (xs.map (read E)) l

theorem ptr (T : ImageSys O) (u v w x y z : O) (h : Data E T [u,v,w] 1)
    (g : Data E T [u,v,w,x,y,z] 3) : Data E T [x,y,z] 1 := by
  refine ⟨fun i p=>g.1 i (by simp at p ⊢;tauto),?_⟩
  exact T.pointer _ _ _ _ _ _ h.2 g.2

theorem countable_chart (s : X.Countable) : ∃ a:O, a<ω₁ ∧ Nonempty (X ≃o Set.Iio a) := by
  letI := s.to_subtype
  exact DiagramRecursion.CountableNativeMotion.ordinal_chart
end Restriction


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.coord
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.mem
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.coord_back
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.back_coord
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.coord_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.read_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.coords_back
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.ptr
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.countable_chart
