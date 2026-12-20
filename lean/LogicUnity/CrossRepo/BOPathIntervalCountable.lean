import LogicUnity.CrossRepo.BOPathIntervalChartImage

/-!
# The minimum common height is countable under separate feasibility alone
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

variable (E : X ≃o Set.Iio a) {K : O → O → Prop}

theorem display (r : Closed T K X) (p : Answers T.Fact K) {v : Fin (n+1) → O}
    (d : Displays T v) (u : ∀ i, v i∈X) :
    Displays (image E r p) (enter E ∘ v) := by
  refine ⟨fun i j l=>(coord_lt E (u i) (u j)).mpr (d.1 l),?_⟩
  intro q h
  have w : ∀ x∈q.1.map v,x∈X := by
    intro x t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    exact u i
  refine ⟨?_,?_⟩
  · intro x t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    exact coord E (u i)
  · rw [←List.map_map,coords_back E w]
    exact d.2 q h

theorem small_display (h : RealizesTop n x) :
    ∃ y<ω₁, RealizesTop n y := by
  obtain ⟨T,v,p,d,_⟩ := h
  obtain ⟨Y,b,w,r⟩ := hull T (fun x y=> y<x) (Set.countable_range v)
  obtain ⟨a,t,⟨E⟩⟩ := countable_chart w
  have u (i) : v i∈Y := b (Set.mem_range_self i)
  refine ⟨_,(coord E (u (Fin.last n))).trans t, image E r p,_,reflect E r p,display E r p d u,rfl⟩
end Restriction

theorem min_countable (t : Feasible) (n : ℕ) : minTop t n < ω₁ := by
  obtain ⟨y,h,r⟩ := Restriction.small_display (realizes_min t n)
  exact (min_le t r).trans_lt h

theorem stage_countable (t : Feasible) : minStage t < ω₁ :=
  Ordinal.iSup_lt_omega_one (min_countable t)

theorem countable_common :
    Feasible ↔ ∃ a<ω₁, ∃ T, Common T a ∧ Supported T a := by
  constructor
  · exact fun t=>⟨_,stage_countable t,attained t⟩
  · rintro ⟨a,_,T,d,_⟩
    exact d.realizes


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.display
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.small_display
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_countable
#print axioms LogicUnity.CrossRepo.BOPath.Interval.stage_countable
#print axioms LogicUnity.CrossRepo.BOPath.Interval.countable_common
