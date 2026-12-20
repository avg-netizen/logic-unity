import LogicUnity.CrossRepo.BOPathIntervalChart

/-!
# All finite reflection operations descend to the countable suborder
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

variable (r : Closed T K X) (p : Answers T.Fact K)
include r p in
theorem respond : Answers (Data E T) (fun x y=> y<a ∧ K (read E x) (read E y)) := by
  classical
  intro xs top l h F e
  obtain ⟨u,d⟩ := h
  have H := u top (by simp)
  have c (x) (m : x∈xs) : x<a := u _ (List.mem_append_left _ m)
  let G := F.image (read E)
  have small (y) (v : y∈F) := (e y v).trans H
  have b (y) (v : y∈F) : read E y∈G := Finset.mem_image_of_mem _ v
  have g : ∀ z∈G,z<read E top := by
    intro z w
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp w
    exact (read_lt E (small _ v) H).mpr (e _ v)
  have gX : ∀ z∈G,z∈X := by
    intro z w
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp w
    exact mem E (small _ v)
  have hX : ∀ z∈xs.map (read E),z∈X := by
    intro z w
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp w
    exact mem E (c _ v)
  rw [List.map_append,List.map_singleton] at d
  obtain ⟨f,⟨lq,m,t,i,k⟩,s⟩ := r.reflect _ _ l _ hX (mem E H) gX (p _ _ _ d _ g)
  let j := enter E ∘ f ∘ read E
  have q (y) (v : y∈F) : j y < a ∧ K (read E top) (read E (j y)) := by
    have z := s _ (b _ v)
    change enter E (f (read E y)) < a ∧ K _ (read E (enter E (f (read E y))))
    rw [coord_back E z]
    exact ⟨coord E z,lq _ (b _ v)⟩
  refine ⟨j,q,?_,?_,?_,?_⟩
  · intro x v y w l
    exact (coord_lt E (s _ (b _ v)) (s _ (b _ w))).mpr
      (m _ (b _ v) _ (b _ w) ((read_lt E (small _ v) (small _ w)).mpr l))
  · intro x v l
    change enter E (f (read E x))=x
    rw [t _ (b _ v) ?_,back_coord E (small _ v)]
    intro z w
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp w
    exact (read_lt E (small _ v) (c _ m)).mpr (l _ m)
  · intro n x y v w e
    change enter E (f (read E y))=x
    rw [i n (read E x) (read E y) (by simp [v]) (by simp [w]) (b _ e),
      back_coord E (c _ (List.mem_of_getElem? v))]

  · intro ys n v w
    constructor
    · intro z r
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp r
      exact (q _ (w _ m)).1
    · have t := k _ _ v.2 (by
        intro z r
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp r
        exact b _ (w _ m))
      rw [List.map_map] at t ⊢
      have d : ys.map (read E ∘ j)=ys.map (f ∘ read E) :=
        List.map_congr_left fun _ u=>coord_back E (s _ (b _ (w _ u)))
      rwa [d]

theorem reflect (r : Closed T (fun x y=>y<x) X) (p : Inside T.Fact) :
    Inside (Data E T) := by
  intro xs top l h F e
  obtain ⟨g,v,k⟩ := respond E r p _ _ _ h _ e
  exact ⟨g,fun y m=>(read_lt E (v y m).1 (h.1 top (by simp))).mp (v y m).2,k⟩

noncomputable def system (r : Closed T K X) (p : Answers T.Fact K) : Sys O where
  Fact := Data E T
  reflect := by
    intro xs y l h F e
    obtain ⟨g,_,u⟩ := respond E r p _ _ _ h F e
    exact ⟨g,u⟩
  pointer := ptr E T
end Restriction


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.respond
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.reflect
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.system
