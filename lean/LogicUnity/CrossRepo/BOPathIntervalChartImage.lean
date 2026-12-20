import LogicUnity.CrossRepo.BOPathIntervalChartReflection

/-!
# Pulling back image answers along a countable chart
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

def Under (a : O) (xs : List O) := ∀ x∈xs,x<a

theorem Under.take (u : Under a xs) (k : ℕ) : Under a (xs.take k) :=
  fun _ h=>u _ ((List.take_sublist ..).subset h)
theorem Under.drop (u : Under a xs) (k : ℕ) : Under a (xs.drop k) :=
  fun _ h=>u _ (List.mem_of_mem_drop h)
theorem Under.init (u : Under a xs) : Under a xs.dropLast :=
  fun _ h=>u _ ((List.dropLast_sublist _).subset h)
theorem Under.append (u : Under a xs) (v : Under a ys) : Under a (xs++ys) :=
  fun _ h=>(List.mem_append.mp h).elim (u _) (v _)

theorem Under.range (u : Under a xs) : ∀ x∈xs.map (read E),x∈X := by
  intro x r
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp r
  exact mem E (u _ t)

theorem pull_answer (r : Closed T K X) (p : Answers T.Fact K)
    (v : Under a xs) (u : Under a us)
    (t : Answer T (xs.map (read E)) l (us.map (read E)) ys) (d : ∀ y∈ys,y∈X) :
    ImageAt (system E r p) xs l us := by
  obtain ⟨w,o,h,k,g⟩ := t
  let zs := ys.map (enter E)
  have yv : Under a zs := by
    intro z m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact coord E (d _ u)
  refine ⟨zs,by simpa [zs] using w, List.pairwise_map.mpr (o.imp_of_mem
    fun p q e => (coord_lt E (d _ p) (d _ q)).mpr e),?_,?_,?_⟩
  · intro z e
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp e
    obtain ⟨a₁,a₂⟩ := h _ m
    rw [←List.map_dropLast] at a₁
    rw [←List.map_drop] at a₂
    constructor
    · intro x j
      refine (read_lt E (v.init _ j) (coord E (d _ m))).mp ?_
      rw [coord_back E (d _ m)]
      exact a₁ _ (List.mem_map_of_mem j)
    · intro x j
      refine (read_lt E (coord E (d _ m)) (v.drop _ _ j)).mp ?_
      rw [coord_back E (d _ m)]
      exact a₂ _ (List.mem_map_of_mem j)

  · intro k₀ e
    refine ⟨(((v.take _).append (u.take _)).append (v.drop _).init).append (yv.take _),?_⟩
    simpa only [zs,List.map_append,List.map_take,List.map_dropLast,List.map_drop,
      coords_back E d] using k k₀ (by simpa using e)
  · refine ⟨((((v.take _).append u).append (v.drop _).init).append yv).append (v.drop _),?_⟩
    simpa only [zs,List.map_append,List.map_take,List.map_dropLast,List.map_drop,
      List.length_map,coords_back E d] using g

noncomputable def image (r : Closed T K X) (p : Answers T.Fact K) : ImageSys O where
  toSys := system E r p
  image := by
    intro xs l us h d w n o m
    have v : Under a xs := h.1
    have u : Under a us := by
      obtain ⟨x,j⟩ := List.exists_mem_of_ne_nil (xs.drop l) (List.ne_nil_of_length_pos (by
        rw [List.length_drop];omega))
      exact fun _ t=>((m _ t).2 _ j).trans (v.drop l _ j)
    have k : ImageAt T.toSys (xs.map (read E)) l (us.map (read E)) := by
      refine T.image _ _ _ h.2 (by simpa using d) w (by simpa using n) ?_ ?_
      · exact List.pairwise_map.mpr (o.imp_of_mem fun e t k=>(read_lt E (u _ e) (u _ t)).mpr k)
      intro z j
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
      rw [←List.map_take,←List.map_drop]
      constructor
      · intro x t
        obtain ⟨b,q,rfl⟩ := List.mem_map.mp t
        exact (read_lt E (v.take l _ q) (u _ k)).mpr ((m _ k).1 _ q)
      · intro x t
        obtain ⟨b,q,rfl⟩ := List.mem_map.mp t
        exact (read_lt E (u _ k) (v.drop l _ q)).mpr ((m _ k).2 _ q)
    obtain ⟨ys,t,s⟩ := r.image _ _ _ (v.range E) (u.range E) k
    exact pull_answer E r p v u t s
end Restriction


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.pull_answer
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.image
