import LogicUnity.CrossRepo.BOPathIntervalTail

/-!
# Completion in every translated tail of an image system

The inserted points lie above the nonempty old prefix. The response
can therefore be translated back, including the final fact.
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


theorem answer_back (a : O) (h : 2≤xs.length)
    (r : ImageAt S (xs.map (up a)) l (us.map (up a))) :
    ImageAt (tail S a) xs l us := by
  obtain ⟨ys,d,p,t,e,g⟩ := r
  have nonempty : xs.dropLast ≠ [] := by
    intro z
    have w := congrArg List.length z
    rw [List.length_dropLast,List.length_nil] at w
    omega
  obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil _ nonempty
  have high (y) (v : y∈ys) : a<y := by
    exact (above a x).trans ((t y v).1 (up a x) (by
      rw [←List.map_dropLast];exact List.mem_map_of_mem u))
  let zs := ys.map (down a)
  have w : zs.map (up a)=ys := lifted_map high
  have len : zs.length=us.length := by simpa [zs] using d
  have ord : zs.Pairwise (· < ·) := by
    have o : (zs.map (up a)).Pairwise (· < ·) := w.symm ▸ p
    exact (List.pairwise_map.mp o).imp fun h=>(strict a).lt_iff_lt.mp h
  refine ⟨zs,len,ord,?_,?_,?_⟩
  · intro y v
    have m : up a y∈ys := w ▸ List.mem_map_of_mem v
    obtain ⟨lo,hi⟩ := t _ m
    rw [←List.map_dropLast] at lo
    rw [←List.map_drop] at hi
    exact ⟨fun x v=>(strict a).lt_iff_lt.mp (lo _ (List.mem_map_of_mem v)),
      fun x v=>(strict a).lt_iff_lt.mp (hi _ (List.mem_map_of_mem v))⟩
  · intro k hk
    change S.Fact ((_ ++ _ ++ _ ++ _ : List O).map (up a)) _
    simpa only [List.map_append,List.map_take,List.map_dropLast,List.map_drop,w] using
      e k (by simpa using hk)
  · change S.Fact ((_ ++ _ ++ _ ++ _ ++ _ : List O).map (up a)) _
    simpa only [List.map_append,List.map_take,List.map_dropLast,List.map_drop,List.length_map,w] using g

noncomputable def imageTail (T : ImageSys O) (a : O) : ImageSys O where
  toSys := tail T.toSys a
  image xs l us f h t n p u := by
    apply answer_back a (by omega)
    refine T.image _ l _ f (by simpa using h) t (by simpa using n)
      (List.pairwise_map.mpr (p.imp (fun k=>strict _ k))) ?_
    intro y v
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp v
    rw [←List.map_take,←List.map_drop]
    constructor
    · intro x b
      obtain ⟨w,i,rfl⟩ := List.mem_map.mp b
      exact strict _ ((u z j).1 w i)
    · intro x b
      obtain ⟨w,i,rfl⟩ := List.mem_map.mp b
      exact strict _ ((u z j).2 w i)

end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.answer_back
#print axioms LogicUnity.CrossRepo.BOPath.Interval.imageTail
