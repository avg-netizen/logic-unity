import LogicUnity.CrossRepo.BOPathIntervalWithin

/-!
# Completion in a sequence of bounded images
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


namespace Blocks
variable (B : Blocks)

theorem lift_response (v : B.Within i xs) (u : B.Within i us) (d : xs.length=2*l+1)
    (r : ImageAt (B.systems i).toSys (xs.map (down (B.base i))) l
      (us.map (down (B.base i)))) : ImageAt B.system xs l us := by
  obtain ⟨ys,w,p,t,k,g⟩ := r
  let f := up (B.base i)
  let zs := ys.map f
  have below (y) (m : y∈ys) (x) (h : x∈xs.drop (2*l)) : f y < x := by
    have l := (t _ m).2
    rw [←List.map_drop] at l
    exact (v.drop _).lower (l _ (List.mem_map_of_mem h)) h
  have a := v.answer d below
  refine ⟨zs,by simpa [zs] using w,List.pairwise_map.mpr (p.imp fun e=>strict _ e),?_,?_,?_⟩
  · intro z h
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
    refine ⟨?_,below _ m⟩
    intro x h
    have l := (t _ m).1
    rw [←List.map_dropLast] at l
    exact v.init.upper (l _ (List.mem_map_of_mem h)) h
  · intro n e
    refine ⟨i,(((v.take l).append (u.take _)).append (v.drop l).init).append (a.take _),?_⟩
    simpa only [zs,f,List.map_append,List.map_take,List.map_dropLast,List.map_drop,down_map]
      using k n (by simpa using e)
  · refine ⟨i,((((v.take l).append u).append (v.drop l).init).append a).append (v.drop _),?_⟩
    simpa only [zs,f,List.map_append,List.map_take,List.map_dropLast,List.map_drop,down_map,
      List.length_map] using g

noncomputable def joined : ImageSys O where
  toSys := B.system
  image := by
    intro xs l us h d w n p m
    obtain ⟨i,v,e⟩ := h
    have u := v.request d w m
    refine B.lift_response v u d ((B.systems i).image _ _ _ e (by simpa using d) w
      (by simpa using n) ?_ ?_)
    · exact List.pairwise_map.mpr (p.imp_of_mem fun b _ k => B.down_lt (u _ b).1 k)
    intro z r
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp r
    rw [←List.map_take,←List.map_drop]
    constructor
    · intro x t
      obtain ⟨b,a,rfl⟩ := List.mem_map.mp t
      exact B.down_lt (v.take l _ a).1 ((m _ k).1 _ a)
    · intro x t
      obtain ⟨b,a,rfl⟩ := List.mem_map.mp t
      exact B.down_lt (u _ k).1 ((m _ k).2 _ a)
end Blocks


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.lift_response
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.joined
