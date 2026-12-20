import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstRequest

/-!
# Removing the roof over the final aligned coordinate

Testing the final source as well forces the entire shorter
test to land below its own roof. For an even-length prefix
this proves the intermediate fact, subject only to the pointer.
The proof works at an arbitrary original roof.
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


theorem strip_refl (h : Fact (xs ++ [b] ++ [d]) l) (n : l ≤ xs.length) :
    Refl (BelowR Fact b) xs b l := by
  have pos := (fact_shape h).2.1
  have a := before_last h
  have bd := a b (List.mem_append_right _ (List.mem_singleton_self _))
  have pw := (List.pairwise_append.mp (fact_shape h).1).1
  have before (x) (i : x ∈ xs) :=
    (List.pairwise_append.mp pw).2.2 _ i b (List.mem_singleton_self _)
  have r := (fact_unfold (c:=d) List.getLast?_concat h).1.2.1
  rw [List.dropLast_concat] at r
  intro F s
  have lim (x) (i : x ∈ insert b F) : x < d :=
    (Finset.mem_insert.mp i).elim (fun e => e.trans_lt bd) (fun j => (s _ j).trans bd)
  obtain ⟨f,_,m,e,t,k⟩ := bounded_refl a r lim
  have i : b ∈ insert b F := Finset.mem_insert_self ..
  have sub := Finset.subset_insert b F
  have v : f b = xs[xs.length-l]'(by omega) :=
    t (xs.length-l) _ _ (by rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem _])
      (by rw [Nat.sub_add_cancel n,List.getElem?_append_right le_rfl,Nat.sub_self];rfl) i
  have w := v.trans_lt (before _ (List.getElem_mem _))
  refine ⟨f,fun _ j _ g => m _ (sub j) _ (sub g),?_,?_,?_⟩
  · intro x j u
    apply e _ (sub j)
    intro y q
    exact (List.mem_append.mp q).elim (u _) (fun z => (s _ j).trans_eq (List.mem_singleton.mp z).symm)
  · intro j x y u v o
    exact t j _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp u).1,u])
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).1,v]) (sub o)
  intro ys q old o
  refine ⟨k _ _ old.1 (fun _ j => sub (o _ j)),?_⟩
  intro x j
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? j)
  exact (m _ (sub (o _ t)) _ i (s _ (o _ t))).trans w

theorem strip_even (h : Fact (xs ++ [b] ++ [d]) l)
    (n : (xs ++ [b]).length = 2*l)
    (ptr : l = 3 → Fact ((xs ++ [b]).drop 3) 1) :
    Fact (xs ++ [b]) l := by
  have pos := (fact_shape h).2.1
  have len := n
  rw [List.length_append,List.length_singleton] at len
  refine fact_of_basic (c:=b) List.getLast?_concat ?_
    (fun s => by have := s.1;omega)
  refine ⟨⟨(List.pairwise_append.mp (fact_shape h).1).1,pos,by omega⟩,
    by rw [List.dropLast_concat]; exact strip_refl h (by omega),?_⟩
  intro t _
  have u : ((xs ++ [b]).drop 3).getLast? = some b := by
    rw [List.drop_append_of_le_length (by omega),List.getLast?_concat]
  have k := (fact_unfold u (ptr t)).1
  exact ⟨k.1,k.2.1⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.strip_refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.strip_even

