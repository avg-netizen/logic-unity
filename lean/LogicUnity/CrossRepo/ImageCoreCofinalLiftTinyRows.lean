import LogicUnity.CrossRepo.ImageCoreCofinalLiftShortCut

/-!
# What the two smallest nontrivial strides force

At stride two a single point in the request gap forces a
pointer triple through the last proper pair. Stride three
already carries the pointer at length six.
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


namespace ShortCut
variable (s : ShortCut x)
include s

theorem gap {t : Ω} (ax : a < x) (h : Fact [a,t,b,y,z] 2) : y < x := by
  have bx : b < x := s.multiple (xs:=[a,t,b,y]) (z:=z) (l:=2) (n:=1) h rfl ax (by simp)
  by_cases w : ∃ u, t < u ∧ u < b
  · obtain ⟨u,i,j⟩ := w
    have req : ReqAt [a,t,b,y,z] 2 [u] := one_request (fact_shape h) i j
    obtain ⟨r,k,_⟩ := fact_steps z [a,t,b,y] 2 h (by simp [Suitable]) u req
    exact s.triple (z:=r) bx (pointer_of_answer (xs:=[a,t,b,y]) (l:=2) rfl k rfl)
  exact s.empty ax ⟨List.pairwise_iff_getElem.mp (fact_shape h).1 1 2
    (by simp) (by simp) (by decide), fun _ i j => w ⟨_,i,j⟩⟩ h

theorem pointer {t v : Ω} (ax : a < x) (h : Fact [a,t,v,b,y,z] 3) : y < x := by
  have bx : b < x := s.multiple (xs:=[a,t,v,b,y]) (z:=z) (l:=3) (n:=1) h rfl ax (by simp)
  obtain ⟨u,w⟩ := (fact_unfold (c:=z) rfl h).1.2.2 (by decide) (by simp)
  exact s.triple (z:=z) bx (fact_of_basic (c:=z) rfl ⟨u,w,by simp⟩ (by simp [Suitable]))

theorem tiny (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a) (ax : a < x)
    (lo : 2 ≤ l) (hi : l ≤ 3) (n : xs.length = 2+l) :
    xs[1+l]'(by omega) < x := by
  rcases xs with _|⟨a',_|⟨t,_|⟨u,_|⟨v,_|⟨w,_|⟨r,ys⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at n <;> try omega
  · obtain rfl : a' = a := Option.some.inj hd
    obtain rfl : l = 2 := by omega
    exact s.gap (z:=z) ax h
  · obtain rfl : a' = a := Option.some.inj hd
    obtain rfl : l = 3 := by omega
    exact s.pointer (z:=z) ax h

end ShortCut

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.pointer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.tiny

