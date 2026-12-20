import LogicUnity.CrossRepo.ImageCoreCofinalLiftTightRows

/-!
# Three local obstructions at an anchored endpoint

Each obstruction has highest proper label x and roof its immediate
successor. No other label at or above x is tested.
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


variable {reg : Reg Ω}

structure EndCut (reg : Reg Ω) (x : Ω) : Prop where
  empty : ∀ {a t b}, t ⋖ b → ¬ Fact [a,t,b,x,stepUp reg x] 2
  two : ∀ {a t v w b}, ¬ Fact [a,t,v,w,b,x,stepUp reg x] 4
  three : ∀ {a v t w b c}, ¬ Fact [a,v,t,w,b,c,x,stepUp reg x] 4

theorem Cut.endCut (reg : Reg Ω) (s : Cut x) : EndCut reg x := by
  have k := (cut_iff_short.mp s)
  refine ⟨?_,?_,?_⟩
  · intro a t b tb h
    exact lt_irrefl _ (k.empty (a:=a) (List.pairwise_iff_getElem.mp (fact_shape h).1
      0 3 (by simp) (by simp) (by decide)) tb h)
  · intro a t v w b h
    exact lt_irrefl _ (k.two (a:=a) (List.pairwise_iff_getElem.mp (fact_shape h).1
      0 5 (by simp) (by simp) (by decide)) h)
  intro a v t w b c h
  exact lt_irrefl _ (k.three (a:=a) (List.pairwise_iff_getElem.mp (fact_shape h).1
    0 6 (by simp) (by simp) (by decide)) h)

theorem AtEnd.reaches (s : AtEnd reg x q) (ax : a < x) (r : Reach a y) (xy : x ≤ y) :
    Reach x y := s.all reg (r.trim ax.le xy) r xy

theorem AtEnd.cut_iff (s : AtEnd reg x q) : Cut x ↔ EndCut reg x := by
  refine ⟨Cut.endCut reg,fun v => cut_iff_short.mpr ?_⟩
  have two {a t u w b y z : Ω} (ax : a < x) (h : Fact [a,t,u,w,b,y,z] 4) : y < x := by
    have bx : b < x := s.multiple (xs:=[a,t,u,w,b,y]) (z:=z) (l:=4) (n:=1) h rfl ax (by simp)
    have r : Reach a y := reach_member h (by simp) (p:=y) (by simp)
    exact lt_of_not_ge (fun e => v.two (tight_two reg h bx (s.reaches ax r e)))
  refine ⟨fun ax h => s.bound reg _ ax ⟨_,h⟩,?_,@two,?_⟩
  · intro a t b y z ax tb h
    have bx : b < x := s.multiple (xs:=[a,t,b,y]) (z:=z) (l:=2) (n:=1) h rfl ax (by simp)
    have r : Reach a y := reach_member h (by simp) (p:=y) (by simp)
    exact lt_of_not_ge (fun e => v.empty tb (tight_gap reg h tb bx (s.reaches ax r e)))
  intro a u t w b c y z ax h
  have cx := two ax (three_two h)
  have r : Reach a y := reach_member h (by simp) (p:=y) (by simp)
  exact lt_of_not_ge (fun e => v.three (tight_three reg h cx (s.reaches ax r e)))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.endCut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.cut_iff
