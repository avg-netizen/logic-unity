import LogicUnity.CrossRepo.ImageCoreCofinalLiftResponseFloor

/-!
# A second limit above the pivot of each recurring failure

Every prescribed finite response pool is avoided at some earlier
roof. Applying this to the finite successors of the first limit
above the pivot forces a second full successor string below the
head's maximum reach.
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


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem SingleEscape.late_response (s : SingleEscape D a xs l x)
    (i : xs[l]? = some b) (qd : q < D) (n : ℕ) :
    ∃ z < D, q < z ∧ ∃ y, (run reg (crest reg b) n < y ∧ y < E a) ∧
      Reply z xs l [x] [y] := by
  let F := (Finset.range (n+1)).image (run reg (crest reg b))
  obtain ⟨z,r,k,_,y,notin,t⟩ := s.fresh qd F
  refine ⟨_,r,k,y,⟨?_,?_⟩,t⟩
  · by_contra! e
    obtain ⟨j,u,w⟩ := run_member (s.response_floor reg i t) e
    exact notin (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),w⟩)
  have ad := s.often.below _ (List.mem_of_head? s.head)
  have pos : 0 < l := by have := s.suitable.2;omega
  have h : Fact (extendPair xs l x y ++ [z]) (l+1) := t.2
  have len := extendPair_len (a:=x) (b:=y) s.len
  exact proper_strict h (by omega) (expand_head pos s.head) ad y
    (List.mem_append_right _ (List.mem_singleton_self _))

theorem SingleEscape.second_limit (s : SingleEscape D a xs l x)
    (i : xs[l]? = some b) : crest reg (crest reg b) ≤ E a := by
  apply crest_le
  intro n
  obtain ⟨_,_,_,_,⟨j,k⟩,_⟩ := s.late_response reg i (botI_lt_leastPosCoreI reg) n
  exact j.trans k

theorem RecurringFailure.second_limit (s : RecurringFailure D xs l)
    (hd : xs.head? = some a) (i : xs[l]? = some b) :
    crest reg (crest reg b) ≤ E a := by
  obtain ⟨ys,m,x,v,k⟩ := s.extends hd
  exact k.second_limit reg (v.pivot.symm.trans i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.late_response
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.second_limit
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RecurringFailure.second_limit

