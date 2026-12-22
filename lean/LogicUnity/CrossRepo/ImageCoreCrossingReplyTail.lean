import LogicUnity.CrossRepo.ImageCoreCrossingReturn

/-!
# A common tail for every answer to an escaping request
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- The same lower cut works for every response, even when the
response has not been chosen yet. -/
theorem SingleEscape.reply_below (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (h : Reply z xs l [x] [b]) : ∀ y ∈ extendPair xs l x b, y < q := by
  have k := s.suitable.2
  have e : (extendPair xs l x b).head? = some p := expand_head (by omega) s.head
  have t : Fact (extendPair xs l x b ++ [z]) (l+1) := h.2
  have j := c t (by simp [extendPair_len s.len];omega)
    ⟨p,List.mem_append_left _ (List.mem_of_head? e),pq⟩
  rwa [List.dropLast_concat] at j

theorem SingleEscape.reply_cut (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (h : Reply z xs l [x] [b]) : b < q :=
  s.reply_below c pq h b (List.mem_append_right _ (List.mem_singleton_self _))

include reg in
theorem SingleEscape.descend (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (qy : q ≤ y) (yz : y ≤ z) (h : Reply z xs l [x] [b]) : Reply y xs l [x] [b] := by
  have k := s.reply_below c pq h
  exact ⟨answer_smaller s.len h.1 (fun _ i => (k _ i).trans_le qy),
    c.descend reg qy yz k h.2⟩

include reg in
theorem SingleEscape.each (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (qy : q ≤ y) (yd : y < d) : ∃ b, Reply y xs l [x] [b] := by
  obtain ⟨z,_,j,_,b,_,h⟩ := s.fresh yd ∅
  exact ⟨_,s.descend reg c pq qy j.le h⟩

/-- At each fixed finite support, the successful replies form
nested nonempty sets. A single value in the intersection would
be a stable answer. -/
theorem SingleEscape.gone (s : SingleEscape d p xs l x) (b : Ω) :
    ∃ w < d, ∀ z, w < z → z < d → ¬ Reply z xs l [x] [b] := by
  obtain ⟨w,i,j⟩ := s.escapes {b}
  refine ⟨_,i,fun z a e h => ?_⟩
  obtain ⟨u,l,k⟩ := j z a e _ h
  exact k (Finset.mem_singleton.mpr (List.mem_singleton.mp l))

#print axioms SingleEscape.reply_cut
#print axioms SingleEscape.descend
#print axioms SingleEscape.each
#print axioms SingleEscape.gone

end LogicUnity.CrossRepo.ImageCoreCofinalLift
