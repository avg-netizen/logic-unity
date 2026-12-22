import LogicUnity.CrossRepo.ImageCoreCrossingReplyLimit
import LogicUnity.CrossRepo.ImageCoreCrossingReturn

/-!
# Where the least replies can accumulate and when the failed pointer has to return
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

namespace ReplyLimit
variable (r₀ : ReplyLimit d p xs l x q f b)
include r₀

theorem no_cut (c : Cut t) (i : p < t) : b ≤ t := by
  by_contra! h
  obtain ⟨y,j,m,v⟩ := r₀.least _ h
  exact v.not_gt (r₀.reply_cut c i (r₀.reply _ j m))

include reg in
theorem reach : Reach p b := by
  have pb := r₀.floor _ (List.mem_of_head? r₀.head)
  refine ⟨pb.le,fun F v => ?_⟩
  let G := insert p F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have t : G.max' n < b := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt pb) (v _)
  obtain ⟨y,i,_,u,j⟩ := r₀.tail reg t r₀.room
  have m : Fact (extendPair xs l x (f y) ++ [y]) (l+1) := (r₀.reply _ i u).2
  have v := r₀.suitable.2
  have l0 : l+1+1 < (extendPair xs l x (f y) ++ [y]).length := by
    simp [extendPair_len r₀.toSingleEscape.len]
  have w : f y ∈ (extendPair xs l x (f y) ++ [y]).dropLast := by
    rw [List.dropLast_concat]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h : (extendPair xs l x (f y) ++ [y]).head? = some p :=
    List.head?_append_of_ne_nil (extendPair xs l x (f y)) (by
      apply List.ne_nil_of_length_pos
      rw [extendPair_len r₀.toSingleEscape.len]
      omega) |>.trans (expand_head (by omega) r₀.head)
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at h
  have e := reach_member m l0 w
  rw [h] at e
  exact e.2 F (fun _ a => (G.le_max' _ (Finset.mem_insert_of_mem a)).trans_lt j)

include reg in
theorem pointer : PointerAt xs l b :=
  pointer_of_answer r₀.toSingleEscape.len (r₀.answer reg (r₀.cap.trans_lt r₀.room))

include reg in
theorem failed : ¬Recurs d (extendPair xs l x b) (l+1) :=
  fun k => r₀.no _ ⟨r₀.answer reg (r₀.cap.trans_lt r₀.room),k⟩

include reg in
theorem return_below (s : FirstEscape d p xs l x) (e : a ⋖ x)
    (h : StableOne d xs l a t) (k : t < b) (j : xs.drop l = [u,v]) :
    ∃ z, crest reg t ≤ z ∧ z < b ∧ ReturnAt u v (stepUp reg t) z := by
  obtain ⟨m,_,w,i,_,g⟩ := s.failed_pointer reg e h
  have n := s.stride_two reg e
  have p₀ := m n
  rw [j] at p₀
  have vt := (triple_shape p₀).2
  have no : ¬Fact [u,v,w] 1 := fun h => g (by intro _;rwa [j])
  obtain ⟨y,iy,_,s',r⟩ := r₀.tail reg k r₀.room
  have m := pointer_of_answer r₀.toSingleEscape.len (r₀.reply _ iy s').1 n
  rw [j] at m
  have wy := le_of_not_gt (i.2 r)
  obtain ⟨z,l,hz⟩ := first_return (vt.trans i.1) wy no m
  have e' : w = stepUp reg t :=
    le_antisymm (le_of_not_gt (i.2 (cov_step reg t).1))
      (le_of_not_gt ((cov_step reg t).2 i.1))
  exact ⟨_,crest_le (run_below reg (i.1.trans hz.above) hz.limit),
    l.trans_lt (r₀.upper _ iy s'),e' ▸ hz⟩
end ReplyLimit

#print axioms ReplyLimit.no_cut
#print axioms ReplyLimit.reach
#print axioms ReplyLimit.pointer
#print axioms ReplyLimit.failed
#print axioms ReplyLimit.return_below

end LogicUnity.CrossRepo.ImageCoreCofinalLift
