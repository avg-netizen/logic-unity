import LogicUnity.CrossRepo.DotCrossRootMJunkFast
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawFrozenSuffixCopy RawIsolatedProduct
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open DotCrossRootJunkWord DotCrossRootZeroOne
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open scoped Ordinal
open Tm
private abbrev O := Ordinal.{0}

/-- Cheap front-end for the common case in which compression is
followed by a finite uncharged run down to a compiler leaf. -/
def peelM : ℕ → Pat → Pat
  | 0,P=>P
  | n+1,P=>
    if Raw.case P=.M then
      match M P with
      | none=>P
      | some Q=>peelM n Q
    else if Raw.case P=.del then peelM n P.dropLast else P

theorem peelM_rank (n : ℕ) (P : Pat) (x : O) :
    HasRankRaw (peelM n P) x↔HasRankRaw P x := by
  induction n generalizing P with
  | zero=>rfl
  | succ n ih=>
    rw [peelM]
    split
    next c=>
      cases e : M P with
      | none=>rfl
      | some Q=>rw [ih,rank_M_iff_here c e]
    next c=>
      split
      next d=>rw [ih,rank_del_iff d]
      next=>rfl

def directErasureName (steps fuel : ℕ) (W : Pat) : Option CutAddr :=
  if erasureCheck W then clearName fuel (peelM steps (eraseJunk W)) else none

theorem directErasureName_sound {steps fuel : ℕ} {W : Pat} {i : CutAddr}
    (r : directErasureName steps fuel W=some i) : Names W i := by
  unfold directErasureName at r
  split at r
  next check=>
    obtain ⟨v,x,rk,d⟩ := clearName_sound r
    have eq := (erasureCheck_sound check).2 x
    obtain ⟨Q,f,vq,sq,hq,p⟩ := (erasureCheck_iff_image W).mp check
    have vw : Valid W := p.symm ▸ padMap_valid hq vq
    exact ⟨vw,x,eq.mpr ((peelM_rank steps (eraseJunk W) x).mp rk),d⟩
  next=>contradiction

theorem junkDemo_M_child : M junkDemo=some junkDemoChild := by decide

theorem directErasureName_demo (n fuel : ℕ) :
    directErasureName 1 fuel (padFrom (gapDemo n) 1 junkDemo)=clearName fuel junkDemoChild := by
  simp [directErasureName,junkDemo_reader n,junkDemo_erase n,peelM,junkDemo_M,junkDemo_M_child]

theorem directErasureName_demo_halts (n : ℕ) :
    ∃ N,∀ fuel,N≤fuel→(directErasureName 1 fuel (padFrom (gapDemo n) 1 junkDemo)).isSome=true := by
  obtain ⟨N,h⟩ := clearName_halts junkDemoChild_valid junkDemoChild_clear
  exact ⟨N,fun fuel hf=>by rw [directErasureName_demo];exact h fuel hf⟩

/-- Actual name generation on a padded M input, using raw recognition,
intrinsic erasure, genuine M and the existing compiler. -/
theorem directErasureName_run : (directErasureName 1 32 (padFrom (gapDemo 100) 1 junkDemo)).isSome=true := by decide

#print axioms directErasureName_sound
#print axioms directErasureName_demo_halts
#print axioms directErasureName_run
end LogicUnity.CrossRepo.DotCrossRootMJunk
