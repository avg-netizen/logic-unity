import LogicUnity.CrossRepo.RoadRankLinkFrame
/-!
# The tape `link` has a rank

`floorRows` is the tape S(2,3,4,5)(0,1,2,4,5,6)/3 without its first row. `floor_rich`: it is a history that may stand at every site. At the start its rank is known
(`AboveStarts.floor_rank`), at a nested site it is a root block with one unit, a pair with one row that aims at it (`unit_frame`).
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank

def floorRows : Pat := [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([0,1,2,4,5,6],3)]

theorem floor_eq : firstRow ++ floorRows = AboveStarts.floor := by decide

theorem floor_rich : AnchorRich .start floorRows := by
  intro o f a t
  have f0 : f 0 = o.h := a.h
  have f1 : f 1 = o.b := a.b
  have f2 : f 2 = o.c := a.c
  have f3 : f 3 = o.c+1 := by rw [← f2]; exact t.add 1
  have f4 : f 4 = o.c+2 := by rw [← f2]; exact t.add 2
  have f5 : f 5 = o.c+3 := by rw [← f2]; exact t.add 3
  have f6 : f 6 = o.c+4 := by rw [← f2]; exact t.add 4
  cases o with
  | start =>
    have e : tr f floorRows = floorRows := by
      simp only [floorRows,tr,List.map_cons,List.map_nil,mapRow,f0,f1,f2,f3,f4,f5,f6]; rfl
    rw [e]
    refine ⟨⟨_,_,rfl,rfl⟩,?_,?_,fun _ _ => ⟨_,floor_eq ▸ AboveStarts.floor_rank⟩⟩
    · unfold Clear; decide
    · decide
  | up d =>
    have fr := unit_frame d [] (d.c+1) le_rfl (Nat.lt_succ_self _) [1]
    have s : rooted 0 (.up d) [] [Stages.pair d.h d.b d.c] := ⟨rfl,(seed (.up d)).anchor⟩
    have r := ((rooted_usable 0).rich ((rooted_usable 0).close fr rfl s)).get
    have e : tr f floorRows = [Stages.pair d.h d.b d.c] ++ (rootAt d [] (d.c+1) ++ units ⟨d,d.c,le_rfl⟩ (d.c+1) (d.c+1+(0+1)) [1]) := by
      simp only [floorRows,tr,List.map_cons,List.map_nil,mapRow,f0,f1,f2,f3,f4,f5,f6]
      simp [proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,units,unit,node,Site.h,Site.b,Site.c,List.range'_succ]
    rw [e]
    exact r

/-- What a frame may add after `floor`: here every native stage, for the starters `startTape q`. -/
theorem after_floor (q : ℕ) (v : Valid (AboveStarts.floor ++ proposedStage .start [] 6 q)) (s : Stable (AboveStarts.floor ++ proposedStage .start [] 6 q)) :
    Ranked (AboveStarts.floor ++ proposedStage .start [] 6 q) := by
  have r := ((rooted_usable 0).rich ((rooted_usable 0).close (all_native_frames q .start [] 6) (by decide) ⟨rfl,floor_rich⟩)).get.ready
  rw [← floor_eq,List.append_assoc] at v s ⊢
  exact r v s

/-- **S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,6,7)(2,6,7,8) has a rank.** -/
theorem link_ranked : Ranked AboveStarts.link :=
  after_floor 1 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

#print axioms link_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
