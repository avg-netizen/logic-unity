import LogicUnity.CrossRepo.DotRankD2OuterCloseAliasRich
import LogicUnity.CrossRepo.DotRankD2OuterSites

/-! The first receiver's actual three wide macro tiles, including the
odd close donor, form a single portable history. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.DotRankMovingHeaderD2
open LogicUnity.Lanes.AstraA

noncomputable def x10Plus:Loc:=⟨deck10Plus,10,by rfl⟩
noncomputable def X11Plus:DotRootLoc:=⟨x10Plus,11,by decide⟩

theorem D2_first_close_rich : AnchorRich (.up deck10Plus) ((prefix19.take 13).drop 9) := by
  have seed:rooted 0 (.up deck10Plus) [] [prefix19[9]]:=⟨rfl,anchor10Plus⟩
  have upper:DotFlexRep dotLooseDirectClass x10Plus 11 12 [prefix19[11]]:=
    dot_flex_rep_pair_alias (J:=dotPairTower 1) mode12Plus
  have head:RootHead 11 [prefix19[11]]:=⟨prefix19[11],[],rfl,by decide,by decide⟩
  have goal:=dot_direct_close_alias_rich (x:=X11Plus) (r:=prefix19[10]) (mid:=prefix19[11])
    (z:=prefix19[12]) rfl seed rfl mode11Plus upper head mode13Plus
  change AnchorRich (.up deck10Plus) ([prefix19[9]]++[prefix19[10],prefix19[11],prefix19[12]]) at goal
  rwa [show (prefix19.take 13).drop 9=[prefix19[9]]++[prefix19[10],prefix19[11],prefix19[12]] by decide]

theorem D2_first_close_red :
    Red deck10Plus.M.world deck10Plus.x 8 9 ((prefix19.take 13).drop 8) := by
  have h:=D2_first_close_rich.get.ready [prefix19[8]] rfl node9Plus
  change Red deck10Plus.M.world deck10Plus.x 8 9 ([prefix19[8]]++(prefix19.take 13).drop 9) at h
  simpa only [show (prefix19.take 13).drop 8=[prefix19[8]]++(prefix19.take 13).drop 9 by decide] using h

#print axioms D2_first_close_rich
#print axioms D2_first_close_red
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
