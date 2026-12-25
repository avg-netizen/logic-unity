import LogicUnity.CrossRepo.DotRankRelativeMacroD2Ready

/-! The entire actual D₂ stripe family is ready at the second
receiver site, with its literal donor/pair history. This is the
portable rank-induction result; its final outer interpretation
at the very start remains a separate obligation. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.DotRankMovingHeaderD2
open LogicUnity.Lanes.AstraA

theorem D2_stripes_rich (m:ℕ):
    AnchorRich (.up deck16) ((prefix19.drop 15)++RawTransientClosure.copies 20 stripe m) := by
  have root:DotFlexRoot dotLooseAnyMacroClass (.up deck16) [] 17 [prefix19[16]]:=.aliasRow mode17
  have q:DotFlexRep dotLooseAnyMacroClass x16 17 18 [prefix19[17]]:=
    dot_flex_rep_pair_alias (J:=dotAnyPairClass) mode18
  have block:Block dotRootWorld X17 18 19 [prefix19[18]]:=dot_root_node X17 18 19
  have B:=dot_root_face_copies block (n:=20) rfl (by change 17<18;decide) (by decide) m
  change Block dotRootWorld X17 18 19 ([prefix19[18]]++RawTransientClosure.copies 20 stripe m) at B
  have rep:=dot_root_rep_block (x:=X17) q B rfl (by simp)
  have good:=rep.here (k:=18) (w:=[]) (by change 16<17;decide) (by decide) rfl
    (dot_flex_good_nil dotLooseAnyMacroClass x16 17 18)
  have G:=good.here (L:=[]) (R:=[prefix19[16]]) rfl (by change 16<17;decide) root rfl
  have S:rooted 0 (.up deck16) [] [prefix19[15]]:=⟨rfl,anchor16⟩
  have rich:=((rooted_usable _).rich ((rooted_usable _).close G.2 rfl S))
  rw [show prefix19.drop 15=[prefix19[15]]++[prefix19[16]]++[prefix19[17]]++[prefix19[18]] by decide]
  change AnchorRich (.up deck16) _ at rich
  simpa only [List.nil_append,List.append_assoc] using rich

theorem D2_stripes_stem (m:ℕ) :
    Stem deck16.M.world deck16.x deck16.h deck16.b deck16.c
      ((prefix19.drop 15)++RawTransientClosure.copies 20 stripe m) :=
  (D2_stripes_rich m).stem

#print axioms D2_stripes_rich
#print axioms D2_stripes_stem
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
