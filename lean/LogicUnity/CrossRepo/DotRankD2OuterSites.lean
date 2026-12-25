import LogicUnity.CrossRepo.DotRankD2OuterCloseRead
import LogicUnity.CrossRepo.DotRankRelativeMacroD2Ready

/-! Equip the literal first D2 receiver with all four prior
donors, including the odd close2 and the following different pair.
The existing macro and pair certificates project unchanged. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.DotRankMovingHeaderD2
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay (close2)

def close5:DotCloseDonor:=⟨.start,2,3,4,by decide,by decide,by decide⟩
def pair6:DotPairDonor dotLiteralPairClass:=
  ⟨.start,4,5,6,Stages.pair 4 5 6,by decide,by decide,by decide,rfl⟩

def world0Plus:World:=dotProductWorld (dotProductWorld world0 dotCloseWorld) (dotPairWorld dotLiteralPairClass)
def ctx0Plus:world0Plus.Ctx:=((ctx0,close5),pair6)
theorem per0Plus:Persistent world0Plus:=dot_product_per (dot_product_per per0 dot_close_per) dot_pair_per

noncomputable def deck10Plus:Deck:=⟨sample per0Plus ctx0Plus,[],8,9,10,by decide,by decide,by decide⟩
theorem proj0Plus:View world0 ctx0 world0Plus ctx0Plus:=
  (dot_product_left (w:=world0) (v:=dotCloseWorld) ctx0 close5).trans
    (dot_product_left (w:=dotProductWorld world0 dotCloseWorld)
      (v:=dotPairWorld dotLiteralPairClass) (ctx0,close5) pair6)
theorem projClose5:View dotCloseWorld close5 world0Plus ctx0Plus:=
  (dot_product_right (w:=world0) (v:=dotCloseWorld) ctx0 close5).trans
    (dot_product_left (w:=dotProductWorld world0 dotCloseWorld)
      (v:=dotPairWorld dotLiteralPairClass) (ctx0,close5) pair6)
theorem projPair6:View (dotPairWorld dotLiteralPairClass) pair6 world0Plus ctx0Plus:=
  dot_product_right (w:=dotProductWorld world0 dotCloseWorld)
    (v:=dotPairWorld dotLiteralPairClass) (ctx0,close5) pair6

theorem pre3Plus:DotLooseNativePrior native3 (.up deck10Plus):=
  proj3.trans (proj0Plus.trans (visit_view per0Plus ctx0Plus []))
theorem pre4Plus:DotPairPrior pair4 (.up deck10Plus):=
  proj4.trans (proj0Plus.trans (visit_view per0Plus ctx0Plus []))
theorem pre5Plus:DotClosePrior close5 (.up deck10Plus):=
  projClose5.trans (visit_view per0Plus ctx0Plus [])
theorem pre6Plus:DotPairPrior pair6 (.up deck10Plus):=
  projPair6.trans (visit_view per0Plus ctx0Plus [])
theorem anchor10Plus:AnchorRich (.up deck10Plus) [prefix19[9]]:=
  anchor_rich_from_projected_face per0Plus mark3 (projM3.trans proj0Plus)
    (by decide) (by decide) (by decide)
theorem node9Plus:Block deck10Plus.M.world deck10Plus.x 8 9 [prefix19[8]]:=
  ((anchor_mark_view mark3).trans ((projM3.trans proj0Plus).trans
    (visit_view per0Plus ctx0Plus []))).block (site_node .start 8 9)

theorem ctx0PlusReal:world0Plus.real ctx0Plus (prefix19.take 8):=by
  refine ⟨⟨ctx0real,?_⟩,?_⟩
  · exact ⟨firstRow,prefix19.take 4,trivial,by decide,by decide,by decide⟩
  · exact ⟨firstRow,prefix19.take 5,trivial,by decide,by decide,by decide⟩
theorem site10PlusReal:Site.real (.up deck10Plus) (prefix19.take 9):=by
  exact ⟨prefix19.take 8,[prefix19[8]],ctx0PlusReal,by decide,by decide,node9Plus,by decide⟩

theorem mode11Plus:dotLooseDirectClass.mode (.up deck10Plus) [] 11 prefix19[10]:=
  ⟨native3,pre3Plus,by decide,rfl⟩
theorem mode12Plus:(dotPairTower 1).mode (.up deck10Plus) 10 11 12 prefix19[11]:=
  ⟨pair4,pre4Plus,rfl⟩
theorem mode13Plus:DotCloseMode (.up deck10Plus) 10 11 12 prefix19[12]:=
  ⟨close5,pre5Plus,rfl⟩
theorem row14_wide : prefix19[13]=columns [0,1,2,3,4,5] [8,9,10,11,12,13] 6 [7] 14:=rfl

theorem alias13_literal :
    Raw.case (prefix19.take 13)=.M ∧
      M (prefix19.take 13)=some (prefix19.take 12++[close2 10 11 12]) := by
  have h:=dot_close_alias_read pre5Plus (b:=10) (i:=11) (a:=12)
    (by change 10≤10;decide) (by decide) (by decide)
    site10PlusReal (show prefix19.take 9<+:prefix19.take 12 by decide)
    (by decide) (by decide) (by exact valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide))
  simpa only [show prefix19.take 12++[dotCloseAlias close5 (.up deck10Plus) 10 11 12]=
      prefix19.take 13 by decide] using h

#print axioms site10PlusReal
#print axioms mode13Plus
#print axioms alias13_literal
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
