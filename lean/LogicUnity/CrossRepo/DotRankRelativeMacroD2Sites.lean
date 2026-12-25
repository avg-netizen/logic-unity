import LogicUnity.CrossRepo.DotRankRelativeMacroProducts

/-! The actual two successive macro/pair donors of D₂, with
literal source addresses and separate prior projections. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.DotRankMovingHeaderD2
open LogicUnity.Lanes.AstraA

def mark3:Mark:=⟨.start,3,by decide⟩
def native3:DotNativeDonor:=
  ⟨⟨.start,[4,3],by decide,by decide⟩,[],4,3,[],rfl,rfl⟩
def pair4:DotPairDonor dotLiteralPairClass:=
  ⟨.start,2,3,4,Stages.pair 2 3 4,by decide,by decide,by decide,rfl⟩

def world0:World:=dotProductWorld (dotProductWorld dotLooseNativeWorld (dotPairWorld dotLiteralPairClass)) anchorMarked
def ctx0:world0.Ctx:=((native3,pair4),mark3)
theorem per0:Persistent world0:=dot_product_per (dot_product_per dot_loose_native_per dot_pair_per) anchorMarked_per
noncomputable def deck10:Deck:=⟨sample per0 ctx0,[],8,9,10,by decide,by decide,by decide⟩
theorem proj3:View dotLooseNativeWorld native3 world0 ctx0:=
  (dot_product_left (w:=dotLooseNativeWorld) (v:=dotPairWorld dotLiteralPairClass) native3 pair4).trans (dot_product_left (w:=dotProductWorld dotLooseNativeWorld (dotPairWorld dotLiteralPairClass)) (v:=anchorMarked) (native3,pair4) mark3)
theorem proj4:View (dotPairWorld dotLiteralPairClass) pair4 world0 ctx0:=
  (dot_product_right (w:=dotLooseNativeWorld) (v:=dotPairWorld dotLiteralPairClass) native3 pair4).trans (dot_product_left (w:=dotProductWorld dotLooseNativeWorld (dotPairWorld dotLiteralPairClass)) (v:=anchorMarked) (native3,pair4) mark3)
theorem projM3:View anchorMarked mark3 world0 ctx0:=dot_product_right (w:=dotProductWorld dotLooseNativeWorld (dotPairWorld dotLiteralPairClass)) (v:=anchorMarked) (native3,pair4) mark3
theorem pre3:DotLooseNativePrior native3 (.up deck10):=proj3.trans (visit_view per0 ctx0 [])
theorem pre4:DotPairPrior pair4 (.up deck10):=proj4.trans (visit_view per0 ctx0 [])
theorem anchor10:AnchorRich (.up deck10) [prefix19[9]]:=
  anchor_rich_from_projected_face per0 mark3 projM3 (by decide) (by decide) (by decide)
theorem node9:Block deck10.M.world deck10.x 8 9 [prefix19[8]]:=
  ((anchor_mark_view mark3).trans (projM3.trans (visit_view per0 ctx0 []))).block (site_node .start 8 9)

theorem ctx0real:world0.real ctx0 (prefix19.take 8):=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact ⟨firstRow,prefix19.take 2,trivial,by decide,by decide,by decide⟩
  · exact ⟨firstRow,prefix19.take 3,trivial,by decide,by decide,by decide⟩
  · exact ⟨firstRow,[Stages.pair 0 1 2],trivial,rfl,rfl,(seed .start).anchor,by decide⟩
theorem site10real:Site.real (.up deck10) (prefix19.take 9):=by
  exact ⟨prefix19.take 8,[prefix19[8]],ctx0real,by decide,by decide,node9,by decide⟩

theorem mode11:dotLooseDirectClass.mode (.up deck10) [] 11 prefix19[10]:=
  ⟨native3,pre3,by decide,rfl⟩
theorem mode12:(dotPairTower 1).mode (.up deck10) 10 11 12 prefix19[11]:=
  ⟨pair4,pre4,rfl⟩
noncomputable def mark11:Mark:=⟨.up deck10,11,by change 10<11;decide⟩
noncomputable def alias11:DotAliasDonor dotLooseDirectClass:=
  ⟨⟨.up deck10,[12,11],by change ∀ u∈[12,11],10<u;decide,by decide⟩,
    [],12,11,[],prefix19[10],rfl,rfl,mode11,
    by change ∀ u∈[0,1,2,3,4,8,9,10,11,12],u≤12 ∧ (u<8∨u∈[8,9,10]∨11≤u)
       decide⟩
noncomputable def pair12:DotPairDonor (dotPairTower 1):=
  ⟨.up deck10,10,11,12,prefix19[11],by change 10≤10;omega,by decide,by decide,mode12⟩

def world1:World:=dotProductWorld (dotProductWorld (dotLooseAliasWorld dotLooseDirectClass) (dotPairWorld (dotPairTower 1))) anchorMarked
noncomputable def ctx1:world1.Ctx:=((alias11,pair12),mark11)
theorem per1:Persistent world1:=dot_product_per (dot_product_per dot_loose_alias_per dot_pair_per) anchorMarked_per
noncomputable def deck16:Deck:=
  ⟨sample per1 ctx1,[],14,15,16,by change 13<14;decide,by decide,by decide⟩
theorem proj11:View (dotLooseAliasWorld dotLooseDirectClass) alias11 world1 ctx1:=
  (dot_product_left (w:=dotLooseAliasWorld dotLooseDirectClass) (v:=dotPairWorld (dotPairTower 1)) alias11 pair12).trans (dot_product_left (w:=dotProductWorld (dotLooseAliasWorld dotLooseDirectClass) (dotPairWorld (dotPairTower 1))) (v:=anchorMarked) (alias11,pair12) mark11)
theorem proj12:View (dotPairWorld (dotPairTower 1)) pair12 world1 ctx1:=
  (dot_product_right (w:=dotLooseAliasWorld dotLooseDirectClass) (v:=dotPairWorld (dotPairTower 1)) alias11 pair12).trans (dot_product_left (w:=dotProductWorld (dotLooseAliasWorld dotLooseDirectClass) (dotPairWorld (dotPairTower 1))) (v:=anchorMarked) (alias11,pair12) mark11)
theorem projM11:View anchorMarked mark11 world1 ctx1:=dot_product_right (w:=dotProductWorld (dotLooseAliasWorld dotLooseDirectClass) (dotPairWorld (dotPairTower 1))) (v:=anchorMarked) (alias11,pair12) mark11
theorem pre11:DotLooseAliasPrior alias11 (.up deck16):=proj11.trans (visit_view per1 ctx1 [])
theorem pre12:DotPairPrior pair12 (.up deck16):=proj12.trans (visit_view per1 ctx1 [])
theorem anchor16:AnchorRich (.up deck16) [prefix19[15]]:=
  anchor_rich_from_projected_face per1 mark11 projM11 (by change 13<14;decide) (by decide) (by decide)
theorem node15:Block deck16.M.world deck16.x 14 15 [prefix19[14]]:=
  ((anchor_mark_view mark11).trans (projM11.trans (visit_view per1 ctx1 []))).block (site_node (.up deck10) 14 15)

theorem ctx1real:world1.real ctx1 (prefix19.take 14):=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact ⟨prefix19.take 9,prefix19.take 10,site10real,by decide,by decide,by decide⟩
  · exact ⟨prefix19.take 9,prefix19.take 11,site10real,by decide,by decide,by decide⟩
  · exact ⟨prefix19.take 9,[prefix19[9]],site10real,by decide,by change 10+1=11;decide,anchor10,by decide⟩
theorem site16real:Site.real (.up deck16) (prefix19.take 15):=by
  exact ⟨prefix19.take 14,[prefix19[14]],ctx1real,by decide,by decide,node15,by decide⟩

theorem mode17:dotLooseAnyMacroClass.mode (.up deck16) [] 17 prefix19[16]:=
  ⟨1,alias11,pre11,by decide,rfl⟩
theorem mode18:dotAnyPairClass.mode (.up deck16) 16 17 18 prefix19[17]:=
  ⟨2,pair12,pre12,rfl⟩

#print axioms site10real
#print axioms site16real
#print axioms mode17
#print axioms mode18
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
