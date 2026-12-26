import LogicUnity.CrossRepo.DotRankD2VirtualPadded
import LogicUnity.CrossRepo.DotRankRelativeMacroPair

/-! A relative replay unit need not be an unpadded pair class.
Any suitably supported even table with an actual branch to a
previously certified replacement tail is a genuine flexible action. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)

theorem flex_good_replace_even {K:DotMacroClass} {x:Loc} {i k n:ℕ}
    {W T:Pat} {r:Row×ℕ}
    (old:DotFlexGood K x i k W) (target:DotFlexGood K x i k (W++T))
    (atN:k+W.length=n) (even:suitable r.1=false)
    (fit:∀ (y:Loc) (f:ℕ→ℕ),Loc.Mor x y f→Tail k f→y.base < f i→f i < f n→
      RowsFit y.base (f i) (f k) [mapRow f r] ∧ Clear y.d.h y.d.b [mapRow f r])
    (read:∀ (y:Loc) (f:ℕ→ℕ),Loc.Mor x y f→Tail k f→y.base < f i→f i < f n→
      ∀ V P:Pat,Site.real (.up y.d) V→V<+:P→P.length+1=f n→
      Valid (P++[mapRow f r])→Stable (P++[mapRow f r])→
      Branch (P++[mapRow f r]) (fun _=>P++tr f T)):
    DotFlexGood K x i k (W++[r]) := by
  apply dot_flex_good_intro
  intro y L f R b lt m t root at'
  obtain ⟨ft,al⟩:=old y L f R b lt m t root at'
  have fn:f n=f k+(tr f W).length:=by rw [←atN,t.add,tr_len]
  have ini:f i < f n:=by have :=root.pos;omega
  obtain ⟨ff,cl⟩:=fit y f m t lt ini
  have ne:suitable (mapRow f r).1=false:=by simpa [suitable,mapRow] using even
  have nxt:=target y L f R b lt m t root at'
  rw [tr_add] at nxt
  rw [tr_add,show tr f [r]=[mapRow f r] from rfl]
  refine ⟨ft.append ff,fun S rs ad=>?_⟩
  have before:=((rooted_usable _).rich ((rooted_usable _).close al ad rs)).get
  have after:=((rooted_usable _).rich ((rooted_usable _).close nxt.2 ad rs))
  rw [show S++(R++(tr f W++[mapRow f r]))=(S++(R++tr f W))++[mapRow f r] by
    simp only [List.append_assoc]]
  refine ⟨before.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with pre|post
    · exact before.safe z pre
    · exact cl z post
  · intro z hz su
    rcases List.mem_append.mp hz with pre|post
    · exact before.high z pre su
    · obtain rfl:=List.mem_singleton.mp post
      rw [ne] at su
      contradiction
  apply ready_step
  intro V ctx loc valid stable
  let P:=V++(S++(R++tr f W))
  have loc':V.length+1=y.d.c:=loc
  have pin:P.length+1=f n:=by simp only [P,List.length_append];omega
  rw [←List.append_assoc] at valid stable ⊢
  change Valid (P++[mapRow f r]) at valid
  change Stable (P++[mapRow f r]) at stable
  have br:=read y f m t lt ini V P ctx (List.prefix_append ..) pin valid stable
  refine ⟨_,br,fun _=>⟨_,?_,after⟩⟩
  simp only [P,List.append_assoc]

#print axioms flex_good_replace_even
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
