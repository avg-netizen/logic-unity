import LogicUnity.CrossRepo.DotRankMovingHeaderNativePairRaw

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {X:DotNativeDonor} {C:List ℕ} {h b c p:ℕ}

def dotNativeUnit (X:DotNativeDonor) (o:Site) (C:List ℕ) (p:ℕ) : Pat :=
  [dotNativeRibbon X o C p,Stages.pair (C.headD o.c) p (p+1)]

/-- A native balanced macro followed by its moving pair is a portable
frame at arbitrary rooted depth. The paired read genuinely crosses
an internal mark; the extra older name is supplied by the actual
completion of the changed table. -/
theorem dot_native_unit_allows {hh:dotNativeWorld.top X<h} {hb:h<b} {bc:b<c}
    (size:X.older.length=C.length) :
    Allows (rooted C.length) (.up (dotNativeDeck X hh hb bc)) C p
      (dotNativeUnit X (.up (dotNativeDeck X hh hb bc)) C p) := by
  refine ⟨by simp [dotNativeUnit],fun o f a t hi low S ad recv=>?_⟩
  obtain ⟨x,m,front,view,prior⟩:=dot_native_prior a
  let R:=C.map f
  let i:=f p
  let r:=dotNativeRibbon x o R i
  let b0:=R.headD o.c
  have rr:tr f (dotNativeUnit X (.up (dotNativeDeck X hh hb bc)) C p)=dotNativeUnit x o R i:=by
    unfold dotNativeUnit
    rw [show [dotNativeRibbon X (.up (dotNativeDeck X hh hb bc)) C p,
      Stages.pair (C.headD (Site.up (dotNativeDeck X hh hb bc)).c) p (p+1)]=
      [dotNativeRibbon X (.up (dotNativeDeck X hh hb bc)) C p]++
      [Stages.pair (C.headD (Site.up (dotNativeDeck X hh hb bc)).c) p (p+1)] by rfl,
      tr_add,dot_native_ribbon_map m a t]
    have hh0:f (C.headD (Site.up (dotNativeDeck X hh hb bc)).c)=R.headD o.c:=(headD_relocate a C).symm
    simp only [tr,Stages.pair,mapRow,List.map_cons,List.map_nil,hh0,t.add,(t.after (by omega:p≤p+1)).add,R,i]
    rfl
  rw [rr]
  have mapSize:R.length=C.length:=by simp [R]
  have q:= (dot_native_ribbon_allows (hh:=hh) (hb:=hb) (bc:=bc) (p:=p) size).map a t
  rw [dot_native_ribbon_map m a t] at q
  have rootedS:rooted R.length o R S:=by rw [mapSize];exact recv
  have q':Allows (rooted R.length) o R i [r]:=by rw [mapSize];exact q
  have lt : ∀ u ∈ R, u < i := by
    intro u mu
    obtain ⟨v,mv,rfl⟩:=List.mem_map.mp mu
    exact low _ mv
  have rb:rooted (R.length+1) o (i::R) (S++[r]):=
    ⟨hi,lt,S,[r],rfl,ad,rootedS,q',dot_native_ribbon_head x o R i⟩
  have hs:=((rooted_usable _).rich rb).get
  have base:o.c≤b0:=by
    dsimp [b0]
    cases h:R with
    | nil=>simp
    | cons u R=>
      simp only [List.headD_cons]
      exact ((rooted_order rootedS).2.2 _ (by simp [h])).le
  have bi : b0 < i := by
    dsimp [b0]
    cases h:R with
    | nil=>simpa using hi
    | cons u R=>exact lt _ (by simp [h])
  change AnchorSound o (S++[r,Stages.pair b0 i (i+1)])
  rw [show [r,Stages.pair b0 i (i+1)]=[r]++[Stages.pair b0 i (i+1)] by rfl,←List.append_assoc]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hs.safe _ hz
    obtain rfl:=List.mem_singleton.mp hz
    have :=o.ord.2.1
    simp [Stages.pair,suitable];omega
  · intro z hz su
    rcases List.mem_append.mp hz with hz|hz
    · exact hs.high _ hz su
    obtain rfl:=List.mem_singleton.mp hz
    simp [Stages.pair,suitable] at su
  apply ready_step
  intro V ctx pin valid stable
  let Z:=V++S
  have vz:Valid (Z++[r,Stages.pair b0 i (i+1)]):=by
    simpa only [Z,List.append_assoc,List.singleton_append] using valid
  have sz:Stable (Z++[r,Stages.pair b0 i (i+1)]):=by
    simpa only [Z,List.append_assoc,List.singleton_append] using stable
  have donor:=dot_native_per x V Z (view.real ctx) (List.prefix_append ..)
  have ds:x.older.length=R.length:=by rw [←m.older,List.length_map,size,mapSize]
  have br:=dot_native_pair_read donor pin rfl rootedS front ds ad vz sz
  have frame:=all_native_frames 0 o (i::R) (i+1)
  have before:o.c+(S++[r]).length=i+1:=by simp;omega
  have after:=((rooted_usable _).rich ((rooted_usable _).close frame before rb))
  refine ⟨_,by simpa only [Z,List.append_assoc,List.singleton_append] using br,fun _=>?_⟩
  exact ⟨S++[r]++proposedStage o (i::R) (i+1) 0,by simp only [Z,List.append_assoc,List.singleton_append,r,i],after⟩

#print axioms dot_native_unit_allows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
