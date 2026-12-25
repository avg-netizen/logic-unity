import LogicUnity.CrossRepo.DotRankMovingHeaderNativeWorld

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open private balanced_head from LogicUnity.Lanes.AstraA7.OrbitPreparedColumns

variable {X : DotNativeDonor} {o : Site} {C : List ℕ} {p h b c:ℕ} {S : Pat} {f:ℕ→ℕ}

def dotNativeRibbon (X:DotNativeDonor) (o:Site) (C:List ℕ) (p:ℕ) : Row×ℕ :=
  balancedRibbon X.mark.site o X.older C X.source X.stop p

theorem dot_native_ribbon_head (X:DotNativeDonor) (o:Site) (C:List ℕ) (p:ℕ) :
    RootHead (C.headD o.c) [dotNativeRibbon X o C p] := balanced_head ..

theorem dot_native_ribbon_map {x y:DotNativeDonor} {l o:Site} {C:List ℕ} {p:ℕ} {f:ℕ→ℕ}
    (m:DotNativeDonor.Mor x y f) (a:Across l o f) (t:Tail p f) :
    tr f [dotNativeRibbon x l C p]=[dotNativeRibbon y o (C.map f) (f p)] := by
  unfold dotNativeRibbon balancedRibbon
  rw [columns_translate _ _ _ _ _ _ t,columnNames_move m.stack.site,columnNames_move a,
    m.older,m.src,List.map_singleton,m.dst]

/-- A balanced native donor ribbon is an actual action in every
projected receiver. It preserves the rooted edge structure. The
sample retains the donor shape for the subsequent paired read. -/
theorem dot_native_ribbon_sound {hh:dotNativeWorld.top X<h} {hb:h<b} {bc:b<c}
    (size:X.older.length=C.length)
    (a:Across (.up (dotNativeDeck X hh hb bc)) o f) (t:Tail p f)
    (low:∀ u∈C,f u<f p) (recv:rooted C.length o (C.map f) S) (ad:o.c+S.length=f p) :
    AnchorSound o (S++tr f [dotNativeRibbon X (.up (dotNativeDeck X hh hb bc)) C p]) := by
  obtain ⟨x,m,stop,view,prior⟩:=dot_native_prior a
  let l:=x.mark.site
  let L:=x.older
  let R:=C.map f
  let I:=x.source
  let J:=x.stop
  have st:x.mark.aims=x.newer++J::I::L:=x.shape
  have xOrd:=x.mark.order
  rw [st] at xOrd
  have oOrd:=o.ord
  have ij:I<J:=(List.pairwise_cons.mp (List.pairwise_append.mp xOrd).2.1).1 _ (by simp)
  have jh:J<o.h:=(x.mark.mem_bound (by simp [st]:J∈x.mark.aims)).trans_lt stop
  have cI:l.c<I:=x.mark.earlier _ (by simp [st])
  have cJ:l.c<J:=cI.trans ij
  have rp:o.c<f p:=by have :=((rooted_usable _).rich recv).pos;omega
  let r:=dotNativeRibbon x o R (f p)
  rw [dot_native_ribbon_map m a t]
  change AnchorSound o (S++[r])
  have sz:L.length=R.length:=by
    change x.older.length=(C.map f).length
    rw [←m.older,List.length_map,List.length_map,size]
  have ln:(columnNames l L).length=(columnNames o R).length:=by simp [columnNames,sz]
  have uns:suitable r.1=false:=columns_balanced_even _ _ _ _ _ ln
  have hs:=((rooted_usable _).rich recv).get
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.safe _ yes
    obtain rfl:=List.mem_singleton.mp yes
    refine ⟨fun u hu=>?_,by rw [uns];simp⟩
    simp only [r,dotNativeRibbon,balancedRibbon,columns,columnNames,List.mem_append,List.mem_cons,
      List.mem_nil_iff,or_false,List.mem_reverse,L,R,I,J,l] at hu
    have topBound:x.mark.site.c≤dotNativeWorld.top x:=x.mark.base_bound
    rcases hu with (((((rfl|rfl|rfl)|w)|rfl)|rfl)|((rfl|rfl|rfl)|w))|(rfl|rfl)
    all_goals try have :=x.mark.site.ord.1;try have :=x.mark.site.ord.2.1;try have :=topBound;try have :=stop
    all_goals try omega
    · have uJ:u≤dotNativeWorld.top x:=x.mark.mem_bound (x.older_mem w)
      exact .inl (uJ.trans stop.le)
    · have ru:o.c<u:=(rooted_order recv).2.2 _ w
      exact .inr (oOrd.2.1.le.trans ru.le)
  · intro z hz su
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.high _ yes su
    obtain rfl:=List.mem_singleton.mp yes
    rw [uns] at su;contradiction
  apply ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  let Z:=V++S
  have stableZ:Stable Z:=stable_prefix valid stable (List.prefix_append ..)
  obtain ⟨⟨U,K,_,uPin,w,oldPre⟩,native⟩:=view.real ctx
  change rooted x.mark.aims.length l x.mark.aims K at w
  have pold:U++K<+:Z:=oldPre.trans (List.prefix_append V S)
  rw [st] at w
  have nrecv:rooted R.length o R S:=by simpa [R] using recv
  obtain ⟨D,_,branch,next⟩:=rooted_column_replay w nrecv pold uPin pin
    sz (by rfl) r rfl valid stableZ prior
  exact ⟨_,by rw [←List.append_assoc];exact branch,
    fun _=>⟨S++tr (CapMap r) D,List.append_assoc ..,(rooted_usable _).rich next⟩⟩

theorem dot_native_ribbon_allows {hh:dotNativeWorld.top X<h} {hb:h<b} {bc:b<c}
    (size:X.older.length=C.length) :
    Allows (rooted C.length) (.up (dotNativeDeck X hh hb bc)) C p
      [dotNativeRibbon X (.up (dotNativeDeck X hh hb bc)) C p] := by
  refine ⟨by simp,fun _ _ a t _ low _ ad recv=>?_⟩
  exact dot_native_ribbon_sound size a t low recv ad

#print axioms dot_native_ribbon_map
#print axioms dot_native_ribbon_sound
#print axioms dot_native_ribbon_allows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
