import LogicUnity.Lanes.AstraA7.OrbitColumnReplay

/-! A balanced cap above a sampled rooted stack is a
valid action at any common arity of the older-name
lists. W10/W12/W14/... are not separate rank arguments. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {S V : Pat} {X : StackMark} {H B C : List ℕ}
variable {i j h b c p : ℕ} {f : ℕ→ℕ}

def balancedRibbon (l o : Site) (B C : List ℕ) (i j p : ℕ) : Row×ℕ :=
  columns (columnNames l B) (columnNames o C) i [j] p

theorem balanced_ribbon_sound {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (shape : X.aims=H++j::i::B) (size : B.length=C.length)
    (a : Across (.up (rootStackDeck X hh hb bc)) o f) (t : Tail p f)
    (low : ∀ u∈C,f u < f p) (recv : rooted C.length o (C.map f) S) (ad : o.c+S.length=f p) :
    AnchorSound o (S++tr f [balancedRibbon X.site (.up (rootStackDeck X hh hb bc)) B C i j p]) := by
  obtain ⟨x,m,stop,view,prior⟩ := root_stack_prior a
  let l := x.site
  let I := f i
  let J := f j
  let L := B.map f
  let R := C.map f
  have st : x.aims=H.map f++J::I::L := by rw [←m.aims,shape,List.map_append];rfl
  have xOrd := x.order
  rw [st] at xOrd
  have oOrd := o.ord
  have ij : I < J := (List.pairwise_cons.mp (List.pairwise_append.mp xOrd).2.1).1 _ (by simp)
  have jh : J < o.h := (x.mem_bound (by simp [st] : J∈x.aims)).trans_lt stop
  have cI : l.c < I := x.earlier _ (by simp [st])
  have cJ : l.c < J := cI.trans ij
  have rp : o.c < f p := by have := ((rooted_usable _).rich recv).pos;omega
  let r := balancedRibbon l o L R I J (f p)
  have rr : tr f [balancedRibbon X.site (.up (rootStackDeck X hh hb bc)) B C i j p]=[r] := by
    unfold balancedRibbon r
    rw [columns_translate _ _ _ _ _ _ t,columnNames_move m.site,columnNames_move a]
    rfl
  rw [rr]
  have ln : (columnNames l L).length=(columnNames o R).length := by simp [columnNames,L,R,size]
  have uns : suitable r.1=false := columns_balanced_even _ _ _ _ _ ln
  have hs := ((rooted_usable _).rich recv).get
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.safe _ yes
    obtain rfl := List.mem_singleton.mp yes
    refine ⟨fun u hu=>?_,by rw [uns];simp⟩
    simp only [r,balancedRibbon,columns,columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,
      or_false,List.mem_reverse] at hu
    rcases hu with (((((rfl|rfl|rfl)|w)|rfl)|rfl)|((rfl|rfl|rfl)|w))|(rfl|rfl)
    all_goals try have := l.ord.1;try have := l.ord.2.1
    all_goals try omega
    · have uJ : u≤rootStackWorld.top x := x.mem_bound (by simp [st,w])
      exact .inl (uJ.trans stop.le)
    · have ru : o.c < u := (rooted_order recv).2.2 _ w
      exact .inr (oOrd.2.1.le.trans ru.le)
  · intro z hz su
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.high _ yes su
    obtain rfl := List.mem_singleton.mp yes
    rw [uns] at su; contradiction
  apply ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  let Z := V++S
  have stableZ : Stable Z := stable_prefix valid stable (List.prefix_append ..)
  obtain ⟨U,K,_,uPin,w,oldPre⟩ := view.real ctx
  change rooted x.aims.length l x.aims K at w
  have pold : U++K<+:Z := oldPre.trans (List.prefix_append V S)
  rw [st] at w
  have nrecv : rooted R.length o R S := by simpa [R] using recv
  obtain ⟨D,_,branch,next⟩ := rooted_column_replay w nrecv pold uPin pin
    (by simpa [L,R] using size) (by rfl) r rfl valid stableZ prior
  exact ⟨_,by rw [←List.append_assoc];exact branch,
    fun _=>⟨S++tr (CapMap r) D,List.append_assoc ..,(rooted_usable _).rich next⟩⟩

theorem balanced_ribbon_allows {hh : rootStackWorld.top X < h} {hb : h < b} {bc : b < c}
    (shape : X.aims=H++j::i::B) (size : B.length=C.length) :
    Allows (rooted C.length) (.up (rootStackDeck X hh hb bc)) C p
      [balancedRibbon X.site (.up (rootStackDeck X hh hb bc)) B C i j p] := by
  refine ⟨by simp,fun _ _ a t _ low _ ad recv=>?_⟩
  exact balanced_ribbon_sound shape size a t low recv ad

#print axioms balanced_ribbon_allows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
