import LogicUnity.Lanes.AstraA7.UniformRank
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


variable {t : Plan}

theorem shape_good (x : Shape t h b b D) : Good h b D := by
  induction x.acc generalizing h b D with
  | intro t _ ih =>
    refine ⟨x.pos,fun f a=>?_⟩
    have y := x.map a.low a.up (by omega)
    rw [show b+(f b-b)=f b by have := a.le;omega] at y
    refine ⟨y.safe,?_⟩
    change Shape t (f h) (f b) (f b) (tr f D) at y
    by_cases e : tr f D=chunk (f h) (f b) []
    · rw [e]
      exact ((initial_good (f h) (f b) 0).get a.pos a.lt).2
    apply Live.step
    intro U l v s
    rcases y.advance a.pos a.lt l v s with (⟨_,_,eq⟩|⟨bad,_⟩)|⟨q,u,r⟩
    · contradiction
    · omega
    refine ⟨q,u,fun m=>?_⟩
    obtain ⟨w,E,n,d,z,e⟩ := r m
    exact ⟨E,n,e,ih _ d z⟩

theorem segment_map (x : Segment h b c t i T) (hi : 8≤ i) (a : Above h b c i f) :
    Segment (f h) (f b) (f c) t (f i) (tr f T) := by
  induction x with
  | @base i =>
    rw [show tr f [translated h b c i]=[translated (f h) (f b) (f c) (f i)] by
      simp [tr,translated,row,mapRow,a.add]]
    exact .base
  | @child t u i D E x z ih =>
    rw [tr_add]
    apply Segment.child (ih hi a)
    rw [tr_len,←a.add]
    have b := (a.inner (show i< i+D.length by have := x.pos;omega))
    have g := z.map b.low b.up (by omega)
    rw [show i+D.length+(f (i+D.length)-(i+D.length))=f (i+D.length) by have := b.le;omega] at g
    exact g
  | @resume t i k D w x l g n ih =>
    have r := narrow_map (D:=D) a.low a.up hi g
    rw [show i+(f i-i)=f i by have := a.le;omega] at r
    rw [tr,r]
    exact .resume (ih hi a) (by rw [List.length_map,l]) g n

theorem segment_safe (x : Segment h b c t i T) (bc : b<c) (ci : c< i) (hi : 8≤ i) :
    Safe h b T := by
  induction x with
  | base => simp [Safe,translated,row,suitable,gapHi];omega
  | child _ z ih => exact combine (ih ci hi) z.safe (by omega) (by omega)
  | resume _ _ s _ ih => exact narrow_safe (by omega) hi s (ih ci hi)

theorem segment_layer (x : Segment h b c t i T) (hi : 8≤ i) : Layer h b c i T := by
  induction x.acc generalizing h b c i T with
  | intro t _ ih =>
    refine ⟨x.pos,fun f a D S eq ad z r=>?_⟩
    have y := segment_map x hi a
    have hh := a.pos
    have hb := a.lt
    have bc := a.bc
    have ci := a.ci
    have l : 8≤f i := hi.trans a.le
    constructor
    · intro e he
      rcases List.mem_append.mp he with he|he
      · exact ((r.get z eq).get hh hb).1 _ he
      exact segment_safe y bc ci l _ he
    by_cases k : tr f T=[translated (f h) (f b) (f c) (f i)]
    · rw [k,List.append_assoc]
      exact ((((root _ _ _ _).get r ad).get z eq).get hh hb).2
    apply Live.step
    intro U u v s
    rw [←List.append_assoc] at v s
    rcases y.advance l (by simp only [List.length_append];omega) v s with e|⟨q,br,g⟩
    · contradiction
    apply live_one _ (by rw [←List.append_assoc];exact br)
    intro m
    obtain ⟨w,E,n,d,t',e⟩ := g m
    exact ⟨_,by rw [e];simp only [List.append_assoc],
      ((ih w d t' l).iterate r ad hh hb bc (n+1)).get z eq⟩

theorem archive_stem (ad : U.length+1=c) (hc : 7≤c)
    (x : Archive h b c (U++[face h b c]) V) : ∃ S,Stem h b c S ∧ V=U++S := by
  induction x with
  | nil => exact ⟨_,key _ _ _,rfl⟩
  | @snoc V D t _ a ih =>
    obtain ⟨S,z,rfl⟩ := ih
    have p := z.1
    rw [List.length_append,show U.length+S.length+1=c+S.length by omega] at a
    exact ⟨_,(segment_layer a (by omega)).get z rfl,List.append_assoc ..⟩

theorem history_stem (ad : U.length+1=c) (z : Stem h b c S) (x : History c (U++S) V) :
    ∃ E,Stem h b c E ∧ V=U++E := by
  induction x with
  | nil => exact ⟨_,z,rfl⟩
  | @snoc V D t _ a ih =>
    obtain ⟨F,k,rfl⟩ := ih
    rw [List.length_append,show U.length+F.length+1=c+F.length by omega] at a
    exact ⟨_,k.child (shape_good a) rfl,List.append_assoc ..⟩

theorem terminal_stem (ad : U.length+1=c) (hc : 7≤c)
    (x : Archive h b c (U++[face h b c]) V) (r : History c V W) :
    ∃ S,Stem h b c S ∧ showAt W c (W.length+1) []=U++S := by
  obtain ⟨S,z,rfl⟩ := archive_stem ad hc x
  obtain ⟨E,t,rfl⟩ := history_stem ad z r
  rw [showAt,List.length_append,show U.length+E.length+1=c+E.length by omega]
  exact ⟨_,t.child (initial_good _ _ 0) rfl,List.append_assoc ..⟩

theorem terminal_good (ad : U.length+1=b) (hc : 7≤c) (cut : b+D.length=c)
    (z : Good h b D) (x : Archive h b c (U++D++[face h b c]) V) (r : History c V W) :
    ∃ E,Good h b E ∧ showAt W c (W.length+1) []=U++E := by
  obtain ⟨S,t,e⟩ := terminal_stem (by rw [List.length_append];omega) hc x r
  exact ⟨_,t.get z cut,e.trans (List.append_assoc ..)⟩

theorem source_good (x : Source U h b V) (r : Restored V (b+4) (recallOutput V b m) W) :
    ∃ E,Good h b E ∧ showAt W (b+4) (W.length+1) []=U++E := by
  have f : Frames.Ready U h b mixed 1 := x.1.ready
  have := f.low
  have := f.lt
  exact terminal_good (D:=initialRows h b 1) f.addr (by omega) rfl (initial_good _ _ 1)
    (by simpa [beforeRow,initialRows,mixed,groupWord] using x.path.1) r.1

#print axioms shape_good
#print axioms segment_map
#print axioms segment_safe
#print axioms segment_layer
#print axioms archive_stem
#print axioms history_stem
#print axioms terminal_stem
#print axioms terminal_good
#print axioms source_good

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
