import LogicUnity.Lanes.AstraA7.OrbitRootedStack

/-! Turning one final relay pair into the next native
stage is a uniform rule on the rooted stack. In
particular this is not a list of transitions tied
to four particular numerical row addresses. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def stageNames (l : Site) (L : List ℕ) : Row :=
  [l.h,l.b]++(l.c::L.reverse).dropLast

def proposedStage (l : Site) (L : List ℕ) (i q : ℕ) : Pat :=
  Stages.block (stageNames l L) (L.headD l.c) i L.length q

theorem stageNames_map {l o : Site} {f : ℕ→ℕ} (r : Across l o f) (L : List ℕ) :
    (stageNames l L).map f=stageNames o (L.map f) := by
  simp [stageNames,List.map_dropLast,List.map_reverse,r.h,r.b,r.c]

theorem stageNames_push (l : Site) (i : ℕ) (L : List ℕ) :
    stageNames l (i::L)=stageNames l L++[L.headD l.c] := by
  unfold stageNames
  rw [List.reverse_cons,←List.cons_append,List.dropLast_concat]
  cases L with
  | nil => rfl
  | cons a L =>
    rw [List.reverse_cons,←List.cons_append,List.dropLast_concat]
    simp only [List.append_assoc,List.headD_cons]

theorem stageNames_len (l : Site) (L : List ℕ) : (stageNames l L).length=L.length+2 := by
  simp [stageNames]

theorem stageNames_low {l : Site} {L : List ℕ} {n : ℕ} {S : Pat}
    (w : rooted n l L S) : ∀ u∈stageNames l L,u < L.headD l.c := by
  intro u mu
  have ord := l.ord
  cases L with
  | nil => change u<l.c; simp [stageNames] at mu;rcases mu with rfl|rfl <;> omega
  | cons a L =>
    change u<a
    rw [stageNames_push] at mu
    have data := rooted_order w
    have below := (List.pairwise_cons.mp data.2.1).1
    have ca := data.2.2 a (by simp)
    have older : ∀ v∈l.c::L.reverse,v < a := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ca
      · exact below _ (List.mem_reverse.mp hv)
    rcases List.mem_append.mp mu with mu|mu
    · simp only [stageNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mu
      rcases mu with (rfl|rfl)|mu
      · omega
      · omega
      · exact older _ (List.mem_of_mem_dropLast mu)
    · obtain rfl := List.mem_singleton.mp mu
      cases L with
      | nil => exact ca
      | cons g L => exact below _ (by simp)

theorem block_root_head (N : Row) (b i d q : ℕ) :
    RootHead b (Stages.block N b i d q) := by
  cases d with
  | zero =>
    let r := (N++[b,i,i+1],2)
    refine ⟨r,Stages.pairs b i (i+1) q,by simp [Stages.block,Stages.evens,Stages.cap,r,List.append_assoc,List.range'_succ],by simp [r],?_⟩
    simp [r,fromEnd,List.getD_eq_getElem?_getD]
  | succ d =>
    let r := (N.take 3++[b,i,i+1],3)
    refine ⟨r,(Stages.block N b i (d+1) q).tail,?_,by simp [r],?_⟩
    · simp [Stages.block,Stages.evens,List.range_succ_eq_map,List.cons_append,r,Stages.face,List.range'_succ]
    · simp [r,fromEnd,List.getD_eq_getElem?_getD]

theorem rooted_stage_growth_sound {l : Site} {L : List ℕ} {i q : ℕ} {S : Pat}
    (w : rooted L.length l L S) (ad : l.c+S.length=i)
    (short : Allows (rooted L.length) l L i (proposedStage l L i q))
    (next : Allows (rooted (L.length+1)) l (i::L) (i+(L.length+1+q))
      (proposedStage l (i::L) (i+(L.length+1+q)) q)) :
    AnchorSound l (S++proposedStage l L i (q+1)) := by
  let d := L.length
  let N := stageNames l L
  let b := L.headD l.c
  let T := proposedStage l L i q
  let k := i+(d+1+q)
  let U := proposedStage l (i::L) k q
  have pos := ((rooted_usable _).rich w).pos
  have ci : l.c < i := by omega
  have low : ∀ a∈L,a < i := by
    intro a m
    cases L with
    | nil => simp at m
    | cons h L =>
      obtain ⟨_,keys,A,D,rfl,pin,_,u,_⟩ := w
      simp only [List.length_append] at ad
      have := u.1
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have := keys _ m;omega
  have bi : b < i := by
    dsimp [b];cases L with
    | nil => exact ci
    | cons h L => exact low _ (by simp)
  have bc : l.c≤b := by
    dsimp [b];cases L with
    | nil => rfl
    | cons h L => exact ((rooted_order w).2.2 _ (by simp)).le
  have m := (rooted_usable _).rich ((rooted_usable _).close short ad w)
  have hs := m.get
  have e : proposedStage l L i (q+1)=T++[Stages.pair b i k] := Stages.splitLast _ _ _ _ _
  rw [e,←List.append_assoc]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact hs.safe _ hr
    obtain rfl := List.mem_singleton.mp hr
    have := l.ord.2.1
    simp [Stages.pair,suitable];omega
  · intro r hr su
    rcases List.mem_append.mp hr with hr|hr
    · exact hs.high _ hr su
    obtain rfl := List.mem_singleton.mp hr
    simp [Stages.pair,suitable] at su
  apply ready_step
  intro V _ loc valid stable
  rw [←List.append_assoc,←List.append_assoc V] at valid stable
  have vf : Valid ((V++S)++Stages.block N b i d (q+1)) := by
    rw [Stages.splitLast]
    simpa only [T,proposedStage,List.append_assoc] using valid
  have st : Stable ((V++S)++Stages.block N b i d q) :=
    stable_prefix vf (by
      rw [Stages.splitLast]
      simpa only [T,proposedStage,k,d,List.append_assoc] using stable)
      (by rw [Stages.splitLast,←List.append_assoc];exact List.prefix_append ..)
  obtain ⟨ca,ma⟩ := Stages.grow (by simp only [List.length_append];omega) (stageNames_len l L)
    (stageNames_low w) bi (by have := l.ord.2.2;omega) vf st
  have write : Stages.block (N++[b]) i k (d+1) q=U := by
    simp only [U,proposedStage,stageNames_push,List.headD_cons,List.length_cons,d,N,b]
  rw [write] at ma
  have atNext : i+T.length=k := by simp [T,proposedStage,k,d]
  have before : rooted (d+1) l (i::L) (S++T) :=
    ⟨ci,low,_,_,rfl,ad,w,short,block_root_head ..⟩
  have after := (rooted_usable _).rich ((rooted_usable _).close next
    (by rw [List.length_append];omega) before)
  have trn : Raw.case (V++(S++T++[Stages.pair b i k]))=.M ∧
      M (V++(S++T++[Stages.pair b i k]))=some (V++(S++T++U)) := by
    rw [Stages.splitLast] at ca ma
    exact ⟨by simpa only [T,proposedStage,k,d,N,b,List.append_assoc] using ca,
      by simpa only [T,proposedStage,k,d,N,b,List.append_assoc] using ma⟩
  refine ⟨fun _=>V++(S++T++U),⟨fun _=>.single ⟨0,by rw [rawStep,trn.1,trn.2];rfl⟩,?_⟩,
    fun _=>⟨_,rfl,after⟩⟩
  exact (transRank trn.1 trn.2).trans ⟨fun r _=>r,fun r=>r 0⟩

theorem rooted_stage_growth (l : Site) (L : List ℕ) (i q : ℕ)
    (short : ∀ i,Allows (rooted L.length) l L i (proposedStage l L i q))
    (next : ∀ k,Allows (rooted (L.length+1)) l (i::L) k (proposedStage l (i::L) k q)) :
    Allows (rooted L.length) l L i (proposedStage l L i (q+1)) := by
  refine ⟨by simp [proposedStage],fun o f a t _ _ S eq y=>?_⟩
  have map_stage (L : List ℕ) (k : ℕ) (z : ℕ) (tk : Tail k f) :
      tr f (proposedStage l L k z)=proposedStage o (L.map f) (f k) z := by
    rw [proposedStage,stage_map _ tk,stageNames_map a,←headD_relocate a]
    simp [proposedStage]
  have shk : Allows (rooted (L.map f).length) o (L.map f) (f i)
      (proposedStage o (L.map f) (f i) q) := by
    rw [←map_stage _ _ _ t,List.length_map]
    exact (short i).map a t
  -- The only next-stage address used is the affine image
  -- of the caller's native growth address.
  rw [map_stage _ _ _ t]
  apply rooted_stage_growth_sound (by simpa only [List.length_map] using y) eq shk
  let k := i+(L.length+1+q)
  have tk := t.after (by dsimp [k];omega : i≤k)
  have mapped := (next k).map a tk
  rw [map_stage _ _ _ tk,List.map_cons] at mapped
  have eqk : f k=f i+((L.map f).length+1+q) := by simpa only [k,List.length_map] using t.add (L.length+1+q)
  rw [List.length_map]
  rw [eqk] at mapped
  simpa only [List.length_map] using mapped

#print axioms rooted_stage_growth_sound
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
