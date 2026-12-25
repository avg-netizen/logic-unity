import LogicUnity.CrossRepo.DotRankMovingHeaderLooseRouteRead
import LogicUnity.CrossRepo.DotRankMovingHeaderRouteMacroGrow

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {X:DotNativeDonor} {o:Site} {C:List ℕ} {p q:ℕ} {S:Pat}

private theorem route_names_safe (w:rooted C.length o C S) :
    ∀ u∈stageNames o C,u≤o.h∨o.b≤u := by
  intro u m
  simp only [stageNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with (rfl|rfl)|m
  · exact .inl le_rfl
  · exact .inr le_rfl
  rcases List.mem_cons.mp (List.mem_of_mem_dropLast m) with rfl|m
  · exact .inr o.ord.2.1.le
  · exact .inr (o.ord.2.1.le.trans ((rooted_order w).2.2 _ (List.mem_reverse.mp m)).le)

private theorem route_stage_safe (w:rooted C.length o C S)
    (front:dotNativeWorld.top X<o.h) (sz:X.older.length≤C.length) (ci:o.c<p)
    (low:∀ a∈C,a<p) :
    Clear o.h o.b (dotRouteStage X o C p q) ∧
      ∀ r∈dotRouteStage X o C p q,suitable r.1=false := by
  have base:o.c≤C.headD o.c:=by
    cases C with
    | nil=>rfl
    | cons a C=>exact ((rooted_order w).2.2 _ (by simp)).le
  have oldBase:=X.mark.base_bound
  have oldOrd:=X.mark.site.ord
  have oo:=o.ord
  change X.mark.aims.headD X.mark.site.c<o.h at front
  have len:(columnNames X.mark.site X.older).length=
      ((stageNames o C).take (X.older.length+2)++[C.headD o.c]).length:=by
    simp [columnNames,List.length_take,stageNames_len,Nat.min_eq_left (by omega:X.older.length+2≤C.length+2)]
  have inert:∀ r∈dotRouteStage X o C p q,suitable r.1=false:=by
    intro r m
    rcases List.mem_append.mp m with m|m
    · obtain rfl:=List.mem_singleton.mp m
      exact columns_balanced_even _ _ _ _ _ len
    · obtain ⟨a,_,rfl⟩:=List.mem_map.mp m
      simp [Stages.pair,suitable]
  refine ⟨?_,inert⟩
  intro r mr
  refine ⟨?_,by rw [inert _ mr];simp⟩
  intro u mu
  rcases List.mem_append.mp mr with m|m
  · obtain rfl:=List.mem_singleton.mp m
    simp only [dotRouteMacro,columns,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,
      columnNames,List.mem_reverse] at mu
    rcases mu with (((((rfl|rfl|rfl)|a)|rfl)|rfl)|(a|rfl))|(rfl|rfl)
    all_goals try have :=X.mark.mem_bound X.src_mem
    all_goals try have :=X.mark.mem_bound X.dst_mem
    all_goals first | omega | (have :=X.mark.mem_bound (X.older_mem a);omega) |
      exact route_names_safe w _ (List.mem_of_mem_take a)
  · obtain ⟨a,ma,rfl⟩:=List.mem_map.mp m
    have a0:p+1≤a:=by simp [List.mem_range'] at ma;omega
    have base':o.c≤C.head?.getD o.c:=by cases C <;> simpa using base
    simp [Stages.pair] at mu
    rcases mu with rfl|rfl|rfl|rfl <;> omega

private theorem head_mem_ne (L:List ℕ) (c:ℕ) (ne:L≠[]) : L.headD c∈L:=by
  cases L with
  | nil=>contradiction
  | cons a L=>simp

private theorem route_stage_head (X:DotNativeDonor) (o:Site) (C:List ℕ) (p q:ℕ) :
    RootHead (C.headD o.c) (dotRouteStage X o C p q) := by
  refine ⟨dotRouteMacro X o C p,Stages.pairs (C.headD o.c) p (p+1) q,rfl,?_,?_⟩
  · simp [dotRouteMacro,columns] <;> omega
  · let A:=columnNames X.mark.site X.older++[X.source]++[X.stop]++
      (stageNames o C).take (X.older.length+2)
    have row:(dotRouteMacro X o C p).1=A++[C.headD o.c,p,p+1]:=by
      simp [dotRouteMacro,columns,A,List.append_assoc]
    rw [row,fromEnd,show (A++[C.headD o.c,p,p+1]).length-3=A.length by simp,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

/-- Uniform rankability of native balanced macros with arbitrarily
many omitted receiving names and arbitrarily many ensuing relay
pairs. The induction is on the number of final relays, not on
column arity, number of missing predecessor edges, or tape rank. -/
theorem dot_loose_route_frames (q:ℕ) : ∀ (X:DotNativeDonor) (o:Site) (C:List ℕ) (p:ℕ),
    DotLooseNativePrior X o→X.older.length≤C.length→
    Allows (rooted C.length) o C p (dotRouteStage X o C p q) := by
  induction q with
  | zero =>
    intro X o C p prior sz
    refine ⟨by simp,fun l f a t ci low S ad recv=>?_⟩
    obtain ⟨Y,m,prior'⟩:=prior.map a
    rw [dot_route_stage_map m a t]
    let R:=C.map f
    let i:=f p
    have rl:R.length=C.length:=by simp [R]
    have w:rooted R.length l R S:=by rw [rl];exact recv
    have size:Y.older.length≤R.length:=by rw [←m.older,List.length_map,rl];exact sz
    have low' : ∀ u ∈ R, u < i := by
      intro u mu;obtain ⟨v,mv,rfl⟩:=List.mem_map.mp mu;exact low _ mv
    have hs:=((rooted_usable _).rich w).get
    have ⟨safe,inert⟩:=route_stage_safe (X:=Y) (p:=i) (q:=0) w prior'.front size ci low'
    refine ⟨hs.anchor.append _,fun r mr=>(List.mem_append.mp mr).elim (hs.safe r) (safe r),?_,?_⟩
    · intro r mr su
      rcases List.mem_append.mp mr with mr|mr
      · exact hs.high _ mr su
      · rw [inert _ mr] at su;contradiction
    apply ready_step
    intro V ctx pin v s
    let Z:=V++S
    let r:=dotRouteMacro Y l R i
    have vv:Valid (Z++[r]):=by simpa [Z,r,dotRouteStage,Stages.pairs,List.append_assoc] using v
    have ss:Stable (Z++[r]):=by simpa [Z,r,dotRouteStage,Stages.pairs,List.append_assoc] using s
    have prev:Stable Z:=stable_prefix vv ss (List.prefix_append ..)
    have donor:=dot_loose_native_per Y V Z (prior'.real.real ctx) (List.prefix_append ..)
    have br:=dot_loose_route_macro_read donor pin rfl w prior'.front size ad vv prev
    have nxt:=((rooted_usable _).rich ((rooted_usable _).close (all_native_frames 0 l R i) ad w))
    exact ⟨_,by simpa [Z,r,dotRouteStage,Stages.pairs,List.append_assoc] using br,
      fun _=>⟨_,by rfl,nxt⟩⟩
  | succ q ih =>
    intro X o C p prior sz
    refine ⟨by simp,fun l f a t ci low S ad recv=>?_⟩
    obtain ⟨Y,m,prior'⟩:=prior.map a
    rw [dot_route_stage_map m a t]
    let R:=C.map f
    let i:=f p
    let n:=i+1+q
    let D:=dotRouteStage Y l R i q
    let b:=R.headD l.c
    have rl:R.length=C.length:=by simp [R]
    have w:rooted R.length l R S:=by rw [rl];exact recv
    have size:Y.older.length≤R.length:=by rw [←m.older,List.length_map,rl];exact sz
    have low' : ∀ u ∈ R, u < i := by
      intro u mu;obtain ⟨v,mv,rfl⟩:=List.mem_map.mp mu;exact low _ mv
    have bp : b < i := by
      dsimp [b]
      by_cases e:R=[]
      · simpa [e] using ci
      · exact low' _ (head_mem_ne R l.c e)
    have child:=ih Y l R i prior' size
    have rich:=((rooted_usable _).rich ((rooted_usable _).close child ad w))
    have hs:=rich.get
    rw [dot_route_split_last,←List.append_assoc]
    change AnchorSound l (S++D++[Stages.pair b i n])
    have base:l.c≤b:=by
      dsimp [b]
      by_cases e:R=[]
      · simp [e]
      · exact ((rooted_order w).2.2 _ (head_mem_ne R l.c e)).le
    refine ⟨hs.anchor.append _,?_,?_,?_⟩
    · intro r mr
      rcases List.mem_append.mp mr with mr|mr
      · exact hs.safe _ mr
      obtain rfl:=List.mem_singleton.mp mr
      have :=l.ord.2.1
      simp [Stages.pair,suitable,n];omega
    · intro r mr su
      rcases List.mem_append.mp mr with mr|mr
      · exact hs.high _ mr su
      obtain rfl:=List.mem_singleton.mp mr
      simp [Stages.pair,suitable] at su
    apply ready_step
    intro V ctx pin valid stable
    let Z:=V++S
    have vv:Valid (Z++D++[Stages.pair b i n]):=by
      simpa only [Z,List.append_assoc] using valid
    have ss:Stable (Z++D++[Stages.pair b i n]):=by
      simpa only [Z,List.append_assoc] using stable
    have prev:Stable (Z++D):=stable_prefix vv ss (List.prefix_append ..)
    have zp:Z.length+1=i:=by simp only [Z,List.length_append];omega
    have ⟨ca,ma⟩:=dot_route_stage_grow w prior'.front bp size zp (by have :=l.ord.2.2;omega) vv prev
    have before:rooted (R.length+1) l (i::R) (S++D):=
      ⟨ci,low',S,D,rfl,ad,w,child,route_stage_head Y l R i q⟩
    have nxt:=ih Y l (i::R) n prior' (by simp;omega)
    have pin':l.c+(S++D).length=n:=by simp [D,n];omega
    have after:=((rooted_usable _).rich ((rooted_usable _).close nxt pin' before))
    have br:Branch (Z++D++[Stages.pair b i n]) (fun _=>Z++D++dotRouteStage Y l (i::R) n q):=by
      refine ⟨fun _=>Relation.TransGen.single ⟨0,by rw [rawStep,ca];exact ma⟩,?_⟩
      rw [forall_const]
      exact transRank ca ma
    exact ⟨_,by simpa only [Z,List.append_assoc] using br,
      fun _=>⟨S++D++dotRouteStage Y l (i::R) n q,by simp only [Z,List.append_assoc],after⟩⟩

#print axioms dot_loose_route_frames
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
