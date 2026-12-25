import LogicUnity.CrossRepo.DotRankRelativeMacroRoot

/-! A good tail follows every certified root, not only a native
packet of length L.length+1. The same rank induction consumes a
pair even when the root stays a wide even alias row. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit raiseAt grow_tail)

variable {K:DotMacroClass} {x y z:Loc} {i k n:ℕ} {T W:Pat} {f g:ℕ→ℕ}

def DotFlexGood (K:DotMacroClass) (x:Loc) (i k:ℕ) (W:Pat):Prop :=
  ∀ (y:Loc) (L:List ℕ) (f:ℕ→ℕ) (R:Pat),
    y.base=L.headD y.d.c → y.base<f i → Loc.Mor x y f → Tail k f →
    DotFlexRoot K (.up y.d) L (f i) R → f k=f i+R.length →
    RowsFit y.base (f i) (f k) (tr f W) ∧
    Allows (rooted L.length) (.up y.d) L (f i) (R++tr f W)

theorem DotFlexGood.map (q:DotFlexGood K x i k W) (m:Loc.Mor x y f) (t:Tail k f):
    DotFlexGood K y (f i) (f k) (tr f W) := by
  intro z L g R b lt a u r at'
  have h:=q z L (g∘f) R b lt (m.comp a) (t.comp u) r at'
  rwa [←tr_comp] at h

theorem DotFlexGood.here {L:List ℕ} {R:Pat}
    (q:DotFlexGood K x i k W) (b:x.base=L.headD x.d.c) (lt:x.base < i)
    (r:DotFlexRoot K (.up x.d) L i R) (at':k=i+R.length):
    RowsFit x.base i k W ∧ Allows (rooted L.length) (.up x.d) L i (R++W) := by
  have h:=q x L id R b lt (Loc.Mor.fixed x (fun _ _ => rfl)) ⟨le_rfl,by simp⟩ r at'
  simpa using h

theorem dot_flex_good_intro
    (h:∀ (y:Loc) (L:List ℕ) (f:ℕ→ℕ) (R:Pat),
      y.base=L.headD y.d.c → y.base<f i → Loc.Mor x y f → Tail k f →
      DotFlexRoot K (.up y.d) L (f i) R → f k=f i+R.length →
      RowsFit y.base (f i) (f k) (tr f W) ∧
      ∀ S:Pat,rooted L.length (.up y.d) L S → y.d.c+S.length=f i →
        AnchorSound (.up y.d) (S++(R++tr f W))) :
    DotFlexGood K x i k W := by
  intro y L f R b lt m t r at'
  refine ⟨(h y L f R b lt m t r at').1,by simp;have :=r.pos;omega,fun o g a u low lows S ad rs=>?_⟩
  cases o with
  | start=>exact False.elim a.prev
  | up e=>
    obtain ⟨le,cs⟩:=base_of_rooted rs
    let z:Loc:=⟨e,(L.map g).headD e.c,le⟩
    have hb:g y.base=z.base:=by rw [b];exact (headD_relocate a L).symm
    have mz:Loc.Mor y z g:=by
      refine ⟨a.prev,a.h,a.b,hb,fun c=>⟨a.c,?_⟩⟩
      rcases cs with c'|c'
      · exact c'
      · rw [List.map_eq_nil_iff] at c';subst c';exact absurd b.le (not_le.mpr c)
    have ltz:z.base < g (f i):=by
      change (L.map g).headD e.c<_
      cases L with
      | nil=>exact low
      | cons p L=>exact lows p (by simp)
    have tk:Tail (f k) g:=u.after (by omega)
    have rg:=r.map a u
    have at'' : (g∘f) k=(g∘f) i+(tr g R).length:=by
      rw [tr_len];simp only [Function.comp_apply,at'];exact u.add _
    have res:=(h z (L.map g) (g∘f) (tr g R) rfl ltz (m.comp mz) (t.comp tk) rg at'').2 S
      (by rw [List.length_map];exact rs) ad
    rw [tr_add,tr_comp]
    exact res

theorem dot_flex_good_nil (K:DotMacroClass) (x:Loc) (i k:ℕ):DotFlexGood K x i k []:=by
  intro y L f R _ _ _ _ r _
  rw [show tr f ([]:Pat)=[] by rfl,List.append_nil]
  exact ⟨fun _ h=>(List.not_mem_nil h).elim,r.allows⟩

/-- The actual pair-growth induction, uniform across native and
all finite-depth macro roots. -/
theorem dot_flex_good_pair (q:DotFlexGood K x i k W) (a:k+W.length=n):
    DotFlexGood K x i k (W++[Stages.pair x.base i n]) := by
  apply dot_flex_good_intro
  intro y L f R b lt m t r at'
  obtain ⟨ft,al⟩:=q y L f R b lt m t r at'
  have fn:f n=f k+(tr f W).length:=by rw [←a,t.add,tr_len]
  have tn:Tail n f:=t.after (by omega)
  have pm:tr f [Stages.pair x.base i n]=[Stages.pair y.base (f i) (f n)]:=by
    simp [tr,Stages.pair,mapRow,m.base,tn.add]
  rw [tr_add,pm]
  refine ⟨ft.append ?_,fun S rs ad=>?_⟩
  · intro row hr
    obtain rfl:=List.mem_singleton.mp hr
    exact ⟨by simp [Stages.pair];omega,by simp [Stages.pair,suitable]⟩
  set b' := y.base
  set i' := f i
  set n' := f n
  set W' := tr f W
  have o:=y.ord
  have le:=y.le
  have rich:=((rooted_usable _).rich ((rooted_usable _).close al ad rs))
  have hs:=rich.get
  have low:∀ v ∈ L, v < i':=by
    intro v hv
    have ord:=(rooted_order rs).2.1
    cases L with
    | nil=>simp at hv
    | cons p L=>
      rw [List.headD_cons] at b
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · have :=(List.pairwise_cons.mp ord).1 v h;omega
  rw [show S++(R++(W'++[Stages.pair b' i' n']))=S++(R++W')++[Stages.pair b' i' n'] by simp only [List.append_assoc]]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro row hr
    rcases List.mem_append.mp hr with old|new
    · exact hs.safe _ old
    obtain rfl:=List.mem_singleton.mp new
    change (∀ v∈(Stages.pair b' i' n').1,v≤y.d.h∨y.d.b≤v)∧_
    simp [Stages.pair,suitable];omega
  · intro row hr su
    rcases List.mem_append.mp hr with old|new
    · exact hs.high _ old su
    obtain rfl:=List.mem_singleton.mp new
    simp [Stages.pair,suitable] at su
  apply ready_step
  intro V _ loc valid stable
  change V.length+1=y.d.c at loc
  have re:V++(S++(R++W')++[Stages.pair b' i' n'])=
      (V++S)++R++W'++[Stages.pair b' i' n']:=by simp only [List.append_assoc]
  rw [re] at valid stable ⊢
  have st:Stable ((V++S)++R++W'):=stable_prefix valid stable (List.prefix_append ..)
  have ft':RowsFit b' i' (i'+R.length) W':=by rw [←at'];exact ft
  obtain ⟨Q,e,qr,mv,ca,ma⟩:=dot_flex_grow r rs (by rw [←b];exact lt)
    (H:=V++S) (W:=W') (a:=n') (by rw [List.length_append];omega)
    (by omega) (by omega) (by rwa [←b]) (by rwa [←b]) st
  rw [←b] at mv ca ma
  let z:Loc:=⟨y.d,i',by omega⟩
  have me:Loc.Mor y z e:=by
    have fx:=mv.fixed
    refine ⟨prior_fix _ fun u h=>fx u (by omega),fx _ (by omega),fx _ (by omega),mv.base,fun c=>⟨fx _ c,by change y.d.c < i';omega⟩⟩
  have te:Tail (f k) e:=by rw [at'];exact mv.tail
  have nx:Allows (rooted (L.length+1)) (.up y.d) (i'::L) n' (Q++tr e W'):=by
    have qq:=q z (i'::L) (e∘f) Q rfl (by change i' < e i';rw [mv.root];have :=r.pos;omega)
      (m.comp me) (t.comp te) (by change DotFlexRoot K (.up y.d) (i'::L) (e i') Q;rw [mv.root];exact qr)
      (by change e (f k)=e i'+_;rw [at',mv.root,mv.after])
    rw [←tr_comp] at qq
    have aa:=qq.2
    change Allows (rooted (L.length+1)) (.up y.d) (i'::L) (e i') (Q++tr e W') at aa
    rwa [mv.root] at aa
  have before:rooted (L.length+1) (.up y.d) (i'::L) (S++(R++W')):=
    ⟨by change y.d.c < i';omega,low,S,_,rfl,ad,rs,al,r.head.append _⟩
  have after:=((rooted_usable _).rich ((rooted_usable _).close nx
      (by rw [List.length_append,List.length_append];change y.d.c+_=n';omega) before))
  refine ⟨_,⟨fun _=>.single ⟨0,by rw [rawStep,ca];exact ma⟩,
    by rw [forall_const];exact transRank ca ma⟩,fun _=>?_⟩
  exact ⟨S++(R++W')++(Q++tr e W'),by simp only [List.append_assoc],after⟩

#print axioms DotFlexGood.map
#print axioms dot_flex_good_intro
#print axioms dot_flex_good_pair
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
