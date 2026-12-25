import LogicUnity.CrossRepo.DotRankMovingHeaderLooseAliasWorld
import LogicUnity.CrossRepo.DotRankMovingHeaderLooseDirectClass

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

variable {K:DotMacroClass} {X:DotAliasDonor K} {o:Site} {C:List ℕ} {p:ℕ} {S:Pat}

def dotLooseAliasMacro (X:DotAliasDonor K) (o:Site) (C:List ℕ) (p:ℕ) : Row×ℕ :=
  columns (columnNames X.mark.site X.older)
    ((stageNames o C).take (X.older.length+2)++[C.headD o.c])
    X.source [X.stop] p

def DotLooseAliasMode (K:DotMacroClass) (o:Site) (C:List ℕ) (p:ℕ) (r:Row×ℕ) : Prop :=
  ∃ X:DotAliasDonor K,DotLooseAliasPrior X o ∧ X.older.length ≤ C.length ∧ r=dotLooseAliasMacro X o C p

theorem dot_loose_alias_rebase {l o:Site} {L C:List ℕ} {i:ℕ} {f:ℕ → ℕ} {r:Row×ℕ}
    (q:DotLooseAliasMode K l L i r) (a:Prior l o f) (t:Tail i f)
    (sz:L.length ≤ C.length)
    (names:(stageNames l L).map f=(stageNames o C).take (L.length+2))
    (base:f (L.headD l.c)=C.headD o.c) :
    DotLooseAliasMode K o C (f i) (mapRow f r) := by
  obtain ⟨X,pr,k,rfl⟩:=q
  obtain ⟨Y,m,pr'⟩:=pr.rebase a
  have s:Y.older.length ≤ C.length:=by rw [←m.older,List.length_map];omega
  refine ⟨Y,pr',s,?_⟩
  have e:((stageNames l L).take (X.older.length+2)).map f =
      (stageNames o C).take (Y.older.length+2) := by
    rw [List.map_take,names,List.take_take,←m.older,List.length_map]
    congr 1;omega
  unfold dotLooseAliasMacro
  have col:=List.singleton_inj.mp
    (columns_translate f (columnNames X.mark.site X.older)
      ((stageNames l L).take (X.older.length+2)++[L.headD l.c])
      [X.stop] X.source i t)
  rw [columnNames_move m.stack.site,m.older,m.src,List.map_append,e,List.map_singleton,base] at col
  simp only [List.map_cons,List.map_nil,m.dst] at col
  exact col

private theorem alias_column_len (sz:X.older.length ≤ C.length) :
    (columnNames X.mark.site X.older).length=
      ((stageNames o C).take (X.older.length+2)++[C.headD o.c]).length := by
  simp [columnNames,List.length_take,stageNames_len,Nat.min_eq_left (by omega:X.older.length+2 ≤ C.length+2)]

private theorem alias_even (sz:X.older.length ≤ C.length) : suitable (dotLooseAliasMacro X o C p).1=false :=
  columns_balanced_even _ _ _ _ _ (alias_column_len sz)

private theorem alias_head (X:DotAliasDonor K) (o:Site) (C:List ℕ) (p:ℕ) :
    RootHead (C.headD o.c) [dotLooseAliasMacro X o C p] := by
  let A:=columnNames X.mark.site X.older++[X.source]++[X.stop]++
    (stageNames o C).take (X.older.length+2)
  have eq:(dotLooseAliasMacro X o C p).1=A++[C.headD o.c,p,p+1]:=by
    simp [dotLooseAliasMacro,columns,A,List.append_assoc]
  refine ⟨_,[],rfl,by rw [eq];simp,?_⟩
  rw [eq,fromEnd,show (A++[C.headD o.c,p,p+1]).length-3=A.length by simp,
    List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

private theorem alias_support (pr:DotLooseAliasPrior X o) (w:rooted C.length o C S)
    (lt:C.headD o.c < p) :
    ∀ u∈(dotLooseAliasMacro X o C p).1,u ≤ p+1 ∧ (u < o.h ∨ u∈columnNames o C ∨ p ≤ u) := by
  intro u mu
  have front:=pr.front
  change X.mark.aims.headD X.mark.site.c < o.h at front
  have oldBase:=X.mark.base_bound
  have oldOrd:=X.mark.site.ord
  have oo:=o.ord
  have base:o.c ≤ C.headD o.c:=by
    cases C with
    | nil=>rfl
    | cons a C=>exact ((rooted_order w).2.2 _ (by simp)).le
  simp only [dotLooseAliasMacro,columns,columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at mu
  rcases mu with (((((rfl|rfl|rfl)|a)|rfl)|rfl)|(a|rfl))|(rfl|rfl)
  all_goals try have :=X.mark.mem_bound X.src_mem
  all_goals try have :=X.mark.mem_bound X.dst_mem
  all_goals first
    | (constructor <;> omega)
    | (have :=X.mark.mem_bound (X.older_mem a);constructor <;> omega)
    | (have mem:=List.mem_of_mem_take a;have less:=stageNames_low w _ mem
       refine ⟨by omega,.inr (.inl ?_)⟩;rw [dot_column_split];simp [mem])
    | (refine ⟨by omega,.inr (.inl ?_)⟩;rw [dot_column_split];simp)

private theorem alias_clear (pr:DotLooseAliasPrior X o) (w:rooted C.length o C S)
    (lt:C.headD o.c < p) (size:X.older.length ≤ C.length) :
    Clear (C.headD o.c) p [dotLooseAliasMacro X o C p] := by
  intro r mr
  obtain rfl:=List.mem_singleton.mp mr
  refine ⟨fun u hu=>?_,by rw [alias_even size];simp⟩
  obtain ⟨_,a|a|a⟩:=alias_support pr w lt u hu
  · have base:o.c ≤ C.headD o.c:=by
      cases C with
      | nil=>rfl
      | cons v C=>exact ((rooted_order w).2.2 _ (by simp)).le
    have :=o.ord
    omega
  · rw [dot_column_split] at a
    rcases List.mem_append.mp a with a|a
    · exact .inl (stageNames_low w _ a).le
    · obtain rfl:=List.mem_singleton.mp a
      exact .inl le_rfl
  · exact .inr a

private theorem alias_anchor_safe (pr:DotLooseAliasPrior X o) (w:rooted C.length o C S)
    (lt:C.headD o.c < p) (size:X.older.length ≤ C.length) :
    Clear o.h o.b [dotLooseAliasMacro X o C p] := by
  intro r mr
  obtain rfl:=List.mem_singleton.mp mr
  refine ⟨fun u hu=>?_,by rw [alias_even size];simp⟩
  obtain ⟨_,a|a|a⟩:=alias_support pr w lt u hu
  · exact .inl a.le
  · simp only [columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at a
    have oo:=o.ord
    rcases a with (rfl|rfl|rfl)|a
    all_goals first | omega | (have :=(rooted_order w).2.2 _ a;omega)
  · have oo:=o.ord
    have base:o.c ≤ C.headD o.c:=by
      cases C with
      | nil=>rfl
      | cons u C=>exact ((rooted_order w).2.2 _ (by simp)).le
    omega

/-- A whole arbitrary-depth alias layer: the saved row is even, so
its literal wide copy is silent on that row. Its previous class then
handles *all* omitted receiver marks through the rebase certificate.
This is a rank proof, not an assumption of a native-looking width. -/
theorem dot_loose_alias_sound (pr:DotLooseAliasPrior X o)
    (w:rooted C.length o C S) (size:X.older.length ≤ C.length) (ad:o.c+S.length=p) :
    AnchorSound o (S++[dotLooseAliasMacro X o C p]) := by
  have ci:o.c < p:=by have :=((rooted_usable _).rich w).pos;omega
  have lt:C.headD o.c < p:=by
    cases C with
    | nil=>exact ci
    | cons a C=>
      obtain ⟨_,_,A,D,eq,pin,_,q,_⟩:=w
      rw [eq,List.length_append] at ad
      have :=q.1
      simp;omega
  have hs:=((rooted_usable _).rich w).get
  refine ⟨hs.anchor.append _,fun r m=>(List.mem_append.mp m).elim (hs.safe r) (alias_anchor_safe pr w lt size r),?_,?_⟩
  · intro r m su
    rcases List.mem_append.mp m with old|new
    · exact hs.high _ old su
    · obtain rfl:=List.mem_singleton.mp new
      rw [alias_even size] at su;contradiction
  apply ready_step
  intro V ctx pin v s
  let Z:=V++S
  let r:=dotLooseAliasMacro X o C p
  have vv:Valid (Z++[r]):=by simpa only [Z,r,List.append_assoc] using v
  have ss:Stable (Z++[r]):=by simpa only [Z,r,List.append_assoc] using s
  have st:Stable Z:=stable_prefix vv ss (List.prefix_append ..)
  have donor:=dot_loose_alias_per X V Z (pr.real.real ctx) (List.prefix_append ..)
  obtain ⟨V0,U,_,_,atU,pref⟩:=donor
  let l:=X.mark.site
  let L:=X.older
  let A:=(stageNames o C).take (L.length+2)
  let b:=C.headD o.c
  let g:=CapMap r
  have layout:r=columns (columnNames l L) (A++[b]) X.source [X.stop] p:=rfl
  have len:=alias_column_len (X:=X) (o:=o) size
  have lo':cutLo r=X.source:=by rw [layout,columns_cutLo _ _ _ _ _ len]
  have hi':cutHi r=X.stop:=by
    rw [layout,columns_cutHi _ _ _ _ _ len (by simp)]
    rfl
  have hd':LogicUnity.Lanes.AstraA8.hd r=l.h:=by rw [layout,columns_head _ _ _ _ _ (by simp [columnNames])];rfl
  have p3:3 ≤ X.source:=by have :=X.mark.earlier _ X.src_mem;have :=X.mark.site.ord.2.2;omega
  have zn:2 ≤ Z.length:=by
    have zp:Z.length+1=p:=by simp only [Z,List.length_append];omega
    have :=o.ord.2.2;omega
  have wide:7 ≤ r.1.length:=by rw [layout,columns_width _ _ _ _ _ len];simp [columnNames];omega
  have row:=rowAt_last vv
  have img:(columnNames l L).map g=A++[b]:=by
    change (columnNames l L).map (CapMap r)=_
    rw [layout]
    exact columns_image _ _ _ _ _ len (layout ▸ row.increasing)
  rw [dot_column_split,List.map_append,List.map_singleton] at img
  have al:A.length=L.length+2:=by
    change ((stageNames o C).take (L.length+2)).length=L.length+2
    have ss:L.length≤C.length:=size
    rw [List.length_take,stageNames_len,Nat.min_eq_left (by omega)]
  obtain ⟨names,gb⟩:=List.append_inj img (by simp [stageNames_len,al])
  have base:g (L.headD l.c)=b:=List.singleton_inj.mp gb
  have keys:∀ u∈columnNames l L,u∈r.1:=by
    intro u hu
    rw [layout,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))
  have fit:AdmittedBody r [X.tile]:=by
    intro q mq u mu
    obtain rfl:=List.mem_singleton.mp mq
    obtain ⟨bound,a|a|a⟩:=X.support _ mu
    · exact ⟨by rwa [hi'],.inl (hd'.symm ▸ a)⟩
    · exact ⟨by rwa [hi'],.inr (.inl (keys _ a))⟩
    · exact ⟨by rwa [hi'],.inr (.inr (lo'.symm ▸ a))⟩
  have cp:=actual_table_copy pref (lo'.trans atU.symm) (by rw [hi'];have :=X.length;simp only [List.length_singleton];omega) (by omega) fit vv
  have ca:=cap_M_case zn wide cp
  have su:suitable (mapRow g X.tile).1=false:=by simpa [mapRow,suitable] using K.even X.mode
  have ma:M (Z++[r])=some (Z++[mapRow g X.tile]):=by
    rw [M_attach vv st cp]
    change some (Z++attach (plan Z r) Z.length [mapRow g X.tile])=_
    simp [attach,su,faces,later_zero]
  have prior:Prior l o g:=pr.substitute g (fun u hu=>by change CapMap r u=u;rw [CapMap,if_pos (hd'.symm ▸ hu)])
  have tg:=table_tail row
  have gp:g X.source=p:=by rw [←lo'];exact tg.1.trans (by simp only [Z,List.length_append];omega)
  have mode:=K.rebase X.mode prior (lo' ▸ tg.2) size names base
  rw [gp] at mode
  have after:=((rooted_usable _).rich ((rooted_usable _).close (K.allows mode) ad w))
  refine ⟨fun _=>Z++[mapRow g X.tile],?_,fun _=>?_⟩
  · refine ⟨fun _=>.single ⟨0,?_⟩,?_⟩
    · rw [←List.append_assoc,rawStep,ca];exact ma
    · rw [←List.append_assoc,forall_const];exact transRank ca ma
  · exact ⟨_,List.append_assoc ..,after⟩

def dotLooseAliasClass (K:DotMacroClass) : DotMacroClass where
  mode := DotLooseAliasMode K
  rebase := dot_loose_alias_rebase
  allows := by
    intro l L i r q
    refine ⟨by simp,fun o f a t _ _ S ad w=>?_⟩
    have names:(stageNames l L).map f=(stageNames o (L.map f)).take (L.length+2):=by
      rw [stageNames_map a,List.take_of_length_le (by rw [stageNames_len,List.length_map])]
    have q':=dot_loose_alias_rebase q a.prev t (by simp) names (headD_relocate a L).symm
    obtain ⟨X,pr,sz,e⟩:=q'
    rw [show tr f [r]=[mapRow f r] by rfl,e]
    have w':rooted (L.map f).length o (L.map f) S:=by simpa only [List.length_map] using w
    exact dot_loose_alias_sound pr w' sz ad
  head := by
    intro l L i r q
    obtain ⟨X,pr,sz,rfl⟩:=q
    exact alias_head ..
  clear := by
    intro l L i r S q w lt
    obtain ⟨X,pr,sz,rfl⟩:=q
    exact alias_clear pr w lt sz
  support := by
    intro l L i r S q w lt u mu
    obtain ⟨X,pr,sz,rfl⟩:=q
    exact alias_support pr w lt u mu
  even := by
    intro l L i r q
    obtain ⟨X,pr,sz,rfl⟩:=q
    exact alias_even sz

/-- Arbitrarily deep native macro chains, not a list of fixed
depth cases. All interfaces are proved at once by iteration. -/
def dotLooseMacroTower : ℕ → DotMacroClass
  | 0=>dotLooseDirectClass
  | n+1=>dotLooseAliasClass (dotLooseMacroTower n)

def DotLooseAnyMacroMode (l:Site) (L:List ℕ) (i:ℕ) (r:Row×ℕ) : Prop :=
  ∃ n,(dotLooseMacroTower n).mode l L i r

def dotLooseAnyMacroClass : DotMacroClass where
  mode := DotLooseAnyMacroMode
  rebase := by
    rintro l o L C i f r ⟨n,m⟩ pr tail size names base
    exact ⟨n,(dotLooseMacroTower n).rebase m pr tail size names base⟩
  allows := by rintro l L i r ⟨n,m⟩;exact (dotLooseMacroTower n).allows m
  head := by rintro l L i r ⟨n,m⟩;exact (dotLooseMacroTower n).head m
  clear := by rintro l L i r S ⟨n,m⟩ w lt;exact (dotLooseMacroTower n).clear m w lt
  support := by rintro l L i r S ⟨n,m⟩ w lt;exact (dotLooseMacroTower n).support m w lt
  even := by rintro l L i r ⟨n,m⟩;exact (dotLooseMacroTower n).even m

#print axioms dot_loose_alias_rebase
#print axioms dot_loose_alias_sound
#print axioms dotLooseAliasClass
#print axioms dotLooseAnyMacroClass
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
