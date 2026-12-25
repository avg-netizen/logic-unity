import LogicUnity.CrossRepo.DotRankMovingHeaderPairClass

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

variable {K:DotPairClass} {X:DotPairDonor K} {l o:Site} {b i a:ℕ} {r:Row×ℕ}

def dotPairAlias (X:DotPairDonor K) (o:Site) (b i a:ℕ) : Row×ℕ :=
  columns [X.site.h,X.site.b,X.base,X.root] [o.h,o.b,b,i] X.source [X.source+1] a

def DotPairAliasMode (K:DotPairClass) (o:Site) (b i a:ℕ) (r:Row×ℕ) : Prop :=
  ∃ X:DotPairDonor K,DotPairPrior X o ∧ r=dotPairAlias X o b i a

theorem dot_pair_alias_rebase {f:ℕ → ℕ}
    (q:DotPairAliasMode K l b i a r) (pr:Prior l o f)
    (fh:f l.h=o.h) (fb:f l.b=o.b) (t:Tail a f) :
    DotPairAliasMode K o (f b) (f i) (f a) (mapRow f r) := by
  obtain ⟨X,old,rfl⟩:=q
  obtain ⟨Y,m,new⟩:=old.rebase pr
  refine ⟨Y,new,?_⟩
  have e:=List.singleton_inj.mp (columns_translate f
    [X.site.h,X.site.b,X.base,X.root] [l.h,l.b,b,i] [X.source+1] X.source a t)
  simp only [List.map_cons,List.map_nil,m.site.h,m.site.b,m.base,m.root,m.source,m.next,fh,fb] at e
  exact e

private theorem pair_alias_even (X:DotPairDonor K) (o:Site) (b i a:ℕ) :
    suitable (dotPairAlias X o b i a).1=false:=by
  exact columns_balanced_even _ _ _ _ _ (by simp)

private theorem pair_alias_support (pr:DotPairPrior X o) (cb:o.c ≤ b) (bi:b < i) (ia:i < a) :
    ∀ u∈(dotPairAlias X o b i a).1,u ≤ a+1 ∧ (u < o.h ∨ u=o.h ∨ u=o.b ∨ u=b ∨ u=i ∨ a ≤ u) := by
  intro u m
  have front:=pr.front
  change X.source+1 < o.h at front
  have :=X.cb
  have :=X.bi
  have :=X.ia
  have oo:=o.ord
  have old:=X.site.ord
  simp only [dotPairAlias,columns,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with (((((rfl|rfl|rfl|rfl)|rfl)|rfl)|(rfl|rfl|rfl|rfl))|(rfl|rfl)) <;>
    constructor <;> omega

/-- One actual alias layer reads an even saved pair frame with the
four distinguished recipient roles. The old class recursively
discharges the result in the very same receiving prefix. -/
theorem dot_pair_alias_read {V P:Pat}
    (pr:DotPairPrior X o) (cb:o.c ≤ b) (bi:b < i) (ia:i < a)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=a)
    (v:Valid (P++[dotPairAlias X o b i a])) (s:Stable (P++[dotPairAlias X o b i a])) :
    Branch (P++[dotPairAlias X o b i a]) (fun _=>P++[Stages.pair b i a]) := by
  let r:=dotPairAlias X o b i a
  let g:=CapMap r
  have donor:=dot_pair_per X V P (pr.real.real ctx) pre
  obtain ⟨V0,U,_,_,atU,srcPre⟩:=donor
  have lo:cutLo r=X.source:=by rfl
  have hi:cutHi r=X.source+1:=by rfl
  have hdEq:LogicUnity.Lanes.AstraA8.hd r=X.site.h:=by rfl
  have source3:3 ≤ X.source:=by have :=X.cb;have :=X.bi;have :=X.ia;have :=X.site.ord.2.2;omega
  have fit:AdmittedBody r [X.tile]:=by
    intro z mz u mu
    obtain rfl:=List.mem_singleton.mp mz
    obtain ⟨bound,m|m|m|m|m|m⟩:=K.support X.mode X.cb X.bi X.ia u mu
    · exact ⟨by rwa [hi],.inl (hdEq.symm ▸ m)⟩
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,dotPairAlias,columns]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,dotPairAlias,columns]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,dotPairAlias,columns]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,dotPairAlias,columns]
    · exact ⟨by rwa [hi],.inr (.inr (lo.symm ▸ m))⟩
  have row:=rowAt_last v
  have img:[X.site.h,X.site.b,X.base,X.root].map g=[o.h,o.b,b,i]:=
    columns_image _ _ _ _ _ (by simp) row.increasing
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at img
  have ga:g X.source=a:=by
    change CapMap r X.source=a
    rw [←lo,(table_tail row).1,pin]
  have prev:Stable P:=stable_prefix v s (List.prefix_append ..)
  have cp:=actual_table_copy srcPre (lo.trans atU.symm) (by rw [hi];simp;omega) (by omega) fit v
  have p2:2 ≤ P.length:=by have :=o.ord.2.2;omega
  have wide:7 ≤ r.1.length:=by simp [r,dotPairAlias,columns] <;> omega
  have ca:=cap_M_case p2 wide cp
  have su:suitable (mapRow g X.tile).1=false:=by simpa [mapRow,suitable] using K.even X.mode
  have ma:M (P++[r])=some (P++[mapRow g X.tile]):=by
    rw [M_attach v prev cp]
    change some (P++attach (plan P r) P.length [mapRow g X.tile])=_
    simp [attach,su,faces,later_zero]
  have prior:Prior X.site o g:=pr.substitute g (fun u hu=>by change CapMap r u=u;rw [CapMap,if_pos (hdEq.symm ▸ hu)])
  have mode:=K.rebase X.mode prior img.1 img.2.1 (lo ▸ (table_tail row).2)
  rw [img.2.2.1,img.2.2.2,ga] at mode
  have call:RawCallOrder.StepR rawStep (P++[mapRow g X.tile]) (P++[r]):=
    ⟨0,by rw [rawStep,ca];exact ma⟩
  have vv:=M_valid v ma
  have ss:=raw_stable v s call
  rcases K.read mode cb bi ia ctx pre pin vv ss with equal|br
  · rw [equal] at ma
    exact ⟨fun _=>.single ⟨0,by rw [rawStep,ca];exact ma⟩,
      by rw [forall_const];exact transRank ca ma⟩
  · exact ⟨fun m=>(br.call m).trans (.single call),(transRank ca ma).trans br.iff_rank⟩

def dotPairAliasClass (K:DotPairClass) : DotPairClass where
  mode := DotPairAliasMode K
  rebase := dot_pair_alias_rebase
  support := by
    intro l b i a r q cb bi ia u mu
    obtain ⟨X,pr,rfl⟩:=q
    exact pair_alias_support pr cb bi ia u mu
  even := by
    intro l b i a r q
    obtain ⟨X,pr,rfl⟩:=q
    exact pair_alias_even X l b i a
  read := by
    intro l b i a r V P q cb bi ia ctx pre pin v s
    obtain ⟨X,pr,rfl⟩:=q
    exact .inr (dot_pair_alias_read pr cb bi ia ctx pre pin v s)

def dotPairTower : ℕ → DotPairClass
  | 0=>dotLiteralPairClass
  | n+1=>dotPairAliasClass (dotPairTower n)

def DotAnyPairMode (l:Site) (b i a:ℕ) (r:Row×ℕ) : Prop :=
  ∃ n,(dotPairTower n).mode l b i a r

def dotAnyPairClass : DotPairClass where
  mode := DotAnyPairMode
  rebase := by
    rintro l o b i a f r ⟨n,q⟩ pr fh fb t
    exact ⟨n,(dotPairTower n).rebase q pr fh fb t⟩
  support := by
    rintro l b i a r ⟨n,q⟩ cb bi ia u mu
    exact (dotPairTower n).support q cb bi ia u mu
  even := by rintro l b i a r ⟨n,q⟩;exact (dotPairTower n).even q
  read := by
    rintro l b i a r V P ⟨n,q⟩ cb bi ia ctx pre pin v s
    exact (dotPairTower n).read q cb bi ia ctx pre pin v s

#print axioms dot_pair_alias_rebase
#print axioms dot_pair_alias_read
#print axioms dotAnyPairClass
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
