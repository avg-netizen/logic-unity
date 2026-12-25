import LogicUnity.CrossRepo.DotRankD2OuterCloseWorld

/-! A wide macro reading a literal odd close2 is a genuine
single-row raw call when the receiver has its earlier pair edge.
The copied odd row is not erroneously treated as an even alias. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open DotRankWidthFiveReplay (close2)
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

variable {X:DotCloseDonor} {o:Site} {b i a:ℕ}

theorem dot_close_alias_read {V P:Pat}
    (pr:DotClosePrior X o) (cb:o.c≤b) (bi:b < i) (ia:i < a)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=a+1)
    (edge:predecessor P a=i)
    (v:Valid (P++[dotCloseAlias X o b i a])) (s:Stable P):
    Raw.case (P++[dotCloseAlias X o b i a])=.M ∧
      M (P++[dotCloseAlias X o b i a])=some (P++[close2 b i a]) := by
  let r:=dotCloseAlias X o b i a
  let g:=CapMap r
  have donor:=dot_close_per X V P (pr.real.real ctx) pre
  obtain ⟨V0,U,_,_,atU,srcPre⟩:=donor
  have lo:cutLo r=X.source:=rfl
  have hi:cutHi r=X.stop:=rfl
  have hdEq:LogicUnity.Lanes.AstraA8.hd r=X.site.h:=rfl
  have source3:3≤X.source:=by unfold DotCloseDonor.source;have :=X.cb;have :=X.bi;have :=X.ia;have :=X.site.ord.2.2;omega
  have fit:AdmittedBody r [X.tile]:=by
    intro z mz u mu
    obtain rfl:=List.mem_singleton.mp mz
    simp only [DotCloseDonor.tile,close2,List.mem_cons,List.mem_nil_iff,or_false] at mu
    rcases mu with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by rw [hi];unfold DotCloseDonor.stop;have :=X.bi;have :=X.ia;omega,
        .inr (.inl (by simp [r,dotCloseAlias,columns]))⟩
    · exact ⟨by rw [hi];unfold DotCloseDonor.stop;have :=X.ia;omega,
        .inr (.inl (by simp [r,dotCloseAlias,columns]))⟩
    · exact ⟨by rw [hi];unfold DotCloseDonor.stop;omega,
        .inr (.inl (by simp [r,dotCloseAlias,columns]))⟩
    · exact ⟨by rw [hi];unfold DotCloseDonor.stop;omega,
        .inr (.inr (by rw [lo];simp [DotCloseDonor.source]))⟩
    · exact ⟨by rw [hi];unfold DotCloseDonor.stop;omega,
        .inr (.inr (by rw [lo];simp [DotCloseDonor.source]))⟩
  have row:=rowAt_last v
  have img:[X.site.h,X.site.b,X.base,X.root,X.pairAt].map g=[o.h,o.b,b,i,a]:=
    columns_image _ _ _ _ _ (by simp) row.increasing
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at img
  have gs:g X.source=a+1:=by
    change CapMap r X.source=a+1
    rw [←lo,(table_tail row).1,pin]
  have gt:g X.stop=a+2:=by
    have t:Tail X.source g:=lo ▸ (table_tail row).2
    have e:=t.add 1
    change g (X.source+1)=g X.source+1 at e
    rw [gs] at e
    have eq:X.source+1=X.stop:=by unfold DotCloseDonor.source DotCloseDonor.stop;omega
    rwa [eq] at e
  have mapped:mapRow g X.tile=close2 b i a:=by
    unfold DotCloseDonor.tile close2
    change mapRow g ([X.base,X.root,X.pairAt,X.pairAt+1,X.pairAt+2],2)=_
    have ea:=img.2.2.2.2
    -- Separate each named coordinate; source and stop are the two affine entries.
    simp only [mapRow,List.map_cons,List.map_nil,Prod.mk.injEq, List.cons.injEq,and_true]
    exact ⟨img.2.2.1,img.2.2.2.1,ea,gs,gt⟩
  have cp:=actual_table_copy srcPre (lo.trans atU.symm)
    (by rw [hi];simp [DotCloseDonor.source,DotCloseDonor.stop] at atU ⊢;omega)
    (by omega) fit v
  have p2:2≤P.length:=by have :=o.ord.2.2;omega
  have wide:7≤r.1.length:=by simp [r,dotCloseAlias,columns]
  have ca:=cap_M_case p2 wide cp
  rw [show tr g [X.tile]=[mapRow g X.tile] from rfl,mapped] at cp
  have vp:Valid P:=by
    simpa only [List.dropLast_concat] using v.dropLast (by simp;omega)
  have ins:inserted P i a=[]:=by
    have al:a ≤ P.length:=by omega
    have e:predecessor P a ≤ i:=edge.le
    have t:Triv P (close2 b i a):=(triv_iff_predecessor vp
      (r:=close2 b i a) ia al).2 e
    exact t
  have quiet:plan P r P.length (close2 b i a)=[]:=by
    unfold plan
    change (if _ then inserted P (gapLo (close2 b i a)) (gapHi (close2 b i a)) else [])=[]
    change (if _ then inserted P i a else [])=[]
    rw [ins]
    split <;> rfl
  refine ⟨ca,?_⟩
  rw [M_attach v s cp]
  change some (P++attach (plan P r) P.length [close2 b i a])=_
  have su:suitable (close2 b i a).1=true:=by simp [close2,suitable]
  simp [attach,su,quiet,faces]

#print axioms dot_close_alias_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
