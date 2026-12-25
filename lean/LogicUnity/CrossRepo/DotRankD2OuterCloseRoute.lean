import LogicUnity.CrossRepo.DotRankMovingHeaderRouteNative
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

theorem dot_close_alias_route {V P:Pat} {C:Row} {z:ℕ}
    (pr:DotClosePrior X o) (cb:o.c≤b) (bi:b < i) (ia:i < a)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=a+1)
    (route:PredRoute P a C z) (stp : z ≤ i)
    (v:Valid (P++[dotCloseAlias X o b i a])) (s:Stable P):
    Raw.case (P++[dotCloseAlias X o b i a])=.M ∧
      let T:=C.takeWhile (fun u=>decide (i < u))
      M (P++[dotCloseAlias X o b i a])=some
        (P++Stages.block ([b,i]++T.insertionSort (·≤·)) a (a+1) T.length 0) := by
  dsimp only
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
  let N:Row:=[X.base,X.root]
  have shape:Stages.block N X.pairAt X.source 0 0++[]= [X.tile]:=by
    rfl
  have old:U++(Stages.block N X.pairAt X.source 0 0++[])<+:P:=by rwa [shape]
  have low:∀ u∈N,u < X.pairAt:=by
    intro u mu
    simp [N] at mu
    rcases mu with rfl|rfl <;> have :=X.bi <;> have :=X.ia <;> omega
  have atHi:cutHi r=X.source+(Stages.block N X.pairAt X.source 0 0++[]).length:=by
    rw [shape,hi]
    unfold DotCloseDonor.stop DotCloseDonor.source
    rfl
  have atHead:r.1.headD 0≤X.pairAt:=by
    change X.site.h≤X.pairAt
    have :=X.site.ord;have :=X.cb;have :=X.bi;have :=X.ia;omega
  have route':PredRoute P (g X.pairAt) C z:=by rw [img.2.2.2.2];exact route
  have z':z ≤ g (N.getD (0+1) 0):=by change z≤g X.root;rw [img.2.2.2.1];exact stp
  have mm:=wide_native_route atU (show N.length=0+2 from rfl) low
    (by simp [DotCloseDonor.source]) old lo atHi source3 atHead
    (by rw [shape];exact fit) (by simp [RoadRank.LinkFrame.RowsFit]) v s route' z'
  change M (P++[r])=some (P++(Stages.block (N.map g++(C.takeWhile (fun u=>decide (g (N.getD (0+1) 0) < u))).insertionSort (·≤·))
    (g X.pairAt) (g X.source) (0+(C.takeWhile (fun u=>decide (g (N.getD (0+1) 0) < u))).length) 0++_)) at mm
  have ni:N.getD (0+1) 0=X.root:=rfl
  have nm:N.map g=[b,i]:=by simp [N,img.2.2.1,img.2.2.2.1]
  rw [ni,nm,img.2.2.2.1,img.2.2.2.2,gs] at mm
  refine ⟨ca,?_⟩
  simpa [tr] using mm

#print axioms dot_close_alias_route
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
