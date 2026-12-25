import LogicUnity.CrossRepo.DotRankD2OuterCloseRead

/-! Columns not used by the copied literal pair need not be
erased. A single macro can carry arbitrary extra named columns
and still perform exactly the same literal pair read. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

def AlignedColumn (L R:Row) (i j:ℕ):Prop :=
  ∃ k:ℕ,L[k]?=some i∧R[k]?=some j

theorem AlignedColumn.image {L R:Row} {i j:ℕ} {f:ℕ→ℕ}
    (a:AlignedColumn L R i j) (eq:L.map f=R):f i=j:=by
  obtain ⟨k,x,y⟩:=a
  rw [←eq,List.getElem?_map,x,Option.map_some,Option.some.injEq] at y
  exact y

theorem AlignedColumn.left_mem {L R:Row} {i j:ℕ} (a:AlignedColumn L R i j):i∈L:=by
  obtain ⟨k,x,_⟩:=a
  exact List.mem_of_getElem? x

theorem padded_pair_read {X:DotPairDonor dotLiteralPairClass} {o:Site} {V P:Pat}
    {b i a:ℕ} {L R:Row}
    (pr:DotPairPrior X o) (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=a)
    (len:L.length=R.length) (wide:2≤L.length)
    (bc:AlignedColumn L R X.base b) (ic:AlignedColumn L R X.root i)
    (v:Valid (P++[columns L R X.source [X.source+1] a])) (s:Stable P):
    Raw.case (P++[columns L R X.source [X.source+1] a])=.M ∧
      M (P++[columns L R X.source [X.source+1] a])=some (P++[Stages.pair b i a]) := by
  let r:=columns L R X.source [X.source+1] a
  let g:=CapMap r
  have donor:=dot_pair_per X V P (pr.real.real ctx) pre
  obtain ⟨V0,U,_,_,atU,srcPre⟩:=donor
  have lo:cutLo r=X.source:=columns_cutLo _ _ _ _ _ len
  have hi:cutHi r=X.source+1:=by
    rw [show r=columns L R X.source [X.source+1] a from rfl,
      columns_cutHi _ _ _ _ _ len (by intro e;rw [len,e] at wide; simp at wide)]
    rfl
  have old:X.tile=Stages.pair X.base X.root X.source:=X.mode
  have source3:3≤X.source:=by have :=X.cb;have :=X.bi;have :=X.ia;have :=X.site.ord.2.2;omega
  have fit:AdmittedBody r [X.tile]:=by
    intro z mz u mu
    obtain rfl:=List.mem_singleton.mp mz
    rw [old] at mu
    simp only [Stages.pair,List.mem_cons,List.mem_nil_iff,or_false] at mu
    rcases mu with rfl|rfl|rfl|rfl
    · refine ⟨by rw [hi];have :=X.bi;have :=X.ia;omega,.inr (.inl ?_)⟩
      simp [r,columns,bc.left_mem]
    · refine ⟨by rw [hi];have :=X.ia;omega,.inr (.inl ?_)⟩
      simp [r,columns,ic.left_mem]
    · exact ⟨by rw [hi];omega,.inr (.inr (by rw [lo]))⟩
    · exact ⟨by rw [hi],.inr (.inr (by rw [lo];omega))⟩
  have row:=rowAt_last v
  have img:L.map g=R:=columns_image _ _ _ _ _ len row.increasing
  have gb:g X.base=b:=bc.image img
  have gi:g X.root=i:=ic.image img
  have ga:g X.source=a:=by
    change CapMap r X.source=a
    rw [←lo,(table_tail row).1,pin]
  have tail:Tail X.source g:=lo ▸ (table_tail row).2
  have mapped:mapRow g X.tile=Stages.pair b i a:=by
    rw [old]
    simp [mapRow,Stages.pair,gb,gi,ga,tail.add]
  have cp:=actual_table_copy srcPre (lo.trans atU.symm) (by rw [hi];simp;omega) (by omega) fit v
  have p2:2≤P.length:=by have h:=srcPre.length_le; simp at h;omega
  have wr:7≤r.1.length:=by rw [columns_width _ _ _ _ _ len];simp;omega
  have ca:=cap_M_case p2 wr cp
  rw [show tr g [X.tile]=[mapRow g X.tile] from rfl,mapped] at cp
  refine ⟨ca,?_⟩
  rw [M_attach v s cp]
  change some (P++attach (plan P r) P.length [Stages.pair b i a])=_
  simp [attach,Stages.pair,suitable,faces,later_zero]

#print axioms padded_pair_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
