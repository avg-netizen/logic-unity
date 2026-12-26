import LogicUnity.CrossRepo.DotRankD2VirtualCutWorld

/-! Replay an older rooted interval ending at an unrooted cut.
This is the exact native column proof: the terminal cut's row
is not read, and no fake rooted action at that address is used. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open private cap_M_case interval_unique from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay
open private keep_edge from LogicUnity.Lanes.AstraA7.OrbitColumnReplay

variable {l o:Site} {V S U K:Pat} {B C J:List ℕ} {i j p:ℕ}

theorem terminal_column_replay
    (w:rooted (B.length+1) l (i::B) S) (endAt:l.c+S.length=j)
    (recv:rooted C.length o C K) (pre:V++S<+:U++K)
    (oldPin:V.length+1=l.c) (newPin:U.length+1=o.c)
    (size:B.length=C.length) (upper:j=J.headD o.h)
    (t:Row×ℕ) (layout:t=columns (columnNames l B) (columnNames o C) i J p)
    (v:Valid (U++K++[t])) (s:Stable (U++K))
    (prior:∀ g:ℕ→ℕ,(∀ u,u<l.h→g u=u)→Prior l o g):
    ∃ D,spanRows (U++K) t=D ∧ Branch (U++K++[t]) (fun _=>U++K++tr (CapMap t) D) ∧
      rooted (B.length+1) o (CapMap t i::C) (K++tr (CapMap t) D) := by
  let Z:=U++K
  have ln:(columnNames l B).length=(columnNames o C).length:=by simp [columnNames,size]
  have img:(columnNames l B).map (CapMap t)=columnNames o C:=by
    rw [layout]
    exact columns_image _ _ _ _ _ ln (layout ▸ (rowAt_last v).increasing)
  obtain ⟨fh,fb,fc,ff⟩:=columnNames_image img
  have hdEq:hd t=l.h:=by rw [layout,columns_head _ _ _ _ _ (by simp [columnNames])];rfl
  have lo:cutLo t=i:=by rw [layout,columns_cutLo _ _ _ _ _ ln]
  have hi:cutHi t=j:=by
    rw [layout,columns_cutHi _ _ _ _ _ ln (by simp [columnNames]),upper]
    rfl
  have wide:7≤t.1.length:=by
    rw [layout,columns_width _ _ _ _ _ ln]
    simp [columnNames];omega
  have names:∀ u∈columnNames l B,u∈t.1:=by
    intro u m
    rw [layout,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  have Eold:=rooted_edges w oldPin pre
  have e:Edges Z l.c B:=Eold.2
  have er:Edges Z o.c C:=rooted_edges recv newPin (List.prefix_refl _)
  have new:Edges Z o.c (B.map (CapMap t)):=ff.symm ▸ er
  have oldRich:=((rooted_usable _).rich w)
  have oldA:predecessor Z l.c=l.b:=
    keep_edge pre (by have := l.ord.2.2;omega)
      (by have :=oldRich.pos;simp only [List.length_append];omega)
      (oldRich.get.anchor.predecessor oldPin)
  have newA:predecessor Z o.c=o.b:=((rooted_usable _).rich recv).get.anchor.predecessor newPin
  have keys:∀ u∈l.h::l.b::l.c::B,u∈t.1:=by
    intro u hu
    apply names
    simp only [columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at hu ⊢
    tauto
  have cert:=rooted_order w
  have late:l.c< i:=cert.2.2 _ (by simp)
  have away:∀ a∈B,a< i:=(List.pairwise_cons.mp cert.2.1).1
  obtain ⟨A,D,eq,ai,ij,portable,high,replay⟩:=terminal_interval_world_replay w endAt
  have ijlt:i<j:=by
    obtain ⟨_,_,A0,D0,e0,ad0,_,act,_⟩:=w
    have pos:=act.1
    rw [e0,List.length_append] at endAt
    omega
  have small (u:ℕ) (m:u∈l.h::l.b::l.c::B):Admitted t u:=by
    refine ⟨?_,.inr (.inl (keys _ m))⟩
    rw [hi]
    have lr:=l.ord
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · omega
    · omega
    · omega
    · have :=away _ m;omega
  have stops:NamedStops t Z (l.c::B):=
    named_of_rooted_edges fc fb oldA newA e new (small _ (by simp))
      (fun y h=>small _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have across:Across l o (CapMap t):=
    ⟨prior _ (fun _ h=>by rw [CapMap,if_pos (hdEq.symm ▸ h)]),fh,fb,fc⟩
  have seed:rooted B.length o (B.map (CapMap t)) K:=by rw [ff,size];exact recv
  let P:=V++A
  have fit:P.length+1=i:=by simp only [P,List.length_append];omega
  have pref:P++D<+:Z:=by
    change V++A++D<+:Z
    rw [List.append_assoc,←eq]
    exact pre
  have atLo:cutLo t=P.length+1:=lo.trans fit.symm
  have atHi:cutHi t=P.length+D.length+1:=by omega
  have sp:=interval_unique pref atLo atHi
  have contains:=pref.trans (List.prefix_append Z [t])
  have vv:Valid (P++D):=v.prefix (List.prefix_of_prefix_length_le v.starts contains
    (by simp only [List.length_append,show base.length=2 from rfl];have :=l.ord.2.2;omega)) contains
  have ks:AdmittedBody t D:=by
    intro r hr a ar
    have bound:=valid_suffix_bounds vv rfl fit r hr a ar
    refine ⟨by omega,?_⟩
    rcases portable r hr a ar with q|rfl|rfl|rfl|q|q
    · exact .inl (hdEq ▸ q)
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp [q])))
    · exact .inr (.inr (lo ▸ q))
  have oldPos:3≤cutLo t:=by have :=l.ord.2.2;omega
  have cp:=actual_table_copy pref atLo atHi oldPos ks v
  have clear:ExternalStops t Z D:=
    external_from_named_stops pref v s atLo oldPos ks (lo.symm ▸ portable) high stops
  have move: M (Z++[t])=some (Z++tr (CapMap t) D):=
    (cap_replay_iff pref atLo atHi oldPos ks v s).mpr clear
  have zn:2≤Z.length:=by have h:=pref.length_le;simp only [List.length_append] at h;omega
  have cas:=cap_M_case zn wide cp
  have row:=rowAt_last v
  have tails:=table_tail row
  have fI:CapMap t i=Z.length+1:=lo ▸ tails.1
  have strict {a:ℕ} (ac:a∈t.1) (below:a< i):CapMap t a<CapMap t i:=
    apEntry_strict row.increasing row.step_pos row.step_fits below
      (actual_table_entry ⟨by omega,.inr (.inl ac)⟩)
      (actual_table_entry ⟨by omega,.inr (.inr lo.le)⟩)
  have lt:o.c<CapMap t i:=across.c ▸ strict (keys _ (by simp)) late
  have npos:o.c+K.length=Z.length+1:=by simp only [Z,List.length_append];omega
  have y:=replay o (CapMap t) across (lo ▸ tails.2) lt
    (fun a ha=>strict (keys _ (by simp [ha])) (away _ ha)) K (fI.symm ▸ npos) seed
  rw [List.map_cons,ff] at y
  refine ⟨D,sp,⟨fun _=>.single ⟨0,by change rawStep (Z++[t]) 0=some (Z++tr (CapMap t) D); rw [rawStep,cas]; exact move⟩,?_⟩,y⟩
  exact (Two.transRank cas move).trans ⟨fun z _=>z,fun z=>z 0⟩

#print axioms terminal_column_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
