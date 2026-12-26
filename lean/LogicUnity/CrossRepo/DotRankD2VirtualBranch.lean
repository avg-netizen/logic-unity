import LogicUnity.CrossRepo.DotRankD2VirtualMoved
import LogicUnity.CrossRepo.DotRankD2VirtualUnroll
import LogicUnity.CrossRepo.DotLongPortCopy

/-! The whole virtual-header return is a single portable raw
branch, valid for arbitrary native/pair alias depths and any
actual predecessor chain. Its leaf is the four-aim native stage. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay (pair_plain)
open RawPairWords (att)
open Packets Band

theorem constant_branch_comp {P Q R:Pat} (a:Branch P (fun _=>Q)) (b:Branch Q (fun _=>R)) :
    Branch P (fun _=>R) := by
  refine ⟨fun m=>(b.call m).trans (a.call 0),?_⟩
  have aa:Ranked P↔Ranked Q:=by simpa only [forall_const] using a.iff_rank
  exact aa.trans b.iff_rank

theorem M_const_branch {P Q:Pat} (ca:Raw.case P=.M) (ma:M P=some Q) :
    Branch P (fun _=>Q) :=
  ⟨fun _=>.single ⟨0,by rw [rawStep,ca];exact ma⟩,
    by rw [forall_const];exact transRank ca ma⟩

theorem virtual_pair_face {P:Pat} {c i:ℕ} (ci:c< i) (i3:3≤ i)
    (pin:P.length+1=i+3)
    (v:Valid (P++[virtualFace c i,Stages.pair (i+2) (i+3) (i+4)]))
    (s:Stable (P++[virtualFace c i])) :
    Branch (P++[virtualFace c i,Stages.pair (i+2) (i+3) (i+4)])
      (fun _=>P++[virtualFace c i,virtualMovedFace c i]) := by
  have cl:Clear (i+2) (i+3) [virtualFace c i]:=by
    intro r rm
    obtain rfl:=List.mem_singleton.mp rm
    constructor
    · simp only [virtualFace,List.mem_cons,List.mem_nil_iff,or_false]
      intro u m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp [virtualFace,suitable]
  have h:=pair_plain (H:=P) (B:=[virtualFace c i]) pin (by omega : i+2< i+3)
    (by omega : i+3< i+4) (by omega) (by simp) cl
    (by simpa only [List.append_assoc,List.singleton_append] using v) s
  have mv:mapRow (att (i+2) (i+3) ((i+4)-(i+3))) (virtualFace c i)=virtualMovedFace c i:=by
    simp [mapRow,virtualFace,virtualMovedFace,att,show c< i+2 by omega,
      show i< i+2 by omega,show i+1< i+2 by omega,show ¬i+2< i+2 by omega,show ¬i+3< i+2 by omega,show ¬i+4< i+2 by omega] <;> omega
  simpa only [List.map_singleton,mv,List.append_assoc,List.singleton_append] using M_const_branch h.1 h.2

theorem chain_prefix {P Q:Pat} {b:ℕ} {L:List ℕ} (pre:P<+:Q)
    (bound:∀ u∈L,0<u∧u≤P.length) (edge:Edges P b L) :
    Edges Q b L := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    have ib:=bound i (by simp)
    exact ⟨(LogicUnity.CrossRepo.DotLongPortExposure.predecessor_prefix pre ib.1 ib.2).trans edge.1,
      ih (fun u hu=>bound u (List.mem_cons_of_mem _ hu)) edge.2⟩

theorem virtual_return_branch {d:Deck} {i:ℕ}
    {V S:Pat} {r mid z:Row×ℕ} {J:DotPairClass}
    (rs:rooted 0 (.up d) [] S) (atI:d.c+S.length=i)
    (ctx:Site.real (.up d) V) (pin:V.length+1=d.c)
    (ci:d.c< i) (rootMode:DotLooseAnyMacroMode (.up d) [] i r)
    (pairMode:J.mode (.up d) d.c i (i+1) mid)
    (edges:Edges (V++S++[r,mid,z]) d.c [i+2,i+1,i])
    (baseEdge:predecessor (V++S++[r,mid,z]) d.c=d.b)
    (valid:Valid (V++S++[r,mid,z]++[virtualFace d.c i,virtualCap d.c i]))
    (stable:Stable (V++S++[r,mid,z]++[virtualFace d.c i,virtualCap d.c i])):
    let P:=V++S++[r,mid,z]
    let Q:=P++[virtualFace d.c i]
    Branch (Q++[virtualCap d.c i])
      (fun _=>Q++proposedStage (.up d) [i+3,i+2,i+1,i] (i+4) 0) := by
  intro P Q
  let H:=V++S
  have dc2:2≤d.c:=(Site.up d).ord.2.2
  have i3:3≤ i:=by omega
  have hp:H.length+1=i:=by simp only [H,List.length_append];omega
  have pn:P.length+1=i+3:=by simp [P,List.length_append];omega
  have qn:Q.length+1=i+4:=by simp [Q,List.length_append];omega
  have vv:Valid (Q++[virtualCap d.c i]):=by simpa only [Q,P,List.append_assoc,List.singleton_append] using valid
  have ss:Stable (Q++[virtualCap d.c i]):=by simpa only [Q,P,List.append_assoc,List.singleton_append] using stable
  have sc:Stable Q:=stable_prefix vv ss (List.prefix_append ..)
  let g:=capMove d.c i
  have hcap:=virtual_cap_read (d:=d) (i:=i) (H:=H++[r]) (mid:=[z,virtualFace d.c i])
    pairMode ci (by simp [H,List.length_append];omega)
    (by simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using vv)
    (by simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using sc)
  have c1:Raw.case (Q++[virtualCap d.c i])=.M:=by
    simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hcap.2.1
  have m1:M (Q++[virtualCap d.c i])=some (Q++[mapRow g mid]):=by
    simpa only [Q,P,H,g,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hcap.2.2
  have b1:=M_const_branch c1 m1
  have st1:=b1.post vv ss 0
  have pre:V<+:Q:=by simp only [Q,P,List.append_assoc];exact List.prefix_append ..
  have md:J.mode (.up d) (i+2) (i+3) (i+4) (mapRow g mid):=hcap.1
  have b2:Branch (Q++[virtualCap d.c i]) (fun _=>Q++[Stages.pair (i+2) (i+3) (i+4)]) := by
    rcases J.read md (by change d.c≤ i+2;omega) (by omega) (by omega) ctx pre qn st1.1 st1.2 with eq|br
    · rw [eq] at b1
      exact b1
    · exact constant_branch_comp b1 br
  have st2:=b2.post vv ss 0
  have b3':Branch (Q++[Stages.pair (i+2) (i+3) (i+4)]) (fun _=>Q++[virtualMovedFace d.c i]):=
    by simpa only [Q,List.append_assoc,List.singleton_append] using
      virtual_pair_face ci i3 pn (by simpa only [Q,List.append_assoc,List.singleton_append] using st2.1) sc
  have b3:=constant_branch_comp b2 b3'
  have st3:=b3.post vv ss 0
  let g':=faceMove d.c i
  have hf:=virtual_face_read (K:=dotLooseAnyMacroClass) (d:=d) (i:=i)
    (H:=H) (mid:=[mid,z,virtualFace d.c i]) rootMode rs ci hp
    (by simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using st3.1)
    (by simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using sc)
  have b4':Branch (Q++[virtualMovedFace d.c i]) (fun _=>Q++[mapRow g' r]):=
    M_const_branch
      (by simpa only [Q,P,H,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hf.2.1)
      (by simpa only [Q,P,H,g',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hf.2.2)
  have b4:=constant_branch_comp b3 b4'
  have st4:=b4.post vv ss 0
  have mdr:DotLooseAnyMacroMode (.up d) [i+3,i+2,i+1,i] (i+4) (mapRow g' r):=hf.1
  obtain ⟨s,mode,unrolled⟩:=loose_any_unroll mdr ctx pre qn st4.1 st4.2
  have b5:Branch (Q++[virtualCap d.c i]) (fun _=>Q++[s]):=by
    rcases unrolled with eq|more
    · subst s
      exact b4
    · exact constant_branch_comp b4 more
  have st5:=b5.post vv ss 0
  have e0:predecessor Q d.c=d.b:=
    (LogicUnity.CrossRepo.DotLongPortExposure.predecessor_prefix (List.prefix_append P [virtualFace d.c i])
      (by omega) (by omega)).trans baseEdge
  have old:Edges Q d.c [i+2,i+1,i]:=
    chain_prefix (List.prefix_append P [virtualFace d.c i]) (by simp;omega) edges
  have new:predecessor Q (i+3)=i+2:=by
    unfold predecessor
    rw [show i+3-1=P.length by omega]
    change fromEnd ((P++[virtualFace d.c i]).getD P.length ([],0)).1 3=i+2
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have all:Edges Q d.c [i+3,i+2,i+1,i]:=⟨new,old⟩
  obtain ⟨X,pr,size,rfl⟩:=mode
  have donor:=dot_loose_native_per X V Q (pr.real.real ctx) pre
  have final:=dot_loose_route_macro_read_edges (o:=.up d) (C:=[i+3,i+2,i+1,i]) donor qn (by simp)
    (by intro u hu; simp at hu; change d.c<u; omega) all e0 size (by omega) st5.1 sc
  exact constant_branch_comp b5 final

#print axioms virtual_pair_face
#print axioms virtual_return_branch
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
