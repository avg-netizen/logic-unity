import LogicUnity.CrossRepo.WideStemForestLeaf
import LogicUnity.CrossRepo.WideNativeRecallStair
import LogicUnity.CrossRepo.WideCroppedHeadHistory

/-! The full finite recall staircase is a spine in the
ordered stem forest. Its older bare body was already
present before the first short read. -/
namespace LogicUnity.CrossRepo.WideStemCarrierPrint

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadTail WideStemForest
open LogicUnity.CrossRepo.WideNativeRecallStair WideNativeArchiveCarrier WideNativeShortRecall
open LogicUnity.CrossRepo.WideNativeEmptyLead WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativeLeadOrigin (unique_one)
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideHeadRowTrace WideFirstHistory WideWarmExit
open LogicUnity.CrossRepo.WideCroppedHeadHistory
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.RawBLPWellFormed

structure Printed {n h d : ℕ} (B : Body h d) (C : Carrier n) where
  focus : Focus
  shape : closed B (focus.plug (Wood.leaf 0))=C.before
  parent : (view B focus).owner=C.u
  slot : (view B focus).start=C.v
  leadS : C.s=B.H.g
  leadT : C.t=B.H.l
  leadP : C.p=B.H.p

theorem Printed.first_prefix {n h d : ℕ} {B : Body h d} {C : Carrier n}
    (T : Printed B C) :
    C.before=(view B T.focus).pre++[firstRow B.H.s B.H.t C.u C.v] := by
  rw [←T.shape,closed_leaf,leads,List.append_nil,T.parent,T.slot]

theorem Printed.first_read {n h d : ℕ} {B : Body h d} {C : Carrier n} (T : Printed B C) :
    (⟨C.v,[firstRow B.H.s B.H.t C.u C.v]⟩ : Slice).Present C.before :=
  ⟨(view B T.focus).pre,[],T.slot,by simp only [List.append_nil,T.first_prefix]⟩

def Printed.advance {n h d : ℕ} {B : Body h d} {C N : Carrier n} (T : Printed B C)
    {k : ℕ} (adj : C.port=C.v+1) (blank : C.word=[]) (step : ShortImage C k N) :
    Printed B N := by
  let F := Focus.child T.focus k .nil
  obtain ⟨s,t,p⟩ := step.sameLead
  have eq : step.s=B.H.s ∧ step.t=B.H.t := heads_eq (unique_one step.source T.first_read)
  have out : (C.copy k).port=C.v+1+k := by
    change C.port+C.layout.width*k=C.v+1+k
    rw [adj,blank_width C blank,Nat.one_mul]
  have layout : (C.copy k).before=C.before++leads B.H C.u C.v (C.v+1) k := by
    change C.before++C.layout.blocks C.port k=_
    rw [blank_blocks C B.H blank T.leadS T.leadT T.leadP,adj]
  refine ⟨F,?_,?_,?_,s.trans T.leadS,t.trans T.leadT,p.trans T.leadP⟩
  · rw [closed_leaf,leads,List.append_nil,step.before_eq,layout,eq.1,eq.2]
    change (view B F).pre++[firstRow B.H.s B.H.t (view B F).owner (view B F).start]=_
    have a : (view B F).owner=C.v := T.slot
    have c : (view B F).start=(C.copy k).port := by
      rw [show F=Focus.child T.focus k .nil from rfl,view_child_start,T.slot,out]
      rfl
    rw [a,c,T.first_prefix]
    change ((view B T.focus).pre++[firstRow B.H.s B.H.t (view B T.focus).owner (view B T.focus).start]++
      leads B.H (view B T.focus).owner (view B T.focus).start ((view B T.focus).start+1) k++[])++[_]=_
    rw [T.parent,T.slot,List.append_nil]
    rfl
  · exact T.slot.trans step.u_eq.symm
  · rw [show F=Focus.child T.focus k .nil from rfl,view_child_start,T.slot,step.v_eq,out]
    rfl

theorem Printed.head_gate {n h d : ℕ} {B : Body h d} {C : Carrier n} (T : Printed B C) (adj : C.port=C.v+1) :
    headLimit C=marked B (.child T.focus 0 .nil) := by
  unfold headLimit marked
  rw [adj,view_child_start,T.slot]
  change C.before++[nodeRow C.v (C.v+1)]=
    ((view B T.focus).pre++[firstRow B.H.s B.H.t (view B T.focus).owner (view B T.focus).start]++[]++[])++
      [nodeRow (view B T.focus).start (C.v+1)]
  rw [T.first_prefix,T.parent,T.slot]
  simp

theorem stair_prints {n h d : ℕ} {C U : Carrier n} {B : Body h d} {q k : ℕ}
    (T : Printed B C) (stair : Stair C q k U) : Nonempty (Printed B U) := by
  induction stair with
  | start => exact ⟨T⟩
  | step prior adj blank img ih =>
    obtain ⟨P⟩ := ih
    exact ⟨P.advance adj blank img⟩

theorem history_has_row {P : Pat} {a c d : ℕ} (H : FirstHistory P a c d) :
    ∃ s t,s<t ∧ t+2<a ∧ (⟨c,[firstRow s t a c]⟩ : Slice).Present P ∧ RowTrace P s t d := by
  cases H with
  | native lo ac r =>
    exact ⟨0,1,by decide,lo,r,.native⟩
  | shifted prev lo hi r =>
    exact ⟨_,_,prev.addresses.2,lo,r,.history prev⟩

theorem print_root {n h : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    (valid : Valid C.pattern) (leadTrace : LeadTrace C.before C.s C.t C.p h) :
    ∃ B : Body h C.depth,Nonempty (Printed B C) ∧ B.prefix=C.before.dropLast ∧ B.H.a=C.u := by
  obtain ⟨s,t,order,below,read,rTrace⟩ := history_has_row C.history
  obtain ⟨P,R,addr,eq⟩ := read
  change P.length+1=C.v at addr
  have old := C.history.addresses.1
  have oc := C.u_v
  have cl : C.before.length=C.v := by have := C.addr; omega
  have nil : R=[] := by
    apply List.length_eq_zero_iff.mp
    rw [eq,List.length_append,List.length_append,List.length_singleton] at cl
    omega
  subst R
  change C.before=P++[firstRow s t C.u C.v]++[] at eq
  rw [List.append_nil] at eq
  let H : Head := ⟨C.u,s,t,C.s,C.t,C.p,old,order,below,C.s_t,C.t_p,C.p_u⟩
  let pre := P.take (C.u-1)
  let block := P.drop (C.u-1)
  have fit : C.u≤P.length := by omega
  have enough : 2≤P.length := by omega
  have pp : P<+:C.before := ⟨[_],eq.symm⟩
  have original : C.before<+:C.pattern := (List.prefix_append ..).trans (List.prefix_append ..)
  have baseOld := shorter_prefix C.base_in pp (by change 2≤P.length; exact enough)
  have beforeValid := valid.prefix C.base_in original
  have good := beforeValid.prefix baseOld pp
  have stable := stable_prefix pp good beforeValid C.stable
  have chunk : pre++block=P := List.take_append_drop ..
  have first := firstTrace_crop rTrace pp (by omega)
  have l := C.t_p
  have b := C.p_u
  have lead := leadTrace_crop leadTrace pp (by omega)
  let B : Body h C.depth := ⟨pre,block,H,
    by simp only [pre,List.length_take,H]; omega,
    by simp only [block,List.length_drop]; omega,
    chunk.symm ▸ good,chunk.symm ▸ stable,chunk.symm ▸ first,chunk.symm ▸ lead⟩
  have ep : B.prefix=P := chunk
  have eH : B.H.a=C.u := rfl
  let F := Focus.root .nil
  have viewEq : (view B F).pre=P := by
    change B.prefix++[]=P
    simpa only [List.append_nil] using ep
  have v : (view B F).start=C.v := by
    change (view B F).pre.length+1=C.v
    rwa [viewEq]
  have shape : closed B (F.plug (Wood.leaf 0))=C.before := by
    rw [closed_leaf,viewEq,v,leads,List.append_nil]
    exact eq.symm
  exact ⟨B,⟨⟨F,shape,eH,v,rfl,rfl,rfl⟩⟩,by rw [ep,eq,List.dropLast_concat],eH⟩

end LogicUnity.CrossRepo.WideStemCarrierPrint
