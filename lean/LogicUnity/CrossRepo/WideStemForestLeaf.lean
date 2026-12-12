import LogicUnity.CrossRepo.WideStemForestView
import LogicUnity.CrossRepo.WideNativeShortRecall

/-! Closing a rightmost nonempty lead run consumes a lead
and creates one child with the smaller lead run. The
physical rewrite uses the original short recall rule. -/
namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadBody
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeShortRecall
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativeLeadOrigin (unique_one)
open LogicUnity.CrossRepo.WideHeadRowTrace WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

theorem blank_width {n : ℕ} (R : Carrier n) (empty : R.word=[]) : R.layout.width=1 := by
  change R.band.length=1
  rw [R.band_length,empty]
  rfl

theorem blank_band {n : ℕ} (R : Carrier n) (empty : R.word=[]) :
    R.band=[lead R.s R.t R.p R.u R.v R.port] := by
  simp [Carrier.band,empty,WideNativeThirdPort.tape3]

theorem blank_blocks {n : ℕ} (R : Carrier n) (H : Head) (empty : R.word=[])
    (s : R.s=H.g) (t : R.t=H.l) (p : R.p=H.p) (q : ℕ) :
    R.layout.blocks R.port q=leads H R.u R.v R.port q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Layout.blocks,leads,ih]
    congr 1
    change R.band.map (mapRow (sh R.port (R.port+R.layout.width*q-R.port)))=_
    rw [Nat.add_sub_cancel_left,blank_width R empty,Nat.one_mul,blank_band R empty,
      List.map_singleton,R.shift_lead,s,t,p]

theorem first_close {h d : ℕ} (C : Body h d) (F : Focus) :
    Replay d (closed C (F.plug (Wood.leaf 0))) (marked C F) := by
  let V := view C F
  have trace := C.first.extend (view_prefix C F)
  have run := trace.peel V.owner V.start
    (by have := (view_order C F).1; have := C.H.old; change 0<(view C F).owner; omega)
    (view_stable C F) (C.valid.starts.trans (view_prefix C F))
  rw [closed_leaf]
  simpa only [leads,List.append_nil,marked,V] using run

theorem stem_close {h d : ℕ} (C : Body h d) (F : Focus) (k : ℕ) :
    Replay (h+2) (closed C (F.plug (Wood.leaf (k+1))))
      (closed C (F.plug (.snoc .nil k (Wood.leaf k)))) := by
  let V := view C F
  let H := C.H
  let v := V.start
  let a := V.owner
  let top := firstRow H.s H.t a v
  let P := V.pre++[top]
  have pos := view_order C F
  have firstBelow : H.t+2<a := H.firstBelow.trans_le pos.1
  have leadBelow : H.p<a := H.leadBelow.trans_le pos.1
  have read : (⟨v,[top]⟩ : Slice).Present P := ⟨V.pre,[],rfl,by simp [P]⟩
  have srcTrace : RowTrace P H.s H.t d :=
    C.first.extend ((view_prefix C F).trans (List.prefix_append ..))
  have hist := srcTrace.row_history firstBelow pos.2 read
  have stable : Stable P := stable_even_suffix (view_stable C F) (by simp [top,firstRow,WideWarmRibbon.X_head,suitable])
  have baseP : base<+:P := (C.valid.starts.trans (view_prefix C F)).trans (List.prefix_append ..)
  let R : Carrier 0 := ⟨P,H.g,H.l,H.p,a,v,v+1,[],H.leadOrder,H.leadCut,leadBelow,pos.2,
    Nat.lt_succ_self _,by simp [P,v,View.start],stable,baseP,d,hist⟩
  have st : LeadTrace R.before R.s R.t R.p h :=
    C.lead.extend ((view_prefix C F).trans (List.prefix_append ..))
  let U := R.copy k
  let w := U.port
  have short := lead_to_short (st.extend (List.prefix_append R.before (R.layout.blocks R.port k)))
    U.u U.v U.port U.stable U.base_in
  obtain ⟨N,adj,blank,depth,t,⟨img⟩,move⟩ := short_recall_with_image R rfl k st
  change Replay 1 (U.before++[shortZ a v w]) (N.before++N.layout.blocks N.port k) at move
  have e : R.before=P ∧ R.s=H.g ∧ R.t=H.l ∧ R.p=H.p ∧ R.port=v+1 := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have origin : (⟨R.v,[firstRow H.s H.t R.u R.v]⟩ : Slice).Present R.before := read
  have other : (⟨R.v,[firstRow img.s img.t R.u R.v]⟩ : Slice).Present R.before := img.source
  have labels := heads_eq (unique_one other origin)
  have ub : U.before=P++leads H a v (v+1) k := by
    change P++R.layout.blocks R.port k=_
    rw [blank_blocks R H rfl rfl rfl rfl]
  have wp : w=v+1+k := by
    change R.port+R.layout.width*k=v+1+k
    rw [blank_width R rfl,Nat.one_mul]
  have src : closed C (F.plug (Wood.leaf (k+1)))=
      U.before++[lead U.s U.t U.p U.u U.v U.port] := by
    rw [closed_leaf,ub,leads,←List.append_assoc]
    change _=(P++leads H a v (v+1) k)++[lead H.g H.l H.p a v w]
    rw [wp]
  have newp : N.before=U.before++[firstRow H.s H.t v w] := by
    rw [img.before_eq,labels.1,labels.2]
    rfl
  have next : N.layout.blocks N.port k=leads H v w (w+1) k := by
    obtain ⟨es,et,ep⟩ := img.sameLead
    rw [blank_blocks N H blank es et ep,adj,img.u_eq,img.v_eq]
  have endAt : N.before++N.layout.blocks N.port k=
      closed C (F.plug (.snoc .nil k (Wood.leaf k))) := by
    rw [newp,ub,next,closed_focused,wp]
    change ((P++leads H a v (v+1) k)++[firstRow H.s H.t v (v+1+k)])++
      leads H v (v+1+k) (v+1+k+1) k=_
    simp [P,top,Wood.leaf,emit,Wood.rows,H,V,a,v,List.append_assoc]
  rw [src,←endAt]
  have run : Replay (h+1+1) (U.before++[lead U.s U.t U.p U.u U.v U.port])
      (N.before++N.layout.blocks N.port k) := short.append move
  simpa only [Nat.add_assoc] using run

end LogicUnity.CrossRepo.WideStemForest
