import LogicUnity.Lanes.AstraA8.HistoryUnboundedSparseFence
import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemand

/-! With all actual old losses paid, ordinary sparse
descent cannot make a genuinely new demand on the
paid side of a transported old frontier. A full
payment yields this barrier at every arity. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {W : Pat} {q : R} {p : ℕ}

/-- Past a paid caller, the next true demand cannot
belong to the old named side of the cut. The output
keeps all its receipts in the same order and still
strictly decreases the ordinary support weight before
it reaches the new demand. -/
theorem Obstruction.next_demand_past_named_fence
    (o : Obstruction Γ W q) (hz : Horizon Γ q) (no : ¬Missing Γ W q)
    (cap : p≤W.length+1) (f : History.Fence Γ q p) :
    ∃ g Y r j x, Carries Γ g ∧ Obstruction (Γ.map g) Y r ∧ Horizon (Γ.map g) r ∧
      Missing (Γ.map g) Y r ∧ DemandCut (Γ.map g) Y r x ∧
      weight (Γ.map g) r<weight Γ q ∧ j≤x ∧
      (∀ a∈Γ,a<p ↔ g a<j) ∧ (3≤p → 3≤j) := by
  obtain ⟨g,Z,r,j,c,o₁,h,small,lim,ff,ss,pos⟩ := o.descend_named_fence hz no cap f
  obtain ⟨k,Y,t,l,d,o₂,hh,miss,_,fff,sss,pos₂,le⟩ := o₁.escape_named_fence h lim ff
  obtain ⟨x,top⟩ := o₂.top_demand hh miss
  have grown : l≤x := by
    by_contra! past
    exact top.fresh (fff _ top.row top.high past)
  have eq : (Γ.map g).map k=Γ.map (k∘g) := List.map_map
  refine ⟨k∘g,Y,t,l,x,c.comp d,?_⟩
  rw [←eq]
  exact ⟨o₂,hh,miss,top,le.trans_lt small,grown,
    fun a m=>(ss a m).trans (sss _ (List.mem_map_of_mem m)),pos₂∘pos⟩

/-- At arbitrary width, every missing copied old
source image is a proper old column of the caller.
A fully paid old frontier therefore eliminates every
current missing image at once. -/
theorem Obstruction.no_missing_of_full_fence
    (o : Obstruction Γ W q) (paid : History.Fence Γ q (W.length+1)) :
    ¬Missing Γ W q := by
  rintro ⟨t,mt,old,late,absent⟩
  have h := o.moving.1
  have v := o.2.2
  have row := rowAt_last v.tape.1
  have fit := bad_fit v.tape.1 v.pre v.start v.fail h
  have baseCut : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  obtain ⟨_,tag⟩ := row_mem v.pre (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem tag)
  have cap := (act_ren row h).low dom (by omega : src t≤cutLo q-1)
  change act q (src t)≤W.length at cap
  have mem := (act_old row old (baseCut.trans late.le) (by omega)).2
  exact absent (paid _ mem (by omega) (by omega))

/-- A complete old payment, not just the highest
currently demanded slot, launches a strictly new
demand on the other side of the transported frontier.
This uses no width bound or global monotone map. -/
theorem Obstruction.full_payment_birth
    (o : Obstruction Γ W q) (hz : Horizon Γ q)
    (pW : Tape W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ g Y r j x,
      Carries (Paid Γ q W.length) g ∧ Obstruction ((Paid Γ q W.length).map g) Y r ∧
      Horizon ((Paid Γ q W.length).map g) r ∧ Missing ((Paid Γ q W.length).map g) Y r ∧
      DemandCut ((Paid Γ q W.length).map g) Y r x ∧
      weight ((Paid Γ q W.length).map g) r<weight (Paid Γ q W.length) q ∧
      3≤j ∧ j≤x ∧ (∀ a∈Paid Γ q W.length,g a<j) := by
  let L := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  have world : Real L W := (plan_iff_paid o.1 pW row hz le_rfl).mp plan
  have bad : Obstruction L W q :=
    ⟨world,fun x m lo le=>paid_contains (o.2.1 x m lo le),o.2.2⟩
  have full : History.Fence L q (W.length+1) :=
    fun x m small old=>paid_past m small (by omega)
  have h : Horizon L q := paid_horizon hz
  obtain ⟨g,Y,r,j,x,keep,notRank,z,miss,top,lt,new,split,hi⟩ :=
    bad.next_demand_past_named_fence h (bad.no_missing_of_full_fence full) le_rfl full
  have low := world.base.1
  exact ⟨g,Y,r,j,x,keep,notRank,z,miss,top,lt,hi (by omega),new,
    fun a ma=>(split a ma).mp (by have e := (world.bound ma).2;omega)⟩

/-- A full planned move carries an older numbered
world and creates its next true demand strictly later
than every old receipt, with a separate transported
fence inside that gap. -/
def Demand.FullStep (next prev : Demand) : Prop :=
  ∃ g j x, Carries (Paid prev.saves prev.row prev.ctx.length) g ∧
    next.saves=(Paid prev.saves prev.row prev.ctx.length).map g ∧
    DemandCut next.saves next.ctx next.row x ∧ 3≤j ∧ j≤x ∧
    (∀ a∈next.saves,a<j)

theorem Demand.fullStep_of_plan (d : Demand)
    (plan : Worlds.Plan Tape d.ctx d.saves (Due d.saves d.row d.ctx.length)) :
    ∃ next, FullStep next d := by
  have t := closed.pre d.bad.2.2.tape (List.prefix_append ..) d.bad.2.2.pre.starts
  obtain ⟨g,Y,r,j,x,keep,b,h,m,cut,_,lo,hi,earlier⟩ :=
    d.bad.full_payment_birth d.horizon t plan
  refine ⟨⟨_,Y,r,b,h,m⟩,g,j,x,keep,rfl,cut,lo,hi,?_⟩
  intro a ma
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ma
  exact earlier _ mz

theorem Demand.FullStep.grows {a b : Demand} (s : FullStep a b) :
    b.saves.length<a.saves.length := by
  obtain ⟨g,_,_,_,eq,_,_,_,_⟩ := s
  obtain ⟨p,top⟩ := b.bad.top_demand b.horizon b.missing
  have mem : p∈Due b.saves b.row b.ctx.length :=
    due_mem.mpr ⟨top.row,top.high,top.bound,top.fresh⟩
  have some : 0<(Due b.saves b.row b.ctx.length).length := List.length_pos_of_mem mem
  rw [eq,List.length_map,Paid,List.length_append,List.length_reverse]
  omega

#print axioms Obstruction.next_demand_past_named_fence
#print axioms Obstruction.full_payment_birth
#print axioms Demand.fullStep_of_plan
#print axioms Demand.FullStep.grows

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
