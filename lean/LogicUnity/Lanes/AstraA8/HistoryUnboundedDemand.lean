import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

/-! The highest actually missing destination is the exact payment
boundary. Retain the ordered old saves through each sparse test, rather
than comparing numerical addresses across a compressive renaming. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {W : Pat} {q : R} {p : ℕ}

def demands (Γ : List ℕ) (W : Pat) (q : R) : List ℕ :=
  (spanRows W q).filterMap fun t=>
    if src t<cutLo q ∧ cutLo q<act q (src t) ∧ act q (src t)∉Γ then
      some (act q (src t)) else none

theorem demands_mem :
    p∈demands Γ W q ↔ ∃ t∈spanRows W q, src t<cutLo q ∧
      cutLo q<act q (src t) ∧ act q (src t)∉Γ ∧ act q (src t)=p := by
  rw [demands,List.mem_filterMap]
  apply exists_congr fun t=>and_congr_right fun _=>?_
  split
  · rename_i a
    simp [a]
  rename_i notDemand
  constructor
  · intro h; contradiction
  rintro ⟨a,b,c,_⟩
  exact (notDemand ⟨a,b,c⟩).elim

structure DemandCut (Γ : List ℕ) (W : Pat) (q : R) (p : ℕ) : Prop where
  max_eq : (demands Γ W q).max?=some p
  row : p∈q.1
  high : 3≤p
  bound : p≤W.length
  fresh : p∉Γ
  cover : ∀ t∈spanRows W q, src t<cutLo q → cutLo q<act q (src t) → act q (src t)≤p

theorem Obstruction.top_demand (o : Obstruction Γ W q) (hz : Horizon Γ q)
    (m : Missing Γ W q) : ∃ p, DemandCut Γ W q p := by
  obtain ⟨t,mt,lo,hi,no⟩ := m
  have has : act q (src t)∈demands Γ W q := demands_mem.mpr ⟨t,mt,lo,hi,no,rfl⟩
  obtain ⟨p,ep⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem has)
  have cell := (List.max?_eq_some_iff.mp ep)
  obtain ⟨r,mr,cut,late,fresh,eq⟩ := demands_mem.mp cell.1
  have s := o.2.2.tape
  have high := o.moving.1
  have row := rowAt_last s.1
  have fit := bad_fit s.1 o.2.2.pre o.2.2.start o.2.2.fail high
  have ren := act_ren row high
  obtain ⟨_,a⟩ := row_mem o.2.2.pre (sub_span mr)
  have lim : act q (src r)≤W.length := ren.low (fit.dom _ mr _ (src_mem a)) (by omega)
  have gap : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  have pNamed : p∈q.1 := eq ▸ (act_old row cut (by omega) (by omega)).2
  refine ⟨p,ep,pNamed,by omega,by omega,eq ▸ fresh,?_⟩
  intro u mu cu la
  by_cases saved : act q (src u)∈Γ
  · exact (hz _ pNamed (by omega) (eq ▸ fresh) _ saved).le
  exact cell.2 _ (demands_mem.mpr ⟨u,mu,cu,la,saved,rfl⟩)

theorem DemandCut.grows (d : DemandCut Γ W q p) : Γ.length<(Paid Γ q p).length := by
  have m : p∈Due Γ q p := due_mem.mpr ⟨d.row,d.high,le_rfl,d.fresh⟩
  have b := List.length_pos_of_ne_nil (List.ne_nil_of_mem m)
  unfold Paid
  rw [List.length_append,List.length_reverse]
  omega

structure Demand where
  saves : List ℕ
  ctx : Pat
  row : R
  bad : Obstruction saves ctx row
  horizon : Horizon saves row
  missing : Missing saves ctx row

def Demand.Step (next prev : Demand) : Prop :=
  ∃ p g, DemandCut prev.saves prev.ctx prev.row p ∧
    Carries (Paid prev.saves prev.row p) g ∧
    next.saves=(Paid prev.saves prev.row p).map g

def UniformPayment :=
  ∀ d : Demand, ∀ p, DemandCut d.saves d.ctx d.row p →
    Worlds.Plan Tape d.ctx d.saves (Due d.saves d.row p)

theorem Demand.step_of_payment (all : UniformPayment) (d : Demand) : ∃ next, Step next d := by
  obtain ⟨p,cut⟩ := d.bad.top_demand d.horizon d.missing
  have s : Tape d.ctx := closed.pre d.bad.2.2.tape (List.prefix_append ..) d.bad.2.2.pre.starts
  obtain ⟨g,Z,t,gc,b,hz,_⟩ := d.bad.pay_and_descend_labeled d.horizon s cut.bound cut.cover
    (all d _ cut)
  obtain ⟨f,Y,r,fc,c,hy,my⟩ := b.escape_labeled hz
  refine ⟨⟨_,Y,r,c,hy,my⟩,p,f∘g,cut,gc.comp fc,?_⟩
  exact List.map_map

theorem Demand.Step.grows {a b : Demand} (h : Step a b) : b.saves.length<a.saves.length := by
  obtain ⟨p,g,cut,_,eq⟩ := h
  rw [eq,List.length_map]
  exact cut.grows

noncomputable def Demand.iterate (all : UniformPayment) (d : Demand) : ℕ→Demand
  | 0 => d
  | n+1 => Classical.choose (step_of_payment all (iterate all d n))

theorem Demand.iterate_step (all : UniformPayment) (d : Demand) (n : ℕ) :
    Step (iterate all d (n+1)) (iterate all d n) := by
  change Step (Classical.choose (step_of_payment all (iterate all d n))) (iterate all d n)
  exact Classical.choose_spec (step_of_payment all (iterate all d n))

theorem Demand.iterate_growth (all : UniformPayment) (d : Demand) (n : ℕ) :
    d.saves.length+n ≤ (iterate all d n).saves.length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have grow := (iterate_step all d n).grows
    omega

theorem failure_has_demand (fail : ¬∀ P, Valid P → Clean P → Ranked P) : Nonempty Demand := by
  have notFresh : ¬Fresh := fun a=>fail (arbitrary_clean_ranked_iff.mpr a)
  unfold Fresh at notFresh
  push Not at notFresh
  obtain ⟨Γ,W,q,u,save,hz,s,_,_,_,⟨t,mt,slot,late,above⟩,no⟩ := notFresh
  have bw : base<+:W := List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..)
    (by change 2≤W.length;exact u.base.1)
  have a : Failure W q := ⟨s.1.prefix bw (List.prefix_append ..),s,u.base.2,
    fun rank=>no ((ranked_iff_acc s.1).mpr rank)⟩
  have before := (inputs_between (rowAt_last s.1) slot).2
  exact ⟨⟨Γ,W,q,⟨u,save,a⟩,hz,⟨t,mt,before,late,fun paid=>(above _ paid).false⟩⟩⟩

/-- Exact alternatives for an unranked clean tape in the canonical
payment formulation. An infinite chain here is a chain of tests,
not a literal run of raw M and E. -/
theorem failure_payment_alternatives (fail : ¬∀ P, Valid P → Clean P → Ranked P) :
    (∃ (d : Demand) (p : ℕ), DemandCut d.saves d.ctx d.row p ∧
      ¬Worlds.Plan Tape d.ctx d.saves (Due d.saves d.row p)) ∨
      ∃ h : ℕ→Demand, (∀ n, Demand.Step (h (n+1)) (h n)) ∧
        (∀ n,(h 0).saves.length+n≤(h n).saves.length) := by
  by_cases all : UniformPayment
  · obtain ⟨d⟩ := failure_has_demand fail
    exact .inr ⟨Demand.iterate all d,Demand.iterate_step all d,Demand.iterate_growth all d⟩
  unfold UniformPayment at all
  push Not at all
  exact .inl all

#print axioms Obstruction.top_demand
#print axioms Demand.step_of_payment
#print axioms Demand.iterate_growth
#print axioms failure_payment_alternatives
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
