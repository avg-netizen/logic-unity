import LogicUnity.Lanes.AstraA8.HistoryRewindPlanner
import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemand

/-! Insert the least Clear rewind into the actual moving demand recursion.
A failed replay has a strict native donor which still realizes the entire
paid past, not only a rank proof for its bare tape. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Γ : List ℕ} {W : Pat} {q : R} {p x : ℕ}

private theorem tape_of_call_chain {V X : Pat} (chain : TransGen (StepR rawStep) V X)
    (s : Tape X) : Tape V := by
  induction chain with
  | single e => exact closed.step s e
  | tail _ edge ih => exact ih (closed.step s edge)

/-- Unlike plain native accessibility, this leaves all older saves
available on the strictly smaller native donor. The corresponding
receiving failure is still allowed to have a different context. -/
theorem RankPaymentDebt.native_world (debt : RankPaymentDebt Γ W p)
    (world : Real Γ W) (s : Tape W) (lo : 3≤p) (hi : p≤W.length)
    (before : ∀ x∈Γ,x<p) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧
      Real Γ (W.take (p-1)++C) ∧
      TransGen (StepR rawStep) (W.take (p-1)++C) W ∧
      SparseMove Γ p (C++[t]) g ∧
      Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
      Horizon (Γ.map g) (mapRow g t) := by
  obtain ⟨g,K,C,t,head,lt,src,ren,_,_,_,strict,_,block,bad,here⟩ := debt
  let H := W.take (p-1)
  have len : H.length=p-1 := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)]
  have old := world.restrictRight s.1 (clean_stable s.1 s.2) (List.take_prefix (p-1) W)
    (by change 2≤H.length;omega) (by intro x m;change x≤H.length;have := before x m;omega)
  have hx : H.length+1=p := by omega
  exact ⟨g,K,C,t,head,lt,src,old.extend policy (hx.symm ▸ block) (tape_of_call_chain strict s),
    strict,ren,bad,here⟩

def Demand.family (d : Demand) (p : ℕ) : Finset ℕ :=
  replayFamily d.ctx d.saves (Due d.saves d.row p).toFinset

def Demand.kept (d : Demand) (p : ℕ) : List ℕ := replayKeep d.saves (d.family p)

def Demand.replay (d : Demand) (p : ℕ) : List ℕ :=
  ((d.family p)\(d.kept p).toFinset).sort (·≤·)

def Demand.repaired (d : Demand) (p : ℕ) : List ℕ :=
  (d.replay p).reverse++d.kept p

theorem Demand.family_bounds (d : Demand) (cut : DemandCut d.saves d.ctx d.row p) :
    ∀ x∈d.family p,3≤x ∧ x≤d.ctx.length ∧ (x∈d.saves ∨ x≤p) := by
  have pre : ∀ k∈d.saves,k<p := d.horizon p cut.row cut.high cut.fresh
  have start : ∀ x∈d.saves.toFinset∪(Due d.saves d.row p).toFinset,
      3≤x ∧ x≤p ∧ x∉([]:List ℕ) := by
    intro x m
    rcases Finset.mem_union.mp m with old|du
    · have hit := List.mem_toFinset.mp old
      exact ⟨(d.bad.1.bound hit).1,(pre x hit).le,by simp⟩
    obtain ⟨_,lo,up,_⟩ := due_mem.mp (List.mem_toFinset.mp du)
    exact ⟨lo,up,by simp⟩
  intro x mx
  have b := clearIter_bounds (n:=d.ctx.length+2) start x mx
  exact ⟨b.1,b.2.1.trans cut.bound,.inr b.2.1⟩

theorem Demand.mem_repaired (d : Demand) : x∈d.repaired p ↔ x∈d.family p := by
  have kept : (d.kept p).toFinset⊆d.family p := by
    intro x m
    have old := ((mem_replayKeep (W:=d.ctx) d.bad.1).mp (List.mem_toFinset.mp m)).1
    exact clearIter_grows (Finset.mem_union_left _ (List.mem_toFinset.mpr old))
  unfold Demand.repaired Demand.replay
  rw [List.mem_append,List.mem_reverse,Finset.mem_sort,←List.mem_toFinset]
  constructor
  · rintro (a|a)
    · exact (Finset.mem_sdiff.mp a).1
    exact kept a
  intro m
  by_cases k : x∈(d.kept p).toFinset
  · exact .inr k
  exact .inl (Finset.mem_sdiff.mpr ⟨m,k⟩)

theorem Demand.includes_due (d : Demand) : Paid d.saves d.row p⊆d.repaired p := by
  intro x m
  apply (d.mem_repaired).mpr
  apply clearIter_grows
  rcases List.mem_append.mp m with du|o
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_reverse.mp du))
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr o)

theorem Demand.strictly_grows (d : Demand) (cut : DemandCut d.saves d.ctx d.row p)
    (paid : Real (d.repaired p) d.ctx) : d.saves.length<(d.repaired p).length := by
  have pp : p∈d.repaired p := d.includes_due (paid_past cut.row cut.high le_rfl)
  have sub : (p::d.saves).toFinset⊆(d.repaired p).toFinset := by
    intro x m
    rw [List.mem_toFinset,List.mem_cons] at m
    exact List.mem_toFinset.mpr (m.elim (fun e=>e.symm ▸ pp) (fun old=>d.includes_due (paid_contains old)))
  have n : (p::d.saves).Nodup := List.nodup_cons.mpr ⟨cut.fresh,
    d.bad.1.descending.imp (fun h=>Nat.ne_of_gt h)⟩
  have nd : (d.repaired p).Nodup := paid.descending.imp (fun h=>Nat.ne_of_gt h)
  have b := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup n,List.toFinset_card_of_nodup nd,List.length_cons] at b
  omega

theorem Demand.after_replay (d : Demand) (cut : DemandCut d.saves d.ctx d.row p)
    (paid : Real (d.repaired p) d.ctx) :
    ∃ next : Demand, ∃ g, Carries (d.repaired p) g ∧
      next.saves=(d.repaired p).map g ∧ d.saves.length<next.saves.length := by
  have ready : Obstruction (d.repaired p) d.ctx d.row :=
    ⟨paid,fun x m lo l=>d.includes_due (paid_contains (d.bad.2.1 x m lo l)),d.bad.2.2⟩
  have hz := horizon_of_extra_saves d.horizon (d.includes_due (p:=p))
    (fun x m=>(d.family_bounds cut x ((d.mem_repaired).mp m)).2.2)
  have no : ¬Missing (d.repaired p) d.ctx d.row := by
    rintro ⟨t,mt,low,high,absent⟩
    have r := rowAt_last d.bad.2.2.tape.1
    have b : hd d.row≤cutLo d.row := head_le_cut r.increasing r.step_fits
    have hh := d.bad.moving.1
    have present := (act_old r low (by omega) (by omega)).2
    exact absent (d.includes_due (paid_past present (by omega) (cut.cover _ mt low high)))
  obtain ⟨g,Z,r,c,a,h,_⟩ := ready.descend_labeled hz no
  obtain ⟨f,Y,t,k,b,i,j⟩ := a.escape_labeled h
  refine ⟨⟨_,Y,t,b,i,j⟩,f∘g,c.comp k,List.map_map,?_⟩
  simpa only [List.length_map] using d.strictly_grows cut paid

def Demand.ActualDebt (d : Demand) (p : ℕ) : Prop :=
  ∃ (P : List ℕ) (i : ℕ) (Q : List ℕ),
    d.replay p=P++i::Q ∧ Real (P.reverse++d.kept p) d.ctx ∧
    RankPaymentDebt (P.reverse++d.kept p) d.ctx i ∧
    ∃ C, Real (P.reverse++d.kept p) (d.ctx.take (i-1)++C) ∧
      TransGen (StepR rawStep) (d.ctx.take (i-1)++C) d.ctx

theorem Demand.replay_outcomes (d : Demand) (cut : DemandCut d.saves d.ctx d.row p) :
    d.ActualDebt p ∨ Real (d.repaired p) d.ctx := by
  have s : Tape d.ctx := closed.pre d.bad.2.2.tape (List.prefix_append ..) d.bad.2.2.pre.starts
  have v : ∀ x∈(Due d.saves d.row p).toFinset,3≤x ∧ x≤d.ctx.length := by
    intro x m
    obtain ⟨_,lo,hi,_⟩ := due_mem.mp (List.mem_toFinset.mp m)
    exact ⟨lo,hi.trans cut.bound⟩
  rcases minimum_rewind_rank_outcomes d.bad.1 s v with good|⟨P,i,Q,eq,world,bad⟩
  · exact .inr good
  change d.replay p=P++i::Q at eq
  change Real (P.reverse++d.kept p) d.ctx at world
  change RankPaymentDebt (P.reverse++d.kept p) d.ctx i at bad
  obtain ⟨_,go,_⟩ := minimum_rewind d.bad.1 v
  change CanReplay d.ctx d.saves (d.kept p) (Due d.saves d.row p).toFinset (d.replay p) at go
  have mi : i∈d.replay p := eq.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨lo,hi,after⟩ := go.2.2 i mi
  have earlier (x : ℕ) (m : x∈P.reverse++d.kept p) : Nat.lt x i := by
    rcases List.mem_append.mp m with prior|kept
    · have sort := List.pairwise_append.mp (eq ▸ go.1.1)
      exact sort.2.2 x (List.mem_reverse.mp prior) i (List.mem_cons_self ..)
    exact after x kept
  obtain ⟨_,_,C,_,_,_,_,native,strict,_⟩ := bad.native_world world s lo hi earlier
  exact .inl ⟨P,i,Q,eq,world,bad,C,native,strict⟩

/-- A clean failure either encounters a real rank debt *after the
least syntax repair*, or yields indefinitely many paid/replayed
changes of receiving world with strictly growing saved families. -/
theorem unranked_clean_replay_alternatives (fail : ¬∀ P, Valid P → Clean P → Ranked P) :
    (∃ (d : Demand) (p : ℕ), DemandCut d.saves d.ctx d.row p ∧ d.ActualDebt p) ∨
    ∃ h : ℕ→Demand, ∀ n,
      ∃ p g, DemandCut (h n).saves (h n).ctx (h n).row p ∧
        Real ((h n).repaired p) (h n).ctx ∧ Carries ((h n).repaired p) g ∧
        (h (n+1)).saves=((h n).repaired p).map g ∧ (h n).saves.length<(h (n+1)).saves.length := by
  by_cases existsDebt : ∃ (d : Demand) (p : ℕ), DemandCut d.saves d.ctx d.row p ∧ d.ActualDebt p
  · exact .inl existsDebt
  right
  obtain ⟨init⟩ := failure_has_demand fail
  have advance (d : Demand) : ∃ next : Demand, ∃ p g,
      DemandCut d.saves d.ctx d.row p ∧ Real (d.repaired p) d.ctx ∧
      Carries (d.repaired p) g ∧ next.saves=(d.repaired p).map g ∧ d.saves.length<next.saves.length := by
    obtain ⟨p,cut⟩ := d.bad.top_demand d.horizon d.missing
    have paid := (d.replay_outcomes cut).resolve_left (fun bad=>existsDebt ⟨d,p,cut,bad⟩)
    obtain ⟨next,g,cargo,eq,lt⟩ := d.after_replay cut paid
    exact ⟨next,p,g,cut,paid,cargo,eq,lt⟩
  let h : ℕ→Demand := Nat.rec init (fun _ d=>Classical.choose (advance d))
  exact ⟨h,fun n=>Classical.choose_spec (advance (h n))⟩

#print axioms RankPaymentDebt.native_world
#print axioms unranked_clean_replay_alternatives
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
