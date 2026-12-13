import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReservoir

/-! A minimum-head Fresh step-three caller can be
paid by a genuinely moving receiving suffix. Keep
the old family, and certify the upper and target
stages without reopening the head receipt. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {W D E : Pat} {r : R} {i : ℕ}

/-- Concatenate two uniform tests sharing exactly the
same older world. No new save at the first cut is
needed or silently assumed. In particular the later
Clear condition does not become tighter. -/
theorem Block.join_same_context {Accept : Pat→Prop} (policy : PrefixClass Accept)
    (first : Block Accept Γ i D) (later : Block Accept Γ (i+D.length) E) :
    Block Accept Γ i (D++E) := by
  constructor
  · intro r mr y my
    rcases List.mem_append.mp mr with old|new
    · exact first.1 _ old _ my
    rcases later.1 _ new _ my with low|past|inside|free
    · exact .inl low
    · exact .inr (.inl past)
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr free))
  intro T pre g move K len u
  by_cases short : T.length≤D.length
  · exact first.2 T (List.prefix_of_prefix_length_le pre (List.prefix_append ..) short)
      g move K len u
  have dp : D<+:T := List.prefix_of_prefix_length_le (List.prefix_append ..) pre (by omega)
  obtain ⟨B,rfl⟩ := dp
  rw [List.prefix_append_right_inj] at pre
  rw [List.map_append,←List.append_assoc]
  intro syn
  have s₁ : Accept (K++D.map (mapRow g)) := policy.pre syn (List.prefix_append ..)
    (List.prefix_of_prefix_length_le (policy.valid syn).starts (List.prefix_append ..)
      (by change 2≤_;simp only [List.length_append,List.length_map];have := u.base.1;omega))
  have cert := first.map (move.pre (List.prefix_append ..))
  rw [←len] at cert
  have now := u.extend policy cert s₁
  have a := move.after (j:=i+D.length) (by omega)
  have use : SparseMove Γ (i+D.length) B g := by
    refine ⟨a.positive,a.nonshrinking,a.fix,a.tail,?_⟩
    have inc {x : ℕ} (m : Names Γ (i+D.length) B x) : Names (i::Γ) (i+D.length) B x := by
      rcases m with low|old|inside|ref
      · exact .inl low
      · exact .inr (.inl (List.mem_cons_of_mem _ old))
      · exact .inr (.inr (.inl inside))
      exact .inr (.inr (.inr ref))
    exact fun {_ _} hx hy h=>a.lt (inc hx) (inc hy) h
  exact later.2 B pre g use _ (by rw [move.tail,←len,List.length_append,List.length_map];omega) now syn

/-- The closed moving row certificate needed by a
receiving stem. Every ancestor may contain other
moving rows, and all its tests are sparse and uniform. -/
structure MinimumPaidRow (Γ : List ℕ) (i : ℕ) (r : R) : Prop where
  validRow : RowAt i r
  high : 3≤hd r
  width : r.1.length=6
  step : r.2=3
  head : hd r∈Γ
  cut : cutLo r∈Γ
  recv : History.receiving r∈Γ
  minimum : ∀ x∈Γ,hd r≤x

def GuardedReceiverRow (Γ : List ℕ) (i : ℕ) (r : R) : Prop :=
  Clear Γ i [r] ∧ (hd r<3 ∨ hd r=src r ∨ MinimumPaidRow Γ i r)

def GuardedReceiverStem (Γ : List ℕ) : ℕ → Pat → Prop
  | _,[] => True
  | i,t::D => GuardedReceiverRow Γ i t ∧ GuardedReceiverStem Γ (i+1) D

theorem GuardedReceiverRow.block (h : GuardedReceiverRow Γ i r) :
    Block Unbounded.Tape Γ i [r] := by
  rcases h.2 with low|stationary|paid
  · exact Unbounded.simple_row (.inl low) h.1
  · exact Unbounded.simple_row (.inr stationary) h.1
  exact min_head_step_three_paid_block paid.validRow paid.high paid.width paid.step
    paid.head paid.cut paid.recv paid.minimum h.1

theorem GuardedReceiverStem.block (h : GuardedReceiverStem Γ i D) :
    Block Unbounded.Tape Γ i D := by
  induction D generalizing i with
  | nil =>
    refine ⟨by simp [Clear],?_⟩
    intro E e g mv K pin u syn
    have eq : E=[] := by simpa using e.length_le
    rw [eq,List.map_nil,List.append_nil]
    exact u.base.2
  | cons t D ih =>
    obtain ⟨row,rest⟩ := h
    exact row.block.join_same_context Unbounded.policy (ih rest)

/-- A genuinely Fresh minimum-head step-three call
has rank if the exact receiver suffix can be built
from guarded rows. If its excluded upper cut was not
saved, certify that stage over the old world and the
actual target over the enlarged one. The old head
remains paid throughout; its suffix may call it. -/
theorem minimum_head_fresh_with_moving_receivers
    (u : Unbounded.Real Γ W) (w : Unbounded.Tape W) (next : Valid (W++[r]))
    (high : 3≤hd r) (width : r.1.length=6) (step : r.2=3)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (least : ∀ x∈Γ,hd r≤x)
    (hz : Horizon Γ r) (fit : Fits r (spanRows W r))
    (fresh : History.needsTarget Γ W r)
    (stages :
      (cutHi r∈Γ → GuardedReceiverStem Γ (History.receiving r) (W.drop (History.receiving r-1))) ∧
      (cutHi r∉Γ → GuardedReceiverStem Γ (cutHi r) (W.drop (cutHi r-1)) ∧
        GuardedReceiverStem (cutHi r::Γ) (History.receiving r) (W.drop (History.receiving r-1)))) :
    Ranked (W++[r]) := by
  have row := rowAt_last next
  have ⟨mem,hi,strict⟩ := History.step_three_upper row width step high
  obtain ⟨t,mt,off,late,above⟩ := fresh
  obtain ⟨_,tTag⟩ := row_mem w.1 (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem tTag)
  have eq := (History.fresh_image row width dom off late).1
  change act r (src t)=History.receiving r at eq
  rw [eq] at above
  have recvUpper := (act_ren row high).low dom (by omega : src t≤cutLo r-1)
  change act r (src t)≤W.length at recvUpper
  rw [eq] at recvUpper
  have stable := clean_stable w.1 w.2
  by_cases paid : cutHi r∈Γ
  · have real := (u.saveAbove w.1 stable (hi.trans strict.le) recvUpper above).mpr
      ((stages.1 paid).block)
    exact min_head_step_three_paid_rank real w next high width step
      (List.mem_cons_of_mem _ head) (List.mem_cons_of_mem _ cut) (by simp)
      (fun x m=>(List.mem_cons.mp m).elim
        (fun e=>e.symm ▸ (show hd r≤cutLo r from head_le_cut row.increasing row.step_fits).trans
          ((cuts row).1.trans strict).le)
        (least _)) fit
  obtain ⟨b,c⟩ := stages.2 paid
  have mid := (u.saveAbove w.1 stable hi (strict.le.trans recvUpper) (hz _ mem hi paid)).mpr
    b.block
  have real := (mid.saveAbove w.1 stable (hi.trans strict.le) recvUpper
    (fun x m=>(List.mem_cons.mp m).elim (fun e=>e.symm ▸ strict) (above _))).mpr c.block
  have hc : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have cutsR := cuts row
  exact min_head_step_three_paid_rank real w next high width step
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ head))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ cut)) (by simp)
    (fun x m=>by
      rcases List.mem_cons.mp m with rfl|m
      · omega
      rcases List.mem_cons.mp m with rfl|m
      · omega
      exact least _ m) fit

#print axioms Block.join_same_context
#print axioms GuardedReceiverStem.block
#print axioms minimum_head_fresh_with_moving_receivers

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
