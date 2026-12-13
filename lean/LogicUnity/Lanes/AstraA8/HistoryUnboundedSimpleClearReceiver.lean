import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelay

/-! A ranked native receiver suffix can contain
arbitrary moving internal calls. Clear and simple
external sources are enough for a sparse Block, even
with passive old fields and no Tight condition. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {H D W : Pat} {r : R} {p : ℕ}

/-- The old part of an arbitrary native block can
supply passive names. The only required simplicity
is at *external sources*, not every row of the stem. -/
theorem native_simple_clear_block
    (baseH : base<+:H) (tape : Unbounded.Tape (H++D)) (rank : A (H++D))
    (simple : Simple H.length D) (clear : Clear Γ (H.length+1) D) :
    Block Unbounded.Tape Γ (H.length+1) D := by
  let L := fun x=>x≤2 ∨ H.length<x ∨ ∃ t∈D,x∈t.1
  have F : Ren H.length H.length L id :=
    ⟨baseH.length_le,le_rfl,fun _ s=>.inl s,fun _ _=>rfl,fun _ h=>.inr (.inl h),
      fun _ _=>by simp,fun _ _ e=>e⟩
  have on : OnRows L D := fun r mr x mx=>.inr (.inr ⟨r,mr,mx⟩)
  have ad : Admitted Γ H.length L id := by
    intro x m old
    rcases m with low|new|⟨t,mt,mx⟩
    · exact .inl low
    · omega
    rcases clear _ mt _ mx with sm|paid|inside|free
    · exact .inl sm
    · exact .inr (.inl paid)
    · omega
    exact .inr (.inr free.1)
  have calls : ∀ t∈D,src t≤H.length → id (src t)≤2 ∨ id (src t)∈Γ := by
    intro t mt old
    obtain ⟨_,row⟩ := row_mem tape.1 (List.mem_append_right _ mt)
    rcases clear _ mt _ (src_mem row) with sm|paid|inside|free
    · exact .inl sm
    · exact .inr paid
    · omega
    exact (free.2 rfl).elim
  have block := Unbounded.simple_action_with_passive_names F baseH tape.1 tape.2 rank on ad simple calls
  have idRow : mapRow id=id := by funext r;simp [mapRow]
  rwa [idRow,List.map_id] at block

theorem Real.native_simple_clear_suffix (u : Unbounded.Real Γ W)
    (w : Unbounded.Tape W) (lo : 3≤p) (hi : p≤W.length+1)
    (simple : Simple (p-1) (W.drop (p-1))) (clear : Clear Γ p (W.drop (p-1))) :
    Block Unbounded.Tape Γ p (W.drop (p-1)) := by
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have len : H.length=p-1 := by unfold H;rw [List.length_take];omega
  have eq : H++D=W := List.take_append_drop ..
  have bh : Raw.base<+:H := List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have h : H.length+1=p := by omega
  change Block Unbounded.Tape Γ p D
  rw [←h]
  refine native_simple_clear_block bh (eq.symm ▸ w) (eq.symm ▸ u.base.2) ?_ ?_
  · rw [len]
    exact simple
  rw [h]
  exact clear

/-- A generated stage can either be assembled from
guarded moving pieces or certified as one native
simple-external block, or supplied ready-made. These choices can be mixed
independently at the two receiver cuts. -/
def ReceiverStage (Γ : List ℕ) (p : ℕ) (D : Pat) : Prop :=
  GuardedReceiverStem Γ p D ∨ (Simple (p-1) D ∧ Clear Γ p D) ∨ Block Unbounded.Tape Γ p D

theorem ReceiverStage.block (u : Unbounded.Real Γ W)
    (w : Unbounded.Tape W) (lo : 3≤p) (hi : p≤W.length+1)
    (h : ReceiverStage Γ p (W.drop (p-1))) : Block Unbounded.Tape Γ p (W.drop (p-1)) := by
  rcases h with built|⟨simple,clear⟩|already
  · exact built.block
  · exact u.native_simple_clear_suffix w lo hi simple clear
  exact already

/-- Pay exact stage certificates, allowing the
simple-external stage to retain non-Tight passive
names. This requires no equality of different old
archives in the tested receiving worlds. -/
theorem minimum_head_fresh_with_receiver_stages
    (u : Unbounded.Real Γ W) (w : Unbounded.Tape W) (next : Valid (W++[r]))
    (high : 3≤hd r) (width : r.1.length=6) (step : r.2=3)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (least : ∀ x∈Γ,hd r≤x)
    (hz : Horizon Γ r) (fit : Fits r (spanRows W r))
    (fresh : History.needsTarget Γ W r)
    (stages :
      (cutHi r∈Γ → ReceiverStage Γ (History.receiving r) (W.drop (History.receiving r-1))) ∧
      (cutHi r∉Γ → ReceiverStage Γ (cutHi r) (W.drop (cutHi r-1)) ∧
        ReceiverStage (cutHi r::Γ) (History.receiving r) (W.drop (History.receiving r-1)))) :
    Ranked (W++[r]) := by
  have row := rowAt_last next
  have ⟨mem,hi,strict⟩ := History.step_three_upper row width step high
  obtain ⟨t,mt,off,late,above⟩ := fresh
  obtain ⟨_,tag⟩ := row_mem w.1 (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem tag)
  have eq := (History.fresh_image row width dom off late).1
  change act r (src t)=History.receiving r at eq
  rw [eq] at above
  have cap := (act_ren row high).low dom (by omega : src t≤cutLo r-1)
  change act r (src t)≤W.length at cap
  rw [eq] at cap
  have recvLo := hi.trans strict.le
  have stable := clean_stable w.1 w.2
  have hc : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have cutsR := cuts row
  by_cases saved : cutHi r∈Γ
  · have block := (stages.1 saved).block u w recvLo (by omega)
    have full := (u.saveAbove w.1 stable recvLo cap above).mpr block
    exact min_head_step_three_paid_rank full w next high width step (List.mem_cons_of_mem _ head)
      (List.mem_cons_of_mem _ cut) (by simp)
      (fun x m=>(List.mem_cons.mp m).elim (fun e=>e.symm ▸ hc.trans (cutsR.1.trans strict).le)
        (least _)) fit
  obtain ⟨onUpper,onRecv⟩ := stages.2 saved
  have on := (u.saveAbove w.1 stable hi (strict.le.trans cap) (hz _ mem hi saved)).mpr
    (onUpper.block u w hi (by omega))
  have b := onRecv.block on w recvLo (by omega)
  have full := (on.saveAbove w.1 stable recvLo cap
    (fun x m=>(List.mem_cons.mp m).elim (fun e=>e.symm ▸ strict) (above _))).mpr b
  exact min_head_step_three_paid_rank full w next high width step
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ head))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ cut)) (by simp)
    (fun x m=>by
      rcases List.mem_cons.mp m with rfl|m
      · omega
      rcases List.mem_cons.mp m with rfl|m
      · omega
      exact least _ m) fit

#print axioms native_simple_clear_block
#print axioms Real.native_simple_clear_suffix
#print axioms minimum_head_fresh_with_receiver_stages

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
