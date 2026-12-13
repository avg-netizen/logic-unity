import LogicUnity.Lanes.AstraA8.HistorySixSingleReceiverPayment

/-! At a one-input read, a charged exit cannot go
forward. A strict rewind needs an actual live old
head, not merely an older receipt on the ledger. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded (liveLowerReceipts liveLowerReceipts_mem sparse_forward_interval_budget)
variable {Γ : List ℕ} {W : Pat} {q : R}

/-- This does not require the head to be the least
receipt. All older receipts can instead be dormant
on the actual read. -/
theorem one_input_no_live_lower_no_charged_six_exit
    (u : Real Γ W) (row : RowAt (W.length+1) q)
    (high : 3 ≤ hd q) (strict : hd q < cutLo q) (saved : Saved Γ q)
    (cap : arity q ≤ 1) (quiet : liveLowerReceipts Γ W q=∅) :
    ¬NativeChargedSixExit Γ W q := by
  rintro ⟨g,K,C,t,move,pin,_,_,on,bad,_,_,oldSrc⟩
  let r := mapRow (g∘act q) t
  have se : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (se.symm ▸ strict.le)
  have cut : cutLo q∈Γ := se ▸ saved _ (src_mem row) (se.symm ▸ high.trans strict.le) le_rfl
  have tr := rowAt_last bad.2.2.six.1
  have dom : OnRows (Dom q) (C++[t]) := fun a ma x mx=>(on a ma x mx).1
  have earlier : hd r < g (hd q) := by
    by_contra! after
    obtain ⟨a,b,lt,top,_,_,_⟩ := sparse_forward_interval_budget row high head move pin dom tr
      after bad.moving.2.1 oldSrc
    omega
  have ht : hd t∈t.1 := by
    have len := tr.nontrivial
    simp only [mapRow,List.length_map] at len
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have htRead := on t (by simp) _ ht
  have nm : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q (hd t)) :=
    .inr (.inr (.inr ⟨_,List.mem_map_of_mem (by simp : t∈C++[t]),List.mem_map_of_mem ht⟩))
  have mapped := (move.ren_comp pin (act_ren row high)).head t
  have prior : hd t < hd q := by
    by_contra! not
    have b := act_band row htRead.1 not
    rw [mapped] at earlier
    exact ((move.ren.cmp nm (.inr (.inl head))).mp earlier).not_ge (by omega)
  have actFix := Loose.fix row prior
  have nativeHigh : 3 ≤ hd t := by
    by_contra! low
    have gLow := move.fix (hd t) (by omega)
    have out := bad.moving.1
    rw [mapped] at out
    change 3 ≤ g (act q (hd t)) at out
    rw [actFix,gLow] at out
    omega
  have paid := (Worlds.saved_of_supported_left_for (sparse_six_real_eq.mp u)
    head cut strict htRead prior).resolve_left (by omega)
  have here : ∃ t0∈spanRows W q,hd t∈t0.1 := by
    rcases htRead.2 with small|found|later
    · omega
    · exact found
    omega
  have present := liveLowerReceipts_mem.mpr ⟨paid,prior,here⟩
  rw [quiet] at present
  simp at present

/-- An exact single receiver save closes a
one-input Fresh call as soon as there is no
older live head. The enlarged receipt list need
not satisfy the global whole-caller Horizon. -/
theorem one_input_fresh_rank_single_receiver
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (high : 3 ≤ hd q) (width : q.1.length=6) (fit : Fits q (spanRows W q))
    (saved : Saved Γ q) (strict : hd q < cutLo q)
    (fresh : History.needsTarget Γ W q)
    (cap : arity q ≤ 1) (quiet : liveLowerReceipts Γ W q=∅)
    (test : Block Γ (History.receiving q) (W.drop (History.receiving q-1))) :
    Ranked (W++[q]) := by
  have row := rowAt_last tape.1
  have ⟨real,rank⟩ := six_fresh_single_receiver_payment u w tape high width fit saved strict fresh test
  have hand : Saved (History.receiving q::Γ) q := fun x m lo hi=>List.mem_cons_of_mem _ (saved x m lo hi)
  have target : hd q ≤ History.receiving q := by
    obtain ⟨t,mt,old,late,_⟩ := fresh
    obtain ⟨_,tr⟩ := row_mem w.1 (sub_span mt)
    have eq := (History.fresh_image row width (fit.dom _ mt _ (src_mem tr)) old late).1
    change act q (src t)=History.receiving q at eq
    omega
  have now : liveLowerReceipts (History.receiving q::Γ) W q=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x mx
    obtain ⟨already,lt,used⟩ := liveLowerReceipts_mem.mp mx
    rcases List.mem_cons.mp already with rfl|prior
    · omega
    have h := liveLowerReceipts_mem.mpr ⟨prior,lt,used⟩
    rw [quiet] at h
    simp at h
  exact rank.resolve_right (one_input_no_live_lower_no_charged_six_exit real row high strict hand cap now)

theorem minimum_head_step_three_fresh_rank_single_receiver
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (high : 3 ≤ hd q) (width : q.1.length=6) (step : q.2=3)
    (fit : Fits q (spanRows W q)) (saved : Saved Γ q) (strict : hd q < cutLo q)
    (fresh : History.needsTarget Γ W q) (least : ∀ x∈Γ,hd q ≤ x)
    (test : Block Γ (History.receiving q) (W.drop (History.receiving q-1))) :
    Ranked (W++[q]) := by
  have cap : arity q ≤ 1 := by unfold arity;omega
  apply one_input_fresh_rank_single_receiver u w tape high width fit saved strict fresh cap _ test
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x m
  obtain ⟨paid,lt,_⟩ := liveLowerReceipts_mem.mp m
  exact lt.not_ge (least _ paid)

#print axioms one_input_no_live_lower_no_charged_six_exit
#print axioms one_input_fresh_rank_single_receiver
#print axioms minimum_head_step_three_fresh_rank_single_receiver
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
