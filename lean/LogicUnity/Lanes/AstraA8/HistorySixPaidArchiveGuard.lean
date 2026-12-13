import LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalence
import LogicUnity.Lanes.AstraA8.HistoryArchiveMassGuard

/-! Apply the paid live-mass accounting to the
actual Clean Six saved worlds of HardFresh. There
is no appeal to their unbounded-width counterparts:
every realized successor witnesses Six again. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded (Due Paid due_mem Carries ActualDonorOrigin lowerReceipts lowerReceipts_strict lowerReceipts_card_map
  paid_past paid_contains paid_horizon liveMass liveLowerReceipts liveLowerReceipts_after_payment
  LiveMassDescends archiveMassGuard archiveMassWitness archiveMassGuard_iff_bound
  archiveDormantWitness_complete native_charged_live_mass_for)
variable {Γ : List ℕ} {W : Pat} {q : R} {p n : ℕ}

def NativeChargedSixExit (Γ : List ℕ) (W : Pat) (q : R) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
    let T := mapRow (g∘act q) t
    let Y := K++C.map (mapRow (g∘act q))
    SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g ∧
    K.length+1=g (W.length+1) ∧
    TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
      (W.take (cutLo q-1)++spanRows W q) ∧
    ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
    OnRows (available W q) (C++[t]) ∧
    Obstruction (Γ.map g) Y T ∧ Horizon (Γ.map g) T ∧
    ((lowerReceipts (Γ.map g) (hd T)).card < (lowerReceipts Γ (hd q)).card ∨ arity T < arity q) ∧
    src t < cutLo q

theorem six_plan_iff_paid (u : Worlds.Real Six Γ W) (s : Six W)
    (v : RowAt n q) (h : Horizon Γ q) (pW : p≤W.length) :
    Worlds.Plan Six W Γ (Due Γ q p) ↔ Worlds.Real Six (Paid Γ q p) W := by
  apply u.plan_iff s.1 (clean_stable s.1 s.2.1)
  · exact v.increasing.filter _
  intro x hx
  obtain ⟨m,lo,le,no⟩ := due_mem.mp hx
  exact ⟨lo,le.trans pW,h _ m lo no⟩

theorem six_paid_outcome_of_offer
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (big : 3≤hd q) (fit : Fits q (spanRows W q))
    (strict : hd q < cutLo q) (saved : Saved Γ q)
    (off : Admitted Γ (W.take (cutLo q-1)).length (available W q) (act q))
    (paid : ∀ t∈spanRows W q,src t < cutLo q → act q (src t)≤2 ∨ act q (src t)∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    (Ranked (W++[q]) ∧ Real Γ Y) ∨ NativeChargedSixExit Γ W q := by
  intro Y
  by_cases debt : NativeChargedSixExit Γ W q
  · exact .inr debt
  left
  have row := rowAt_last tape.1
  have c : 3≤cutLo q := big.trans strict.le
  have mainSrc : src q=cutLo q := if_neg (by omega)
  have hc : hd q∈Γ := saved _ (head_mem row) big (by rw [mainSrc];exact strict.le)
  have cc : cutLo q∈Γ := by
    have e := saved _ (src_mem row) (by rw [mainSrc];exact c) le_rfl
    rwa [mainSrc] at e
  let H := W.take (cutLo q-1)
  let D := spanRows W q
  have hlen : H.length=cutLo q-1 := by
    unfold H
    rw [List.length_take,Nat.min_eq_left (by have := (u.bound cc).2;omega)]
  have ro : Ren H.length W.length (Dom q) (act q) := by rw [hlen];exact act_ren row big
  have F : Ren H.length W.length (available W q) (act q) :=
    ⟨ro.baseLen,ro.le,fun x z=>⟨ro.small x z,.inl z⟩,ro.fix,
      fun x z=>⟨ro.high x z,.inr (.inr (by omega))⟩,ro.shift,fun a b e=>ro.lt a.1 b.1 e⟩
  let E := fun p b shape =>(act q p≤2 ∨ act q p∈Γ) ∧ ActualDonorOrigin W q p b shape
  have mark : Mark H.length (available W q) E D := by
    refine ⟨fun t mt x mx=>⟨fit.dom _ mt _ mx,.inr (.inl ⟨t,mt,mx⟩)⟩,?_⟩
    intro t mt small
    exact ⟨paid _ mt (by rw [hlen] at small;omega),⟨t,mt,rfl,rfl,rfl⟩⟩
  have test : Exits E Γ W.length H D (available W q) (act q) := by
    intro g K C t move len ctx bad path _ _ on _ ext orig se _ used
    let r := mapRow (g∘act q) t
    have bound (x : ℕ) (m : x∈Γ) : g x < g (W.length+1) :=
      move.lt (.inr (.inl m)) (.inr (.inr (.inl le_rfl))) (by have := (u.bound m).2;omega)
    have hz : Horizon (Γ.map g) r := by
      intro y my ly absent x mx
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      obtain ⟨y,d,byy,rfl⟩ := used y my (ge.trans_lt (bound _ m))
      rcases off y d.1 byy with low|v|high
      · rw [move.fix _ low] at ly;omega
      · exact absent (List.mem_map_of_mem v)
      exact ge.not_gt (move.lt (.inr (.inl m)) d.2 (high _ m))
    have ps : src r∈Γ.map g := by
      rcases orig.1 with sm|m
      · have low : src r≤2 := by rw [se,move.fix _ sm];exact sm
        exact (no_base_exit low bad.bad).elim
      exact se.symm ▸ List.mem_map_of_mem m
    have keep : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra no
      exact le.not_gt (hz y my ly no _ ps)
    obtain ⟨high,moving,_⟩ := Sparse.moving ctx ps bad
    have rRow := rowAt_last bad.six.1
    have hMem := keep _ (head_mem rRow) high moving.le
    have onto : OnRows (Dom q) (C++[t]) := fun r mr x mx=>(on r mr x mx).1
    have charged := Worlds.sparse_external_exit_earlier_or_arity row big hc onto move
      rRow moving (by rw [hlen] at ext;omega)
    have cost : (lowerReceipts (Γ.map g) (hd r)).card < (lowerReceipts Γ (hd q)).card ∨ arity r < arity q := by
      rcases charged with older|less
      · left
        have order : Carries Γ g := fun _ a _ b=>move.lt (.inr (.inl a)) (.inr (.inl b))
        have cut := lowerReceipts_strict hMem older
        rwa [lowerReceipts_card_map order hc] at cut
      exact .inr less
    exact debt ⟨g,K,C,t,move,len,path,orig.2,on,⟨ctx,keep,bad⟩,hz,cost,
      by rw [hlen] at ext;omega⟩
  have pre : H++D<+:W := by
    unfold H D spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have bh : base<+:H := List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have start := bh.trans (List.prefix_append H D)
  have cert := action F bh (w.1.prefix start pre) (clean_pre w.2.1 pre)
    (acc_pre w.1 w.2.1 u.base.2 start pre) mark off
    (fun _ _ _ e _ _=>e.1) test
  have run := m_run tape.1 w.2.1 big fit
  have realStep : StepR rawStep Y (W++[q]) := by
    refine ⟨0,?_⟩
    rw [rawStep,high_case tape.1 big fit]
    exact run
  have vY := six_closed.step tape realStep
  have rank := u.extend cert vY
  refine ⟨(ranked_iff_acc tape.1).mpr (.intro _ ?_),rank⟩
  rintro Z ⟨i,e⟩
  rw [step_M (high_case tape.1 big fit) run e]
  exact rank.base.2

theorem six_paid_rank_or_native_charged_exit
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (big : 3≤hd q) (fit : Fits q (spanRows W q))
    (strict : hd q < cutLo q) (saved : Saved Γ q) (horizon : Horizon Γ q)
    (paid : ∀ t∈spanRows W q,src t < cutLo q → act q (src t)≤2 ∨ act q (src t)∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    (Ranked (W++[q]) ∧ Real Γ Y) ∨ NativeChargedSixExit Γ W q := by
  have row := rowAt_last tape.1
  have source : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) big (source.symm ▸ strict.le)
  have cut : cutLo q∈Γ := source ▸ saved _ (src_mem row) (source.symm ▸ big.trans strict.le) le_rfl
  exact six_paid_outcome_of_offer u w tape big fit strict saved (offer u cut row big head strict horizon) paid

theorem Obstruction.full_paid_native_six_exit (o : Obstruction Γ W q) (h : Horizon Γ q)
    (w : Six W) (plan : Worlds.Plan Six W Γ (Due Γ q W.length)) :
    NativeChargedSixExit (Paid Γ q W.length) W q := by
  let Δ := Paid Γ q W.length
  obtain ⟨high,moving,_⟩ := o.moving
  have t := o.2.2.six
  have row := rowAt_last t.1
  have fit := bad_fit t.1 o.2.2.pre o.2.2.start o.2.2.fail high
  have eq : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := eq ▸ moving
  have head := o.2.1 _ (head_mem row) high moving.le
  have ctx : Real Δ W := sparse_six_real_eq.mpr
    ((six_plan_iff_paid (sparse_six_real_eq.mp o.1) w row h le_rfl).mp plan)
  have paid (r : R) (mr : r∈spanRows W q) (old : src r < cutLo q) :
      act q (src r)≤2 ∨ act q (src r)∈Δ := by
    obtain ⟨_,v⟩ := row_mem w.1 (sub_span mr)
    have dom := fit.dom _ mr _ (src_mem v)
    by_cases early : src r < hd q
    · have cap : cutLo q∈Γ := by
        have b := o.2.1 _ (src_mem row) (by rw [eq];omega) le_rfl
        rwa [eq] at b
      rw [Loose.fix row early]
      exact (Worlds.saved_of_supported_left_for (sparse_six_real_eq.mp o.1) head cap strict
        ⟨dom,.inr (.inl ⟨r,mr,src_mem v⟩)⟩ early).imp_right (fun v=>paid_contains v)
    by_cases small : act q (src r)≤2
    · exact .inl small
    have band := act_band row dom (by omega)
    have low := (act_ren row high).low dom (by omega : src r≤cutLo q-1)
    exact .inr (paid_past ((act_old row old (strict.le.trans band) (by omega)).2) (by omega) low)
  have big := six_paid_rank_or_native_charged_exit ctx w t high fit strict
    (fun x m a b=>paid_contains (o.2.1 x m a b)) (paid_horizon h) paid
  exact big.resolve_left (fun h=>o.2.2.fail ((ranked_iff_acc t.1).mp h.1))

/-- A fully paid Clean Six obstruction either
spends live mass, or its genuine next Clean Six
archive supplies a concrete newly activated
receipt not read on the transported side. -/
theorem Obstruction.six_full_paid_archive_guard
    (o : Obstruction Γ W q) (h : Horizon Γ q) (w : Six W)
    (plan : Worlds.Plan Six W Γ (Due Γ q W.length)) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      let Δ := Paid Γ q W.length
      let r := mapRow (g∘act q) t
      let D := C.map (mapRow (g∘act q))
      let L := (liveLowerReceipts Γ W q).image g
      Carries Δ g ∧
      TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
        (W.take (cutLo q-1)++spanRows W q) ∧
      ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
      Obstruction (Δ.map g) (K++D) r ∧ Horizon (Δ.map g) r ∧
      ((archiveMassGuard (Δ.map g) L K D r=true ∧ LiveMassDescends Γ W q (Δ.map g) (K++D) r) ∨
        ∃ y s,archiveMassWitness (Δ.map g) L K D r=some (y,s)) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.six.1
  obtain ⟨high,move,_⟩ := o.moving
  have head := o.2.1 _ (head_mem row) high move.le
  have e : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := e ▸ move
  have keep : Saved Δ q := fun x m hi lo=>paid_contains (o.2.1 x m hi lo)
  have real := (six_plan_iff_paid (sparse_six_real_eq.mp o.1) w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h head
  obtain ⟨g,K,C,t,shift,pin,desc,origin,used,bad,hz,charge,oldSrc⟩ := o.full_paid_native_six_exit h w plan
  let r := mapRow (g∘act q) t
  let D := C.map (mapRow (g∘act q))
  let L := (liveLowerReceipts Γ W q).image g
  have ord : Carries Δ g := fun _ mx _ my=>shift.lt (.inr (.inl mx)) (.inr (.inl my))
  refine ⟨g,K,C,t,ord,desc,origin,bad,hz,?_⟩
  by_cases good : archiveMassGuard (Δ.map g) L K D r=true
  · left
    refine ⟨good,?_⟩
    have rTag := rowAt_last bad.2.2.six.1
    have cap : arity r≤2 := by
      have width := bad.2.2.six.2.2 r (List.mem_append_right _ (List.mem_singleton_self _))
      have leg := rTag.step
      change StepAllowed r.1.length r.2 at leg
      unfold StepAllowed arity at *
      omega
    have inner := (archiveMassGuard_iff_bound (fun _ m=>(bad.1.bound m).1) bad.2.2.pre).mp good
    have out := native_charged_live_mass_for real row high strict keep shift pin used oldSrc
      (sparse_six_real_eq.mp bad.1) bad.2.2.six.1 bad.moving.1 bad.moving.2.1 charge cap
      (by rw [same];exact inner)
    unfold LiveMassDescends liveMass at out ⊢
    rwa [same] at out
  right
  exact archiveDormantWitness_complete (Bool.eq_false_iff.mpr good)

#print axioms six_plan_iff_paid
#print axioms six_paid_rank_or_native_charged_exit
#print axioms Obstruction.full_paid_native_six_exit
#print axioms Obstruction.six_full_paid_archive_guard
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
