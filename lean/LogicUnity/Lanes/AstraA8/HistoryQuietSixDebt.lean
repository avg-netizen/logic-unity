import LogicUnity.Lanes.AstraA8.HistorySixSingleReceiverDebt

/-! A quiet one-input state cannot hide behind a
series of further paid remints. If it is unranked
it is already step-three Fresh with an unpaid
single actual receiver. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded (liveLowerReceipts)
variable {Γ : List ℕ} {W D : Pat} {p : ℕ} {q : R}

theorem Obstruction.one_input_quiet_is_fresh_debt
    (o : Obstruction Γ W q) (h : Horizon Γ q)
    (cap : arity q≤1) (quiet : liveLowerReceipts Γ W q=∅) :
    q.1.length=6 ∧ q.2=3 ∧ Raw.case (W++[q])=.M ∧ History.needsTarget Γ W q ∧
      ¬Block Γ (History.receiving q) (W.drop (History.receiving q-1)) := by
  have tape := o.2.2.six
  have w : Six W := six_closed.pre tape (List.prefix_append ..)
    (List.prefix_of_prefix_length_le tape.1.starts (List.prefix_append ..) o.1.base.1)
  have row := rowAt_last tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have se : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := se ▸ move
  have head := o.2.1 _ (head_mem row) high move.le
  have cut : cutLo q∈Γ := se ▸ o.2.1 _ (src_mem row) (se.symm ▸ high.trans strict.le) le_rfl
  have fit := bad_fit tape.1 o.2.2.pre o.2.2.start o.2.2.fail high
  have missing : Missing Γ W q := by
    by_contra no
    have paid (t : R) (mt : t∈spanRows W q) (old : src t < cutLo q) :
        act q (src t)≤2 ∨ act q (src t)∈Γ := by
      obtain ⟨_,rt⟩ := row_mem w.1 (sub_span mt)
      have dom := fit.dom _ mt _ (src_mem rt)
      by_cases prior : src t < hd q
      · rw [Loose.fix row prior]
        exact Worlds.saved_of_supported_left_for (sparse_six_real_eq.mp o.1) head cut strict
          ⟨dom,.inr (.inl ⟨t,mt,src_mem rt⟩)⟩ prior
      have band := act_band row dom (by omega)
      by_cases beyond : cutLo q < act q (src t)
      · exact .inr (Classical.byContradiction (fun absent=>no ⟨t,mt,old,beyond,absent⟩))
      exact .inr ((show act q (src t)=cutLo q by omega).symm ▸ cut)
    have out := six_paid_rank_or_native_charged_exit o.1 w tape high fit strict o.2.1 h paid
    rcases out with rank|move
    · exact o.2.2.fail ((ranked_iff_acc tape.1).mp rank.1)
    exact one_input_no_live_lower_no_charged_six_exit o.1 row high strict o.2.1 cap quiet move
  obtain ⟨width,cs⟩ := o.wide missing
  have step : q.2=3 := by have s := row.step;unfold StepAllowed arity at *;omega
  obtain ⟨t,mt,old,late,unpaid⟩ := missing
  obtain ⟨_,rt⟩ := row_mem w.1 (sub_span mt)
  have named := (act_old row old (strict.le.trans late.le) (by omega)).2
  have fresh : History.needsTarget Γ W q := ⟨t,mt,old,late,h _ named (by omega) unpaid⟩
  refine ⟨width,step,cs,fresh,?_⟩
  exact fun block=>o.2.2.fail ((ranked_iff_acc tape.1).mp
    (one_input_fresh_rank_single_receiver o.1 w tape high width fit o.2.1 strict fresh cap quiet block))

/-- Exact syntactic missing payment: a non-base old
field is neither saved nor allowed to be passive
above all earlier saves. -/
def SixClearConflict (Γ : List ℕ) (p : ℕ) (D : Pat) : Prop :=
  ∃ r∈D,∃ x∈r.1,3≤x ∧ x < p ∧ x∉Γ ∧ (x=src r ∨ ∃ y∈Γ,x≤y)

theorem sixClearConflict_iff : SixClearConflict Γ p D ↔ ¬Clear Γ p D := by
  constructor
  · rintro ⟨r,mr,x,mx,hi,lo,absent,source|⟨y,my,before⟩⟩ all
    · rcases all r mr x mx with low|paid|inside|free
      · omega
      · exact absent paid
      · omega
      exact free.2 source
    rcases all r mr x mx with low|paid|inside|free
    · omega
    · exact absent paid
    · omega
    exact before.not_gt (free.1 _ my)
  intro no
  unfold Clear at no
  push Not at no
  obtain ⟨r,mr,x,mx,hi,absent,lo,free⟩ := no
  refine ⟨r,mr,x,mx,by omega,by omega,absent,?_⟩
  by_cases eq : x=src r
  · exact .inl eq
  right
  have debt : ¬∀ y∈Γ,y<x := fun t=>eq (free t)
  push Not at debt
  exact debt

def SixPaymentOrigin (W : Pat) (p s h : ℕ) (σ : Stamp) : Prop :=
  ∃ t∈W.drop (p-1),src t=s ∧ hd t=h ∧ stamp t=σ

def NativeSixPaymentDebt (Γ : List ℕ) (W : Pat) (p : ℕ) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R), hd t∈Γ ∧ hd t < src t ∧ src t∈Γ ∧ src t < p ∧
    SixPaymentOrigin W p (src t) (hd t) (stamp t) ∧
    SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
    ReflTransGen (StepR rawStep) (W.take (p-1)++C++[t]) W ∧
    TransGen (StepR rawStep) (W.take (p-1)++C) W ∧ A (W.take (p-1)++C) ∧
    Block Γ p C ∧ Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
    Horizon (Γ.map g) (mapRow g t)

theorem failed_six_receiver_exact_debt (u : Real Γ W) (w : Six W)
    (lo : 3≤p) (hi : p≤W.length) (older : ∀ x∈Γ,x < p)
    (bad : ¬Block Γ p (W.drop (p-1))) :
    SixClearConflict Γ p (W.drop (p-1)) ∨ NativeSixPaymentDebt Γ W p := by
  by_cases clear : Clear Γ p (W.drop (p-1))
  · right
    let H := W.take (p-1)
    let D := W.drop (p-1)
    have join : H++D=W := List.take_append_drop ..
    have pin : H.length+1=p := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)];omega
    have origin t (mt : t∈D) (_ : src t≤H.length) :
        SixPaymentOrigin W p (src t) (hd t) (stamp t) := ⟨t,mt,rfl,rfl,rfl⟩
    obtain ⟨g,K,C,t,mv,cut,real,head,lt,source,ext,path,drop,rank,paid,o,hz,stampOrigin⟩ :=
      failed_clear_six_payment_marked pin lo (join.symm ▸ w) (join.symm ▸ u.base.2)
        older clear origin bad
    rw [join] at path drop
    exact ⟨g,K,C,t,head,lt,source,by omega,stampOrigin,mv,cut,real,
      path,drop,rank,paid,o,hz⟩
  exact .inl (sixClearConflict_iff.mpr clear)

theorem Obstruction.one_input_quiet_exact_debt
    (o : Obstruction Γ W q) (h : Horizon Γ q)
    (cap : arity q≤1) (quiet : liveLowerReceipts Γ W q=∅) :
    let p := History.receiving q
    q.1.length=6 ∧ q.2=3 ∧ History.needsTarget Γ W q ∧
      (SixClearConflict Γ p (W.drop (p-1)) ∨ NativeSixPaymentDebt Γ W p) := by
  obtain ⟨width,step,_,fresh,no⟩ := o.one_input_quiet_is_fresh_debt h cap quiet
  have w : Six W := six_closed.pre o.2.2.six (List.prefix_append ..)
    (List.prefix_of_prefix_length_le o.2.2.six.1.starts (List.prefix_append ..) o.1.base.1)
  have row := rowAt_last o.2.2.six.1
  have high := o.moving.1
  have fit := bad_fit o.2.2.six.1 o.2.2.pre o.2.2.start o.2.2.fail high
  obtain ⟨t,mt,old,late,before⟩ := fresh
  obtain ⟨_,rt⟩ := row_mem w.1 (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem rt)
  have eq : act q (src t)=History.receiving q := (History.fresh_image row width dom old late).1
  have lo : 3≤History.receiving q := by
    rw [←eq]
    have cmp : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
    omega
  have hi : History.receiving q≤W.length := eq ▸ (act_ren row high).low dom (by omega)
  exact ⟨width,step,⟨t,mt,old,late,before⟩,
    failed_six_receiver_exact_debt o.1 w lo hi (by rwa [←eq]) no⟩

#print axioms Obstruction.one_input_quiet_is_fresh_debt
#print axioms failed_six_receiver_exact_debt
#print axioms Obstruction.one_input_quiet_exact_debt
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
