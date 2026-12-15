import LogicUnity.CrossRepo.AppMovingCapFrontier

/-! Split a possible moving-order obstruction cleanly: infinitely
many strictly smaller transported caps, or a tail at one coherent
cap with strictly decreasing reverse observations. -/
namespace LogicUnity.CrossRepo.AppMovingCapDichotomy

open LogicUnity.TrackA AppDyadicCritical AppMovingRawLift AppMovingCapFrontier
open AppFirstMovingCap AppRibbonCopy AppMovingObserverBarrier AppDyadicOutputBound
open RawMacroLeaves RawBLPWellFormed RawCallOrder

variable {H : Leveled}

def CapLE (X Y : State H) : Prop :=
  ∃ d, X.stage=(Y.future d).stage ∧ X.localCap.top≤(Y.future d).localCap.top

def CapLT (X Y : State H) : Prop :=
  ∃ d, X.stage=(Y.future d).stage ∧ X.localCap.top<(Y.future d).localCap.top

def SameCapLess (X Y : State H) : Prop :=
  ∃ d, X.stage=(Y.future d).stage ∧ X.localCap.top=(Y.future d).localCap.top ∧
    depth X.localCap<depth (Y.future d).localCap

private theorem local_cap_le {X Y : Capped (canonicalAlgebra H)}
    (p : Relation.TransGen Capped.Below X Y) : X.top≤Y.top := by
  have one {x y : Capped (canonicalAlgebra H)} (h : Capped.Below x y) : x.top≤y.top :=
    h.elim (fun lt => lt.le) (fun e => e.1.le)
  induction p with
  | single h => exact one h
  | tail h e ih => exact ih.trans (one e)

theorem below_capLE {X Y : State H} (go : Below X Y) : CapLE X Y := by
  obtain ⟨d,stage,path⟩ := go
  exact ⟨d,stage,local_cap_le path⟩

theorem below_cap_or_observer {X Y : State H} (go : Below X Y) :
    CapLT X Y ∨ SameCapLess X Y := by
  obtain ⟨d,stage,path⟩ := go
  rcases eq_or_lt_of_le (local_cap_le path) with eq|lt
  · exact Or.inr ⟨d,stage,eq,depth_lt_of_same_top eq path⟩
  · exact Or.inl ⟨d,stage,lt⟩

private theorem state_next_lt {X Y : State H} (stage : X.stage=Y.stage)
    (h : X.localCap.top<Y.localCap.top) : X.next.localCap.top<Y.next.localCap.top := by
  let A := canonicalAlgebra H
  change A.act (transition A generator X.stage) X.localCap.top <
    A.act (transition A generator Y.stage) Y.localCap.top
  rw [stage]
  exact A.act_strictMono _ h

private theorem state_next_le {X Y : State H} (stage : X.stage=Y.stage)
    (h : X.localCap.top≤Y.localCap.top) : X.next.localCap.top≤Y.next.localCap.top := by
  let A := canonicalAlgebra H
  change A.act (transition A generator X.stage) X.localCap.top ≤
    A.act (transition A generator Y.stage) Y.localCap.top
  rw [stage]
  exact (A.act_strictMono _).monotone h

private theorem future_lt {X Y : State H} (stage : X.stage=Y.stage)
    (h : X.localCap.top<Y.localCap.top) (d : ℕ) :
    (X.future d).localCap.top<(Y.future d).localCap.top := by
  induction d with
  | zero => exact h
  | succ i ih =>
    exact state_next_lt (by rw [State.future_stage,State.future_stage,stage]) ih

private theorem future_le {X Y : State H} (stage : X.stage=Y.stage)
    (h : X.localCap.top≤Y.localCap.top) (d : ℕ) :
    (X.future d).localCap.top≤(Y.future d).localCap.top := by
  induction d with
  | zero => exact h
  | succ i ih =>
    exact state_next_le (by rw [State.future_stage,State.future_stage,stage]) ih

private theorem future_add (S : State H) (a b : ℕ) :
    (S.future a).future b = S.future (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change ((S.future a).future b).next=(S.future (a+b)).next
    rw [ih]

theorem capLE_trans {X Y Z : State H} (xy : CapLE X Y) (yz : CapLE Y Z) : CapLE X Z := by
  obtain ⟨d,s,x⟩ := xy
  obtain ⟨e,t,y⟩ := yz
  have q := future_le t y d
  rw [future_add] at q
  exact ⟨e+d,by rw [s,State.future_stage,State.future_stage,t,State.future_stage,Nat.add_assoc],x.trans q⟩

theorem capLE_capLT {X Y Z : State H} (xy : CapLE X Y) (yz : CapLT Y Z) : CapLT X Z := by
  obtain ⟨d,s,x⟩ := xy
  obtain ⟨e,t,y⟩ := yz
  have q := future_lt t y d
  rw [future_add] at q
  exact ⟨e+d,by rw [s,State.future_stage,State.future_stage,t,State.future_stage,Nat.add_assoc],x.trans_lt q⟩

theorem capLT_capLE {X Y Z : State H} (xy : CapLT X Y) (yz : CapLE Y Z) : CapLT X Z := by
  obtain ⟨d,s,x⟩ := xy
  obtain ⟨e,t,y⟩ := yz
  have q := future_le t y d
  rw [future_add] at q
  exact ⟨e+d,by rw [s,State.future_stage,State.future_stage,t,State.future_stage,Nat.add_assoc],x.trans_le q⟩

private theorem chain_le (w : ℕ → State H) (step : ∀ i, Below (w (i+1)) (w i))
    {i j : ℕ} (ij : i≤j) : CapLE (w j) (w i) := by
  induction ij with
  | refl => exact ⟨0,rfl,le_rfl⟩
  | step _ ih => exact capLE_trans (below_capLE (step _)) ih

theorem obstruction_dichotomy (w : ℕ → State H) (step : ∀ i, Below (w (i+1)) (w i)) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, CapLT (w (f (i+1))) (w (f i))) ∨
      ∃ N, ∀ i≥N, SameCapLess (w (i+1)) (w i) := by
  classical
  by_cases many : ∀ N, ∃ i≥N, CapLT (w (i+1)) (w i)
  · left
    choose q qN qlt using many
    let f : ℕ → ℕ := Nat.rec 0 (fun _ j => q j+1)
    have rise (i : ℕ) : f i<f (i+1) := Nat.lt_succ_of_le (qN _)
    refine ⟨f,strictMono_nat_of_lt_succ rise,?_⟩
    intro i
    change CapLT (w (q (f i)+1)) (w (f i))
    exact capLT_capLE (qlt _) (chain_le w step (qN _))
  · right
    push Not at many
    obtain ⟨N,no⟩ := many
    exact ⟨N,fun i hi => (below_cap_or_observer (step i)).resolve_left (no i hi)⟩

/-- Two separate well-foundedness theorems would now suffice. The
same-cap relation is deliberately stronger than actual application
descent, so this is only a sufficient test. -/
theorem moving_wf_of_two (top : WellFounded (CapLT (H:=H)))
    (depth : WellFounded (SameCapLess (H:=H))) : WellFounded (Below (H:=H)) := by
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  rcases obstruction_dichotomy w step with ⟨f,_,h⟩|⟨N,k⟩
  · exact (not_acc_iff_exists_descending_chain.mpr ⟨w ∘ f,rfl,h⟩) (top.apply (w (f 0)))
  · exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun i => w (N+i),rfl,fun i => by simpa only [Nat.add_assoc] using k (N+i) (by omega)⟩)
      (depth.apply (w (N+0)))

/-- A counterexample under total F gives one bounded-rail
obstruction of one of the two precise kinds. -/
theorem raw_failure_cap_or_observer (H : Leveled) (bad : ¬∀ P, Valid P → Ranked P) :
    ∃ (r : ℕ) (w : ℕ → State H), (∀ i, Under r (w i)) ∧
      ((∀ i, CapLT (w (i+1)) (w i)) ∨ (∀ i, SameCapLess (w (i+1)) (w i))) := by
  obtain ⟨r,w,under,step,_⟩ := failure_yields_bounded_cap_bad_stage_chain H bad
  rcases obstruction_dichotomy w step with ⟨f,_,go⟩|⟨N,go⟩
  · exact ⟨r,w ∘ f,fun i => under (f i),Or.inl go⟩
  · exact ⟨r,fun i => w (N+i),fun i => under (N+i),
      Or.inr (fun i => by simpa only [Nat.add_assoc] using go (N+i) (by omega))⟩

theorem general_rank_of_two_bounded (H : Leveled)
    (top : ∀ r, WellFounded (fun (X Y : {S : State H // Under r S}) => CapLT X.val Y.val))
    (readOrder : ∀ r, WellFounded (fun (X Y : {S : State H // Under r S}) => SameCapLess X.val Y.val)) :
    ∀ P, Valid P → Ranked P := by
  by_contra bad
  obtain ⟨r,w,under,go⟩ := raw_failure_cap_or_observer H bad
  let z (i : ℕ) : {S : State H // Under r S} := ⟨w i,under i⟩
  rcases go with t|k
  · exact (not_acc_iff_exists_descending_chain.mpr ⟨z,rfl,t⟩) ((top r).apply (z 0))
  · exact (not_acc_iff_exists_descending_chain.mpr ⟨z,rfl,k⟩) ((readOrder r).apply (z 0))

#print axioms raw_failure_cap_or_observer
#print axioms general_rank_of_two_bounded
#print axioms obstruction_dichotomy
#print axioms moving_wf_of_two

end LogicUnity.CrossRepo.AppMovingCapDichotomy
