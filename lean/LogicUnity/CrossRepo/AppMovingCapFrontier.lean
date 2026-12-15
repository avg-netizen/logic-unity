import LogicUnity.CrossRepo.AppHigherMovingShoulder

/-! Any counterexample to raw rank under total F produces one bad
semantic path confined below a *fixed finite orbit offset*, but
using unbounded stages on every tail. -/
namespace LogicUnity.CrossRepo.AppMovingCapFrontier

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths
open AppMovingObserverBarrier AppMovingRawLift AppHigherMovingShoulder AppSourceSupply AppRibbonCopy
open RawMacroLeaves RawBLPWellFormed

variable {H : Leveled}

def Under (r : ℕ) (S : State H) : Prop := S.localCap.top≤railCap H r S.stage

private theorem under_next {r : ℕ} {S : State H} (h : Under r S) : Under r S.next := by
  let A := canonicalAlgebra H
  change A.act (transition A generator S.stage) S.localCap.top≤railCap H r (S.stage+1)
  have u := (A.act_strictMono (transition A generator S.stage)).monotone h
  have eq : A.act (transition A generator S.stage) (railCap H r S.stage)=railCap H r (S.stage+1) := by
    unfold transition railCap
    rw [orbit_shift,if_neg (by omega)]
    congr 1
    omega
  exact eq ▸ u

theorem under_future {r : ℕ} {S : State H} (h : Under r S) (d : ℕ) :
    Under r (S.future d) := by
  induction d with
  | zero => exact h
  | succ _ ih => exact under_next ih

private theorem cap_mono {X Y : Capped (canonicalAlgebra H)}
    (go : Relation.TransGen Capped.Below X Y) : X.top≤Y.top := by
  have single {x y : Capped (canonicalAlgebra H)} (h : Capped.Below x y) : x.top≤y.top :=
    h.elim (fun lt => lt.le) (fun e => e.1.le)
  induction go with
  | single e => exact single e
  | tail _ e ih => exact ih.trans (single e)

theorem under_below {r : ℕ} {X Y : State H} (h : Under r Y) (go : Below X Y) :
    Under r X := by
  obtain ⟨d,eq,path⟩ := go
  unfold Under
  rw [eq]
  exact (cap_mono path).trans (under_future h d)

theorem root_rail (H : Leveled) {P : Pat} (v : Valid P) :
    ∃ S : State H, Under (P.length-1) S ∧ Nonempty (Realized S P) := by
  obtain ⟨S,stage,cap,rep⟩ := init_exact H v
  refine ⟨S,?_,rep⟩
  unfold Under railCap
  rw [stage,cap]
  have len := v.base_len
  exact le_of_eq (congrArg (kappa (canonicalAlgebra H) generator) (by omega))

/-- It would suffice to prove well-foundedness on each fixed finite
orbit-bounded initial segment, separately. -/
theorem general_rank_of_bounded_rails (H : Leveled)
    (wf : ∀ r, WellFounded (fun (X Y : {S : State H // Under r S}) => Below X.val Y.val)) :
    ∀ P, Valid P → Ranked P := by
  intro P v
  obtain ⟨S,above,⟨rep⟩⟩ := root_rail H v
  let r := P.length-1
  have lift (Z : {S : State H // Under r S})
      (a : Acc (fun (X Y : {S : State H // Under r S}) => Below X.val Y.val) Z) :
      Acc Below Z.val := by
    induction a with
    | intro z _ ih =>
      exact .intro z.val (fun x step => ih ⟨x,under_below z.prop step⟩ step)
  exact (ranked_iff_acc v).mpr (raw_accessibility (lift ⟨S,above⟩ ((wf r).apply _)) P rep)

private theorem stage_mono {X Y : State H} (go : Below X Y) : Y.stage≤X.stage := by
  obtain ⟨d,eq,_⟩ := go
  rw [eq,State.future_stage]
  exact Nat.le_add_right ..

private theorem finite_key_descent {X Y : State H} (same : X.stage=Y.stage) (go : Below X Y) :
    fuelKey X.localCap<fuelKey Y.localCap := by
  obtain ⟨d,eq,path⟩ := go
  rw [same,State.future_stage] at eq
  have z : d=0 := by omega
  subst d
  have down {x y : Capped (canonicalAlgebra H)} (p : Relation.TransGen Capped.Below x y) :
      fuelKey x<fuelKey y := by
    induction p with
    | single h => exact fuelKey_lt h
    | tail _ e ih => exact ih.trans (fuelKey_lt e)
  exact down path

theorem any_bad_chain_uses_unbounded_stages (w : ℕ → State H)
    (step : ∀ i, Below (w (i+1)) (w i)) (B N : ℕ) :
    ∃ i≥N, B < (w i).stage := by
  classical
  by_contra! cap
  let attained (j : ℕ) := ∃ i≥N, (w i).stage=j
  let k := Nat.findGreatest attained B
  obtain ⟨I,hn,eq⟩ : attained k :=
    Nat.findGreatest_spec (cap N le_rfl) ⟨N,le_rfl,rfl⟩
  have mono : Monotone (fun i => (w i).stage) :=
    monotone_nat_of_le_succ (fun i => stage_mono (step i))
  have const (i : ℕ) (hi : I ≤ i) : (w i).stage=k :=
    le_antisymm (Nat.le_findGreatest (cap i (hn.trans hi)) ⟨i,hn.trans hi,rfl⟩)
      (eq ▸ mono hi)
  let key (i : ℕ) := fuelKey (w (I+i)).localCap
  have down (i : ℕ) : key (i+1)<key i := by
    have e := (const (I+i+1) (by omega)).trans (const (I+i) (by omega)).symm
    simpa only [key,Nat.add_assoc] using finite_key_descent e (step (I+i))
  exact (not_acc_iff_exists_descending_chain.mpr ⟨key,rfl,down⟩) (wellFounded_lt.apply (key 0))

theorem failure_yields_bounded_cap_bad_stage_chain (H : Leveled)
    (bad : ¬∀ P, Valid P → Ranked P) :
    ∃ (r : ℕ) (w : ℕ → State H), (∀ i, Under r (w i)) ∧
      (∀ i, Below (w (i+1)) (w i)) ∧ ∀ B N, ∃ i≥N, B < (w i).stage := by
  classical
  push Not at bad
  obtain ⟨P,v,no⟩ := bad
  obtain ⟨S,cap,⟨rep⟩⟩ := root_rail H v
  have na : ¬Acc Below S := fun acc => no ((ranked_iff_acc v).mpr (raw_accessibility acc P rep))
  obtain ⟨w,zero,step⟩ := not_acc_iff_exists_descending_chain.mp na
  have under (i : ℕ) : Under (P.length-1) (w i) := by
    induction i with
    | zero => exact zero.symm ▸ cap
    | succ i ih => exact under_below ih (step i)
  exact ⟨_,w,under,step,any_bad_chain_uses_unbounded_stages w step⟩

#print axioms general_rank_of_bounded_rails
#print axioms any_bad_chain_uses_unbounded_stages
#print axioms failure_yields_bounded_cap_bad_stage_chain
end LogicUnity.CrossRepo.AppMovingCapFrontier
