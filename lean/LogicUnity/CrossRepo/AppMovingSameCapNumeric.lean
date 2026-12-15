import LogicUnity.CrossRepo.AppMovingCapDichotomy

/-! The same-cap observer order `SameCapLess` depends only on the
numeric key (stage, cap top, reverse depth). Transport acts on that key
by one explicit Laver-table map, which is strictly increasing and never
lowers the depth. Every admissible key is the key of a state, so
well-foundedness of `SameCapLess` on a rail-bounded segment is *exactly*
well-foundedness of one numeric relation on finite Laver-table data. -/
namespace LogicUnity.CrossRepo.AppMovingSameCapNumeric

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingObserver AppMovingRawLift AppFirstMovingCap
open AppMovingCapFrontier AppMovingCapDichotomy AppHigherMovingShoulder AppRibbonCopy
open Proofs.III25 (positiveResidue_identity)

variable {H : Leveled}

/-- The literal translating word at a stage. -/
noncomputable def tr (H : Leveled) (n : ℕ) : LTerm :=
  read (transition (canonicalAlgebra H) generator n)

/-- Transport of a cap top at stage `n`. -/
noncomputable def topMap (H : Leveled) (n k : ℕ) : ℕ := action H (tr H n) k

/-- Transport of a reverse depth at stage `n` and cap top `k`. -/
noncomputable def depthMap (H : Leveled) (n k d : ℕ) : ℕ :=
  2^(topMap H n k)-observer H (tr H n) k (2^k-d)

theorem top_next (S : State H) :
    S.next.localCap.top=topMap H S.stage S.localCap.top :=
  canonical_read_action H _ _

theorem depth_next (S : State H) :
    depth S.next.localCap=depthMap H S.stage S.localCap.top (depth S.localCap) := by
  let A := canonicalAlgebra H
  let t := transition A generator S.stage
  let k := S.localCap.top
  have w := (evalL_range k (read S.localCap.word)).2
  have eq : 2^k-depth S.localCap=evalL k (read S.localCap.word) := by
    change 2^k-(2^k-evalL k (read S.localCap.word))=evalL k (read S.localCap.word)
    omega
  unfold depthMap
  rw [eq,←top_next]
  unfold depth
  rw [top_next]
  change 2^(topMap H S.stage k)-evalL (topMap H S.stage k) (read (A.app t S.localCap.word))=_
  rw [canonical_eval_app]
  exact congrArg (fun x => 2^(topMap H S.stage k)-x) (observe_app H (tr H S.stage) _ k)

private theorem observer_le {n k y : ℕ} (yp : 0<y) (yk : y≤2^k) :
    observer H (tr H n) k y≤2^(topMap H n k) := by
  rcases eq_or_lt_of_le yk with e|lt
  · rw [e]; exact (observer_top H _ k).le
  · exact (observer_increases H _ k yp lt le_rfl).le.trans (observer_top H _ k).le

/-- Transport is strictly increasing on reverse depths. -/
theorem depthMap_lt {n k d d' : ℕ} (lt : d<d') (hk : d'<2^k) :
    depthMap H n k d<depthMap H n k d' := by
  have inc := observer_increases H (tr H n) k (x:=2^k-d') (y:=2^k-d)
    (by omega) (by omega) (by omega)
  have le := observer_le (H:=H) (n:=n) (k:=k) (y:=2^k-d) (by omega) (by omega)
  unfold depthMap
  omega

/-- Transport never lowers a reverse depth. -/
theorem le_depthMap {n k d : ℕ} (hk : d<2^k) : d≤depthMap H n k d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have a := ih (by omega)
    have b := depthMap_lt (H:=H) (n:=n) (k:=k) (show d<d+1 by omega) hk
    omega

/-- Below the stage's dyadic block (and at or above its pivot) the depth
is fixed by transport. -/
theorem depthMap_fix {n k d : ℕ} (kc : pivot H n≤k) (low : d<2^(pivot H n)) :
    depthMap H n k d=d := by
  have crit : sig H (tr H n)=pivot H n := by
    unfold tr
    rw [←canonical_critical_read]
    exact crit_uWord (canonicalAlgebra H) generator (n+2)
  have kl : k≤topMap H n k := by
    unfold topMap tr
    rw [←canonical_read_action]
    exact AppSourceSupply.le_act _ _ k
  exact terminal_observer_depth (period_at_image H (tr H n) k)
    (evalL_range _ (tr H n)).1 (evalL_range _ (tr H n)).2 kc
    ((eval_dvd (tr H n) (kc.trans kl)).mpr ((sig_zero H _ _).mpr crit.ge)) low

/-- Below the pivot the top is fixed and the depth is fixed. -/
theorem below_pivot_fix {n k d : ℕ} (kc : k<pivot H n) (hd : d<2^k) :
    topMap H n k=k ∧ depthMap H n k d=d := by
  have crit : sig H (tr H n)=pivot H n := by
    unfold tr
    rw [←canonical_critical_read]
    exact crit_uWord (canonicalAlgebra H) generator (n+2)
  have top : topMap H n k=k := action_fix H _ (crit ▸ kc)
  refine ⟨top,?_⟩
  have ev : evalL k (tr H n)=2^k := (sig_zero H _ k).mpr (crit ▸ kc.le)
  have top' : action H (tr H n) k=k := top
  unfold depthMap observer
  rw [top,top',ev,(Proofs.III25.value_source _).top (by omega)
    (by omega)]
  omega

/-! ### Iterated transport. -/

noncomputable def topIter (H : Leveled) (n k : ℕ) : ℕ → ℕ
  | 0 => k
  | e+1 => topMap H (n+e) (topIter H n k e)

noncomputable def depthIter (H : Leveled) (n k d : ℕ) : ℕ → ℕ
  | 0 => d
  | e+1 => depthMap H (n+e) (topIter H n k e) (depthIter H n k d e)

theorem future_top_depth (S : State H) (e : ℕ) :
    (S.future e).localCap.top=topIter H S.stage S.localCap.top e ∧
      depth (S.future e).localCap=depthIter H S.stage S.localCap.top (depth S.localCap) e := by
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih =>
    have st : (S.future e).stage=S.stage+e := State.future_stage S e
    refine ⟨?_,?_⟩
    · change (S.future e).next.localCap.top=_
      rw [top_next,st,ih.1]; rfl
    · change depth (S.future e).next.localCap=_
      rw [depth_next,st,ih.1,ih.2]; rfl

/-! ### The numeric relation. -/

/-- Numeric same-cap order on keys (stage, top, depth). -/
def NumLess (H : Leveled) (x y : ℕ × ℕ × ℕ) : Prop :=
  ∃ e, x.1=y.1+e ∧ x.2.1=topIter H y.1 y.2.1 e ∧ x.2.2<depthIter H y.1 y.2.1 y.2.2 e

noncomputable def key (S : State H) : ℕ × ℕ × ℕ := (S.stage,S.localCap.top,depth S.localCap)

theorem sameCapLess_iff {X Y : State H} : SameCapLess X Y ↔ NumLess H (key X) (key Y) := by
  constructor
  · rintro ⟨e,st,top,lt⟩
    obtain ⟨t,d⟩ := future_top_depth Y e
    exact ⟨e,by change X.stage=Y.stage+e; rw [st,State.future_stage],top.trans t,d ▸ lt⟩
  · rintro ⟨e,st,top,lt⟩
    obtain ⟨t,d⟩ := future_top_depth Y e
    refine ⟨e,?_,top.trans t.symm,d.symm ▸ lt⟩
    rw [State.future_stage]; exact st

/-- Keys of rail-bounded actual states. -/
def Admissible (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  x.2.1≤railCap H r x.1 ∧ 0<x.2.2 ∧ x.2.2<2^x.2.1

theorem depth_pos (C : Capped (canonicalAlgebra H)) : 0<depth C := by
  have h := active_at_cap H C.top C.word C.active
  have r := evalL_range C.top (read C.word)
  unfold depth
  by_contra z
  have e : evalL C.top (read C.word)=2^C.top := by omega
  apply h
  change evalL C.top (read C.word) % 2^C.top=0
  rw [e,Nat.mod_self]

theorem depth_lt_pow (C : Capped (canonicalAlgebra H)) : depth C<2^C.top := by
  have r := evalL_range C.top (read C.word)
  unfold depth
  omega

theorem key_admissible {r : ℕ} {S : State H} (u : Under r S) : Admissible H r (key S) :=
  ⟨u,depth_pos _,depth_lt_pow _⟩

/-- The state with a prescribed admissible key, using a literal shift word. -/
noncomputable def ofKey (x : ℕ × ℕ × ℕ) (pos : 0<x.2.2) (lt : x.2.2<2^x.2.1) : State H :=
  ⟨x.1,⟨x.2.1,Quotient.mk termSetoid (shiftWord (2^x.2.1-x.2.2-1)),by
    change sig H (shiftWord (2^x.2.1-x.2.2-1))<x.2.1
    by_contra! hi
    have e := (sig_zero H _ _).mpr hi
    rw [shiftWord_eval,Nat.sub_add_cancel (by omega),
      positiveResidue_identity (by omega) (by omega)] at e
    omega⟩⟩

theorem key_ofKey (x : ℕ × ℕ × ℕ) (pos : 0<x.2.2) (lt : x.2.2<2^x.2.1) :
    key (ofKey (H:=H) x pos lt)=x := by
  obtain ⟨n,k,d⟩ := x
  change 0<d at pos
  change d<2^k at lt
  change (n,k,2^k-evalL k (read (Quotient.mk termSetoid (shiftWord (2^k-d-1)))))=(n,k,d)
  rw [read_mk _ k,shiftWord_eval,Nat.sub_add_cancel (by omega),
    positiveResidue_identity (by omega) (by omega)]
  congr 2
  omega

/-- Exact numeric reformulation of the same-cap half on each rail. -/
theorem sameCap_wf_iff (H : Leveled) (r : ℕ) :
    WellFounded (fun (X Y : {S : State H // Under r S}) => SameCapLess X.val Y.val) ↔
      WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // Admissible H r x}) => NumLess H x.val y.val) := by
  constructor
  · intro wf
    let f (x : {x : ℕ × ℕ × ℕ // Admissible H r x}) : {S : State H // Under r S} :=
      ⟨ofKey x.val x.prop.2.1 x.prop.2.2,by
        have := key_ofKey (H:=H) x.val x.prop.2.1 x.prop.2.2
        change (key (ofKey (H:=H) x.val x.prop.2.1 x.prop.2.2)).2.1≤
          railCap H r (key (ofKey (H:=H) x.val x.prop.2.1 x.prop.2.2)).1
        rw [this]; exact x.prop.1⟩
    apply (InvImage.wf f wf).mono
    intro x y h
    change SameCapLess (ofKey (H:=H) x.val x.prop.2.1 x.prop.2.2)
      (ofKey (H:=H) y.val y.prop.2.1 y.prop.2.2)
    rw [sameCapLess_iff,key_ofKey,key_ofKey]
    exact h
  · intro wf
    let f (X : {S : State H // Under r S}) : {x : ℕ × ℕ × ℕ // Admissible H r x} :=
      ⟨key X.val,key_admissible X.prop⟩
    apply (InvImage.wf f wf).mono
    intro X Y h
    exact sameCapLess_iff.mp h

#print axioms depth_next
#print axioms depthMap_lt
#print axioms le_depthMap
#print axioms depthMap_fix
#print axioms below_pivot_fix
#print axioms sameCapLess_iff
#print axioms sameCap_wf_iff

end LogicUnity.CrossRepo.AppMovingSameCapNumeric
