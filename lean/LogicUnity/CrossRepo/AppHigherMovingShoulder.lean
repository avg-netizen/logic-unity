import LogicUnity.CrossRepo.AppFirstMovingCap

/-! At every higher moving cap, a whole initial segment of the
same-cap observer order is well-founded. It contains the finite
tail and the finite shoulder above the first moving dyadic power. -/
namespace LogicUnity.CrossRepo.AppHigherMovingShoulder

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical
open AppDyadicOutputBound AppSourceSupply AppMovingObserverBarrier AppMovingObserver
open AppMovingRawLift AppFirstMovingCap Ordinal
open scoped Ordinal

variable {H : Leveled} {r : ℕ}

noncomputable def railCap (H : Leveled) (r n : ℕ) : ℕ :=
  kappa (canonicalAlgebra H) generator (n+2+r)

structure OnRail (H : Leveled) (r : ℕ) where
  state : State H
  cap : state.localCap.top=railCap H r state.stage

private theorem railAct (n r : ℕ) :
    (canonicalAlgebra H).act (transition (canonicalAlgebra H) generator n)
      (railCap H r n)=railCap H r (n+1) := by
  unfold transition railCap
  rw [orbit_shift,if_neg (by omega)]
  congr 1
  omega

noncomputable def OnRail.next (X : OnRail H r) : OnRail H r :=
  ⟨X.state.next,by
    change (canonicalAlgebra H).act (transition (canonicalAlgebra H) generator X.state.stage)
      X.state.localCap.top=_
    rw [X.cap]
    exact railAct _ _⟩

noncomputable def OnRail.future (X : OnRail H r) : ℕ → OnRail H r
  | 0 => X
  | n+1 => (X.future n).next

theorem OnRail.future_state (X : OnRail H r) (d : ℕ) :
    (X.future d).state=X.state.future d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (X.future d).state.next=(X.state.future d).next
    rw [ih]

noncomputable def block (X : OnRail H r) : ℕ := 2^(pivot H X.state.stage)

def Banded (X : OnRail H r) : Prop :=
  2*(depth X.state.localCap-block X)<block X

noncomputable def valueKey (X : OnRail H r) : Ordinal.{0} :=
  if depth X.state.localCap<block X then (depth X.state.localCap : Ordinal)
  else ω+((depth X.state.localCap-block X : ℕ) : Ordinal)

private theorem pivot_lt_rail (X : OnRail H r) (rp : 0<r) :
    pivot H X.state.stage<X.state.localCap.top := by
  rw [X.cap]
  exact (kappa_strictMono _ _) (by omega : X.state.stage+2<X.state.stage+2+r)

private theorem transition_crit (X : OnRail H r) :
    sig H (read (transition (canonicalAlgebra H) generator X.state.stage)) = pivot H X.state.stage := by
  rw [←canonical_critical_read]
  exact crit_uWord (canonicalAlgebra H) generator (X.state.stage+2)

private theorem transition_pivot_next (X : OnRail H r) :
    action H (read (transition (canonicalAlgebra H) generator X.state.stage))
      (pivot H X.state.stage) = pivot H X.next.state.stage := by
  rw [←canonical_read_action]
  exact railAct X.state.stage 0

theorem band_preserved_next (X : OnRail H r) (rp : 0<r) (band : Banded X) :
    Banded X.next ∧ valueKey X.next=valueKey X := by
  let A := canonicalAlgebra H
  let t := transition A generator X.state.stage
  let k := X.state.localCap.top
  let l := action H (read t) k
  let d := depth X.state.localCap
  let b := block X
  let b' := block X.next
  have kc : pivot H X.state.stage<k := pivot_lt_rail X rp
  have crit : sig H (read t)=pivot H X.state.stage := transition_crit X
  have nk : X.next.state.localCap.top=l := by
    change A.act t k=l
    exact canonical_read_action H t k
  have readRule : depth X.next.state.localCap=2^l-observer H (read t) k (2^k-d) := by
    have w := (evalL_range k (read X.state.localCap.word)).2
    have eq : 2^k-d=evalL k (read X.state.localCap.word) := by
      change 2^k-(2^k-evalL k (read X.state.localCap.word))=evalL k (read X.state.localCap.word)
      omega
    unfold depth
    rw [nk,eq]
    change 2^l-evalL l (read (A.app t X.state.localCap.word))=_
    rw [canonical_eval_app,observe_app]
  have kl : k≤l := by
    change k≤action H (read t) k
    rw [←canonical_read_action]
    exact le_act A t k
  have grow : b<b' := Nat.pow_lt_pow_right (by decide) (kappa_lt_succ _ _ _)
  by_cases low : d<b
  · have eq : depth X.next.state.localCap=d := by
      rw [readRule]
      exact terminal_observer_depth (period_at_image H (read t) k)
        (evalL_range l (read t)).1 (evalL_range l (read t)).2 kc.le
        ((eval_dvd (read t) (kc.le.trans kl)).mpr
          ((sig_zero H _ _).mpr crit.ge)) low
    have newlow : depth X.next.state.localCap<block X.next := eq.symm ▸ low.trans grow
    refine ⟨?_,?_⟩
    · unfold Banded
      rw [eq,Nat.sub_eq_zero_of_le (low.trans grow).le]
      exact Nat.two_pow_pos _
    · rw [valueKey,if_pos newlow,valueKey,if_pos low,eq]
  · let e := d-b
    have de : d=b+e := (Nat.add_sub_of_le (not_lt.mp low)).symm
    have room : 2*e<b := band
    have eb : e<b := by omega
    have nd : depth X.next.state.localCap=b'+e := by
      rw [readRule,de]
      have dst := observer_finite_shoulder H (read t) kc eb
        (crit.symm ▸ room) (crit.symm ▸ kc.le)
      rw [transition_pivot_next X] at dst
      exact dst
    have newhigh : ¬depth X.next.state.localCap<block X.next := by
      rw [nd]; omega
    have sub : depth X.next.state.localCap-block X.next=e := by
      rw [nd,Nat.add_sub_cancel_left]
    refine ⟨?_,?_⟩
    · unfold Banded
      rw [sub]
      exact room.trans grow
    · rw [valueKey,if_neg newhigh,valueKey,if_neg low,sub]

theorem band_preserved_future (X : OnRail H r) (rp : 0<r) (band : Banded X) (d : ℕ) :
    Banded (X.future d) ∧ valueKey (X.future d)=valueKey X := by
  induction d with
  | zero => exact ⟨band,rfl⟩
  | succ d ih =>
    obtain ⟨b,e⟩ := band_preserved_next (X.future d) rp ih.1
    exact ⟨b,e.trans ih.2⟩

def SameCapBelow (X Y : OnRail H r) : Prop := AppMovingRawLift.Below X.state Y.state

theorem band_key_below {X Y : OnRail H r} (rp : 0<r) (band : Banded Y)
    (go : SameCapBelow X Y) : Banded X ∧ valueKey X<valueKey Y := by
  obtain ⟨d,stage,path⟩ := go
  let Z := Y.future d
  obtain ⟨bz,keyeq⟩ := band_preserved_future Y rp band d
  rw [←Y.future_state d] at stage path
  change X.state.stage=Z.state.stage at stage
  have cap : X.state.localCap.top=Z.state.localCap.top := by rw [X.cap,Z.cap,stage]
  have blockEq : block X=block Z := by simp only [block,stage]
  have lt := depth_lt_of_same_top cap path
  have less : depth X.state.localCap-block X ≤ depth Z.state.localCap-block Z := by
    rw [blockEq]
    exact Nat.sub_le_sub_right lt.le _
  refine ⟨?_,?_⟩
  · unfold Banded at bz ⊢
    exact (Nat.mul_le_mul_left _ less).trans_lt (blockEq.symm ▸ bz)
  · rw [←keyeq]
    by_cases low : depth Z.state.localCap<block Z
    · have lx : depth X.state.localCap<block X := blockEq.symm ▸ lt.trans low
      rw [valueKey,if_pos lx,valueKey,if_pos low]
      exact_mod_cast lt
    · by_cases lx : depth X.state.localCap<block X
      · rw [valueKey,if_pos lx,valueKey,if_neg low]
        exact (natCast_lt_omega0 _).trans_le (le_self_add ..)
      · rw [valueKey,if_neg lx,valueKey,if_neg low]
        apply add_lt_add_right
        have s : depth X.state.localCap-block X<depth Z.state.localCap-block Z := by
          rw [blockEq]
          rw [blockEq] at lx
          omega
        exact_mod_cast s

/-- This is an initial segment for all same-cap moves at the chosen
moving rail, not an artificially restricted collection of edges. -/
theorem band_accessible (X : OnRail H r) (rp : 0<r) : Banded X → Acc SameCapBelow X := by
  refine (InvImage.wf valueKey wellFounded_lt).induction
    (C:=fun x => Banded x → Acc SameCapBelow x) X ?_
  intro y ih sy
  exact .intro y (fun x go => ih x (band_key_below rp sy go).2 (band_key_below rp sy go).1)

#print axioms band_preserved_next
#print axioms band_accessible

end LogicUnity.CrossRepo.AppHigherMovingShoulder
