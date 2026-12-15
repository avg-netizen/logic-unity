import LogicUnity.CrossRepo.AppMovingRawLift

/-! The moving semantic order is well-founded through its first
moving cap. Actual all-width charts start strictly above that cap,
so this is a checked partial domain, not the missing global claim. -/
namespace LogicUnity.CrossRepo.AppFirstMovingCap

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths AppRibbonCopy
open AppMovingObserverBarrier AppMovingObserver AppMovingRawLift AppSourceSupply Ordinal
open scoped Ordinal

variable {H : Leveled}

noncomputable def pivot (H : Leveled) (n : ℕ) : ℕ :=
  kappa (canonicalAlgebra H) generator (n+2)

private theorem pivot_crit (n : ℕ) :
    (canonicalAlgebra H).crit (transition (canonicalAlgebra H) generator n)=pivot H n :=
  crit_uWord (canonicalAlgebra H) generator (n+2)

private theorem pivot_action (n : ℕ) :
    (canonicalAlgebra H).act (transition (canonicalAlgebra H) generator n) (pivot H n)
      =pivot H (n+1) := by
  unfold transition pivot
  rw [orbit_shift,if_neg (by omega)]

def Safe (S : State H) : Prop := S.localCap.top≤pivot H S.stage

noncomputable def depth (C : Capped (canonicalAlgebra H)) : ℕ :=
  2^C.top-evalL C.top (read C.word)

noncomputable def keyAt (n : ℕ) (C : Capped (canonicalAlgebra H)) : Ordinal.{0} :=
  if C.top<pivot H n then (fuelKey C : Ordinal) else ω+(depth C : Ordinal)

noncomputable def key (S : State H) : Ordinal.{0} := keyAt S.stage S.localCap

private theorem active_eval_lt (C : Capped (canonicalAlgebra H)) :
    evalL C.top (read C.word)<2^C.top := by
  apply lt_of_le_of_ne (evalL_range _ _).2
  intro eq
  have h := active_at_cap H C.top C.word C.active
  apply h
  change evalL C.top (read C.word) % 2^C.top=0
  rw [eq,Nat.mod_self]

private theorem fuel_eq (C : Capped (canonicalAlgebra H)) :
    fuelKey C=2^C.top+depth C := by
  have lt := active_eval_lt C
  unfold fuelKey depth
  change 2^(C.top+1)-(evalL C.top (read C.word) % 2^C.top)=_
  rw [Nat.mod_eq_of_lt lt,pow_succ]
  omega

theorem depth_lt_of_same_top {x y : Capped (canonicalAlgebra H)}
    (top : x.top=y.top) (go : Relation.TransGen Capped.Below x y) : depth x<depth y := by
  have stepFuel {u v : Capped (canonicalAlgebra H)}
      (path : Relation.TransGen Capped.Below u v) : fuelKey u<fuelKey v := by
    induction path with
    | single h => exact fuelKey_lt h
    | tail _ e ih => exact ih.trans (fuelKey_lt e)
  have fk := stepFuel go
  rw [fuel_eq x,fuel_eq y,top] at fk
  exact Nat.lt_of_add_lt_add_left fk

private theorem safe_key_edge {x y : Capped (canonicalAlgebra H)}
    (n : ℕ) (s : y.top≤pivot H n) (go : Capped.Below x y) :
    x.top≤pivot H n ∧ keyAt n x<keyAt n y := by
  have top : x.top≤y.top := go.elim (fun lt => lt.le) (fun e => e.1.le)
  have cap := top.trans s
  refine ⟨cap,?_⟩
  by_cases yh : y.top<pivot H n
  · rw [keyAt,if_pos (top.trans_lt yh),keyAt,if_pos yh]
    exact_mod_cast fuelKey_lt go
  · have ye := le_antisymm s (not_lt.mp yh)
    by_cases xh : x.top<pivot H n
    · rw [keyAt,if_pos xh,keyAt,if_neg yh]
      exact (natCast_lt_omega0 _).trans_le (le_self_add ..)
    · have eq : x.top=y.top := (le_antisymm cap (not_lt.mp xh)).trans ye.symm
      rw [keyAt,if_neg xh,keyAt,if_neg yh]
      apply add_lt_add_right
      exact_mod_cast depth_lt_of_same_top eq (.single go)

private theorem safe_key_path {x y : Capped (canonicalAlgebra H)}
    (n : ℕ) (go : Relation.TransGen Capped.Below x y) :
    y.top≤pivot H n → x.top≤pivot H n ∧ keyAt n x<keyAt n y := by
  induction go with
  | single e => exact fun s => safe_key_edge n s e
  | tail _ e ih =>
    intro s
    obtain ⟨mid,lt⟩ := safe_key_edge n s e
    obtain ⟨low,first⟩ := ih mid
    exact ⟨low,first.trans lt⟩

theorem safe_key_next {S : State H} (safe : Safe S) :
    Safe S.next ∧ key S.next=key S := by
  let A := canonicalAlgebra H
  let t := transition A generator S.stage
  have hc : A.crit t=pivot H S.stage := pivot_crit _
  have move : A.act t (pivot H S.stage)=pivot H (S.stage+1) := pivot_action _
  rcases eq_or_lt_of_le safe with eq|lt
  · have top : S.next.localCap.top=pivot H S.next.stage :=
      show A.act t S.localCap.top=pivot H (S.stage+1) by rw [eq,move]
    refine ⟨top.le,?_⟩
    have depth_eq : depth S.next.localCap=depth S.localCap := by
      have rd := reverse_key_at_critical_transport H t S.localCap.word
      rw [hc,←eq] at rd
      exact rd
    unfold key keyAt
    rw [if_neg (not_lt_of_ge top.ge),if_neg (not_lt_of_ge eq.ge),depth_eq]
  · have small : S.localCap.top<A.crit t := by rwa [hc]
    have fix : S.next.localCap.top=S.localCap.top := A.crit_fix t _ small
    have bound : S.next.localCap.top<pivot H S.next.stage := by
      change A.act t S.localCap.top<pivot H (S.stage+1)
      rw [←move]
      exact A.act_strictMono t lt
    refine ⟨bound.le,?_⟩
    have evalTop : evalL S.localCap.top (read t)=2^S.localCap.top :=
      (sig_zero H _ _).mpr ((canonical_critical_read H t) ▸ small.le)
    have evalKeep : evalL S.localCap.top (read S.next.localCap.word) =
        evalL S.localCap.top (read S.localCap.word) := by
      change evalL S.localCap.top (read (A.app t S.localCap.word))=_
      rw [canonical_eval_app]
      change Proofs.III25.value (2^S.localCap.top) (evalL S.localCap.top (read t))
        (evalL S.localCap.top (read S.localCap.word))=_
      rw [evalTop,(Proofs.III25.value_source _).top (evalL_range _ _).1 (evalL_range _ _).2]
    have fuel : fuelKey S.next.localCap=fuelKey S.localCap := by
      unfold fuelKey
      change 2^(S.next.localCap.top+1)-
          (evalL S.next.localCap.top (read S.next.localCap.word)%2^S.next.localCap.top)=_
      rw [fix,evalKeep]
      rfl
    unfold key keyAt
    rw [if_pos bound,if_pos lt,fuel]

theorem safe_key_future {S : State H} (safe : Safe S) (d : ℕ) :
    Safe (S.future d) ∧ key (S.future d)=key S := by
  induction d with
  | zero => exact ⟨safe,rfl⟩
  | succ d ih =>
    obtain ⟨s,e⟩ := safe_key_next ih.1
    exact ⟨s,e.trans ih.2⟩

theorem safe_key_below {X Y : State H} (s : Safe Y) (go : Below X Y) :
    Safe X ∧ key X<key Y := by
  obtain ⟨d,same,path⟩ := go
  obtain ⟨sy,eq⟩ := safe_key_future s d
  obtain ⟨low,lt⟩ := safe_key_path (Y.future d).stage path sy
  refine ⟨?_,?_⟩
  · unfold Safe
    rwa [same]
  · unfold key at *
    rw [same,←eq]
    exact lt

theorem safe_accessible (S : State H) : Safe S → Acc Below S := by
  refine (InvImage.wf key wellFounded_lt).induction (C:=fun s => Safe s → Acc Below s) S ?_
  intro y ih sy
  exact .intro y (fun x go => ih x (safe_key_below sy go).2 (safe_key_below sy go).1)

/-- A root or descendant that still supports all future widening
starts above the proved safe cap: its third pin is exactly that
cap and its last pin is strictly later. -/
theorem realized_outside_safe {S : State H} {P : Pat} (R : Realized S P) :
    pivot H S.stage<S.localCap.top := by
  have eq : R.chart.pins 2=pivot H S.stage := by
    rw [R.low 2 (by decide)]
    unfold AppSourceSupply.chart sourceIndex pivot
    simp only [show ¬ (2 : ℕ)<2 by decide,if_false]
    congr 1
  have hi := R.chart.valid.base_len
  have lt := R.chart.mono (show 2<P.length+1 by omega)
  rwa [eq,←R.chart.top,R.aligned] at lt

#print axioms safe_accessible
#print axioms realized_outside_safe
end LogicUnity.CrossRepo.AppFirstMovingCap
