import LogicUnity.CrossRepo.AppFirstMovingCap
import LogicUnity.CrossRepo.AppTopChart

/-! Test the positive moving observer fragment on the literal raw
limit. The actual step-three cap word always lies beyond its proven
same-cap shoulder. -/
namespace LogicUnity.CrossRepo.AppLimitObserverWall

open Proofs.III25 LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawBLPWellFormed RawTransientClosure RawCallOrder AppDyadicCritical AppDyadicBoundedPaths
open AppMovingObserver AppMovingRawLift AppFirstMovingCap AppMixedSuffix
open AppSourceSupply AppDyadicOutputBound

/-- If an earlier critical word maps the pivot k to the cap n, its
reverse depth must be at least one and a half times 2^k. The first
2^k active positions and the preserved finite shoulder do not fit. -/
theorem cap_word_minimum_depth (H : Leveled) (w : LTerm) {k : ℕ} (crit : sig H w<k) :
    let n := action H w k
    let d := 2^n-evalL n w
    2^k≤2*(d-2^k) := by
  intro n d
  let p := (2:ℕ)^k
  let N := (2:ℕ)^n
  let a := evalL n w
  have kn : k≤n :=
    le_act (canonicalAlgebra H) (Quotient.mk termSetoid w) k
  have an : a<N := by
    apply lt_of_le_of_ne (evalL_range n w).2
    intro h
    exact (crit.trans_le kn).not_ge ((sig_zero H w n).mp h)
  have ap : 0<a := (evalL_range n w).1
  have first : FirstHit N a p := period_at_image H w k
  obtain ⟨q,le,hq⟩ := exists_first_hit ap an
  have pd : p≤d := (firstHit_unique hq first) ▸ le
  have pp : 0<p := Nat.two_pow_pos k
  have ne : d≠p := by
    intro eq
    have ae : a=N-p := by dsimp [d,N,a] at *;omega
    have div : (2:ℕ)^k∣evalL n w := by
      change p∣a
      rw [ae]
      exact Nat.dvd_sub (pow_dvd_pow 2 kn) dvd_rfl
    exact crit.not_ge ((sig_zero H w k).mp ((eval_dvd w kn).mp div))
  let e := d-p
  have ep : 0<e := by dsimp [e];omega
  by_contra! small
  change 2*e<p at small
  have eb : e<p := by omega
  have fits : p+e<N := by dsimp [e,d,N,a] at *;omega
  have aEq : a=N-p-e := by dsimp [e,d,N,a] at *;omega
  have h : FirstHit N (N-p-e) p := aEq ▸ first
  exact (not_le_of_gt small) (small_period_after_boundary ep eb fits kn h)

/-- This is the actual last-row action, not a heuristic about the
size of a column chosen by the evaluator. -/
theorem limit_chart_observer_wall {H : Leveled} {B : ℕ} {P : Pat}
    (C : Chart H B P) (lim : Raw.case P=.limit) :
    2^(C.pins 2)≤2*(depth C.cap-2^(C.pins 2)) := by
  obtain ⟨Y,a,e,a3,aY⟩ := limit_node C.valid lim
  subst P
  obtain ⟨r,hr,row⟩ := C.rows.last C.last
  have eq : r=nodeRow a (Y.length+1) := by simpa using hr.symm
  subst r
  have actual : RowActs (canonicalAlgebra H) C.cap.word
      ([0,1,2,a,Y.length+1,Y.length+2].map C.pins) 3 := by
    simpa [nodeRow,show a≠0 by omega,Nat.add_assoc] using row
  have ct : (canonicalAlgebra H).crit C.cap.word=C.pins 0 := actual.1.2
  have cp : (canonicalAlgebra H).act C.cap.word (C.pins 2)=C.cap.top := by
    have q : (canonicalAlgebra H).act C.cap.word (C.pins 2)=C.pins (Y.length+2) :=
      actual.2 2 (by simp)
    simpa [C.top,Nat.add_assoc] using q
  have crit : sig H (read C.cap.word)<C.pins 2 := by
    rw [←canonical_critical_read,ct]
    exact C.mono (by decide)
  have main := cap_word_minimum_depth H (read C.cap.word) crit
  rw [←canonical_read_action,cp] at main
  exact main

theorem realized_limit_outside_shoulder {H : Leveled} {S : State H} {P : Pat}
    (R : Realized S P) (lim : Raw.case P=.limit) :
    2^(pivot H S.stage)≤2*(depth S.localCap-2^(pivot H S.stage)) := by
  have e : R.chart.pins 2=pivot H S.stage := by
    rw [R.low 2 (by decide)]
    unfold AppSourceSupply.chart sourceIndex pivot
    simp only [show ¬ (2 : ℕ)<2 by decide,if_false]
    congr 1
  have wall := limit_chart_observer_wall R.chart lim
  rwa [e,R.aligned] at wall

/-- The checked concrete first-limit family lifts at every width; its
parent is nevertheless beyond the bounded observer shoulder. -/
theorem first_literal_limit_test (H : Leveled) :
    ∃ S : State H,
      (2^(pivot H S.stage)≤2*(depth S.localCap-2^(pivot H S.stage))) ∧
      ∀ m, ∃ X : State H, AppMovingRawLift.Below X S ∧
        Nonempty (Realized X (AppRank.succPat (2^(m+1)))) := by
  have v : Valid AppTopFinite.firstLimit := valid_iff_syntax.mpr (by decide)
  obtain ⟨S,⟨R⟩⟩ := init H v
  exact ⟨S,realized_limit_outside_shoulder R (by decide),
    fun m => lift_raw R (AppTopFinite.firstLimit_child m)⟩

#print axioms cap_word_minimum_depth
#print axioms limit_chart_observer_wall
#print axioms first_literal_limit_test
end LogicUnity.CrossRepo.AppLimitObserverWall
