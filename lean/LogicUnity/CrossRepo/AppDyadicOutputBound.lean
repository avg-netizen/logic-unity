import LogicUnity.CrossRepo.AppDyadicCritical

/-! Quantitative calibration of the one-way bridge: the entire numeric
output fits under one value of Laver F, even for arbitrary mixed-width
literal tapes. -/
namespace LogicUnity.CrossRepo.AppDyadicOutputBound

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy AppMixedSuffix
open RawBLPWellFormed QiEvaluator

noncomputable def generator : Canonical := Quotient.mk termSetoid LTerm.gen

theorem uWord_canonical (H : Leveled) (n : ℕ) :
    uWord (canonicalAlgebra H) generator n = Quotient.mk termSetoid (uL n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uWord,ih]
    rfl

theorem kappa_eq_F (H : Leveled) (n : ℕ) :
    kappa (canonicalAlgebra H) generator n = sig H (uL n) := by
  rw [←crit_uWord,uWord_canonical]
  rfl

/-- Every numeric result gives an exponential lower bound on the
entry of F at length plus input. This is not a converse totality
theorem: the total-F hypothesis still supplies the algebra. -/
theorem pow_output_le_F (H : Leveled) {P : Raw.Pat} (v : Valid P) {m out : ℕ}
    (hm : 0<m) (co : Computes P m out) :
    2^out ≤ sig H (uL (m+P.length)) := by
  let A := canonicalAlgebra H
  let θ := AppSourceSupply.chart A generator m
  obtain ⟨ws,R,mono,lining,cap⟩ := AppSourceSupply.realize_valid A generator v hm
  have ne : ws ≠ [] := by
    have e := R.length_eq
    change P.length=ws.length at e
    have k := v.base_len
    intro h; rw [h,List.length_nil] at e; omega
  obtain ⟨j,lj⟩ : ∃ j, ws.getLast? = some j := by
    cases e : ws.getLast? with
    | none => exact (ne (List.getLast?_eq_none_iff.mp e)).elim
    | some j => exact ⟨j,rfl⟩
  let parent : Capped A := ⟨θ (P.length+1),j,rows_last_crit_lt R v mono lj⟩
  have wf : WellFounded (Capped.Below (E:=A)) :=
    AppSemanticEvaluator.observed_capped_wf laverLevels read (val_app H)
      (fun c => ⟨c,active_at_cap H c⟩)
  obtain ⟨u,hc,L⟩ := AppSemanticEvaluator.computes_lined wf parent P θ ws v mono R lj rfl m hm lining
  have same := hc.functional co
  rw [same] at L
  have bd := lin_nat A L
  have cap' : parent.top = sig H (uL (m+P.length)) := cap.trans (kappa_eq_F H _)
  rw [cap'] at bd
  omega

/-- Value bound along with unique totality, assuming Laver F is total. -/
theorem bounded_total_of_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    {P : Raw.Pat} (v : Valid P) {m : ℕ} (hm : 0<m) :
    ∃! out, Computes P m out ∧ 2^out ≤ sig (leveled_of_F h) (uL (m+P.length)) := by
  obtain ⟨out,co,uniq⟩ := total_of_F h v hm
  exact ⟨out,⟨co,pow_output_le_F (leveled_of_F h) v hm co⟩,fun _ z => uniq _ z.1⟩


private def firstSuccessor : Raw.Pat := Raw.base++[([0,1,2,3,4],2)]

private theorem firstSuccessor_valid : Valid firstSuccessor := by
  refine ⟨List.prefix_append ..,?_⟩
  intro i hi
  have b : i<3 := hi
  interval_cases i
  · change RowAt 1 ([0,1,2],1)
    exact ⟨by simp [RawOrderedCopy.Increasing,List.pairwise_cons],by decide,rfl,rfl,by simp [StepAllowed]⟩
  · change RowAt 2 ([0,1,2,3],1)
    exact ⟨by simp [RawOrderedCopy.Increasing,List.pairwise_cons],by decide,rfl,rfl,by simp [StepAllowed]⟩
  · change RowAt 3 ([0,1,2,3,4],2)
    exact ⟨by simp [RawOrderedCopy.Increasing,List.pairwise_cons],by decide,rfl,rfl,by simp [StepAllowed]⟩

/-- Exact first-successor control: the literal trace 1 → 2 → 8
forces F(4) ≥ 256. This is a small calibration, not a new record bound. -/
theorem first_successor_check (H : Leveled) : 256 ≤ sig H (uL 4) :=
  pow_output_le_F H firstSuccessor_valid (m:=1) (out:=8) (by decide)
    (eval_sound (fuel:=2) (by decide))

/-- Quantitative version of the cap argument: even a single
natural-number measure strictly falls on every semantic edge. -/
noncomputable def fuelKey {H : Leveled} (x : Capped (canonicalAlgebra H)) : ℕ :=
  2^(x.top+1)-laverLevels.val x.top (read x.word)

theorem fuelKey_lt {H : Leveled} {x y : Capped (canonicalAlgebra H)}
    (h : Capped.Below x y) : fuelKey x < fuelKey y := by
  rcases h with caps|⟨eq,t,h⟩
  · have le : 2^(x.top+1) ≤ 2^y.top :=
      pow_le_pow_right₀ (by decide) (Nat.succ_le_of_lt caps)
    have lb := laverLevels.bound y.top (read y.word)
    simp only [fuelKey,pow_succ] at *
    omega
  · have ax := active_at_cap H y.top x.word (eq ▸ x.active)
    have ay := active_at_cap H y.top y.word y.active
    have step : AppObserver.Application laverLevels (read x.word) (read y.word) := by
      refine ⟨read t, fun n => ?_⟩
      rw [h,val_app]
    have lt := AppObserver.rises laverLevels step ax ay
    have ub := laverLevels.bound y.top (read x.word)
    simp only [fuelKey,eq,pow_succ]
    omega

end LogicUnity.CrossRepo.AppDyadicOutputBound

#print axioms LogicUnity.CrossRepo.AppDyadicOutputBound.kappa_eq_F
#print axioms LogicUnity.CrossRepo.AppDyadicOutputBound.pow_output_le_F
#print axioms LogicUnity.CrossRepo.AppDyadicOutputBound.bounded_total_of_F

#print axioms LogicUnity.CrossRepo.AppDyadicOutputBound.first_successor_check
#print axioms LogicUnity.CrossRepo.AppDyadicOutputBound.fuelKey_lt
