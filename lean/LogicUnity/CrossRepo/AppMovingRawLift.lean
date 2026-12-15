import LogicUnity.CrossRepo.AppMovingObserver
import LogicUnity.CrossRepo.AppDyadicBoundedPaths

/-! All literal raw calls, with arbitrarily varying E indices, lift
into one moving-stage semantic relation. Its well-foundedness is
the remaining open input; no uniform finite cap is assumed. -/
namespace LogicUnity.CrossRepo.AppMovingRawLift

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open LogicUnity.Lanes.AstraA2 RawMacroLeaves RawBLPWellFormed RawCallOrder AppRibbonCopy AppMixedSuffix
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths
open AppMovingObserverBarrier AppSourceSupply

variable {H : Leveled} {P Q : Pat}

structure State (H : Leveled) where
  stage : ℕ
  localCap : Capped (canonicalAlgebra H)

noncomputable def State.next (S : State H) : State H :=
  let A := canonicalAlgebra H
  let t := transition A generator S.stage
  ⟨S.stage+1,⟨A.act t S.localCap.top,A.app t S.localCap.word,by
    rw [A.crit_app]
    exact A.act_strictMono t S.localCap.active⟩⟩

noncomputable def State.future (S : State H) : ℕ → State H
  | 0 => S
  | n+1 => (S.future n).next

theorem State.future_stage (S : State H) (d : ℕ) : (S.future d).stage=S.stage+d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (S.future d).stage+1=S.stage+(d+1)
    rw [ih,Nat.add_assoc]

/-- Comparing at any promoted stage is legitimate. The target
is represented at that stage, without pretending the numerical
cap or finite table stays fixed across promotions. -/
def Below (X Y : State H) : Prop :=
  ∃ d, X.stage=(Y.future d).stage ∧
    Relation.TransGen Capped.Below X.localCap (Y.future d).localCap

structure Realized (S : State H) (P : Pat) where
  chart : Chart H (S.stage+1) P
  aligned : chart.cap=S.localCap
  low : ∀ i≤2, chart.pins i=AppSourceSupply.chart (canonicalAlgebra H) generator (S.stage+1) i

private theorem rows_push {θ : ℕ → ℕ} {ws : List Canonical}
    (h : Rows (canonicalAlgebra H) θ P ws) (t : Canonical) :
    Rows (canonicalAlgebra H) ((canonicalAlgebra H).act t ∘ θ) P
      (ws.map ((canonicalAlgebra H).app t)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (by simpa only [List.map_map] using rowActs_app (canonicalAlgebra H) h t) ih

noncomputable def Realized.next {S : State H} (R : Realized S P) : Realized S.next P := by
  let A := canonicalAlgebra H
  let t := transition A generator S.stage
  let φ := A.act t ∘ R.chart.pins
  have keep (i : ℕ) (hi : i≤2) :
      φ i=AppSourceSupply.chart A generator (S.stage+1+1) i := by
    change A.act t (R.chart.pins i)=_
    rw [R.low i hi]
    exact AppOrbitGluing.chart_step_moving A generator (Nat.succ_pos _)
  have lining : LinedC A (φ 0) (S.stage+1+1) (φ 1) (φ 2) := by
    rw [keep 0 (by decide),keep 1 (by decide),keep 2 (by decide)]
    exact source_lined A generator (Nat.succ_pos _)
  have last : (R.chart.words.map (A.app t)).getLast? = some S.next.localCap.word := by
    rw [List.getLast?_map,R.chart.last,R.aligned]
    rfl
  have top : S.next.localCap.top=φ (P.length+1) := by
    change A.act t S.localCap.top=_
    rw [←R.aligned,R.chart.top]
    rfl
  exact ⟨⟨R.chart.valid,φ,(A.act_strictMono t).comp R.chart.mono,_,rows_push R.chart.rows t,
    S.next.localCap,last,top,lining⟩,rfl,keep⟩

noncomputable def Realized.future {S : State H} (R : Realized S P) (d : ℕ) : Realized (S.future d) P :=
  match d with
  | 0 => R
  | n+1 => (R.future n).next

theorem lift_raw {S : State H} (R : Realized S P) {j : ℕ}
    (run : rawStep P j=some Q) :
    ∃ X : State H, Below X S ∧ Nonempty (Realized X Q) := by
  let T := S.future j
  let U := R.future j
  have fits : j+1≤T.stage+1 := by
    dsimp [T]
    rw [State.future_stage]
    omega
  obtain ⟨D,_,rel,keep⟩ := U.chart.edge_semantic (dyadic_shortens H) run (fun _ => fits)
  let X : State H := ⟨T.stage,D.cap⟩
  exact ⟨X,⟨j,rfl,U.aligned ▸ rel⟩,⟨⟨D,rfl,fun i hi => (keep i hi).trans (U.low i hi)⟩⟩⟩

theorem init_exact (H : Leveled) (v : Valid P) :
    ∃ S : State H, S.stage=0 ∧ S.localCap.top=kappa (canonicalAlgebra H) generator (1+P.length) ∧
      Nonempty (Realized S P) := by
  let A := canonicalAlgebra H
  let θ := AppSourceSupply.chart A generator 1
  obtain ⟨ws,rows,mono,lining,cap⟩ := realize_valid A generator v (show 0<1 by decide)
  obtain ⟨w,wl⟩ : ∃ w, ws.getLast?=some w := by
    cases eq : ws.getLast? with
    | some w => exact ⟨w,rfl⟩
    | none =>
      have bad := rows.length_eq
      rw [List.getLast?_eq_none_iff.mp eq,List.length_nil] at bad
      have := v.base_len
      omega
  let C : Capped A := ⟨θ (P.length+1),w,rows_last_crit_lt rows v mono wl⟩
  exact ⟨⟨0,C⟩,rfl,cap,⟨⟨⟨v,θ,mono,ws,rows,C,wl,rfl,lining⟩,rfl,fun _ _ => rfl⟩⟩⟩

theorem init (H : Leveled) (v : Valid P) :
    ∃ S : State H, Nonempty (Realized S P) := by
  obtain ⟨S,_,_,h⟩ := init_exact H v
  exact ⟨S,h⟩

theorem raw_accessibility {S : State H} (a : Acc Below S) :
    ∀ P, Realized S P → Acc (StepR rawStep) P := by
  induction a with
  | intro S _ ih =>
    intro P R
    refine Acc.intro _ ?_
    rintro Q ⟨j,run⟩
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R run
    exact ih X go Q R'

/-- The remaining sufficient input is well-foundedness of the
moving semantic order on the realized roots. Total F supplies
all the chart transport and arbitrarily large E linings. -/
theorem general_rank_of_accessible_roots (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (wf : ∀ (S : State (leveled_of_F h)) P, Realized S P → Acc Below S) :
    ∀ P, Valid P → Ranked P := by
  intro P v
  obtain ⟨S,⟨R⟩⟩ := init (leveled_of_F h) v
  exact (ranked_iff_acc v).mpr (raw_accessibility (wf S P R) P R)

theorem general_rank_of_moving_wf (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (wf : WellFounded (Below (H:=leveled_of_F h))) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_accessible_roots h (fun S _ _ => wf.apply S)

#print axioms lift_raw
#print axioms general_rank_of_accessible_roots
#print axioms general_rank_of_moving_wf
end LogicUnity.CrossRepo.AppMovingRawLift
