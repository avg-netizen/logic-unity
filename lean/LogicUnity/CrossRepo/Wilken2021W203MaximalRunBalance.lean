import LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
namespace LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
noncomputable section

private theorem positive_source {g : Grid} {r : Grid} (E : stopZero g=some r) : g≠[[0]] := by
  intro Z
  simp [Z,stopZero] at E

theorem corrected_run_tracking_source (c d : IndexChain) (G : GuardedRegular c) (Td : Tracking d)
    {n : ℕ} (E : correctedRun n c.rows=some d.rows) : Tracking c := by
  induction n generalizing c with
  | zero =>
    have Q := Option.some.inj E
    have H : c=d := by cases c; cases d; cases Q; rfl
    exact H.symm ▸ Td
  | succ n ih =>
    cases A : stopZero c.rows with
    | none => simp [correctedRun,A] at E
    | some g =>
      have nz := positive_source A
      obtain ⟨b,F,Gb⟩ := corrected_step c G A
      have R : correctedRun n b.rows=some d.rows := by rwa [correctedRun,A,Option.bind_some,← F] at E
      have B : ec c=some b.rows := by rwa [stopZero_agrees nz,nextRows_eq_ec,← F] at A
      exact tracking_parent c b B (ih b Gb R)

theorem maximal_tracking_run_balance (c d : IndexChain) (G : GuardedRegular c) (Td : Tracking d)
    {n : ℕ} (E : correctedRun n c.rows=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd+(if n=0 then 0 else stepGap c.rows)=value fixedOps c.rows+dc := by
  induction n generalizing c with
  | zero =>
    have Q := Option.some.inj E
    obtain ⟨dc,C⟩ := repaired_depth_defined c G (corrected_run_tracking_source c d G Td E)
    exact ⟨dc,dc,C,Q ▸ C,by rw [← Q,if_pos rfl,add_zero]⟩
  | succ n ih =>
    have Tc := corrected_run_tracking_source c d G Td E
    cases A : stopZero c.rows with
    | none => simp [correctedRun,A] at E
    | some g =>
      have nz := positive_source A
      obtain ⟨b,F,Gb⟩ := corrected_step c G A
      have R : correctedRun n b.rows=some d.rows := by rwa [correctedRun,A,Option.bind_some,← F] at E
      have B : ec c=some b.rows := by rwa [stopZero_agrees nz,nextRows_eq_ec,← F] at A
      have Tb := corrected_run_tracking_source b d Gb Td R
      obtain ⟨dc,db,C,Fb,H⟩ := maximal_tracking_step_balance c b G Tc nz Tb B
      obtain ⟨db',dd,Fb',Dd,H'⟩ := ih b Gb R
      have same : db'=db := Option.some.inj (Fb'.symm.trans Fb)
      have K := maximal_child_gap_zero c b G nz B
      have tail : value fixedOps d.rows+dd=value fixedOps b.rows+db := by simp [K,same] at H'; exact H'
      refine ⟨dc,dd,C,Dd,?_⟩
      rw [tail,if_neg n.succ_ne_zero]
      exact H

theorem maximal_tracking_total_not_increase (c d : IndexChain) (G : GuardedRegular c) (Td : Tracking d)
    {n : ℕ} (E : correctedRun n c.rows=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd ≤ value fixedOps c.rows+dc := by
  obtain ⟨dc,dd,C,D,F⟩ := maximal_tracking_run_balance c d G Td E
  exact ⟨dc,dd,C,D,F ▸ le_self_add⟩

theorem maximal_tracking_total_when_no_gap (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Z : stepGap c.rows=0) :
    let out := maximalTracking c G T
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+dc := by
  let out := maximalTracking c G T
  have L := maximalTracking_spec c G T
  obtain ⟨dc,dd,C,D,F⟩ := maximal_tracking_run_balance c out.2 G L.2.1 L.1
  exact ⟨dc,dd,C,D,by simpa [Z] using F⟩

theorem chi_one_380_7a (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v : O)
    (S : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    let out := maximalTracking c G T
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+dc ∧
      value fixedOps c.rows+dc=value fixedOps (setLast c.rows (v+1)) := by
  let i := p.length+1
  let j := pre.length+1
  have len : c.rows.length=i := by simp [S,i]
  have W : (rowAt c.rows i).length=j+1 := by simp [S,i,j,rowAt,Nat.add_assoc]
  have last : lastEnd c.rows i=tEnd v := by simp [S,i,lastEnd,rowAt]
  have a : (maxBase c.rows i).value=tEnd u := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (W.symm ▸ (by dsimp [j]; omega : 1 < j+1)),W,Nat.add_sub_cancel]
    simp [S,i,j,endpoint,nth,entryAt]
  have gap : stepGap c.rows=0 := by
    unfold stepGap
    rw [len]
    dsimp only
    rw [W,if_neg (by dsimp [j]; omega : ¬j+1≤1),a,last,if_pos Sub,χ]
    simp
  obtain ⟨dc,dd,C,D,B⟩ := maximal_tracking_total_when_no_gap c G T gap
  obtain ⟨dc',E,A⟩ := grid_depth_successor c G T nz p pre u v S Sub
  have Q : dc'=dc := Option.some.inj (E.symm.trans C)
  exact ⟨dc,dd,C,D,B,by rw [← Q]; exact A.symm⟩

#print axioms corrected_run_tracking_source
#print axioms maximal_tracking_run_balance
#print axioms maximal_tracking_total_not_increase
#print axioms chi_one_380_7a
end
end LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
