import LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth

namespace LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases (Pos)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
noncomputable section

theorem critical_invariant_corrected_run (c : IndexChain) (G : GuardedRegular c)
    {n : ℕ} {r : Grid} (E : correctedRun n c.rows=some r) (p : Pos) :
    CriticalAt r p ↔ CriticalAt c.rows p := by
  induction n generalizing c with
  | zero =>
    have h : c.rows=r := Option.some.inj E
    rw [h]
  | succ n ih =>
    cases S : stopZero c.rows with
    | none => simp [correctedRun,S] at E
    | some d =>
      obtain ⟨t,T,J⟩ := corrected_step c G S
      have E' : correctedRun n t.rows=some r := by simpa [correctedRun,S,T] using E
      have nz : c.rows≠[[0]] := by intro z; simp [z,stopZero] at S
      have A : ec c=some t.rows := by
        rw [stopZero_agrees nz,nextRows_eq_ec,← T] at S
        exact S
      rw [ih t J E']
      cases K : indexOf c with
      | none => simp [ec,K] at A
      | some h =>
        have V : t.rows=append c.rows h := by simpa [ec,K] using A.symm
        exact ⟨critical_backwards c h K t V,fun P => V.symm ▸ critical_step c h K P⟩

theorem no_critical_runs_agree (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (no : ∀ p, ¬ CriticalAt c.rows p) :
    let out := maximalTracking c G T
    maxplus c G=(out.1,out.2.rows) := by
  let out := maximalTracking c G T
  rcases maximal_extension_difference c G T with h | ⟨d,p,y,m,E,D,R,_⟩
  · exact h
  · have A := (maxplus_spec c G).1
    rw [m] at A
    exact (no p ((critical_invariant_corrected_run c G A p).1 R.2.1)).elim

theorem corrected_no_critical_depth (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (no : ∀ p, ¬ CriticalAt c.rows p)
    (nontrivial : 0 < (maximalTracking c G T).1 ∨ (rowAt c.rows c.rows.length).length=1) :
    fixedDepth (maximalTracking c G T).2.rows=some 0 := by
  let out := maximalTracking c G T
  have M : maxplus c G=(out.1,out.2.rows) := no_critical_runs_agree c G T no
  rcases nontrivial with step | one
  · have H := nontrivial_maxplus_depth_zero c G (by rw [M]; exact step)
    simpa only [M] using H
  · by_cases z : out.1=0
    · have A := (maxplus_spec c G).1
      rw [M,z] at A
      have E : c.rows=out.2.rows := Option.some.inj A
      have S := (maxplus_spec c G).2
      rw [M] at S
      change stopZero out.2.rows=none at S
      change fixedDepth out.2.rows=some 0
      rw [← E] at S ⊢
      exact terminal_singleton_depth c G one S
    · have H := nontrivial_maxplus_depth_zero c G (by rw [M]; exact Nat.zero_lt_of_ne_zero z)
      simpa only [M] using H

theorem remaining_exception (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (no : ∀ p, ¬ CriticalAt c.rows p)
    (differ : fixedDepth (maximalTracking c G T).2.rows≠some 0) :
    (maximalTracking c G T).1=0 ∧ (maximalTracking c G T).2.rows=c.rows ∧
    stopZero c.rows=none ∧ 1 < (rowAt c.rows c.rows.length).length := by
  have z : (maximalTracking c G T).1=0 := by
    by_contra h
    exact differ (corrected_no_critical_depth c G T no (.inl (Nat.zero_lt_of_ne_zero h)))
  have M := no_critical_runs_agree c G T no
  simp only at M
  have A := (maxplus_spec c G).1
  have S := (maxplus_spec c G).2
  rw [M,z] at A
  have E : (maximalTracking c G T).2.rows=c.rows := (Option.some.inj A).symm
  rw [M,E] at S
  have l : 1≤(rowAt c.rows c.rows.length).length :=
    List.length_pos_iff.2 (c.nonemptyRow _
      (List.mem_of_getElem? (Wilken2021W134RootArrivalTrace.row_lookup (List.length_pos_iff.2 c.nonempty) le_rfl)))
  exact ⟨z,E,S,l.lt_of_ne (fun eq => differ (corrected_no_critical_depth c G T no (.inr eq.symm)))⟩

#print axioms critical_invariant_corrected_run
#print axioms no_critical_runs_agree
#print axioms corrected_no_critical_depth
#print axioms remaining_exception
end
end LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
