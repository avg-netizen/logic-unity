import LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure

namespace LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
noncomputable section

def extendChain (c : IndexChain) (n : Next) : IndexChain := by
  cases n with
  | kappa y =>
    refine ⟨c.rows++[[y]],by simp,?_⟩
    intro r R
    rcases List.mem_append.1 R with h | h
    · exact c.nonemptyRow r h
    · rw [List.mem_singleton.1 h]; simp
  | nu y =>
    let p := c.rows.dropLast
    let r := c.rows.getLast c.nonempty
    have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
    refine ⟨p++[r++[y]],by simp,?_⟩
    intro a h
    rcases List.mem_append.1 h with h | h
    · exact c.nonemptyRow a (by rw [E]; exact List.mem_append_left _ h)
    · rw [List.mem_singleton.1 h]; simp

theorem extend_rows (c : IndexChain) (n : Next) : (extendChain c n).rows=append c.rows n := by
  cases n with
  | kappa => rfl
  | nu y =>
    let p := c.rows.dropLast
    let r := c.rows.getLast c.nonempty
    have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
    change p++[r++[y]]=append c.rows (.nu y)
    rw [E,append_nu_form]

theorem corrected_step (c : IndexChain) (H : GuardedRegular c) {r : Grid} (E : stopZero c.rows=some r) :
    ∃ d : IndexChain, d.rows=r ∧ GuardedRegular d := by
  by_cases z : c.rows=[[0]]
  · simp [stopZero,z] at E
  rw [stopZero_agrees z,nextRows_eq_ec] at E
  unfold ec at E
  cases A : indexOf c with
  | none => simp [A] at E
  | some a =>
    have e : append c.rows a=r := by simpa [A] using E
    let d := extendChain c a
    have R : d.rows=r := (extend_rows c a).trans e
    exact ⟨d,R,guarded_step_closure c d H z (R.symm ▸ E)⟩

theorem corrected_run_regular (c : IndexChain) (H : GuardedRegular c)
    {n : ℕ} {r : Grid} (R : correctedRun n c.rows=some r) :
    ∃ d : IndexChain, d.rows=r ∧ GuardedRegular d := by
  induction n generalizing c r with
  | zero => exact ⟨c,by simpa [correctedRun] using R,H⟩
  | succ n ih =>
    cases E : stopZero c.rows with
    | none => simp [correctedRun,E] at R
    | some t =>
      obtain ⟨d,D,L⟩ := corrected_step c H E
      rw [correctedRun,E,Option.bind_some,← D] at R
      exact ih d L R

theorem maxplus_regular (c : IndexChain) (H : GuardedRegular c) :
    ∃ d : IndexChain, d.rows=(maxplus c H).2 ∧ GuardedRegular d :=
  corrected_run_regular c H (maxplus_spec c H).1

theorem no_after_terminal {g : Grid} {n : ℕ} {r : Grid} (P : IsTerminal g (n,r)) :
    ∀ m s, correctedRun m g=some s → m ≤ n := by
  intro m s S
  by_contra! H
  have E : m=n+((m-n-1)+1) := by omega
  rw [E, corrected_add,P.1,Option.bind_some, correctedRun,P.2] at S
  cases S

def LastTracking (c : IndexChain) (out : ℕ×IndexChain) : Prop :=
  correctedRun out.1 c.rows=some out.2.rows ∧ Tracking out.2 ∧
    ∀ n d, correctedRun n c.rows=some d.rows → Tracking d → n ≤ out.1

private theorem chain_ext {c d : IndexChain} (E : c.rows=d.rows) : c=d := by cases c; cases d; cases E; rfl

theorem last_tracking_exists (c : IndexChain) (H : GuardedRegular c) (T : Tracking c) :
    ∃! out : ℕ×IndexChain, LastTracking c out := by
  obtain ⟨n,r,R,V⟩ := countable_termination c H
  let P : ℕ → Prop := fun k => ∃ d : IndexChain, correctedRun k c.rows=some d.rows ∧ Tracking d
  have p0 : P 0 := ⟨c,rfl,T⟩
  let k := Nat.findGreatest P n
  obtain ⟨d,A,B⟩ := Nat.findGreatest_spec (P := P) (n := n) (Nat.zero_le n) p0
  have Last : LastTracking c (k,d) := by
    refine ⟨A,B,?_⟩
    intro m s S U
    exact Nat.le_findGreatest (no_after_terminal (g := c.rows) ⟨R,V⟩ m s.rows S) ⟨s,S,U⟩
  refine ⟨(k,d),Last,?_⟩
  intro out Q
  have eq : out.1=k := le_antisymm (Last.2.2 out.1 out.2 Q.1 Q.2.1)
    (Q.2.2 k d A B)
  have eq' : out.2.rows=d.rows := Option.some.inj (Q.1.symm.trans (eq.symm ▸ A))
  exact Prod.ext eq (chain_ext eq')

def maximalTracking (c : IndexChain) (H : GuardedRegular c) (T : Tracking c) : ℕ×IndexChain :=
  Classical.choose (ExistsUnique.exists (last_tracking_exists c H T))

theorem maximalTracking_spec (c : IndexChain) (H : GuardedRegular c) (T : Tracking c) :
    LastTracking c (maximalTracking c H T) :=
  Classical.choose_spec (ExistsUnique.exists (last_tracking_exists c H T))

end
end LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
#print axioms corrected_run_regular
#print axioms maxplus_regular
#print axioms last_tracking_exists
#print axioms maximalTracking_spec
