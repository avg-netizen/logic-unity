import LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial

namespace LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
noncomputable section

/-- Countable ordinal argument domain and the domain guard for the partial μ
used by Definition 3.55; no closure or termination premise. -/
def GuardedRegular (c : IndexChain) : Prop :=
  KappaNuUpsilon c ∧ MuDefinedOnRows c.rows ∧ ∀ r∈c.rows, ∀ a∈r, a < ω₁

theorem positive_countable_termination (c : IndexChain) (H : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) : Terminates c.rows := by
  obtain ⟨K,M,ct⟩ := H
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have R : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have O : r∈c.rows := List.getLast_mem c.nonempty
  have ne : r ≠ [] := c.nonemptyRow r O
  have G := good_regular c K nz
  cases e : r with
  | nil => exact (ne e).elim
  | cons a k =>
    cases k with
    | nil =>
      have A : a∈r := by simp [e]
      exact all_segment_singleton_start c K M p a (by simpa [e] using R)
        ((tEnd_le (G.pos r O a A)).trans_lt (ct r O a A)) nz
    | cons b k =>
      let v := (b::k).getLast (by simp)
      have L : b::k=(b::k).dropLast++[v] := (List.dropLast_append_getLast (by simp : b::k ≠ [])).symm
      let l := a::(b::k).dropLast
      let pre := l.dropLast
      let u := l.getLast (by simp [l])
      have J : r=pre++[u,v] := by
        rw [e,L,← List.cons_append]
        change l++[v]=_
        conv_lhs => rw [← List.dropLast_append_getLast (by simp [l] : l ≠ [])]
        simp [pre,u]
      have A : u∈r := by simp [J]
      exact all_segment_wide_start c K M p pre u v (by simpa [J] using R)
        ((tEnd_le (G.pos r O u A)).trans_lt (ct r O u A)) nz

private theorem corrected_of_literal {n : ℕ} {g t : Grid} (R : run n g=some t) (T : nextRows t=none) :
    ∃ k q, correctedRun k g=some q ∧ stopZero q=none := by
  induction n generalizing g with
  | zero =>
    have E : g=t := by simpa [run] using R
    subst t
    exact ⟨0,g,rfl,by by_cases z : g=[[0]] <;> simp [stopZero,z,T]⟩
  | succ n ih =>
    by_cases z : g=[[0]]
    · exact ⟨0,g,rfl,if_pos z⟩
    · cases S : nextRows g with
      | none => simp [run,S] at R
      | some g' =>
        rw [run,S,Option.bind_some] at R
        obtain ⟨k,q,U,V⟩ := ih R
        exact ⟨k+1,q,by simpa [correctedRun,stopZero_agrees z,S] using U,V⟩

theorem countable_termination (c : IndexChain) (H : GuardedRegular c) :
    ∃ n r, correctedRun n c.rows=some r ∧ stopZero r=none := by
  by_cases z : c.rows=[[0]]
  · exact ⟨0,c.rows,rfl,if_pos z⟩
  · obtain ⟨n,r,R,T⟩ := positive_countable_termination c H z
    exact corrected_of_literal R T

theorem corrected_add (m n : ℕ) (g : Grid) :
    correctedRun (m+n) g=(correctedRun m g).bind (correctedRun n) := by
  induction m generalizing g with
  | zero => simp [correctedRun]
  | succ m ih =>
    rw [Nat.succ_add]
    change (stopZero g).bind (correctedRun (m+n))=
      ((stopZero g).bind (correctedRun m)).bind (correctedRun n)
    cases S : stopZero g with
    | none => rfl
    | some t => simpa using ih t

def IsTerminal (g : Grid) (answer : ℕ×Grid) : Prop :=
  correctedRun answer.1 g=some answer.2 ∧ stopZero answer.2=none

theorem terminal_unique {g : Grid} {a b : ℕ×Grid}
    (A : IsTerminal g a) (B : IsTerminal g b) : a=b := by
  have not_more (m n : ℕ) (x y : Grid)
      (R : correctedRun m g=some x) (S : stopZero x=none) (Q : correctedRun n g=some y) :
      ¬ m < n := by
    intro h
    have len : n=m+((n-m-1)+1) := by omega
    rw [len,corrected_add,R,Option.bind_some,correctedRun,S] at Q
    cases Q
  have eq : a.1=b.1 := by
    apply le_antisymm
    · exact le_of_not_gt (not_more _ _ _ _ B.1 B.2 A.1)
    · exact le_of_not_gt (not_more _ _ _ _ A.1 A.2 B.1)
  exact Prod.ext eq (Option.some.inj (by rw [← A.1,← B.1,eq]))

theorem unique_maxplus (c : IndexChain) (H : GuardedRegular c) :
    ∃! answer : ℕ×Grid, IsTerminal c.rows answer := by
  obtain ⟨n,r,R,T⟩ := countable_termination c H
  exact ⟨(n,r),⟨R,T⟩,fun b B => terminal_unique B ⟨R,T⟩⟩

def maxplus (c : IndexChain) (H : GuardedRegular c) : ℕ×Grid :=
  Classical.choose (ExistsUnique.exists (unique_maxplus c H))

theorem maxplus_spec (c : IndexChain) (H : GuardedRegular c) :
    IsTerminal c.rows (maxplus c H) :=
  Classical.choose_spec (ExistsUnique.exists (unique_maxplus c H))

end
end LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
#print axioms positive_countable_termination
#print axioms countable_termination
#print axioms terminal_unique
#print axioms unique_maxplus
#print axioms maxplus_spec
