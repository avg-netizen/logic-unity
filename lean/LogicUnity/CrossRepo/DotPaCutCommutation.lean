import LogicUnity.CrossRepo.PaUseEps0Descent
import R1Calculator.Correctness

/-! A valid nonprincipal commutation runs uphill for the current
height-based PA-USE measure. This is a test of the proposed step,
not a counterexample to consistency or cut elimination. -/
namespace LogicUnity.CrossRepo.DotPaCutCommutation
open PaUseEps0Descent EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder

private def tr : Form := .eq .zero .zero
private def f : Form := .eq (.succ .zero) .zero
private def l : Form := .or tr f
private def r : Form := .or tr (neg tr)
private def ctx : Sequent := [l, r, tr]

private def ax {Γ : Sequent} (h : tr ∈ Γ) : Deriv Γ :=
  .axTrue tr (by decide) (by decide) h

private def left : Deriv (f :: ctx) :=
  .orL tr f (by decide) (ax (by decide))

private def right : Deriv (neg f :: ctx) :=
  .orL tr (neg tr) (by decide) (ax (by decide))

def source : Deriv ctx := .cut f left right

def commuteLeft : Deriv ctx :=
  .orL tr f (by decide) (.cut f
    (ax (by decide))
    (.orL tr (neg tr) (by decide) (ax (by decide))))

def commuteRight : Deriv ctx :=
  .orL tr (neg tr) (by decide) (.cut f
    (.orL tr f (by decide) (ax (by decide)))
    (ax (by decide)))

private theorem nat23 : less (natCode 2) (natCode 3) = true := by
  have e₂ : natCode 2 = .node .zero 2 .zero := by
    simp [natCode, oneCode, plus_zero_left, plus_unfold, makeNode, Code.head, Code.coeff, Code.tail, less]
  have e₃ : natCode 3 = .node .zero 3 .zero := by
    simp [natCode, oneCode, plus_zero_left, plus_unfold, makeNode, Code.head, Code.coeff, Code.tail, less]
  rw [e₂, e₃]
  simp [less]

theorem source_measure : paOrdinal source = power (natCode 2) := by
  simp [source, left, right, ax, paOrdinal, ord, cutRank, rank, f,
    iterPower, maxCode, less_irrefl, natCode]

theorem left_measure : paOrdinal commuteLeft = power (natCode 3) := by
  simp [commuteLeft, ax, paOrdinal, ord, cutRank, rank, f,
    iterPower, maxCode, natCode, oneCode, plus_zero_left, less]

theorem right_measure : paOrdinal commuteRight = power (natCode 3) := by
  simp [commuteRight, ax, paOrdinal, ord, cutRank, rank, f,
    iterPower, maxCode, natCode, oneCode, plus_zero_left, less]

theorem commutations_increase :
    less (paOrdinal source) (paOrdinal commuteLeft) = true ∧
    less (paOrdinal source) (paOrdinal commuteRight) = true := by
  simp only [source_measure, left_measure, right_measure, less_power_power, nat23, and_self]

theorem neither_controlled (k : StepKind) :
    ¬ ControlledDrop k commuteLeft source ∧ ¬ ControlledDrop k commuteRight source := by
  have check {x : Deriv ctx} (h : less (paOrdinal source) (paOrdinal x) = true) :
      ¬ ControlledDrop k x source := by
    cases k with
    | neutral =>
      intro h'
      rw [h'.1, less_irrefl] at h
      contradiction
    | strict =>
      intro h'
      have hb : less (paOrdinal x) (paOrdinal source) = true := h'
      have c := less_trans _ _ _ h hb
      rw [less_irrefl] at c
      contradiction
  exact ⟨check commutations_increase.1, check commutations_increase.2⟩

/-- The two original tie-breakers are unchanged: the cut rank and
the whole proof's number of nodes. The worsening is in proof height. -/
theorem same_rank_and_size :
    cutRank source = cutRank commuteLeft ∧ cutRank source = cutRank commuteRight ∧
    dsize source = dsize commuteLeft ∧ dsize source = dsize commuteRight := by decide

/-- The sum of the premise sizes of the cut itself does decrease on both
moves. This suggests tracking a multiset of cuts, not whole proof size.
It is not a termination measure for runs involving duplication. -/
def localCutBudget {Γ : Sequent} : Deriv Γ → ℕ
  | .cut _ a b => dsize a + dsize b
  | .orL _ _ _ a => localCutBudget a
  | _ => 0

theorem local_budget_drops :
    localCutBudget commuteLeft < localCutBudget source ∧
    localCutBudget commuteRight < localCutBudget source := by decide

section CalculatorChecks
open R1Calculator

private def n2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def n3 : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def w2 : ONote := ONote.oadd n2 1 ONote.zero
private def w3 : ONote := ONote.oadd n3 1 ONote.zero

theorem calc_checks :
    endpoint w2 = ONote.oadd n2 1 n2 ∧
    endpoint w3 = ONote.oadd n3 1 n3 ∧
    intervalCheck ⟨w3, by decide⟩ ⟨w2, by decide⟩ = false := by decide

end CalculatorChecks

#print axioms source_measure
#print axioms commutations_increase
#print axioms neither_controlled
#print axioms same_rank_and_size
#print axioms local_budget_drops
#print axioms calc_checks
end LogicUnity.CrossRepo.DotPaCutCommutation
