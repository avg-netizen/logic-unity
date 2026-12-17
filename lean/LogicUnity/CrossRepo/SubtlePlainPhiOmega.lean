import LogicUnity.CrossRepo.SubtlePlainCalls
import LogicUnity.CrossRepo.HardyVisibilityValid
import R1Calculator.Correctness

/-! # A `φ(ω, 0)` lower bound for termination of plain calls (`PlainStep`)

A-R1233 proves that `n`-ineffable cardinals for every `n` imply termination of `PlainStep`
(raw BLP calls without genuine completion) on every valid pattern.  A-R1328
(`SubtlePlainLower`) derived the `ε₀` lower bound using forest patterns, which never hit
`Raw.case = .M`.

Here we observe that `RawRank3`'s transfer-row patterns `pat3 x` (`Top x`) — whose exact
ranks cover ALL ordinals `< veblen ω 0 = φ(ω, 0)` (`raw_rank3_range`) — DO hit
`Raw.case = .M`, yet **never perform a genuine completion**: every suitable row in
`copied (pat3 x)` has an empty completion set, so `M (pat3 x) = copied (pat3 x)`
(`M_pat3`, `copied_pat3`).  Consequently:

* Every `rawStep` call from `pat3 x` (`Top x`) is a `PlainStep` and lands on `pat3 y` with
  `Top y` (`pat3_step_plain_closed`).
* No pattern reachable from `pat3 x` by any finite chain of `rawStep` calls ever performs
  a genuine completion (`no_genuine_completion_reachable_pat3`).
* Termination of `PlainStep` on valid patterns forces `Acc (StepR rawStep) (pat3 x)` for
  every `Top x`, including `p_ep` (rank `ε₀`) and `Θ_{k+1}` (rank `φ(k+1, 0)`), and hence
  realizes every ordinal `α < veblen ω 0` as the exact rank of a `Valid`,
  `StepR rawStep`-accessible pattern whose entire call tree is plain
  (`phi_omega_realized_of_plain`).

Honest scope note: just as A-R1328 notes for `ONote`, inside Lean `Ordinal` is already
well-founded.  What this theorem proves is the **call-tree / accessibility route**: plain
calls alone suffice to carry `RawRank3`'s entire `φ(ω, 0)` family (`pat3 x`), strictly
extending A-R1328's forest family (`< ε₀`).  A syntactic `RCA₀`-level `WO(φ(ω, 0))`
notation reversal from `PlainStep` is not constructed here. -/

namespace LogicUnity.CrossRepo.SubtlePlainPhiOmega

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.U3
open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.HardyVisibility
open R1Calculator

/-- Case classification for a whole-pattern term `Top x`: every `Top x` is either `.nil`,
a successor `.child i .nil`, a transient term (`steps3 x ≠ 0`), or a limit term (`Lim3 x`). -/
theorem top_cases {x : U3} (hx : Top x) :
    x = .nil ∨
    (∃ i, Top i ∧ x = .child i .nil) ∨
    steps3 x ≠ 0 ∨
    Lim3 x := by
  cases hx with
  | nil => exact Or.inl rfl
  | @child i k hi hk =>
    cases k with
    | nil => exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    | child i' k' =>
      by_cases hs : steps3 (.child i (.child i' k')) = 0
      · right; right; right
        simp only [Lim3]
        simp only [steps3] at hs
        exact ⟨by simp, hs⟩
      · exact Or.inr (Or.inr (Or.inl hs))
    | unit _ _ => cases hk
    | tr _ => cases hk

/-- Every `rawStep` call from a whole-pattern tape `pat3 x` (`Top x`) is both a `PlainStep`
and closed inside the `pat3` image. -/
theorem pat3_step_plain_closed {x : U3} (hx : Top x) {Q : Pat}
    (hstep : StepR rawStep Q (pat3 x)) :
    PlainStep Q (pat3 x) ∧ ∃ y : U3, Top y ∧ Q = pat3 y := by
  obtain ⟨m, hm⟩ := hstep
  rcases top_cases hx with rfl | ⟨i, hi, rfl⟩ | hs | hl
  · -- `x = .nil` → `case = .zero` (no step)
    have hcase : Raw.case (pat3 .nil) = .zero := rfl
    simp [rawStep, hcase] at hm
  · -- `x = .child i .nil` → `case = .successor`, `Q = pat3 i`
    have e : pat3 (.child i .nil) = base ++ enc3 i 0 0 0 3 ++ [nodeRow 0 (3 + size3 i)] := by
      simp [pat3, enc3, List.append_assoc]
    have hcase : Raw.case (pat3 (.child i .nil)) = .successor := by
      rw [e, case_node]; rfl
    have hQ : Q = pat3 i := by
      have : rawStep (pat3 (.child i .nil)) m =
          if m = 0 then some (pat3 (.child i .nil)).dropLast else none := by
        simp [rawStep, hcase]
      rw [this] at hm
      split_ifs at hm with hm0
      · rw [e, List.dropLast_concat] at hm; cases hm; rfl
    exact ⟨⟨⟨m, hm⟩, fun hM => by rw [hcase] at hM; cases hM⟩, ⟨i, hi, hQ⟩⟩
  · -- `steps3 x ≠ 0` → `case = .M`, `M (pat3 x) = copied (pat3 x) = some (pat3 (M3 x))`
    have hcase : Raw.case (pat3 x) = .M := case_pat3_trans hx hs
    have hM : M (pat3 x) = some (pat3 (M3 x)) := M_pat3 hx hs
    have hcop : copied (pat3 x) = some (pat3 (M3 x)) := copied_pat3 hx hs
    have hQ : Q = pat3 (M3 x) := by
      have : rawStep (pat3 x) m = if m = 0 then M (pat3 x) else none := by
        simp [rawStep, hcase]
      rw [this] at hm
      split_ifs at hm with hm0
      · rw [hM] at hm; cases hm; rfl
    exact ⟨⟨⟨m, hm⟩, fun _ => by rw [hcop, hQ]⟩, ⟨M3 x, top_M3 hx, hQ⟩⟩
  · -- `Lim3 x` → `case = .limit`, `Q = pat3 (E3 (m+1) x)`
    have hcase : Raw.case (pat3 x) = .limit := case_pat3_lim hx.ok hl
    have hE : E (pat3 x) (m + 1) = some (pat3 (E3 (m + 1) x)) := E_pat3 (m + 1) hx.ok hl
    have hQ : Q = pat3 (E3 (m + 1) x) := by
      have : rawStep (pat3 x) m = E (pat3 x) (m + 1) := by
        simp [rawStep, hcase]
      rw [this, hE] at hm; cases hm; rfl
    exact ⟨⟨⟨m, hm⟩, fun hM => by rw [hcase] at hM; cases hM⟩,
      ⟨E3 (m + 1) x, top_E3 (m + 1) hx, hQ⟩⟩

/-- Every call of `pat3 x` (`Top x`) is plain. -/
theorem plain_of_pat3 {x : U3} (hx : Top x) {Q : Pat}
    (h : StepR rawStep Q (pat3 x)) : PlainStep Q (pat3 x) :=
  (pat3_step_plain_closed hx h).1

/-- No `pat3 x` (`Top x`) ever performs a genuine completion. -/
theorem no_genuine_completion_pat3 {x : U3} (hx : Top x) {Q : Pat}
    (h : StepR rawStep Q (pat3 x)) :
    ¬ (Raw.case (pat3 x) = .M ∧ M (pat3 x) = some Q ∧ copied (pat3 x) ≠ some Q) := by
  intro ⟨hM, _, hne⟩
  exact hne ((plain_of_pat3 hx h).2 hM)

/-- No pattern reachable from `pat3 x` (`Top x`) by any finite sequence of raw calls ever
performs a genuine completion. -/
theorem no_genuine_completion_reachable_pat3 {x : U3} (hx : Top x) {P Q : Pat}
    (hreach : Relation.ReflTransGen (fun A B => StepR rawStep B A) (pat3 x) P)
    (hstep : StepR rawStep Q P) :
    ¬ (Raw.case P = .M ∧ M P = some Q ∧ copied P ≠ some Q) := by
  have hclosed : ∀ P, Relation.ReflTransGen (fun A B => StepR rawStep B A) (pat3 x) P →
      ∃ y : U3, Top y ∧ P = pat3 y := by
    intro P hr
    induction hr with
    | refl => exact ⟨x, hx, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      exact (pat3_step_plain_closed hy hbc).2
  obtain ⟨y, hy, rfl⟩ := hclosed P hreach
  exact no_genuine_completion_pat3 hy hstep

/-- Accessibility under `PlainStep` transfers to full `StepR rawStep` on every `pat3 x`. -/
theorem acc_raw_of_plain_pat3 {x : U3} (hx : Top x) (h : Acc PlainStep (pat3 x)) :
    Acc (StepR rawStep) (pat3 x) := by
  suffices H : ∀ P, Acc PlainStep P → ∀ x : U3, Top x → P = pat3 x →
      Acc (StepR rawStep) P from H _ h x hx rfl
  intro P hP
  induction hP with
  | intro P _ ih =>
    rintro x hx rfl
    refine .intro _ fun Q hQ => ?_
    obtain ⟨hplain, y, hy, rfl⟩ := pat3_step_plain_closed hx hQ
    exact ih _ hplain y hy rfl

/-- Termination of plain calls on all valid patterns implies `StepR rawStep`-accessibility
of every `pat3 x` (`Top x`). -/
theorem plain_acc_pat3_of_all (h : ∀ P : Pat, Valid P → Acc PlainStep P)
    {x : U3} (hx : Top x) : Acc (StepR rawStep) (pat3 x) :=
  acc_raw_of_plain_pat3 hx (h _ (valid_pat3 hx))

/-- Plain-call termination implies `Acc (StepR rawStep)` for every transfer-row landmark
`Θ_{k+1}` of exact rank `φ(k+1, 0)`. -/
theorem plain_acc_theta_of_all (h : ∀ P : Pat, Valid P → Acc PlainStep P) (k : ℕ) :
    HasRankRaw (pat3 (theta k)) (veblen ((k : Ordinal.{0}) + 1) 0) ∧
    Acc (StepR rawStep) (pat3 (theta k)) :=
  ⟨raw_rank_theta k, plain_acc_pat3_of_all h (top_theta k)⟩

/-- **`φ(ω, 0)` lower bound for plain calls:** if `PlainStep` terminates on all valid
patterns, then every ordinal `α < φ(ω, 0)` is the exact rank of a valid,
`StepR rawStep`-accessible pattern `pat3 x` whose entire reachable call tree never performs
a genuine completion. -/
theorem phi_omega_realized_of_plain (h : ∀ P : Pat, Valid P → Acc PlainStep P)
    {α : Ordinal.{0}} (hα : α < veblen ω 0) :
    ∃ x : U3, Top x ∧ Valid (pat3 x) ∧ HasRankRaw (pat3 x) α ∧
      Acc (StepR rawStep) (pat3 x) ∧
      (∀ P Q, Relation.ReflTransGen (fun A B => StepR rawStep B A) (pat3 x) P →
        StepR rawStep Q P →
        ¬ (Raw.case P = .M ∧ M P = some Q ∧ copied P ≠ some Q)) := by
  obtain ⟨x, hx, heq⟩ := top_surjective α hα
  refine ⟨x, hx, valid_pat3 hx, heq ▸ raw_theorem_J3 hx, plain_acc_pat3_of_all h hx, ?_⟩
  intro P Q hreach hstep
  exact no_genuine_completion_reachable_pat3 hx hreach hstep

/-- `R1Calculator` checks below `ε₀` (kernel-decided sanity check for `endpoint` and
`intervalCheck` at the basic ordinal levels `ω`, `ω²`, `ω^ω` below `ε₀`). -/
theorem r1check_plain_thresholds :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false := by
  decide

end LogicUnity.CrossRepo.SubtlePlainPhiOmega

#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.top_cases
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.pat3_step_plain_closed
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.plain_of_pat3
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.no_genuine_completion_pat3
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.no_genuine_completion_reachable_pat3
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.acc_raw_of_plain_pat3
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.plain_acc_pat3_of_all
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.plain_acc_theta_of_all
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.phi_omega_realized_of_plain
#print axioms LogicUnity.CrossRepo.SubtlePlainPhiOmega.r1check_plain_thresholds
