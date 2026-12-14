import LogicUnity.CrossRepo.RawValidCallOrder

/-!
# LogicUnity.CrossRepo.HigmanTermination

Kruskal/Higman-style termination for Qi's raw calls (I-1 rank existence, idea 5a of
`tracks/A-reflection-algebra/notes/drafts/I1-REGIMES-SWEEP-draft.md`; draft note
`tracks/A-reflection-algebra/notes/drafts/I1-HIGMAN-TERMINATION-draft.md`, script
`tracks/A-reflection-algebra/code/i1_higman_termination.py`).

* `acc_of_wqo_certificate` — the abstract principle: if `le` is a well-quasi-order on a
  step-closed class `V` and no chain `a →⁺ b` inside `V` has `le a b`, every element of `V`
  is accessible.
* `ranked_of_wqo_certificate` — the instance for Qi's raw calls: such a certificate on
  valid patterns gives rank existence.
* `ladder_M`, `ladder_labels` — a single `M` call that keeps the word of row shapes
  (length, step, base entries) literally, so no certificate can factor through that word
  with a reflexive comparison: the Higman candidates with shape labels fail at one call.
-/

namespace LogicUnity.CrossRepo.HigmanTermination

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves
open Relation

/-- **Termination by a WQO certificate.**  `R b a` reads "`b` is a call of `a`". -/
theorem acc_of_wqo_certificate {α : Type*} (R le : α → α → Prop) (V : α → Prop)
    (closed : ∀ {a b}, V a → R b a → V b)
    (wqo : ∀ f : ℕ → α, (∀ n, V (f n)) → ∃ m n, m < n ∧ le (f m) (f n))
    (cert : ∀ {a b}, V a → TransGen R b a → ¬ le a b) :
    ∀ a, V a → Acc R a := by
  intro a va
  by_contra bad
  have next : ∀ x : {x // V x ∧ ¬ Acc R x}, ∃ y : {y // V y ∧ ¬ Acc R y}, R y.1 x.1 := by
    rintro ⟨x, vx, nx⟩
    by_contra h
    push Not at h
    apply nx
    refine ⟨x, fun y ry => ?_⟩
    by_contra ny
    exact h ⟨y, closed vx ry, ny⟩ ry
  choose g hg using next
  let f : ℕ → {x // V x ∧ ¬ Acc R x} := fun n => g^[n] ⟨a, va, bad⟩
  have step : ∀ n, R (f (n + 1)).1 (f n).1 := by
    intro n
    simp only [f, Function.iterate_succ_apply']
    exact hg _
  have chain : ∀ m k, TransGen R (f (m + k + 1)).1 (f m).1 := by
    intro m k
    induction k with
    | zero => exact .single (step m)
    | succ k ih => exact .head (step (m + k + 1)) ih
  obtain ⟨m, n, mn, h⟩ := wqo (fun n => (f n).1) (fun n => (f n).2.1)
  have e : n = m + (n - m - 1) + 1 := by omega
  have t := chain m (n - m - 1)
  rw [← e] at t
  exact cert (f m).2.1 t h

/-- **Rank existence from a WQO certificate on valid patterns.** -/
theorem ranked_of_wqo_certificate (le : Pat → Pat → Prop)
    (wqo : ∀ f : ℕ → Pat, (∀ n, Valid (f n)) → ∃ m n, m < n ∧ le (f m) (f n))
    (cert : ∀ {P Q}, Valid P → TransGen (StepR rawStep) Q P → ¬ le P Q) :
    ∀ P, Valid P → Ranked P := fun P v =>
  (ranked_iff_acc v).2 <|
    acc_of_wqo_certificate (StepR rawStep) le Valid
      (fun va ⟨_, e⟩ => raw_call_valid va e) wqo cert P v

/-! ### A ladder: one `M` call that keeps the shape word -/

/-- The shape of a row: length, step, and its base entries (names `< 3`). -/
def shape (r : Row × ℕ) : ℕ × ℕ × List ℕ := (r.1.length, r.2, r.1.filter (· < 3))

/-- base · (0,3,4)/1 · (3,4,5)/1 · (4,5,6)/1, a census pattern (two rows above the base
after the first). -/
def ladderP : Pat := base ++ [([0, 3, 4], 1), ([3, 4, 5], 1), ([4, 5, 6], 1)]

/-- Its `M` child: the last row `(4,5,6)` is replaced by the copy `(3,5,6)` of row 4. -/
def ladderQ : Pat := base ++ [([0, 3, 4], 1), ([3, 4, 5], 1), ([3, 5, 6], 1)]

theorem ladder_case : Raw.case ladderP = .M := by decide

theorem ladder_M : M ladderP = some ladderQ := by decide

theorem ladder_step : StepR rawStep ladderQ ladderP :=
  ⟨0, by simp [rawStep, ladder_case, ladder_M]⟩

theorem ladder_labels : ladderP.map shape = ladderQ.map shape := by decide

/-- Any comparison that holds between patterns with the same shape word (for instance
Higman's embedding of shape words with any reflexive label order) fails the one-call
certificate condition. -/
theorem no_shape_certificate (le : Pat → Pat → Prop)
    (refl : ∀ P Q : Pat, P.map shape = Q.map shape → le P Q) :
    ¬ ∀ {P Q}, Valid P → TransGen (StepR rawStep) Q P → ¬ le P Q := by
  intro cert
  have v : Valid ladderP := valid_iff_syntax.mpr (by decide)
  exact cert v (.single ladder_step) (refl _ _ ladder_labels)

end LogicUnity.CrossRepo.HigmanTermination
