import LogicUnity.CrossRepo.SubtlePlainCalls
import LogicUnity.CrossRepo.SubtlePlainLower
import LogicUnity.CrossRepo.HardyVisibilityValid
import LogicUnity.TrackA.RawRank5
import R1Calculator.Correctness

/-! # `Γ₀` (inclusive) lower bound for termination of plain calls (`PlainStep`)

Extends A-R1328 (`SubtlePlainLower`, `ε₀`) and `SubtlePlainPhiOmega` (`φ(ω, 0)`) to the
Feferman–Schütte ordinal `Γ₀` (inclusive).

For every marker-forest pattern `pat5 x` (`Top5 x`) of `RawRank5`:
1. `valid_pat5`: `pat5 x` is a valid BLP (`RawBLPWellFormed.Valid`).
2. `pat5_step_plain_closed`: every `rawStep` call from `pat5 x` is a `PlainStep` (because
   `M_pat5` uses `M_of_triv`, so completion never changes `copied (pat5 x)`) and lands on
   `pat5 y` for some `Top5 y`.
3. `no_genuine_completion_reachable_pat5`: no pattern reachable from `pat5 x` by any finite
   sequence of `rawStep` calls ever performs a genuine completion.
4. `gamma0_range_realized_of_plain`: assuming `∀ P, Valid P → Acc PlainStep P`, every ordinal
   `α < Γ₀` is the exact rank (`HasRankRaw`) of a `Valid`, `StepR rawStep`-accessible pattern
   `pat4 x = pat5 (emb x)` whose entire reachable call tree never performs a genuine completion.
5. `gamma0_realized_of_plain`: assuming `∀ P, Valid P → Acc PlainStep P`, `Γ₀` itself is the
   exact rank of the `Valid`, `StepR rawStep`-accessible pattern `pat5 gammaEnd`, whose entire
   reachable call tree never performs a genuine completion.
-/

namespace LogicUnity.CrossRepo.SubtlePlainGamma0

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.U5
open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.SubtleReflection (PlainStep)
open LogicUnity.CrossRepo.HardyVisibility
  (AllRows allRows_nil allRows_append allRows_cons rowAt_root rowAt_node rowAt_unit rowAt_tr)
open RawBLPWellFormed RawCallOrder RawOrderedCopy

/-! ### Part 1: Validity of `pat5 x` for `Top5 x` -/

private theorem rowAt_trc {u v a j' j : ℕ}
    (huv : u < v) (hva : v < a) (haj' : a < j') (hj'j : j' < j) :
    RowAt j ([u, v, a, j', j, j + 1], 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [Increasing, fromEnd, StepAllowed]; try omega)

theorem rows_enc5 : ∀ x : U5,
    (∀ a u v i, Ok x → 3 ≤ i → a < i → (a = 0 → Top5 x) → (a ≠ 0 → 2 < a ∧ u < a) →
      AllRows i (enc5 x a u v i)) ∧
    (∀ a u v i, OkF x → 3 ≤ i → 2 < a → u < v → v < a → a < i → AllRows i (enc5 x a u v i))
  | .nil => ⟨fun _ _ _ i _ _ _ _ _ => allRows_nil i, fun _ _ _ i _ _ _ _ _ _ => allRows_nil i⟩
  | .child init k => by
    have hI := rows_enc5 init
    have hK := rows_enc5 k
    refine ⟨fun a u v i hok hi hai htop hctx => ?_, fun a u v i hok hi ha huv hva hai => ?_⟩
    · cases hok with
      | child hinit hk =>
        simp only [enc5]
        refine allRows_append (hI.1 a u v i hinit hi hai (fun h0 => ?_) hctx) ?_
        · cases htop h0 with
          | child hi' _ => exact hi'
        rw [length_enc5]
        refine allRows_cons ?_ ?_
        · by_cases h0 : a = 0
          · subst h0; exact rowAt_root (by omega)
          · exact rowAt_node (hctx h0).1 (by omega)
        · exact hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
            (fun _ => ⟨by omega, by omega⟩)
    · cases hok with
      | root hl hk =>
        simp only [enc5]
        refine allRows_append (hI.2 a u v i hl hi ha huv hva hai) ?_
        rw [length_enc5]
        refine allRows_cons (rowAt_node ha (by omega)) ?_
        exact hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
          (fun _ => ⟨by omega, by omega⟩)
  | .unit init l => by
    have hI := rows_enc5 init
    have hL := rows_enc5 l
    refine ⟨fun a u v i hok hi hai htop hctx => ?_, fun a u v i hok => by cases hok⟩
    cases hok with
    | unit hinit hl =>
      have ha0 : a ≠ 0 := fun h0 => by have := htop h0; cases this
      obtain ⟨ha2, hua⟩ := hctx ha0
      simp only [enc5]
      refine allRows_append (hI.1 a u v i hinit hi hai (fun h => absurd h ha0) hctx) ?_
      rw [length_enc5]
      refine allRows_cons (rowAt_unit hua (by omega)) ?_
      exact hL.2 _ _ _ _ hl (by omega) (by omega) hua (by omega) (by omega)
  | .tr init k => by
    have hI := rows_enc5 init
    have hK := rows_enc5 k
    refine ⟨fun _ _ _ _ hok => (by cases hok), fun a u v i hok hi ha huv hva hai => ?_⟩
    cases hok with
    | tr hl hk =>
      simp only [enc5]
      refine allRows_append (hI.2 a u v i hl hi ha huv hva hai) ?_
      rw [length_enc5]
      refine allRows_cons (rowAt_tr huv hva (by omega)) ?_
      exact hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
        (fun _ => ⟨by omega, by omega⟩)
  | .trc init k => by
    have hI := rows_enc5 init
    have hK := rows_enc5 k
    refine ⟨fun _ _ _ _ hok => (by cases hok), fun a u v i hok hi ha huv hva hai => ?_⟩
    cases hok with
    | trc hl hk =>
      simp only [enc5]
      refine allRows_append (hI.2 a u v i hl hi ha huv hva hai) ?_
      rw [length_enc5]
      refine allRows_cons (rowAt_tr huv hva (by omega)) ?_
      refine allRows_append (hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
        (fun _ => ⟨by omega, by omega⟩)) ?_
      rw [length_enc5]
      refine allRows_cons ?_ (allRows_nil _)
      have h' := rowAt_trc huv hva (j' := i + size5 init)
        (j := i + size5 init + 1 + size5 k) (by omega) (by omega)
      simpa only [show i + size5 init + 1 + size5 k = i + size5 init + 1 + size5 k by rfl] using h'

/-- Every whole-pattern marker-forest tape `pat5 x` (`Top5 x`) is a valid BLP. -/
theorem valid_pat5 {x : U5} (hx : Top5 x) : Valid (pat5 x) := by
  have hrows := (rows_enc5 x).1 0 0 0 3 hx.ok le_rfl (by norm_num) (fun _ => hx)
    (fun h => absurd rfl h)
  refine ⟨List.prefix_append _ _, fun p hp => ?_⟩
  unfold pat5 at hp ⊢
  by_cases h2 : p < base.length
  · rw [List.getElem_append_left h2]
    have : p < 2 := h2
    interval_cases p
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
  · rw [List.getElem_append_right (by omega)]
    have hb : base.length = 2 := rfl
    have hp' : p - base.length < (enc5 x 0 0 0 3).length := by simp at hp; omega
    have := hrows (p - base.length) hp'
    rwa [show 3 + (p - base.length) = p + 1 by omega] at this

/-! ### Part 2: Plain-call closure of `pat5 x` -/

theorem top5_cases {x : U5} (hx : Top5 x) :
    x = .nil ∨ (∃ i, Top5 i ∧ x = .child i .nil) ∨ steps5 x ≠ 0 ∨ Lim5 x := by
  cases hx with
  | nil => exact .inl rfl
  | @child i k hi _ =>
    by_cases hk : k = .nil
    · subst hk; exact .inr (.inl ⟨i, hi, rfl⟩)
    · by_cases hs : steps5 k = 0
      · exact .inr (.inr (.inr ⟨hk, hs⟩))
      · exact .inr (.inr (.inl hs))

/-- Every `rawStep` call from `pat5 x` (`Top5 x`) is a `PlainStep` and lands on `pat5 y`
for some `Top5 y`. -/
theorem pat5_step_plain_closed {x : U5} (hx : Top5 x) {j : ℕ} {Q : Pat}
    (hstep : rawStep (pat5 x) j = some Q) :
    PlainStep Q (pat5 x) ∧ ∃ y : U5, Top5 y ∧ Q = pat5 y := by
  rcases top5_cases hx with rfl | ⟨i, hi, rfl⟩ | hs | hl
  · have hc : Raw.case (pat5 .nil) = .zero := rfl
    simp [rawStep, hc] at hstep
  · have e : pat5 (.child i .nil) = base ++ enc5 i 0 0 0 3 ++ [nodeRow 0 (3 + size5 i)] := by
      simp [pat5, enc5, List.append_assoc]
    have hc : Raw.case (pat5 (.child i .nil)) = .successor := by
      rw [e, case_node]; rfl
    have hQ : Q = pat5 i := by
      rw [rawStep, hc] at hstep
      by_cases hj : j = 0
      · subst hj
        simp only [if_true, e, List.dropLast_concat, Option.some.injEq] at hstep
        exact hstep.symm
      · simp [hj] at hstep
    exact ⟨⟨⟨j, hstep⟩, by simp [hc]⟩, i, hi, hQ⟩
  · have hc : Raw.case (pat5 x) = .M := case_pat5_trans hx hs
    have hM : M (pat5 x) = some (pat5 (M5 x)) := M_pat5 hx hs
    have hcop : copied (pat5 x) = some (pat5 (M5 x)) := copied_pat5 hx hs
    have hQ : Q = pat5 (M5 x) := by
      simp [rawStep, hc, hM] at hstep
      exact hstep.2.symm
    refine ⟨⟨⟨j, hstep⟩, fun _ => ?_⟩, M5 x, top5_M5 hx, hQ⟩
    rw [hcop, hQ]
  · have hc : Raw.case (pat5 x) = .limit := case_pat5_lim hx.ok hl
    have hE : E (pat5 x) (j + 1) = some (pat5 (E5 (j + 1) x)) := E_pat5 (j + 1) hx.ok hl
    have hQ : Q = pat5 (E5 (j + 1) x) := by
      rw [rawStep, hc, hE] at hstep
      exact (Option.some.inj hstep).symm
    exact ⟨⟨⟨j, hstep⟩, by simp [hc]⟩, E5 (j + 1) x, top5_E5 (j + 1) hx, hQ⟩

theorem plain_of_pat5 {x : U5} (hx : Top5 x) {Q : Pat} (h : StepR rawStep Q (pat5 x)) :
    PlainStep Q (pat5 x) := by
  obtain ⟨j, hj⟩ := h
  exact (pat5_step_plain_closed hx hj).1

/-- No `pat5 x` (`Top5 x`) performs a genuine completion. -/
theorem no_genuine_completion_pat5 {x : U5} (hx : Top5 x) :
    ¬ (Raw.case (pat5 x) = .M ∧ ∃ Q, M (pat5 x) = some Q ∧ copied (pat5 x) ≠ some Q) := by
  intro ⟨hc, Q, hM, hne⟩
  rcases top5_cases hx with rfl | ⟨i, _, rfl⟩ | hs | hl
  · change Raw.case (pat5 .nil) = .M at hc
    simp [show Raw.case (pat5 .nil) = .zero from rfl] at hc
  · have e : pat5 (.child i .nil) = base ++ enc5 i 0 0 0 3 ++ [nodeRow 0 (3 + size5 i)] := by
      simp [pat5, enc5, List.append_assoc]
    rw [e, case_node] at hc
    cases hc
  · have hM' : M (pat5 x) = some (pat5 (M5 x)) := M_pat5 hx hs
    have hcop' : copied (pat5 x) = some (pat5 (M5 x)) := copied_pat5 hx hs
    rw [hM'] at hM
    injection hM with hQ
    exact hne (by rw [hcop', hQ])
  · rw [case_pat5_lim hx.ok hl] at hc
    cases hc

/-- No pattern reachable from `pat5 x` (`Top5 x`) by any finite sequence of `rawStep` calls
ever performs a genuine completion. -/
theorem no_genuine_completion_reachable_pat5 {x : U5} (hx : Top5 x) {Q : Pat}
    (hreach : Relation.ReflTransGen (StepR rawStep) Q (pat5 x)) :
    ¬ (Raw.case Q = .M ∧ ∃ R, M Q = some R ∧ copied Q ≠ some R) := by
  suffices H : ∀ Q P, Relation.ReflTransGen (StepR rawStep) Q P →
      ∀ x : U5, Top5 x → P = pat5 x → ∃ y : U5, Top5 y ∧ Q = pat5 y by
    obtain ⟨y, hy, rfl⟩ := H _ _ hreach x hx rfl
    exact no_genuine_completion_pat5 hy
  intro Q P h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro x hx hP; exact ⟨x, hx, hP⟩
  | @head a b hstep _ ih =>
    intro x hx hP
    obtain ⟨y, hy, rfl⟩ := ih x hx hP
    obtain ⟨j, hj⟩ := hstep
    exact (pat5_step_plain_closed hy hj).2

/-! ### Part 3: Accessibility transfer and `Γ₀` (inclusive) lower bound -/

theorem acc_raw_of_plain_pat5 {x : U5} (hx : Top5 x) (h : Acc PlainStep (pat5 x)) :
    Acc (StepR rawStep) (pat5 x) := by
  suffices H : ∀ P, Acc PlainStep P → ∀ x : U5, Top5 x → P = pat5 x → Acc (StepR rawStep) P from
    H _ h x hx rfl
  intro P hP
  induction hP with
  | intro P _ ih =>
    intro x hx hP
    subst hP
    refine .intro _ fun Q hQ => ?_
    obtain ⟨j, hj⟩ := hQ
    obtain ⟨hp, y, hy, rfl⟩ := pat5_step_plain_closed hx hj
    exact ih _ hp y hy rfl

/-- Termination of `PlainStep` on valid patterns forces `StepR rawStep`-accessibility of every
marker-forest pattern `pat5 x` (`Top5 x`). -/
theorem plain_acc_pat5_of_all (h : ∀ P : Pat, Valid P → Acc PlainStep P)
    {x : U5} (hx : Top5 x) : Acc (StepR rawStep) (pat5 x) :=
  acc_raw_of_plain_pat5 hx (h _ (valid_pat5 hx))

/-- **Every ordinal `α < Γ₀` is the exact rank of a valid, plain-call-only pattern** whose
entire reachable call tree never performs a genuine completion. -/
theorem gamma0_range_realized_of_plain (h : ∀ P : Pat, Valid P → Acc PlainStep P)
    {α : Ordinal.{0}} (hα : α < Γ₀) :
    ∃ x : U4, Top4 x ∧ Valid (pat4 x) ∧ HasRankRaw (pat4 x) α ∧
      Acc (StepR rawStep) (pat4 x) ∧
      ∀ Q, Relation.ReflTransGen (StepR rawStep) Q (pat4 x) →
        ¬ (Raw.case Q = .M ∧ ∃ R, M Q = some R ∧ copied Q ≠ some R) := by
  obtain ⟨x, hx, hrank⟩ := (raw_rank4_range α).2 hα
  have ht5 : Top5 (emb x) := emb_top hx
  exact ⟨x, hx, valid_pat5 ht5, hrank, plain_acc_pat5_of_all h ht5,
    fun Q hQ => no_genuine_completion_reachable_pat5 ht5 hQ⟩

/-- **`Γ₀` itself is the exact rank of a valid, plain-call-only pattern (`pat5 gammaEnd`)**
whose entire reachable call tree never performs a genuine completion. -/
theorem gamma0_realized_of_plain (h : ∀ P : Pat, Valid P → Acc PlainStep P) :
    Valid (pat5 gammaEnd) ∧ HasRankRaw (pat5 gammaEnd) Γ₀ ∧
      Acc (StepR rawStep) (pat5 gammaEnd) ∧
      ∀ _Q, Relation.ReflTransGen (StepR rawStep) _Q (pat5 gammaEnd) →
        ¬ (Raw.case _Q = .M ∧ ∃ R, M _Q = some R ∧ copied _Q ≠ some R) :=
  ⟨valid_pat5 top5_gammaEnd, raw_rank_gammaEnd, plain_acc_pat5_of_all h top5_gammaEnd,
    fun _ hQ => no_genuine_completion_reachable_pat5 top5_gammaEnd hQ⟩

/-! ### Part 4: `R1Calculator` checks below `ε₀` (`by decide`) -/

open R1Calculator in
theorem r1check_plain_gamma0_shadows :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false := by
  decide

end LogicUnity.CrossRepo.SubtlePlainGamma0

#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.valid_pat5
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.pat5_step_plain_closed
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.plain_of_pat5
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.no_genuine_completion_pat5
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.no_genuine_completion_reachable_pat5
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.acc_raw_of_plain_pat5
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.plain_acc_pat5_of_all
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.gamma0_range_realized_of_plain
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.gamma0_realized_of_plain
#print axioms LogicUnity.CrossRepo.SubtlePlainGamma0.r1check_plain_gamma0_shadows
