import LogicUnity.CrossRepo.AppMovingHighKey

/-! # The u-chain period law implies Laver's `π_n(1) ≤ π_n(2)`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-LAVER-UCHAIN-draft.md`.

A-R1075 reduced the moving route's necessary antitone law to `UChainPeriods`
(`π_n(u_(s+2)) ≤ π_n(u_(s+3))`, `u_(k+1) = 1·u_k = u_k·u_k`) and noted that the generator
instance `GenPeriods` (`π_n(1) ≤ π_n(2)`) is a separate statement. Here:

1. **Descent of the square law along right factors** (`sqTerm_right`): under totality
   (`Leveled`, i.e. Laver's `F` total), the square law at `a·b` implies the square law at `b`.
   Reason: `(a·b)·(a·b) = a·(b·b)` (LD) and `act_(a·c) ∘ act_a = act_a ∘ act_c`, so the square
   law at `a·b`, read on the range of `act_a`, is the square law at `b` conjugated by the
   strictly increasing `act_a`.
2. Every term's right spine ends at the generator, so the square law at **any single term**
   implies it at the generator (`sqTerm_gen_of_any`), which is `GenPeriods`
   (`genPeriods_of_sqTerm`).
3. Hence `Leveled ∧ UChainPeriods ⇒ GenPeriods` (`genPeriods_of_uChain`; one instance `s`
   suffices, `genPeriods_of_uChain_at`), and the route's own necessary inputs give it
   (`genPeriods_of_antitone`, `genPeriods_of_valBlock`).
4. Without any totality hypothesis, the table form of the square law (`TableSqLaw`, every
   `a ∈ A_n`) contains `GenPeriods` as its `a = 1` instance (`genPeriods_of_tableSq`).

`GenPeriods` is Dehornoy's "Question 1" (does `π_n(2) ≥ π_n(1)` always hold?), proved by
Laver from I3 (Handbook of Set Theory, ch. "Elementary embeddings and algebra", Prop. 3.12);
no I3-free proof is known to us. Under `Leveled` the u-chain square laws are moreover
downward closed in `s` (`uChain_down`). -/

namespace LogicUnity.CrossRepo.LaverUChain

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open AppMovingHighKey AppMovingCapWF AppDyadicOutputBound

/-- **The general law, in any Dougherty–Jech embedding algebra:** the square law
`act (c·c) ≤ act c` descends from `a·b` to its right factor `b`. -/
theorem sqLaw_right {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)
    (a b : E.A) (h : ∀ y, E.act (E.app (E.app a b) (E.app a b)) y≤E.act (E.app a b) y) :
    ∀ y, E.act (E.app b b) y≤E.act b y := by
  intro y
  have hy := h (E.act a y)
  rw [← E.ld, E.act_app, E.act_app] at hy
  exact (E.act_strictMono a).le_iff_le.mp hy

/-- The square law for a one-generator term, in the canonical action (needs totality). -/
def SqTerm (H : Leveled) (b : LTerm) : Prop := ∀ y, action H (.dot b b) y≤action H b y

theorem action_congr (H : Leveled) {a b : LTerm} (e : Observes a b) (k : ℕ) :
    action H a k=action H b k :=
  sig_congr H (dot_congr e (fun _ => rfl))

/-- **Descent along right factors.** -/
theorem sqTerm_right (H : Leveled) (a b : LTerm) (h : SqTerm H (.dot a b)) : SqTerm H b := by
  intro y
  have hy := h (action H a y)
  have ld : Observes (.dot (.dot a b) (.dot a b)) (.dot a (.dot b b)) :=
    fun n => (dyadicLD n a b b).symm
  rw [action_congr H ld, action_app H a (.dot b b) y, action_app H a b y] at hy
  exact (action_mono H a).le_iff_le.mp hy

/-- The square law at any single term gives it at the generator. -/
theorem sqTerm_gen_of_any (H : Leveled) : ∀ t, SqTerm H t → SqTerm H .gen
  | .gen, h => h
  | .dot a b, h => sqTerm_gen_of_any H b (sqTerm_right H a b h)

/-- The square law of a term as a period inequality at every finite level. -/
theorem sqTerm_iff_periods (H : Leveled) (b : LTerm) :
    SqTerm H b ↔ ∀ n p q, FirstHit (2^n) (evalL n b) p →
      FirstHit (2^n) (evalL n (.dot b b)) q → p≤q :=
  action_le_iff_periods H b (.dot b b)

theorem genPeriods_iff_sqTerm (H : Leveled) : GenPeriods ↔ SqTerm H .gen :=
  (sqTerm_iff_periods H .gen).symm

/-- **Square law anywhere ⇒ `π_n(1) ≤ π_n(2)`** (under totality). -/
theorem genPeriods_of_sqTerm (H : Leveled) (t : LTerm) (h : SqTerm H t) : GenPeriods :=
  (genPeriods_iff_sqTerm H).mpr (sqTerm_gen_of_any H t h)

/-- `u_k·u_k` and `u_(k+1)` have the same value in every table. -/
theorem uL_sq (k : ℕ) : Observes (.dot (uL k) (uL k)) (uL (k+1)) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro n
    change evalL n (.dot (.dot .gen (uL k)) (.dot .gen (uL k)))=evalL n (.dot .gen (uL (k+1)))
    rw [← dyadicLD n .gen (uL k) (uL k)]
    exact dot_congr (fun _ => rfl) ih n

/-- The `s`-th instance of `UChainPeriods` is the square law at `u_(s+2)`. -/
def UChainAt (s : ℕ) : Prop :=
  ∀ n p q, FirstHit (2^n) (evalL n (uL (s+2))) p →
    FirstHit (2^n) (evalL n (uL (s+3))) q → p≤q

theorem uChainAt_iff_sqTerm (H : Leveled) (s : ℕ) : UChainAt s ↔ SqTerm H (uL (s+2)) := by
  rw [sqTerm_iff_periods]
  unfold UChainAt
  have e : ∀ n, evalL n (.dot (uL (s+2)) (uL (s+2)))=evalL n (uL (s+3)) := uL_sq (s+2)
  simp only [e]

/-- **One instance of the u-chain law already gives Laver's `π_n(1) ≤ π_n(2)`.** -/
theorem genPeriods_of_uChain_at (H : Leveled) (s : ℕ) (h : UChainAt s) : GenPeriods :=
  genPeriods_of_sqTerm H _ ((uChainAt_iff_sqTerm H s).mp h)

/-- **Main implication:** totality of `F` plus `UChainPeriods` gives `GenPeriods`. -/
theorem genPeriods_of_uChain (H : Leveled) (h : UChainPeriods) : GenPeriods :=
  genPeriods_of_uChain_at H 0 (h 0)

/-- Under totality the u-chain laws are downward closed in `s`. -/
theorem uChain_down (H : Leveled) {s t : ℕ} (st : s≤t) (h : UChainAt t) : UChainAt s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le st
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih (Nat.le_add_right _ _)
    apply (uChainAt_iff_sqTerm H _).mpr
    have h' := (uChainAt_iff_sqTerm H (s+(k+1))).mp h
    exact sqTerm_right H .gen (uL (s+k+2)) h'

/-- The route's necessary antitone law (A-R1067/A-R1075) forces `π_n(1) ≤ π_n(2)`. -/
theorem genPeriods_of_antitone (H : Leveled)
    (h : ∀ s k y, step (canonicalAlgebra H) generator (s+k) y≤step (canonicalAlgebra H) generator s y) :
    GenPeriods :=
  genPeriods_of_uChain H ((antitone_iff_uChain H).mp h)

/-- A-R1070's sufficient input `ValBlock` forces `π_n(1) ≤ π_n(2)`. -/
theorem genPeriods_of_valBlock (H : Leveled) (b : AppMovingRealized.ValBlock H) : GenPeriods :=
  genPeriods_of_uChain H (uChain_of_valBlock b)

/-- The table form of the square law: `π_n(a) ≤ π_n(a⋆a)` for every `a ∈ A_n`. -/
def TableSqLaw : Prop :=
  ∀ n a, 0<a → a≤2^n → ∀ p q, FirstHit (2^n) a p → FirstHit (2^n) (value (2^n) a a) q → p≤q

/-- No totality needed: the table square law contains `GenPeriods` (the row `a = 1`). -/
theorem genPeriods_of_tableSq (h : TableSqLaw) : GenPeriods := by
  intro n p q hp hq
  exact h n 1 Nat.one_pos Nat.one_le_two_pow p q hp hq

/-- The table square law implies every term-level square law at every level. -/
theorem tableSq_term (h : TableSqLaw) (b : LTerm) :
    ∀ n p q, FirstHit (2^n) (evalL n b) p → FirstHit (2^n) (evalL n (.dot b b)) q → p≤q := by
  intro n p q hp hq
  obtain ⟨b0,b1⟩ := evalL_range n b
  exact h n (evalL n b) b0 b1 p q hp hq

/-- The table square law also gives `UChainPeriods` (no totality needed). -/
theorem uChain_of_tableSq (h : TableSqLaw) : UChainPeriods := by
  intro s n p q hp hq
  have e : evalL n (uL (s+3))=evalL n (.dot (uL (s+2)) (uL (s+2))) := (uL_sq (s+2) n).symm
  rw [e] at hq
  exact tableSq_term h (uL (s+2)) n p q hp hq

end LogicUnity.CrossRepo.LaverUChain
