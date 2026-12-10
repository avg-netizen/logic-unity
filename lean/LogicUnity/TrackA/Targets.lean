import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness
import OriginalProblems.Patterns
import Proofs.III25.DyadicRecurrence

/-!
# LogicUnity.TrackA.Targets

Universal Lean 4 statement targets for Track A (reflection algebra), connecting:
- Dougherty–Jech two-sorted embedding algebras (universal over arbitrary well-orders),
- Qi's pointer sequences & general basic Laver patterns,
- Carlson's pure R₁ (`R1Calculator`) and multi-order Rₙ (`OriginalProblems.Patterns`).

All targets here are stated as `Prop` definitions (zero `sorry`). Completed proofs
belong in sibling modules `LogicUnity/TrackA/*.lean` with `#print axioms`.
-/

namespace LogicUnity.TrackA

open R1Calculator OriginalProblems.Patterns Proofs.III25

/-! ### 1. Abstract Embedding Algebra (Dougherty–Jech Def. 5.1) -/

/-- A two-sorted embedding algebra on a well-ordered carrier `α`:
an algebraic carrier `A` with left-distributive application `app` acting by
strictly increasing self-maps on `α` with critical points obeying
`crit (app f g) = act f (crit g)`. -/
structure EmbeddingAlgebra (α : Type*) [LinearOrder α] [WellFoundedLT α] where
  A : Type*
  app : A → A → A
  act : A → α → α
  crit : A → α
  ld : ∀ a b c : A, app a (app b c) = app (app a b) (app a c)
  act_strictMono : ∀ a : A, StrictMono (act a)
  crit_lt : ∀ a : A, crit a < act a (crit a)
  crit_fix : ∀ a : A, ∀ x < crit a, act a x = x
  crit_app : ∀ a b : A, crit (app a b) = act a (crit b)
  act_app : ∀ a b : A, ∀ x, act (app a b) (act a x) = act a (act b x)

/-- `m`-linedness of a triple `(c, t₀, t_m)` in an embedding algebra (Qi Def. 2.2 / LIN).

STATUS (A-R10): this relation is empty for `m ≥ 1` (`ProofsLIN.not_lined_succ`): the step
clause makes one embedding send `c` to `t₀` and `t₀` to the previous endpoint. The intended
relation is `ProofsLIN.LinedC`. -/
def Lined {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (c : α) : ℕ → α → α → Prop
  | 0, x, y => c < x ∧ x = y
  | m + 1, x, y =>
      ∃ z, Lined E c m x z ∧
        ∃ a : E.A, E.crit a = c ∧ E.act a c = x ∧ E.act a x = z ∧ E.act a z = y

/-- **Target `LU-A-L2` (Lemma LIN):** if `(c, t₀, tₘ)` is `m`-lined in any
embedding algebra on `ℕ`, then `tₘ - c ≥ 2^m`.

STATUS (A-R10): holds vacuously (`ProofsLIN.target_LIN`). Lemma LIN itself is
`ProofsLIN.lin_nat` and, on any well-order, `ProofsLIN.lin_crit`. -/
def Target_LIN : Prop :=
  ∀ (E : EmbeddingAlgebra.{0, 0} ℕ) (c t₀ tₘ : ℕ) (m : ℕ),
    Lined E c m t₀ tₘ → c + 2 ^ m ≤ tₘ

/-! ### 2. Qi pointer sequences vs. Carlson pure `R₁` (Theorem D / Theorem O) -/

/-- A depth-first pointer sequence `u : List ℕ` (1-indexed parents, `0` = root). -/
def ValidPointerSeq (u : List ℕ) : Prop :=
  ∀ i (hi : i < u.length), u[i] ≤ i

/-- **Target `LU-A-T2` (Theorem D):** Connect Qi's canonical pointer sequence
for `γ : ONote` (`NF γ`) directly to `R1Calculator.principalSum γ` and
`R1Calculator.endpoint (.oadd γ 1 0)`.

(Implement the exact `ps : ONote → List ℕ` and forest realization predicate
in `LogicUnity/TrackA/PatternsBridge.lean` and prove the pointwise-least
realization theorem using `R1Calculator.PureR1.R1_iff_global`.) -/
--  STATUS (A-R10): met by `psToLeastTop := principalSum` (`TargetAudit.target_theoremD_trivial`);
--  a real statement needs `ps`, forests and least realizations as definitions.
--  STATUS (A-R12): Theorem D proper is `BridgeLevel1.bridge_canonical` (and, for the
--  semantic relation and all ordered forests, `BridgeSemantic.bridge_level1_semantic`).
def Target_TheoremD_Statement (psToLeastTop : ONote → ONote) : Prop :=
  ∀ γ : ONote, ONote.NF γ →
    (psToLeastTop γ).repr = (R1Calculator.principalSum γ).repr

/-! ### 3. Level-2 Bridge Target (`OriginalProblems.Patterns` R₂ ↔ Unit Forests / Beyond φ(2,0)) -/

/-- The ordinal `ε₀ = sup_n ω↑↑n`. -/
noncomputable def epsilon0 : Ordinal.{0} :=
  ⨆ n : ℕ, (fun α : Ordinal.{0} => Ordinal.omega0 ^ α)^[n] 1

/-- **Target `LU-A-Level2` (Bridge B5 at Level 2):**
Given any `rows` presenting pure `R₂` (`OriginalProblems.Patterns.presents (· ≤ 2) false rows`),
there is an order-preserving map from a syntactic class of patterns of embeddings
(extending unit forests past `φ(2,0)`) into `Ordinal.{0}` matching the `R₂`
landmark structure (`ε₀`, `φ(2,0)`, and next Wilken landmarks). -/
--  STATUS (A-R10): met by the one-point class (`TargetAudit.target_level2_trivial`).
def Target_Level2_R2_Bridge (Syn : Type) (rank : Syn → Ordinal.{0}) : Prop :=
  ∀ rows : OriginalProblems.Patterns.Rows,
    OriginalProblems.Patterns.presents (· ≤ 2) false rows →
    (∃ s : Syn, rank s = epsilon0) ∧
    (∃ α : Ordinal.{0}, ∀ s : Syn, rank s < α)

end LogicUnity.TrackA
