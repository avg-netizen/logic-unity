import LogicUnity.CrossRepo.SubtleOmegaMeasurable
import LogicUnity.CrossRepo.UnitForestLiteralRawLift
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
import LogicUnity.CrossRepo.PaUseGentzenDescent
import LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers
import LogicUnity.CrossRepo.CompilerUniformJump
import LogicUnity.CrossRepo.DoubleTreeReqTermRankMono
import LogicUnity.CrossRepo.DoubleTreeLoggedSync
import LogicUnity.CrossRepo.DoubleTreeLoggedAntichain

/-!
# Four notes at their stopping points: A-R1493, A-R1494, A-R1564, A-R1587

ROADMAP.md lists them in the row MEASURE, DOUBLETREE, COMPILER, COITERATE, PA-USE, WEAKBASE.
The audit of the stages had not read their statements. They need no large cardinal hypothesis.
-/

namespace LogicUnity.CrossRepo.TMainStageNotes

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### PA-USE (A-R1493)
The calculus `Deriv` is defined in the module. Its axiom rule takes every list of literals that is true
for all values of the variables. That is more than the axioms of arithmetic, and whether a list is such
an axiom is not decided by a program. -/

section
open LogicUnity.CrossRepo.PaUseGentzenDescent LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

/-- Each step lowers the height of a derivation of the empty sequent. Both are defined without ordinals. -/
theorem pa_step_descends (d : Deriv []) :
    less (gentzenOrd (step d)) (gentzenOrd d) = true :=
  LogicUnity.CrossRepo.PaUseGentzenDescent.gentzenOrd_step_lt d

end

section
open LogicUnity.CrossRepo.PaUseGentzenDescent LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

/-- If the order on the codes below ε₀ is well-founded, the empty sequent has no derivation. -/
theorem pa_consistent
    (hwf : WellFounded (fun a b : Eps0Code => less a.1 b.1 = true)) :
    IsEmpty (Deriv []) :=
  LogicUnity.CrossRepo.PaUseGentzenDescent.pa_consistent_of_eps0_wf hwf

end

section
open PaUseGentzenDescent EffectiveSelfIndexedEpsilon

/-- The order on the codes below ε₀ is well-founded: it is the order of their ordinals. -/
theorem pa_order_wellfounded : WellFounded (fun a b : Eps0Code => less a.1 b.1 = true) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun a : Eps0Code => eval a.1)) ?_
    (InvImage.wf _ Ordinal.lt_wf)
  intro a b h
  exact (semantic_lt_and_eq a.1 b.1 ((valid_iff _).1 a.2.1) ((valid_iff _).1 b.2.1)).1.1 h

/-- So there is no derivation of the empty sequent at all, and `pa_step_descends` speaks about an
empty type. Its content is the definition of the step and a proof that uses no ordinals. -/
theorem pa_no_refutation : IsEmpty (Deriv []) := pa_consistent pa_order_wellfounded

end


/-! ### WEAKBASE (A-R1494)
`RCA0Model` is a family of functions on ℕ closed under computation from a member. By a theorem cited
from the literature these are the ω-models of RCA₀. No derivation in the formal system is given. -/

section
open LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers
open UnitForestOrdinalFreeReversal
  (Desc NoteLess ForestLess Labelled Inv tick label steps_primitive
   pullState pull pullLabel pull_invariant pull_labels
   seek seek_bounded pushIndex push no_self_less reif_good tick_correct)

/-- In each such family: without an infinite path of raw calls there is no descending sequence of
notations; and three kinds of descending sequences exist together or not at all. -/
theorem weakbase_chain (M : RCA0Model) :
    ((¬ ∃ p ∈ M.sets, ∃ l ∈ M.sets, CodedRawPath p l) →
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) ∧
    ((¬ ∃ a ∈ M.sets, ∃ l ∈ M.sets, Labelled a l) ↔
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) ∧
    ((¬ ∃ a ∈ M.sets, Desc ForestLess a) ↔
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) :=
  LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.rca0_weakbase_chain M

end

section
open LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers
open UnitForestOrdinalFreeReversal
  (Desc NoteLess ForestLess Labelled Inv tick label steps_primitive
   pullState pull pullLabel pull_invariant pull_labels
   seek seek_bounded pushIndex push no_self_less reif_good tick_correct)

/-- The construction is computable from the given sequence. -/
theorem weakbase_push (a : ℕ → ℕ) : ComputableFrom a (push a) :=
  LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.push_computableFrom a

end

section


/-- The induction used. Its first three hypotheses, on the form of the predicate, are not needed for the
conclusion: it is ordinary induction on ℕ. -/
theorem weakbase_induction (a : ℕ → ℕ)
    (P : ℕ → Prop)
    (χ : List ℕ → ℕ → Bool) (B : ℕ → ℕ)
    (_hχ : Primrec₂ χ) (_hB : Primrec B)
    (_hiff : ∀ n, P n ↔ χ ((List.range (B n)).map a) n = true)
    (h0 : P 0) (hstep : ∀ n, P n → P (n + 1)) :
    ∀ n, P n :=
  LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.rca0_delta0_ind a P χ B _hχ _hB _hiff h0 hstep

end

section
open UnitForestOrdinalFreeReversal WeakbaseOrdinalFreeHelpers SubtleOmega

/-- With a normal measure there is no descending sequence of notations at all. Then both sides of each
clause of `weakbase_chain` are true. The content of the clauses is the computable construction. -/
theorem weakbase_right_side {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (M : NormalMeasure Ω) :
    ¬ ∃ a, Desc NoteLess a :=
  UnitForestLiteralRawLift.general_rank_implies_no_descending_notation (ranked_of_normalMeasure M)

end


/-! ### COMPILER (A-R1564)
`segmentTop` is φ(2,0). Nothing is said at or above it. -/

section
open LogicUnity.CrossRepo.CompilerUniformJump Ordinal OriginalProblems.Patterns
  RnCanonicalValueLimit DotCompilerSerialAll DotCompilerEpsilonSuccessor
  EffectiveSelfIndexedEpsilon
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}

/-- From an exact code for the epsilon number with index β and any code of value γ the operation gives an
exact code for the one with index β+ω^γ, as long as the index is below φ(2,0). -/
theorem compiler_jump {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q)
    (hlt : β + (ω : O) ^ valueIndex (asValue q hq) < segmentTop) :
    ExactAtom (jumpOp c q) (β + (ω : O) ^ valueIndex (asValue q hq)) :=
  LogicUnity.CrossRepo.CompilerUniformJump.jumpOp_exact S hq hlt

end

section
open LogicUnity.CrossRepo.CompilerUniformJump DotCompilerNextBand EffectiveSelfIndexedEpsilon

/-- One program gives an exact code for every normal term below φ(2,0). -/
theorem compiler_exact : ExactBelow compileAll segmentTop :=
  LogicUnity.CrossRepo.CompilerUniformJump.compileAll_exact

end

section
open LogicUnity.CrossRepo.CompilerUniformJump OriginalProblems.Patterns RnCanonicalValueLimit
  DotCompilerSerialAll EffectiveSelfIndexedEpsilon

/-- Every ordinal below φ(2,0) is reached. -/
theorem compiler_onto {x : O} (hx : x < segmentTop) :
    ∃ t : Code, t.Good ∧ eval t = x ∧
      ∃ hc : pattern 2 (compileAll t), valueIndex (asValue (compileAll t) hc) = x :=
  LogicUnity.CrossRepo.CompilerUniformJump.covers_phi_two_zero hx

end

section
open LogicUnity.CrossRepo.CompilerUniformJump Proofs.N61 EffectiveSelfIndexedEpsilon

/-- The comparison of terms is the comparison of the values of their codes. -/
theorem compiler_order {a b : Code} (ha : a.Good) (hb : b.Good)
    (ba : eval a < segmentTop) (bb : eval b < segmentTop) :
    less a b = true ↔ canonicalValue 2 (compileAll a) < canonicalValue 2 (compileAll b) :=
  LogicUnity.CrossRepo.CompilerUniformJump.compileAll_comparator_preserved ha hb ba bb

end

/-! ### DOUBLETREE (A-R1587) -/

section
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.DotConeForest
  LogicUnity.CrossRepo.DoubleTreeRequestGrammar

/-- The covering relation on request terms does not respect ranks. -/
theorem doubletree_terms_fail :
    ¬ (∀ t₁ t₂ : Roots, t₁.Ok Top 0 → t₂.Ok Top 0 → ReqTermCover t₁ t₂ →
      ∀ α β : Ordinal.{0}, HasRankRaw t₁.rows α → HasRankRaw t₂.rows β → α ≤ β) :=
  LogicUnity.CrossRepo.DoubleTreeReqTermRankMono.reqTermCover_not_rank_monotone

end

section
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.DotConeForest
  LogicUnity.CrossRepo.DoubleTreeRequestGrammar LogicUnity.CrossRepo.RnRespectingForestWQO

/-- No well-quasi-order on the labels repairs this for the tree embedding of the module. -/
theorem doubletree_no_labels (R : ℕ → ℕ → Prop) (hwqo : WellQuasiOrdered R) :
    ¬ (∀ t₁ t₂ : Roots, t₁.Ok Top 0 → t₂.Ok Top 0 →
      GEmb (k := 6) R (toGTree t₁) (toGTree t₂) →
      ∀ α β : Ordinal.{0}, HasRankRaw t₁.rows α → HasRankRaw t₂.rows β → α ≤ β) :=
  LogicUnity.CrossRepo.DoubleTreeReqTermRankMono.no_wqo_gEmb_rank_monotone R hwqo

end

section
open LogicUnity.CrossRepo.DoubleTreeLoggedSync LogicUnity.TrackA.Raw DotDoubleTreeLiveParent

/-- On diagrams that come from actual runs the synchronized covering respects ranks. -/
theorem doubletree_runs_rank {k : ℕ} {P Q : LoggedFull k}
    (h : Synchronized P.toFull Q.toFull) {α β : Ordinal.{0}}
    (hp : HasRankRaw P.tape α) (hq : HasRankRaw Q.tape β) : α ≤ β :=
  LogicUnity.CrossRepo.DoubleTreeLoggedSync.loggedFull_synchronized_rank h hp hq

end

section
open LogicUnity.CrossRepo.DoubleTreeLoggedSync DotDoubleTreeLiveParent

/-- It is a well-quasi-order there if copied pins keep their level. -/
theorem doubletree_runs_wqo (k : ℕ)
    (seq : ℕ → LoggedFull k) (hinv : ∀ n, CopyInvariantLvl (seq n).diagram) :
    ∃ i j, i < j ∧ Synchronized (seq i).toFull (seq j).toFull :=
  LogicUnity.CrossRepo.DoubleTreeLoggedSync.loggedFull_synchronized_wqo_copyInv k seq hinv

end

section
open LogicUnity.CrossRepo.DoubleTreeLoggedSync DotDoubleTreeLiveParent

/-- With one level it is a well-quasi-order without a condition. -/
theorem doubletree_runs_wqo_one :
    WellQuasiOrdered (fun P Q : LoggedFull 1 => Synchronized P.toFull Q.toFull) :=
  LogicUnity.CrossRepo.DoubleTreeLoggedSync.loggedFull_synchronized_wqo_one

end

section
open LogicUnity.CrossRepo.DoubleTreeLoggedAntichain DotDoubleTreeLiveParent

/-- With two or more levels and no condition it is not. The class of runs in this module has fewer
conditions than the class of the two theorems before. -/
theorem doubletree_runs_not_wqo (k : ℕ) (hk : 2 ≤ k) :
    ¬ WellQuasiOrdered (fun P Q : LoggedFull k => Synchronized P.toFull Q.toFull) :=
  LogicUnity.CrossRepo.DoubleTreeLoggedAntichain.loggedFull_synchronized_not_wqo k hk

end

section
open DoubleTreeLoggedAntichain DotDoubleTreeLiveParent

/-- The same failure in the class of the two positive theorems, so the condition on copied pins cannot
be dropped there for two or more levels. -/
theorem doubletree_same_class (k : ℕ) (hk : 2 ≤ k) :
    ¬ WellQuasiOrdered (fun P Q : DoubleTreeLoggedSync.LoggedFull k =>
      Synchronized P.toFull Q.toFull) := by
  intro h
  obtain ⟨i, j, l, c⟩ := h (fun n =>
    { toFull := (antiLogged k hk n).toFull, anchor := 3, steps := n+4,
      initTape := (antiLogged k hk n).initTape, logged := (antiLogged k hk n).logged,
      init_ge_two := by show 2 ≤ 3; omega
      anchor_pos := by omega
      anchor_le := by show 3 ≤ 3; omega
      exact_M := rfl })
  exact Nat.ne_of_lt l (antiLogged_synchronized_eq k hk c)

end


end LogicUnity.CrossRepo.TMainStageNotes
