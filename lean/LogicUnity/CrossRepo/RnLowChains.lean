import LogicUnity.CrossRepo.RnExtentGap
import LogicUnity.TrackA.BridgeSemantic
import Mathlib.Order.Fin.Basic

/-!
# Finite low chains for the first pure-R₂ extent gap

The low-realization supplier of `RnExtentGap` is reduced to a precise initial
reduct agreement: pure-R₁ relations below ε₀ transfer to the ambient row 1.
Arbitrarily long finite pure-R₁ chains below ε₀ are constructed from the
existing greedy realization of a chain forest and its proved semantic bridge.
No finite-pattern realization theorem is a new assumption.
-/

namespace LogicUnity.CrossRepo.RnLowChains

open Ordinal OriginalProblems.Patterns R1Calculator R1Calculator.OrderedForest
open R1Calculator.PureR1 LogicUnity.TrackA
open LogicUnity.CrossRepo.RnExtentGap LogicUnity.CrossRepo.RnCorrespondenceCap

/-- Every raw finite Cantor-normal-form expression denotes an ordinal below ε₀.
Normality is unnecessary for this upper bound. -/
theorem note_repr_lt_epsilon : ∀ a : ONote, a.repr < (ε₀ : Ord)
  | .zero => epsilon_pos 0
  | .oadd e n a => by
      have he := note_repr_lt_epsilon e
      have ha := note_repr_lt_epsilon a
      have hp : IsPrincipal (· + ·) (ε₀ : Ord) := by
        simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (ε₀ : Ord)
      have hpow : (ω : Ord) ^ e.repr < ε₀ := by
        have h := (opow_lt_opow_iff_right one_lt_omega0).2 he
        simpa only [omega0_opow_epsilon] using h
      have hmul : ∀ k : ℕ, (ω : Ord) ^ e.repr * (k : Ord) < ε₀ := by
        intro k
        induction k with
        | zero => simpa only [Nat.cast_zero, mul_zero] using epsilon_pos (0 : Ord)
        | succ k ih =>
            rw [Nat.cast_succ, mul_add_one]
            exact hp ih hpow
      change (ω : Ord) ^ e.repr * (n : ℕ) + a.repr < ε₀
      exact hp (hmul n) ha

/-- A single rooted chain with exactly `n` vertices. -/
def chainForest : ℕ → Forest
  | 0 => .nil
  | n + 1 => .cons (chainForest n) .nil

@[simp] theorem chainForest_size (n : ℕ) : (chainForest n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainForest, Forest.size, ih]

/-- Every induced semantic realization of a chain forest is a row-1 chain,
including the diagonal cases. -/
theorem realizes_chainForest : ∀ n (f : Fin (chainForest n).size → Ord),
    RealizesR1 (chainForest n) f →
      ∀ i j, i ≤ j → R1 (f i) (f j)
  | 0, _, _ => fun i => Fin.elim0 i
  | n + 1, f, hf => by
      rcases hf with ⟨hc, _, hrootc, _, _⟩
      have ihc := realizes_chainForest n _ hc
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          exact R1_refl _
        · refine Fin.addCases ?_ ?_ j
          · intro jc _
            exact (hrootc jc).2
          · intro jr
            exact Fin.elim0 jr
      · refine Fin.addCases ?_ ?_ i
        · intro ic j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro hij
            change ic.val + 1 ≤ 0 at hij
            omega
          · refine Fin.addCases ?_ ?_ j
            · intro jc hij
              apply ihc
              change ic.val + 1 ≤ jc.val + 1 at hij
              change ic.val ≤ jc.val
              omega
            · intro jr
              exact Fin.elim0 jr
        · intro ir
          exact Fin.elim0 ir

/-- **Unconditional low-chain supplier for the semantic pure-R₁ relation.**
The labels come from the existing normal-form greedy forest construction. -/
theorem pureR1_low_chains (n : ℕ) :
    ∃ f : Fin n → Ord, StrictMono f ∧ (∀ i, f i < ε₀) ∧
      ∀ i j, i ≤ j → R1 (f i) (f j) := by
  let e : Fin n ≃o Fin (chainForest n).size :=
    Fin.castOrderIso (chainForest_size n).symm
  let labels : Fin (chainForest n).size → Ord :=
    fun i => ((chainForest n).label 0 i).repr
  have hm : StrictMono labels := Forest.greedy_strictMono _ ONote.NF.zero
  have hreal : RealizesR1 (chainForest n) labels :=
    (bridge_level1_semantic (chainForest n) ONote.NF.zero).2.1
  refine ⟨labels ∘ e, hm.comp e.strictMono, ?_, ?_⟩
  · intro i
    exact note_repr_lt_epsilon _
  · intro i j hij
    exact realizes_chainForest n labels hreal (e i) (e j) (e.monotone hij)

/-- Transfer requires only the forward pure-R₁ implication below ε₀.
The relation agreement is kept explicit for the caller proving it. -/
theorem lowFirstChains_of_pureR1 {rows : Rows}
    (htransfer : ∀ a b, b < (ε₀ : Ord) → R1 a b → rows 1 a b) :
    LowFirstChains rows ε₀ := by
  intro n
  obtain ⟨f, hm, hb, hf⟩ := pureR1_low_chains n
  exact ⟨f, hm, hb, fun i j hij => htransfer _ _ (hb j) (hf i j hij)⟩

/-- An equivalence of the initial row-1 reducts supplies the same transfer. -/
theorem lowFirstChains_of_agreement {rows : Rows}
    (hagree : ∀ a b, b < (ε₀ : Ord) → (rows 1 a b ↔ R1 a b)) :
    LowFirstChains rows ε₀ :=
  lowFirstChains_of_pureR1 (fun a b hb h => (hagree a b hb).2 h)

/-- The earlier paper low-realization supplier is now reduced to initial
row-1 agreement alone. Order preservation and row-2 reflexivity come from
the ambient semantic presentation. -/
theorem lowWithoutSecond_of_pureR1 {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (htransfer : ∀ a b, b < (ε₀ : Ord) → R1 a b → rows 1 a b) :
    LowWithoutSecond rows ε₀ :=
  lowWithoutSecond_of_chains (orderedRows_of_presents hR h1 h2)
    (second_refl_of_presents hR h2) (lowFirstChains_of_pureR1 htransfer)

/-- First pure-R₂ least-extent gap, with the low-realization hypothesis
replaced by the precise row-1 reduct transfer. -/
theorem epsilon_gap_of_pureR1_transfer {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (htransfer : ∀ a b, b < (ε₀ : Ord) → R1 a b → rows 1 a b)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * (ω + 1) ≤ leastVal rows P d :=
  epsilon_extent_gap hR hT
    (lowWithoutSecond_of_pureR1 hR (by decide) (by decide) htransfer) hP d hd

end LogicUnity.CrossRepo.RnLowChains

#print axioms LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon
#print axioms LogicUnity.CrossRepo.RnLowChains.pureR1_low_chains
#print axioms LogicUnity.CrossRepo.RnLowChains.lowFirstChains_of_pureR1
#print axioms LogicUnity.CrossRepo.RnLowChains.lowWithoutSecond_of_pureR1
#print axioms LogicUnity.CrossRepo.RnLowChains.epsilon_gap_of_pureR1_transfer
