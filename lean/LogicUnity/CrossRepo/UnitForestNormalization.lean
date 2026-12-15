import LogicUnity.CrossRepo.EffectiveZetaSigned
import LogicUnity.CrossRepo.UnitForestJEvaluation

/-!
# Total executable normalization of unit forests

All operations reuse `EffectiveSelfIndexedEpsilon.Code`, its certified ordinal
addition and exponentiation, and its existing comparator. No new notation
algebra is introduced. The output is canonical for every `UnitForest.U` term,
including transient empty-limit-row units and every fundamental-sequence term.
-/

namespace LogicUnity.CrossRepo.UnitForestNormalization

open Ordinal Order LogicUnity.TrackA
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.UnitForestJEvaluation
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- The existing code algebra's representation of one. -/
def oneCode : Code := .node .zero 1 .zero

theorem oneCode_good : oneCode.Good := by
  simp [oneCode, Code.Good, Code.IsAtom, eval]

theorem oneCode_eval : eval oneCode = 1 := by simp [oneCode, eval]

/-- Index of the least epsilon number strictly above a good code's value. -/
def nextEpsilonIndex : Code → Code
  | .zero => .zero
  | .eps i => plus i oneCode
  | .node e _ _ => nextEpsilonIndex e

/-- The next-epsilon index is executable and carries its exact leastness law. -/
theorem nextEpsilonIndex_spec {a : Code} (ha : a.Good) :
    (nextEpsilonIndex a).Good ∧
      ∀ z : O, eval a < ε_ z ↔ eval (nextEpsilonIndex a) ≤ z := by
  induction a with
  | zero =>
    refine ⟨trivial, ?_⟩
    intro z
    simp only [nextEpsilonIndex, eval]
    exact iff_of_true (epsilon_pos z) zero_le
  | eps i ih =>
    have p := plus_spec i oneCode ha oneCode_good
    refine ⟨p.1, ?_⟩
    intro z
    change ε_ (eval i) < ε_ z ↔ eval (plus i oneCode) ≤ z
    rw [p.2, oneCode_eval]
    constructor
    · intro h
      exact Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 h)
    · intro h
      exact veblen_lt_veblen_iff_right.2 ((lt_add_one _).trans_le h)
  | node e n r ihe _ =>
    obtain ⟨he, hspec⟩ := ihe ha.1
    refine ⟨he, ?_⟩
    intro z
    change eval (.node e n r) < ε_ z ↔ eval (nextEpsilonIndex e) ≤ z
    rw [← hspec z]
    have v := view ha (show Code.node e n r ≠ .zero by simp)
    constructor
    · intro h
      exact ((right_le_opow (eval e) one_lt_omega0).trans v.pow_le).trans_lt h
    · intro h
      simpa only [omega0_opow_epsilon] using v.lt_pow h

/-- Remove the initial one from an index of at least two. Finite indices
lose one; infinite indices are unchanged, since `1 + l = l` there. -/
def predecessorIndex : Code → Code
  | .node .zero n _ => .node .zero (n - 1) .zero
  | a => a

/-- The restricted predecessor operation stays good and provides the exact
`1 + b` decomposition used by the general `J` evaluation law. -/
theorem predecessorIndex_spec {l : Code} (hl : l.Good)
    (h0 : l ≠ .zero) (h1 : l ≠ oneCode) :
    (predecessorIndex l).Good ∧ 1 ≤ eval (predecessorIndex l) ∧
      eval l = 1 + eval (predecessorIndex l) := by
  cases l with
  | zero => exact (h0 rfl).elim
  | eps i =>
    have hi : ω ≤ ε_ (eval i) := (omega0_lt_epsilon _).le
    exact ⟨hl, one_lt_omega0.le.trans hi, (one_add_of_omega0_le hi).symm⟩
  | node e n r =>
    cases e with
    | zero =>
      have rz : r = .zero := by
        have hr : eval r < 1 := by simpa only [eval, opow_zero] using hl.2.2.2.1
        exact (semantic_lt_and_eq r .zero hl.2.1 trivial).2.mp (Order.lt_one_iff.1 hr)
      subst r
      have hn : 2 ≤ n := by
        have hp := hl.2.2.1
        have hn1 : n ≠ 1 := by
          intro hn1
          subst n
          exact h1 rfl
        omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hg : (Code.node .zero (2 + k - 1) .zero).Good := by
        refine ⟨trivial, trivial, by omega, ?_, ?_⟩
        · simp [eval]
        · simp [Code.IsAtom]
      refine ⟨hg, ?_, ?_⟩
      · change 1 ≤ (ω : O) ^ 0 * ((2 + k - 1 : ℕ) : O) + 0
        simp only [opow_zero, one_mul, add_zero]
        exact_mod_cast (show 1 ≤ 2 + k - 1 by omega)
      · change (ω : O) ^ 0 * ((2 + k : ℕ) : O) + 0 =
          1 + ((ω : O) ^ 0 * ((2 + k - 1 : ℕ) : O) + 0)
        simp only [opow_zero, one_mul, add_zero]
        exact_mod_cast (show 2 + k = 1 + (2 + k - 1) by omega)
    | eps i =>
      have v := view hl (show Code.node (.eps i) n r ≠ .zero by simp)
      have hi : 1 ≤ eval (.eps i) := one_lt_omega0.le.trans (omega0_lt_epsilon _).le
      have hw : ω ≤ eval (.node (.eps i) n r) := by
        have p : ω ≤ ω ^ eval (.eps i) := by
          simpa only [opow_one] using opow_le_opow_right omega0_pos hi
        exact p.trans v.pow_le
      exact ⟨hl, one_lt_omega0.le.trans hw, (one_add_of_omega0_le hw).symm⟩
    | node f m s =>
      have v := view hl (show Code.node (.node f m s) n r ≠ .zero by simp)
      have hi : 1 ≤ eval (.node f m s) :=
        Order.one_le_iff_pos.2 (eval_pos hl.1 (by simp))
      have hw : ω ≤ eval (.node (.node f m s) n r) := by
        have p : ω ≤ ω ^ eval (.node f m s) := by
          simpa only [opow_one] using opow_le_opow_right omega0_pos hi
        exact p.trans v.pow_le
      exact ⟨hl, one_lt_omega0.le.trans hw, (one_add_of_omega0_le hw).symm⟩

/-- Executable evaluation of `J` on two good codes. -/
def evaluateJ (l a : Code) : Code :=
  if l = .zero then plus a (power a)
  else if l = oneCode then .eps (nextEpsilonIndex a)
  else .eps (plus (nextEpsilonIndex a) (power (predecessorIndex l)))

theorem evaluateJ_spec (l a : Code) (hl : l.Good) (ha : a.Good) :
    (evaluateJ l a).Good ∧ eval (evaluateJ l a) = J (eval l) (eval a) := by
  have next := nextEpsilonIndex_spec ha
  unfold evaluateJ
  split
  next h0 =>
    subst l
    have p := power_spec ha
    have s := plus_spec a (power a) ha p.1
    refine ⟨s.1, ?_⟩
    rw [s.2, p.2]
    exact (J_zero (eval a)).symm
  next h0 =>
    split
    next h1 =>
      subst l
      refine ⟨next.1, ?_⟩
      rw [oneCode_eval, J_one_eq_eps_of_least next.2]
      rfl
    next h1 =>
      obtain ⟨hp, hpos, heq⟩ := predecessorIndex_spec hl h0 h1
      have p := power_spec hp
      have s := plus_spec _ _ next.1 p.1
      refine ⟨s.1, ?_⟩
      change ε_ (eval (plus (nextEpsilonIndex a) (power (predecessorIndex l)))) = _
      rw [s.2, p.2, heq, J_add_one_eq_eps_of_least next.2 hpos]

/-- Normalize every unit forest in the existing epsilon code algebra. -/
def normalizeU : U → Code
  | .nil => .zero
  | .child i k => plus (normalizeU i) (power (normalizeU k))
  | .unit i l => evaluateJ (normalizeU l) (normalizeU i)

/-- Total normalization: no syntactic admission premise is required. -/
theorem normalizeU_spec (u : U) :
    (normalizeU u).Good ∧ eval (normalizeU u) = U.t u := by
  induction u with
  | nil => exact ⟨trivial, rfl⟩
  | child i k ihI ihK =>
    have p := power_spec ihK.1
    have s := plus_spec _ _ ihI.1 p.1
    refine ⟨s.1, ?_⟩
    change eval (plus (normalizeU i) (power (normalizeU k))) = U.t i + ω ^ U.t k
    rw [s.2, p.2, ihI.2, ihK.2]
  | unit i l ihI ihL =>
    have s := evaluateJ_spec _ _ ihL.1 ihI.1
    refine ⟨s.1, ?_⟩
    change eval (evaluateJ (normalizeU l) (normalizeU i)) = J (U.t l) (U.t i)
    rw [s.2, ihL.2, ihI.2]

theorem normalizeU_good (u : U) : (normalizeU u).Good := (normalizeU_spec u).1

theorem normalizeU_eval (u : U) : eval (normalizeU u) = U.t u := (normalizeU_spec u).2

/-- The output code certifies the actual UnitForest rank. -/
theorem normalizeU_rank (u : U) : HasRankU u (eval (normalizeU u)) := by
  rw [normalizeU_eval]
  exact theorem_J u

/-- The existing executable strict comparator is total on unit forests. -/
theorem normalizeU_less (u v : U) :
    less (normalizeU u) (normalizeU v) = true ↔ U.t u < U.t v := by
  rw [(semantic_lt_and_eq _ _ (normalizeU_good u) (normalizeU_good v)).1]
  rw [normalizeU_eval, normalizeU_eval]

/-- Equal ranks have literally identical canonical output codes. -/
theorem normalizeU_eq (u v : U) : normalizeU u = normalizeU v ↔ U.t u = U.t v := by
  rw [← (semantic_lt_and_eq _ _ (normalizeU_good u) (normalizeU_good v)).2]
  rw [normalizeU_eval, normalizeU_eval]

/-- All good codes occur, so the normalizer covers the complete source-value
quotient below `veblen 2 0`, not only a cofinal subfamily. -/
theorem normalizeU_surjective {c : Code} (hc : c.Good) : ∃ u : U, normalizeU u = c := by
  obtain ⟨u, hu⟩ := target_J_surjective (eval c) (eval_below_top hc)
  refine ⟨u, (semantic_lt_and_eq _ _ (normalizeU_good u) hc).2.mp ?_⟩
  rw [normalizeU_eval, hu]

/-- Every genuine transient step preserves the canonical syntax exactly. -/
theorem normalizeU_M {u : U} (h : U.steps u ≠ 0) :
    normalizeU (U.M u) = normalizeU u :=
  (normalizeU_eq _ _).2 (U.t_M u h)

/-- Deleting a final leaf subtracts exactly one from the source value. -/
theorem normalizeU_leaf (u : U) :
    eval (normalizeU u) + 1 = eval (normalizeU (.child u .nil)) := by
  simp [normalizeU_eval, U.t]

/-- The normalizer preserves strict fundamental-sequence descent. -/
theorem normalizeU_E_lt {u : U} (h : U.Lim u) (m : ℕ) :
    less (normalizeU (U.E m u)) (normalizeU u) = true :=
  (normalizeU_less _ _).2 ((U.E_facts u h).1 m)

/-- The source fundamental sequences remain cofinal after normalization. -/
theorem normalizeU_E_iSup {u : U} (h : U.Lim u) :
    (⨆ m : ℕ, eval (normalizeU (U.E (m + 1) u))) = eval (normalizeU u) := by
  simp only [normalizeU_eval]
  exact (U.E_facts u h).2

end LogicUnity.CrossRepo.UnitForestNormalization
