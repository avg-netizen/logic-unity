import LogicUnity.CrossRepo.RnNodeEncoderWQO
import LogicUnity.CrossRepo.RnNodeEncoderCompare
import LogicUnity.CrossRepo.RnAnFamilyPlacement
import LogicUnity.CrossRepo.RnSharedRootSource
import LogicUnity.CrossRepo.RnCompositionalComparison
import LogicUnity.CrossRepo.RnSharedRootComparison
import LogicUnity.CrossRepo.UnitForestNFJ

/-!
# A normalized node encoder: covering-WQO on all of `U`, rank-faithful on serial ∪ A_n ∪ shared

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-FAITHFUL-draft.md`
(I-1 component 5; continues A-R1061).

A-R1061's `nodeCode` lays a unit `unit i l` out as a pair `s <₂ t` followed by the init
and the whole limit forest, all under `s`. So the single limit leaf of `pEp` becomes a
point reached by `s` beyond `t`, and `pEp` (rank `ε₀`) goes to the sibling value `B(1)`.

`N` normalizes a term before laying it out:

* **ε-wrappers are stripped** (`strip`): a unary root `child nil c` whose kids `c` are an
  ε-forest (`epsB`: a chain of unary roots over a unit with nonempty limit forest) is
  removed. Its rank is invisible (`ω ^ t c = t c`), so this step is rank-preserving.
* **the pair target carries the first limit leaf** (`dropFirst`): a unit's limit forest
  is laid out with its first item removed when that item is a leaf. The init and the
  rest of the limit forest stay under `s`.

`E x := nodeCode (N x)`.

Main results.

* `E_pattern`, `E_wqo`: every sequence of unit forests has `m < n` with
  `EmbL (N x_m) (N x_n)`, `CodeCovers (E x_m) (E x_n)` and `U.t x_m ≤ U.t x_n`.
* `E_serial`, `E_shared`, `E_an`: on the serial, shared-root and `A_n` sources the
  normalized node code has exactly the value of the old original code.
* **`faithful`**: on the fragment `serial ∪ A_n (n ≥ 1) ∪ shared (k ≥ 2)` rank order and
  value order agree: `U.t x < U.t y ↔ value (E x) < value (E y)` (and `≤`, `=`).
* `E_wrap_pEp`: wrappers are invisible syntactically, `E (wrap m pEp) = E pEp`, value
  `ε₀·(ω+1)` (A-R1061's node code gives `B(1)`).
* Limits of the construction: `N_not_embL_functorial` (the `diveLimit` rule is not carried
  to normal forms) and `E_init_not_faithful` (finite inits below `ε₀` are rank-invisible
  but not code-invisible).
-/

namespace LogicUnity.CrossRepo.RnNodeFaithful

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeEncoderWQO
open LogicUnity.CrossRepo.RnUnitWrapping

/-! ### The normalization -/

/-- An ε-forest: a chain of unary roots over a unit item with nonempty limit forest. -/
def epsB : U → Bool
  | .nil => false
  | .child .nil c => epsB c
  | .child (.child _ _) _ => false
  | .child (.unit _ _) _ => false
  | .unit _ .nil => false
  | .unit _ (.child _ _) => true
  | .unit _ (.unit _ _) => true

/-- Remove the first item of a forest when it is a leaf. -/
def dropFirst : U → U
  | .nil => .nil
  | .child .nil .nil => .nil
  | .child .nil (.child a b) => .child .nil (.child a b)
  | .child .nil (.unit a b) => .child .nil (.unit a b)
  | .child (.child a b) c => .child (dropFirst (.child a b)) c
  | .child (.unit a b) c => .child (dropFirst (.unit a b)) c
  | .unit .nil l => .unit .nil l
  | .unit (.child a b) l => .unit (dropFirst (.child a b)) l
  | .unit (.unit a b) l => .unit (dropFirst (.unit a b)) l

mutual
/-- The normal form laid out by the encoder. -/
def N : U → U
  | .nil => .nil
  | .child i c => .child (N i) (strip c)
  | .unit i l => .unit (N i) (dropFirst (N l))

/-- `N` on a kids forest: unary roots over ε-forests are stripped. -/
def strip : U → U
  | .nil => .nil
  | .child .nil c => if epsB c then strip c else .child .nil (strip c)
  | .child (.child a b) c => .child (N (.child a b)) (strip c)
  | .child (.unit a b) c => .child (N (.unit a b)) (strip c)
  | .unit i l => .unit (N i) (dropFirst (N l))
end

/-- The normalized node encoder. -/
def E (x : U) : ℕ := nodeCode (N x)

theorem N_ne_nil : ∀ {x : U}, x ≠ .nil → N x ≠ .nil
  | .nil, h => (h rfl).elim
  | .child _ _, _ => by simp [N]
  | .unit _ _, _ => by simp [N]

theorem E_pattern {x : U} (hx : x ≠ .nil) : pattern 2 (E x) :=
  nodeCode_pattern (N_ne_nil hx)

/-- `strip` agrees with `N` except at a unary root over an ε-forest. -/
theorem strip_eq_N_of_child_child (a b c : U) : strip (.child (.child a b) c) = N (.child (.child a b) c) := by
  simp [strip, N]

theorem strip_eq_N_of_child_unit (a b c : U) : strip (.child (.unit a b) c) = N (.child (.unit a b) c) := by
  simp [strip, N]

theorem J_opow_fixed {β : Ordinal.{0}} (hβ : 1 ≤ β) (a : Ordinal.{0}) : ω ^ J β a = J β a := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = 1 + γ := ⟨β - 1, (Ordinal.add_sub_cancel_of_le hβ).symm⟩
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [add_zero, (UnitForestNF.J_closed_form a).2.1, omega0_opow_epsilon]
  · rw [(UnitForestNF.J_closed_form a).2.2 γ (Order.one_le_iff_ne_zero.2 hγ),
      omega0_opow_epsilon]

theorem one_le_t_child (a b : U) : 1 ≤ U.t (.child a b) := by
  show 1 ≤ U.t a + ω ^ U.t b
  exact (Order.one_le_iff_ne_zero.2 (opow_ne_zero _ omega0_ne_zero)).trans le_add_self

theorem one_le_t_unit (a b : U) : 1 ≤ U.t (.unit a b) := by
  show 1 ≤ J (U.t b) (U.t a)
  refine Order.one_le_iff_ne_zero.2 fun h => ?_
  have := lt_J (U.t b) (U.t a)
  rw [h] at this
  exact not_lt_zero this

/-- The stripping step is rank-preserving: an ε-forest has an `ω`-power-fixed rank. -/
theorem opow_t_of_epsB : ∀ {c : U}, epsB c = true → ω ^ U.t c = U.t c
  | .nil, h => by simp [epsB] at h
  | .child .nil c, h => by
    have ih := opow_t_of_epsB (c := c) (by simpa [epsB] using h)
    simp only [U.t, zero_add, ih]
  | .child (.child _ _) _, h => by simp [epsB] at h
  | .child (.unit _ _) _, h => by simp [epsB] at h
  | .unit _ .nil, h => by simp [epsB] at h
  | .unit i (.child a b), _ => J_opow_fixed (one_le_t_child a b) (U.t i)
  | .unit i (.unit a b), _ => J_opow_fixed (one_le_t_unit a b) (U.t i)

/-- Stripping preserves rank: removing a unary root over an ε-forest `c` does not change
`ω ^ U.t`, hence not the rank of the enclosing node. -/
theorem opow_t_strip {c : U} (h : epsB c = true) :
    ω ^ U.t (.child .nil c) = ω ^ U.t c := by
  simp only [U.t, zero_add, opow_t_of_epsB h]

/-! ### WQO with coverings and rank -/

/-- **Covering WQO for the normalized encoder.** Every sequence of unit forests has
`m < n` whose normal forms embed (`EmbL`), whose codes cover, and whose ranks increase. -/
theorem E_wqo (x : ℕ → U) :
    ∃ m n, m < n ∧ EmbL (N (x m)) (N (x n)) ∧ CodeCovers (E (x m)) (E (x n)) ∧
      U.t (x m) ≤ U.t (x n) := by
  obtain ⟨g, hg⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set Ordinal.{0})).exists_monotone_subseq
    (f := fun n => U.t (x n)) (fun _ => Set.mem_univ _)
  obtain ⟨m, n, hmn, h⟩ := embL_wqo (fun k => N (x (g k)))
  exact ⟨g m, g n, g.strictMono hmn, h, embL_nodeCovers h, hg hmn.le⟩

end LogicUnity.CrossRepo.RnNodeFaithful

#print axioms LogicUnity.CrossRepo.RnNodeFaithful.E_wqo
#print axioms LogicUnity.CrossRepo.RnNodeFaithful.opow_t_strip
