import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic

/-!
# LogicUnity.TrackA.ForestRank

Theorem O (LU-A-T4, notes A-R08 §1) as a statement about a recursion on ordered forests.

An ordered forest is either empty or a forest followed by one more tree, given by the
forest of its children (`F.snoc init kids`).  Trees may be listed in any order.

On forest patterns Qi's operations act as follows (A-R08, Lemma M, rules 1–2; not
formalized here): if the last tree is a single node the pattern is of successor type and
`del` removes it; otherwise it is of limit type and `E m` removes the last node of the
depth-first listing — a leaf — and repeats the subtree of its parent `2 ^ m` times.
`F.E` is that operation and `HasRank` is Qi's Definition 4.10 restricted to these two
rules, with the supremum taken over `m ≥ 1` as in his definition.

* `hasRank_o` : every forest has rank `o F = Σ ω ^ o(children)`, the ordinary ordinal sum
  in the listed order.
* `hasRank_unique` : the rank is unique.
-/

namespace LogicUnity.TrackA

open Ordinal

/-- Ordered forests: a forest followed by a tree with the given forest of children. -/
inductive F : Type
  | nil : F
  | snoc (init : F) (kids : F) : F

namespace F

/-- The ordinal of a forest: ordinary sum of `ω ^ (ordinal of the children)`. -/
noncomputable def o : F → Ordinal.{0}
  | nil => 0
  | snoc i c => o i + ω ^ o c

/-- `i` followed by `n` trees with children `c`. -/
def rep : ℕ → F → F → F
  | 0, i, _ => i
  | n + 1, i, c => snoc (rep n i c) c

/-- Qi's `E(m)` on a forest whose last tree has a child; `del` when the last tree is a
single node. -/
def E (m : ℕ) : F → F
  | nil => nil
  | snoc i c =>
    match c with
    | nil => i
    | snoc c' d =>
      match d with
      | nil => rep (2 ^ m) i c'
      | snoc _ _ => snoc i (E m c)

theorem o_rep (n : ℕ) (i c : F) : (rep n i c).o = i.o + ω ^ c.o * n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, o, ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem E_leaf (m : ℕ) (i c' : F) : E m (snoc i (snoc c' nil)) = rep (2 ^ m) i c' := rfl

theorem E_deep (m : ℕ) (i c' d e : F) :
    E m (snoc i (snoc c' (snoc d e))) = snoc i (E m (snoc c' (snoc d e))) := rfl

theorem omega_opow_pos (a : Ordinal.{0}) : 0 < ω ^ a := opow_pos a omega0_pos

/-- The two facts behind Theorem O: the terms of the fundamental sequence are smaller, and
their supremum (over `m ≥ 1`) is the ordinal of the forest. -/
theorem E_facts : ∀ (k : F), k ≠ nil → ∀ (i : F),
    (∀ m, (E m (snoc i k)).o < (snoc i k).o) ∧
      ⨆ m : ℕ, (E (m + 1) (snoc i k)).o = (snoc i k).o
  | nil, h, _ => absurd rfl h
  | snoc c' nil, _, i => by
    have hlt : ∀ n : ℕ, i.o + ω ^ c'.o * (n : Ordinal) < i.o + ω ^ (c'.o + 1) := by
      intro n
      rw [← Order.succ_eq_add_one c'.o, opow_succ]
      exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (omega_opow_pos _))
    have ho : (snoc i (snoc c' nil)).o = i.o + ω ^ (c'.o + 1) := by simp [o]
    constructor
    · intro m
      rw [E_leaf, o_rep, ho]
      exact hlt _
    · rw [ho]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro m
        rw [E_leaf, o_rep]
        exact (hlt _).le
      · rw [← Order.succ_eq_add_one c'.o, opow_succ, ← iSup_mul_natCast, Ordinal.add_iSup]
        apply Ordinal.iSup_le
        intro n
        have hn : (n : Ordinal.{0}) ≤ ((2 ^ (n + 1) : ℕ) : Ordinal.{0}) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
        calc i.o + ω ^ c'.o * (n : Ordinal)
            ≤ i.o + ω ^ c'.o * ((2 ^ (n + 1) : ℕ) : Ordinal) :=
              (add_le_add_iff_left _).2 (mul_le_mul_right hn _)
          _ = (E (n + 1) (snoc i (snoc c' nil))).o := by rw [E_leaf, o_rep]
          _ ≤ _ := Ordinal.le_iSup (fun m => (E (m + 1) (snoc i (snoc c' nil))).o) n
  | snoc c' (snoc d e), _, i => by
    obtain ⟨ih1, ih2⟩ := E_facts (snoc d e) (by simp) c'
    constructor
    · intro m
      rw [E_deep]
      simp only [o]
      have := ih1 m
      simp only [o] at this
      exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 this)
    · have h1 : ∀ m, (E (m + 1) (snoc i (snoc c' (snoc d e)))).o
          = i.o + ω ^ (E (m + 1) (snoc c' (snoc d e))).o := fun m => by rw [E_deep]; rfl
      simp only [h1]
      have h2 : (snoc i (snoc c' (snoc d e))).o = i.o + ω ^ (snoc c' (snoc d e)).o := rfl
      rw [h2, ← ih2, (isNormal_opow one_lt_omega0).map_iSup (Ordinal.bddAbove_of_small),
        (isNormal_add_right i.o).map_iSup (Ordinal.bddAbove_of_small)]

end F

/-- Qi's rank (Definition 4.10) on forests: zero, successor, and supremum of the
fundamental sequence over `m ≥ 1`. -/
inductive HasRank : F → Ordinal.{0} → Prop
  | nil : HasRank F.nil 0
  | succ {i : F} {α : Ordinal.{0}} : HasRank i α → HasRank (F.snoc i F.nil) (α + 1)
  | lim {i c : F} (hc : c ≠ F.nil) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRank (F.E (m + 1) (F.snoc i c)) (f m)) → HasRank (F.snoc i c) (⨆ m, f m)

/-- **Theorem O** (LU-A-T4): every forest, in any listing order, has rank the ordinary
ordinal sum `o`. -/
theorem hasRank_o : ∀ (α : Ordinal.{0}) (x : F), x.o = α → HasRank x x.o := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x hx
    cases x with
    | nil => simpa [F.o] using HasRank.nil
    | snoc i c =>
      by_cases hc : c = F.nil
      · subst hc
        have hlt : i.o < α := by
          rw [← hx]; simp [F.o]
        have := HasRank.succ (ih i.o hlt i rfl)
        simpa [F.o] using this
      · obtain ⟨h1, h2⟩ := F.E_facts c hc i
        have key := HasRank.lim hc (fun m => (F.E (m + 1) (F.snoc i c)).o)
          (fun m => ih _ (hx ▸ h1 (m + 1)) _ rfl)
        rw [h2] at key
        exact key

theorem theorem_O (x : F) : HasRank x x.o := hasRank_o x.o x rfl

/-- The rank is unique. -/
theorem hasRank_unique {x : F} {α β : Ordinal.{0}} (h1 : HasRank x α) (h2 : HasRank x β) :
    α = β := by
  induction h1 generalizing β with
  | nil => cases h2; rfl
  | succ _ ih =>
    cases h2 with
    | succ h => rw [ih h]
    | lim hc _ _ => exact absurd rfl hc
  | lim hc f _ ih =>
    cases h2 with
    | succ _ => exact absurd rfl hc
    | lim _ g hg =>
      have : f = g := funext fun m => ih m (hg m)
      rw [this]

/-- Qi's rank on forests is exactly `o`. -/
theorem hasRank_iff (x : F) (α : Ordinal.{0}) : HasRank x α ↔ α = x.o :=
  ⟨fun h => hasRank_unique h (theorem_O x), fun h => h ▸ theorem_O x⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_O
#print axioms LogicUnity.TrackA.hasRank_iff
