import LogicUnity.TrackC.SystemT
import Mathlib.Tactic

/-!
# LogicUnity.TrackC.ProofsParikh

Theorem P (LU-C-T1, notes C-R02): digit-count potentials.

* `target_theoremP_false` : the target `Target_TheoremP` as first stated is **false**.
  It asks for equality in every count context, including contexts too small for any
  further rule to apply.  Counterexample: the indicator of "at least one `▷` and at least
  one digit" never increases under a rule, and drops under `f▷ → ▷` in the empty context.
* `theorem_P` : the corrected statement.  If a function of the symbol counts, with values
  in any partial order, never increases under a rule, then every rule leaves it unchanged
  in every context that contains each symbol at least 16 times.  The proof walks once
  around the Parikh cycle (multiplicities 2, 3, 2, 3, 1, 1, 1, 1, 1).
* `theorem_P_no_strict` : in particular no rule is strict in every context.
-/

namespace LogicUnity.TrackC

/-! ### The stated target is false -/

/-- Indicator of "some `▷` and some digit". -/
def markerDigit (c : Sym → ℕ) : ℕ :=
  if 1 ≤ c .rmark ∧ 1 ≤ c .d0 + c .d1 + c .d2 + c .f + c .t then 1 else 0

theorem target_theoremP_false : ¬ Target_TheoremP := by
  intro h
  have hmono : ∀ r : Rule, ∀ ctx : Sym → ℕ,
      markerDigit (fun σ => ctx σ + r.rhs.count σ) ≤ markerDigit (fun σ => ctx σ + r.lhs.count σ) := by
    intro r ctx
    cases r <;> simp only [markerDigit, Rule.lhs, Rule.rhs] <;>
      (split_ifs <;> simp_all (config := { decide := true }))
  have := h ℕ markerDigit hmono .fR (fun _ => 0)
  exact absurd this (by decide)

/-! ### The corrected theorem -/

section

variable {P : Type} [PartialOrder P] (V : (Sym → ℕ) → P)

/-- One abelianized rule application. -/
def applyCount (r : Rule) (c : Sym → ℕ) : Sym → ℕ :=
  fun σ => c σ - r.lhs.count σ + r.rhs.count σ

def applyAll : List Rule → (Sym → ℕ) → (Sym → ℕ)
  | [], c => c
  | r :: l, c => applyAll l (applyCount r c)

/-- Number of occurrences of `σ` on the left of rule `r`, as a table. -/
def lhsC : Rule → Sym → ℕ
  | .fR, .f => 1 | .fR, .rmark => 1
  | .tR, .t => 1 | .tR, .rmark => 1
  | .f0, .f => 1 | .f0, .d0 => 1
  | .f1, .f => 1 | .f1, .d1 => 1
  | .f2, .f => 1 | .f2, .d2 => 1
  | .t0, .t => 1 | .t0, .d0 => 1
  | .t1, .t => 1 | .t1, .d1 => 1
  | .t2, .t => 1 | .t2, .d2 => 1
  | .l0, .lmark => 1 | .l0, .d0 => 1
  | .l1, .lmark => 1 | .l1, .d1 => 1
  | .l2, .lmark => 1 | .l2, .d2 => 1
  | _, _ => 0

/-- Number of occurrences of `σ` on the right of rule `r`, as a table. -/
def rhsC : Rule → Sym → ℕ
  | .fR, .rmark => 1
  | .tR, .d2 => 1 | .tR, .rmark => 1
  | .f0, .d0 => 1 | .f0, .f => 1
  | .f1, .d0 => 1 | .f1, .t => 1
  | .f2, .d1 => 1 | .f2, .f => 1
  | .t0, .d1 => 1 | .t0, .t => 1
  | .t1, .d2 => 1 | .t1, .f => 1
  | .t2, .d2 => 1 | .t2, .t => 1
  | .l0, .lmark => 1 | .l0, .t => 1
  | .l1, .lmark => 1 | .l1, .f => 2
  | .l2, .lmark => 1 | .l2, .f => 1 | .l2, .t => 1
  | _, _ => 0

theorem lhs_count (r : Rule) (σ : Sym) : r.lhs.count σ = lhsC r σ := by
  cases r <;> cases σ <;> rfl

theorem rhs_count (r : Rule) (σ : Sym) : r.rhs.count σ = rhsC r σ := by
  cases r <;> cases σ <;> rfl

theorem lhs_count_le_one (r : Rule) (σ : Sym) : r.lhs.count σ ≤ 1 := by
  cases r <;> cases σ <;> decide

theorem applyCount_le (hV : ∀ r : Rule, ∀ ctx : Sym → ℕ,
    V (fun σ => ctx σ + r.rhs.count σ) ≤ V (fun σ => ctx σ + r.lhs.count σ))
    (r : Rule) (c : Sym → ℕ) (hc : ∀ σ, 1 ≤ c σ) : V (applyCount r c) ≤ V c := by
  have h := hV r (fun σ => c σ - r.lhs.count σ)
  have e : (fun σ => c σ - r.lhs.count σ + r.lhs.count σ) = c := by
    funext σ
    have := lhs_count_le_one r σ
    have := hc σ
    omega
  rw [e] at h
  exact h

theorem applyCount_ge (r : Rule) (c : Sym → ℕ) (n : ℕ) (hc : ∀ σ, n + 1 ≤ c σ) :
    ∀ σ, n ≤ applyCount r c σ := by
  intro σ
  have := lhs_count_le_one r σ
  have := hc σ
  simp only [applyCount]
  omega

theorem applyAll_le (hV : ∀ r : Rule, ∀ ctx : Sym → ℕ,
    V (fun σ => ctx σ + r.rhs.count σ) ≤ V (fun σ => ctx σ + r.lhs.count σ)) :
    ∀ (l : List Rule) (c : Sym → ℕ), (∀ σ, l.length ≤ c σ) → V (applyAll l c) ≤ V c
  | [], c, _ => le_refl _
  | r :: l, c, hc => by
    have hc' : ∀ σ, l.length + 1 ≤ c σ := fun σ => by simpa using hc σ
    have h1 := applyCount_le V hV r c (fun σ => le_trans (Nat.le_add_left 1 _) (hc' σ))
    have h2 := applyAll_le hV l (applyCount r c) (applyCount_ge r c l.length hc')
    exact h2.trans h1

/-- The fourteen applications that complete the Parikh cycle after one application of `r`. -/
def cycleRest : Rule → List Rule
  | .fR => [.fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .t1, .l0, .l1, .l2]
  | .tR => [.fR, .fR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .t1, .l0, .l1, .l2]
  | .f1 => [.fR, .fR, .tR, .tR, .tR, .f1, .f2, .f2, .f2, .t0, .t1, .l0, .l1, .l2]
  | .f2 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .t0, .t1, .l0, .l1, .l2]
  | .t0 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t1, .l0, .l1, .l2]
  | .t1 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .l0, .l1, .l2]
  | .l0 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .t1, .l1, .l2]
  | .l1 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .t1, .l0, .l2]
  | .l2 => [.fR, .fR, .tR, .tR, .tR, .f1, .f1, .f2, .f2, .f2, .t0, .t1, .l0, .l1]
  | .f0 => []
  | .t2 => []

theorem cycleRest_length_le (r : Rule) : (cycleRest r).length ≤ 14 := by
  cases r <;> decide

set_option maxHeartbeats 2000000 in
/-- Walking once around the cycle returns to the starting counts. -/
theorem cycle_closes (r : Rule) (c : Sym → ℕ) (hc : ∀ σ, 16 ≤ c σ) :
    applyAll (cycleRest r) (applyCount r c) = c := by
  funext σ
  have := hc σ
  cases r <;> cases σ <;>
    simp only [cycleRest, applyAll, applyCount, lhs_count, rhs_count, lhsC, rhsC] <;>
    omega

/-- **Theorem P** (LU-C-T1), corrected statement: a function of the symbol counts that
never increases under a rule is left unchanged by every rule, in every context containing
each symbol at least 16 times. -/
theorem theorem_P (hV : ∀ r : Rule, ∀ ctx : Sym → ℕ,
    V (fun σ => ctx σ + r.rhs.count σ) ≤ V (fun σ => ctx σ + r.lhs.count σ))
    (r : Rule) (ctx : Sym → ℕ) (hctx : ∀ σ, 16 ≤ ctx σ) :
    V (fun σ => ctx σ + r.rhs.count σ) = V (fun σ => ctx σ + r.lhs.count σ) := by
  apply le_antisymm (hV r ctx)
  set c : Sym → ℕ := fun σ => ctx σ + r.lhs.count σ with hcdef
  have hc16 : ∀ σ, 16 ≤ c σ := fun σ => le_trans (hctx σ) (Nat.le_add_right _ _)
  have hstep : applyCount r c = fun σ => ctx σ + r.rhs.count σ := by
    funext σ; simp [applyCount, hcdef]
  have hrest := applyAll_le V hV (cycleRest r) (applyCount r c) (fun σ => by
    have h1 := applyCount_ge r c 15 (fun σ => hc16 σ) σ
    exact le_trans (cycleRest_length_le r) (le_trans (by norm_num) h1))
  rw [cycle_closes r c hc16, hstep] at hrest
  exact hrest

/-- No rule is strict in every context. -/
theorem theorem_P_no_strict (hV : ∀ r : Rule, ∀ ctx : Sym → ℕ,
    V (fun σ => ctx σ + r.rhs.count σ) ≤ V (fun σ => ctx σ + r.lhs.count σ)) (r : Rule) :
    ¬ ∀ ctx : Sym → ℕ, V (fun σ => ctx σ + r.rhs.count σ) < V (fun σ => ctx σ + r.lhs.count σ) := by
  intro h
  have := h (fun _ => 16)
  rw [theorem_P V hV r (fun _ => 16) (fun _ => le_refl _)] at this
  exact lt_irrefl _ this

end

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.target_theoremP_false
#print axioms LogicUnity.TrackC.theorem_P
#print axioms LogicUnity.TrackC.theorem_P_no_strict
