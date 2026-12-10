import OriginalProblems.Patterns
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-!
# LogicUnity.Lanes.OpusA.ReachEps

The reflection side above ε₀, from the definition `OriginalProblems.Patterns.presents`
itself (no oracle).

`presents allowed true R` makes `R 1 a b` the relation `a ≤₁ b` of Carlson's *additive*
patterns of resemblance: `a ≤ b` and `(a; ≤, +, ≤₁, …) ≼_{Σ₁} (b; ≤, +, ≤₁, …)`, the
language being the order, the graph of addition and the allowed rows.  We assume only
`allowed 1` (so the theorems hold for `allowed = (· ≤ 1)` and for `allowed = fun _ => True`).

* `row1_mono` — `a ≤₁ c` and `a ≤ b ≤ c` give `a ≤₁ b`.
* `pull` — the Σ₁ reflection step used below, with a matrix and a witness tuple.
* `principal_of_reach` — a point with a proper `≤₁`-successor is additively principal.
* `not_succ_of_reach` — … and not a successor ordinal.
* `reach_closure` — **the invariant.** If `x ≤₁ x + ξ` and `ξ ≤ x`, then for every
  `ξ' < ξ` the point `x` is closed under `γ ↦ γ · ω^(ω^ξ')`.
* `omega0_opow_eq_of_reach_double` — **`a ≤₁ a·2` (with `a > 0`) forces `ω^a = a`**.
* `epsilon_zero_le_of_reach_double` — hence every realization of `a ≤₁ a·2` has
  `ε₀ = φ(1,0) ≤ a`.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- The environment of a block of `k` quantified values followed by the parameters. -/
def env (k : ℕ) (t : Fin k → Ord) (v : ℕ → Ord) : ℕ → Ord :=
  fun i => if h : i < k then t ⟨i, h⟩ else v (i - k)

theorem sigma_single (bound : Ord) (p : Matrix) (k : ℕ) (v : ℕ → Ord) (additive : Bool) :
    sigma R allowed additive bound p [k] v ↔
      ∃ t : Fin k → Ord, (∀ i, t i < bound) ∧ ¬ p.eval R allowed additive (env k t v) :=
  Iff.rfl

/-- Downward closure of `≤₁`. -/
theorem row1_mono (hR : presents allowed true R) (h1 : allowed 1) {a b c : Ord}
    (hac : R 1 a c) (hab : a ≤ b) (hbc : b ≤ c) : R 1 a b := by
  rw [hR.2 1 one_pos h1] at hac ⊢
  refine ⟨hab, fun blocks hlen n p hs v hv => ?_⟩
  have key := hac.2 blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single] at key ⊢
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le hab, hn⟩
    · rintro ⟨t, ht, hn⟩; exact key.2 ⟨t, fun i => (ht i).trans_le hbc, hn⟩
  | _ :: _ :: _, h => simp at h

/-- The Σ₁ reflection step: a quantifier-free statement witnessed below `c`, with
parameters below `a`, is witnessed below `a` when `a ≤₁ c`. -/
theorem pull (hR : presents allowed true R) (h1 : allowed 1) {a c : Ord} (hac : R 1 a c)
    (k n : ℕ) (p : Matrix) (hs : p.inScope (k + n)) (v : ℕ → Ord) (hv : ∀ i < n, v i < a)
    (t : Fin k → Ord) (ht : ∀ i, t i < c) (hp : p.eval R allowed true (env k t v)) :
    ∃ t' : Fin k → Ord, (∀ i, t' i < a) ∧ p.eval R allowed true (env k t' v) := by
  rw [hR.2 1 one_pos h1] at hac
  have hs' : (Matrix.neg p).inScope ([k].sum + n) := by simpa [Matrix.inScope] using hs
  have key := hac.2 [k] (by simp) n (.neg p) hs' v hv
  rw [sigma_single, sigma_single] at key
  obtain ⟨t', ht', hn⟩ := key.2 ⟨t, ht, by simpa [Matrix.eval] using hp⟩
  exact ⟨t', ht', by simpa [Matrix.eval] using hn⟩

/-- A point with a proper `≤₁`-successor is additively principal. -/
theorem principal_of_reach (hR : presents allowed true R) (h1 : allowed 1) {x c : Ord}
    (hxc : R 1 x c) (hlt : x < c) : IsPrincipal (· + ·) x := by
  rw [isPrincipal_add_iff_add_lt_ne_self]
  intro b hb d hd hbd
  -- `∃ u, b + d = u`; witness `u = x`.
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 1 2 (.add 1 2 0) (by simp [Matrix.inScope])
    (fun i => if i = 0 then b else d)
    (by intro i hi; rcases i with _ | _ | i <;> simp_all) (fun _ => x) (fun _ => hlt)
    (by simp [Matrix.eval, env, hbd])
  simp [Matrix.eval, env] at he
  have := ht' 0
  rw [← he, hbd] at this
  exact lt_irrefl _ this

/-- A point with a proper `≤₁`-successor is not a successor ordinal. -/
theorem not_succ_of_reach (hR : presents allowed true R) (h1 : allowed 1) {x c : Ord}
    (hxc : R 1 x c) (hlt : x < c) (δ : Ord) : x ≠ δ + 1 := by
  intro hx
  -- `∃ u, δ < u`; witness `u = x`.
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 1 1 (.neg (.le 0 1)) (by simp [Matrix.inScope])
    (fun _ => δ) (by intro i hi; rw [hx]; exact lt_add_one δ) (fun _ => x) (fun _ => hlt)
    (by simp [Matrix.eval, env, hx])
  simp [Matrix.eval, env] at he
  have := ht' 0
  rw [hx, Order.lt_add_one_iff] at this
  exact absurd this (not_le.2 he)

/-- The base of the invariant: a point with a proper `≤₁`-successor is closed under
`γ ↦ γ · ω`. -/
theorem mul_omega0_lt_of_reach (hR : presents allowed true R) (h1 : allowed 1) {x c γ : Ord}
    (hxc : R 1 x c) (hlt : x < c) (hγ : γ < x) : γ * ω < x := by
  have hP := principal_of_reach hR h1 hxc hlt
  -- `∃ u, γ + u = u`; witness `u = x`.
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 1 1 (.add 1 0 0) (by simp [Matrix.inScope])
    (fun _ => γ) (by intro i hi; exact hγ) (fun _ => x) (fun _ => hlt)
    (by simp [Matrix.eval, env, hP.add_eq_right hγ])
  simp [Matrix.eval, env] at he
  exact lt_of_le_of_lt (add_eq_right_iff_mul_omega0_le.1 he) (ht' 0)

/-- The reflection step of the invariant: from `x ≤₁ c` with `x + ξ' < c` (and parameters
`γ, ξ' < x`) there is `y` with `γ < y < x`, `ξ' ≤ y` and `y ≤₁ y + ξ'`. -/
theorem pull_reach (hR : presents allowed true R) (h1 : allowed 1) {x c γ ξ' : Ord}
    (hxc : R 1 x c) (hc : x + ξ' < c) (hγ : γ < x) (hξ : ξ' < x) :
    ∃ y, y < x ∧ γ < y ∧ ξ' ≤ y ∧ R 1 y (y + ξ') := by
  have hxx : R 1 x (x + ξ') := row1_mono hR h1 hxc le_self_add hc.le
  -- `∃ u w, γ < u ∧ ξ' ≤ u ∧ u + ξ' = w ∧ u ≤₁ w`; witness `(x, x + ξ')`.
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 2 2
    (.conj (.neg (.le 0 2)) (.conj (.le 3 0) (.conj (.add 0 3 1) (.row 1 0 1))))
    (by simp [Matrix.inScope])
    (fun i => if i = 0 then γ else ξ')
    (by intro i hi; rcases i with _ | _ | i <;> simp_all)
    (fun i => if i.val = 0 then x else x + ξ')
    (by
      intro i
      split_ifs
      · exact lt_of_le_of_lt le_self_add hc
      · exact hc)
    (by simp [Matrix.eval, env, hγ, hξ.le, h1, hxx])
  simp [Matrix.eval, env] at he
  obtain ⟨hg, hl, ha, -, hr⟩ := he
  refine ⟨t' 0, ht' 0, hg, hl, ?_⟩
  rw [ha]; exact hr

/-- `B ξ = ω^(ω^ξ)`. -/
noncomputable def B (ξ : Ord) : Ord := ω ^ ω ^ ξ

theorem B_zero : B 0 = ω := by simp [B]

/-- Closure under all `γ ↦ γ · B ζ` (`ζ < ξ`) gives `γ · B ξ ≤ y`. -/
theorem closure_le {y ξ γ : Ord} (hξ : ξ ≠ 0) (hcl : ∀ ζ < ξ, ∀ δ < y, δ * B ζ < y)
    (hγ : γ < y) : γ * B ξ ≤ y := by
  have hlim : IsSuccLimit (B ξ) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)
  rw [mul_le_iff_of_isSuccLimit hlim]
  intro ρ hρ
  obtain ⟨ζ, hζ, n, hn⟩ := (lt_omega0_omega0_opow hξ).1 hρ
  have hpow : ω ^ (ω ^ ζ * (n : Ord)) = B ζ ^ n := by
    rw [opow_mul, opow_natCast]; rfl
  rw [hpow] at hn
  have hit : ∀ m : ℕ, γ * B ζ ^ m < y := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih => rw [pow_succ, ← mul_assoc]; exact hcl ζ hζ _ ih
  exact ((mul_le_mul_left' hn.le γ).trans_lt (hit n)).le

/-- **The invariant.** If `x ≤₁ x + ξ` and `ξ ≤ x`, then for every `ξ' < ξ` the point `x`
is closed under `γ ↦ γ · ω^(ω^ξ')`. -/
theorem reach_closure (hR : presents allowed true R) (h1 : allowed 1) :
    ∀ ξ x : Ord, R 1 x (x + ξ) → ξ ≤ x → ∀ ξ' < ξ, ∀ γ < x, γ * B ξ' < x := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
  intro x hx hξx ξ' hξ' γ hγ
  have hpos : x < x + ξ := lt_add_of_pos_right x (lt_of_le_of_lt (by simp) hξ')
  by_cases h0 : ξ' = 0
  · rw [h0, B_zero]; exact mul_omega0_lt_of_reach hR h1 hx hpos hγ
  · obtain ⟨y, hyx, hγy, hξy, hy⟩ := pull_reach hR h1 hx ((add_lt_add_iff_left x).2 hξ') hγ
      (lt_of_lt_of_le hξ' hξx)
    exact lt_of_le_of_lt (closure_le h0 (ih ξ' hξ' y hy hξy) hγy) hyx

/-- **`a ≤₁ a·2` forces `a` to be an ε-number.** -/
theorem omega0_opow_eq_of_reach_double (hR : presents allowed true R) (h1 : allowed 1)
    {a : Ord} (ha : 0 < a) (h : R 1 a (a + a)) : ω ^ a = a := by
  have hlt : a < a + a := lt_add_of_pos_right a ha
  have hP := principal_of_reach hR h1 h hlt
  have h1a : 1 < a := by
    rcases lt_trichotomy a 1 with h' | h' | h'
    · exact absurd (lt_one_iff_zero.1 h') ha.ne'
    · exact absurd (by rw [h']; simp) (not_succ_of_reach hR h1 h hlt 0)
    · exact h'
  have hlim : IsSuccLimit a := isSuccLimit_of_isPrincipal_add h1a hP
  refine le_antisymm ?_ (right_le_opow a one_lt_omega0)
  rw [opow_le_of_isSuccLimit omega0_ne_zero hlim]
  intro ξ hξ
  have hξ1 : ξ + 1 < a := hlim.add_one_lt hξ
  have hr : R 1 a (a + (ξ + 1)) := row1_mono hR h1 h le_self_add ((add_le_add_iff_left a).2 hξ1.le)
  have := reach_closure hR h1 (ξ + 1) a hr hξ1.le ξ (lt_add_one ξ) 1 h1a
  rw [one_mul] at this
  exact ((opow_le_opow_right omega0_pos (right_le_opow ξ one_lt_omega0))).trans this.le

/-- **Lower bound for the pattern `a ≤₁ a·2`**: every realization has `ε₀ ≤ a`. -/
theorem epsilon_zero_le_of_reach_double (hR : presents allowed true R) (h1 : allowed 1)
    {a : Ord} (ha : 0 < a) (h : R 1 a (a + a)) : veblen 1 0 ≤ a :=
  epsilon_zero_le_of_omega0_opow_le (omega0_opow_eq_of_reach_double hR h1 ha h).le

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.row1_mono
#print axioms LogicUnity.Lanes.OpusA.reach_closure
#print axioms LogicUnity.Lanes.OpusA.omega0_opow_eq_of_reach_double
#print axioms LogicUnity.Lanes.OpusA.epsilon_zero_le_of_reach_double
