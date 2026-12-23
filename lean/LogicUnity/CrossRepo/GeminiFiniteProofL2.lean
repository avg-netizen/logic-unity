import LogicUnity.CrossRepo.RoadFiniteProofReduce

/-!
# FINITE PROOF: Rank-free Lean proof of L2 (`NOTE.md` §6)

This file develops the rank-free proof of **L2** (`Covers u.val v.val → ¬ before v u`)
and its supporting obligations from `lanes/main/agents-2026-12-22/finite-proof-comparator/NOTE.md`
§6, without using the ordinal tower (`K = Ordinal`, `Jumps`, `Expr.val`, `cnfVal`, `Mixed.rank`,
`cmpExpr_spec`, `cmpFuel_correct`, `toExpr_spec`, `Parse.covers_mono`, `qiWellOrder`).

## Structure
1. **Fuel independence** for `cmpExprFuel`, `cmpCnfExprFuel`, `cmpCnfFuel` (unconditional).
2. **`NONote` arithmetic helpers** (the `< ε₀` Cantor-normal-form exponent laws).
3. **`CmpPreorder`** interface packaging the L1 comparator preorder & subterm bounds (`NOTE.md` §5),
   plus derived `cmpCnf` preorder, `cmpCnfExpr = cmpCnf · [(some ·, 0)]`, and `cmpExpr_move_mono`.
4. **Chain-sorted `Cnf` & `(5)`**: `ChainSorted`, `cnfAdd`, `cnfMulPow`, `scriptToCnf` laws.
5. **Pure-sum invariant & Obligation `(6)` (`exponent_below`)**: proved **unconditionally**
   (needs neither ordinal ranks nor L1).
6. **Obligation `(7)` (`stage_step`)**: rank-free from `CmpPreorder`.
7. **Shape-value correspondence `(C0)` & subterm monotonicity `(b*)`, `(b)`**:
   `valN`, `ordFour`, `ExpSubterm`, `ShapeSubterm`, `Mixed.Cover p q → cmpExpr (p.toExpr n) (q.toExpr n) ≠ .gt`.
8. **`(8a)` (`tidy`) & hereditary sortedness**: `tidy_eq`, `toExpr_hsorted`, `tidy_hsorted`.
9. **Assembly of `L2`**: `covers_clash_rankfree`, `compatible_rankfree`, `wo_of_tape_wqo_rankfree`,
   parameterized on `L1 : CmpPreorder` and the `(8b)` print-then-compile hypothesis.
-/

namespace LogicUnity.CrossRepo.GeminiFiniteProofL2

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce

/-! ## Section 1: Fuel independence (unconditional, rank-free) -/

theorem cmpFuel_indep (m : ℕ) :
    (∀ u v k₁ k₂, u.wt + v.wt < m → u.wt + v.wt < k₁ → u.wt + v.wt < k₂ →
      cmpExprFuel k₁ u v = cmpExprFuel k₂ u v) ∧
    (∀ s v k₁ k₂, cnfWt s + v.wt < m → cnfWt s + v.wt < k₁ → cnfWt s + v.wt < k₂ →
      cmpCnfExprFuel k₁ s v = cmpCnfExprFuel k₂ s v) ∧
    (∀ xs ys k₁ k₂, cnfWt xs + cnfWt ys < m → cnfWt xs + cnfWt ys < k₁ → cnfWt xs + cnfWt ys < k₂ →
      cmpCnfFuel k₁ xs ys = cmpCnfFuel k₂ xs ys) := by
  induction m with
  | zero =>
    exact ⟨fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨ihE, ihCE, ihC⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro u v k₁ k₂ hm hk₁ hk₂
      cases k₁ with | zero => omega | succ k₁ =>
      cases k₂ with | zero => omega | succ k₂ =>
      cases u with
      | seed =>
        cases v with
        | seed => rfl
        | move _ _ _ _ => rfl
      | move n₁ p₁ q₁ c₁ =>
        cases v with
        | seed => rfl
        | move n₂ p₂ q₂ c₂ =>
          simp only [Expr.wt] at hm hk₁ hk₂
          simp only [cmpExprFuel]
          by_cases h12 : n₁ < n₂
          · simp only [h12, ↓reduceIte]
            rw [ihE p₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
            cases cmpExprFuel k₂ p₁ (.move n₂ p₂ q₂ c₂) <;> try rfl
            rw [ihE q₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
            cases cmpExprFuel k₂ q₁ (.move n₂ p₂ q₂ c₂) <;> try rfl
            exact ihCE c₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)
          · simp only [h12, ↓reduceIte]
            by_cases h21 : n₂ < n₁
            · simp only [h21, ↓reduceIte]
              rw [ihE p₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
              cases cmpExprFuel k₂ p₂ (.move n₁ p₁ q₁ c₁) <;> try rfl
              rw [ihE q₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
              cases cmpExprFuel k₂ q₂ (.move n₁ p₁ q₁ c₁) <;> try rfl
              rw [ihCE c₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
            · simp only [h21, ↓reduceIte]
              rw [ihE p₁ p₂ k₁ k₂ (by omega) (by omega) (by omega)]
              cases cmpExprFuel k₂ p₁ p₂
              · rw [ihE q₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
                cases cmpExprFuel k₂ q₁ (.move n₂ p₂ q₂ c₂) <;> try rfl
                exact ihCE c₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)
              · rw [ihE q₁ q₂ k₁ k₂ (by omega) (by omega) (by omega)]
                cases cmpExprFuel k₂ q₁ q₂
                · exact ihCE c₁ (.move n₂ p₂ q₂ c₂) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)
                · exact ihC c₁ c₂ k₁ k₂ (by omega) (by omega) (by omega)
                · rw [ihCE c₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
              · rw [ihE q₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
                cases cmpExprFuel k₂ q₂ (.move n₁ p₁ q₁ c₁) <;> try rfl
                rw [ihCE c₂ (.move n₁ p₁ q₁ c₁) k₁ k₂ (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega) (by simp [Expr.wt]; omega)]
    · intro s v k₁ k₂ hm hk₁ hk₂
      cases k₁ with | zero => omega | succ k₁ =>
      cases k₂ with | zero => omega | succ k₂ =>
      cases s with
      | nil => rfl
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => rfl
        | some a =>
          simp only [cnfWt] at hm hk₁ hk₂
          simp only [cmpCnfExprFuel]
          rw [ihE a v k₁ k₂ (by omega) (by omega) (by omega)]
    · intro xs ys k₁ k₂ hm hk₁ hk₂
      cases k₁ with | zero => omega | succ k₁ =>
      cases k₂ with | zero => omega | succ k₂ =>
      cases xs with
      | nil =>
        cases ys <;> rfl
      | cons hd₁ t₁ =>
        cases ys with
        | nil => rfl
        | cons hd₂ t₂ =>
          obtain ⟨o₁, e₁⟩ := hd₁
          obtain ⟨o₂, e₂⟩ := hd₂
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              simp only [cnfWt] at hm hk₁ hk₂
              simp only [cmpCnfFuel, cmpHead]
              cases cmpNONote e₁ e₂ <;> try rfl
              exact ihC t₁ t₂ k₁ k₂ (by omega) (by omega) (by omega)
            | some a₂ => rfl
          | some a₁ =>
            cases o₂ with
            | none => rfl
            | some a₂ =>
              simp only [cnfWt] at hm hk₁ hk₂
              simp only [cmpCnfFuel, cmpHead]
              rw [ihE a₁ a₂ k₁ k₂ (by omega) (by omega) (by omega)]
              cases cmpExprFuel k₂ a₁ a₂ <;> try rfl
              cases cmpNONote e₁ e₂ <;> try rfl
              exact ihC t₁ t₂ k₁ k₂ (by omega) (by omega) (by omega)

theorem cmpExprFuel_eq_cmpExpr {u v : Expr} {k : ℕ} (hk : u.wt + v.wt < k) :
    cmpExprFuel k u v = cmpExpr u v :=
  (cmpFuel_indep (u.wt + v.wt + 1)).1 u v k (u.wt + v.wt + 1) (by omega) hk (by omega)

/-- Executable comparison on `Cnf` lists using sufficient fuel. -/
def cmpCnf (xs ys : Cnf) : Ordering := cmpCnfFuel (cnfWt xs + cnfWt ys + 1) xs ys

theorem cmpCnfFuel_eq_cmpCnf {xs ys : Cnf} {k : ℕ} (hk : cnfWt xs + cnfWt ys < k) :
    cmpCnfFuel k xs ys = cmpCnf xs ys :=
  (cmpFuel_indep (cnfWt xs + cnfWt ys + 1)).2.2 xs ys k (cnfWt xs + cnfWt ys + 1) (by omega) hk (by omega)

/-- Executable comparison of a `Cnf` against a single `Expr` using sufficient fuel. -/
def cmpCnfExpr (s : Cnf) (v : Expr) : Ordering := cmpCnfExprFuel (cnfWt s + v.wt + 1) s v

theorem cmpCnfExprFuel_eq_cmpCnfExpr {s : Cnf} {v : Expr} {k : ℕ} (hk : cnfWt s + v.wt < k) :
    cmpCnfExprFuel k s v = cmpCnfExpr s v :=
  (cmpFuel_indep (cnfWt s + v.wt + 1)).2.1 s v k (cnfWt s + v.wt + 1) (by omega) hk (by omega)

@[simp] theorem cmpCnf_nil_nil : cmpCnf [] [] = .eq := rfl
@[simp] theorem cmpCnf_nil_cons (x : Option Expr × NONote) (ys : Cnf) : cmpCnf [] (x :: ys) = .lt := rfl
@[simp] theorem cmpCnf_cons_nil (x : Option Expr × NONote) (xs : Cnf) : cmpCnf (x :: xs) [] = .gt := rfl

theorem cmpCnf_cons_cons (o₁ : Option Expr) (e₁ : NONote) (t₁ : Cnf)
    (o₂ : Option Expr) (e₂ : NONote) (t₂ : Cnf) :
    cmpCnf ((o₁, e₁) :: t₁) ((o₂, e₂) :: t₂) =
      match cmpOptExp o₁ e₁ o₂ e₂ with
      | .eq => cmpCnf t₁ t₂
      | r => r := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      conv_lhs => unfold cmpCnf
      simp only [cmpCnfFuel, cmpOptExp, cmpHead]
      cases cmpNONote e₁ e₂ <;> try rfl
      exact cmpCnfFuel_eq_cmpCnf (by simp [cnfWt]; omega)
    | some _ => rfl
  | some a₁ =>
    cases o₂ with
    | none => rfl
    | some a₂ =>
      conv_lhs => unfold cmpCnf
      simp only [cmpCnfFuel, cmpOptExp, cmpHead]
      rw [cmpExprFuel_eq_cmpExpr (by simp [cnfWt]; omega)]
      cases cmpExpr a₁ a₂ <;> try rfl
      cases cmpNONote e₁ e₂ <;> try rfl
      exact cmpCnfFuel_eq_cmpCnf (by simp [cnfWt]; omega)

theorem cmpCnfExpr_eq_cmpCnf (s : Cnf) (v : Expr) :
    cmpCnfExpr s v = cmpCnf s [(some v, 0)] := by
  cases s with
  | nil => rfl
  | cons hd rest =>
    obtain ⟨o, e⟩ := hd
    rw [cmpCnf_cons_cons]
    unfold cmpCnfExpr cmpOptExp cmpHead
    cases o with
    | none => rfl
    | some a =>
      simp only [cmpCnfExprFuel]
      rw [cmpExprFuel_eq_cmpExpr (by simp [cnfWt]; omega)]
      cases cmpExpr a v with
      | lt => rfl
      | gt => rfl
      | eq =>
        simp only [cmpNONote]
        have hnotlt : ¬ (e < (0 : NONote)) :=
          not_lt_of_ge (show (0 : NONote) ≤ e from (bot_le : (0 : Ordinal) ≤ e.repr))
        simp only [hnotlt, ↓reduceIte]
        by_cases hpos : (0 : NONote) < e
        · simp [hpos]
        · simp only [hpos, ↓reduceIte]
          cases rest <;> rfl

theorem cmpExpr_move_unfold (n₁ n₂ : ℕ) (p₁ q₁ p₂ q₂ : Expr) (c₁ c₂ : Cnf) :
    cmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) =
      let u := Expr.move n₁ p₁ q₁ c₁
      let v := Expr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then
        match cmpExpr p₁ v with
        | .lt =>
          match cmpExpr q₁ v with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₁
          | .lt => cmpCnfExpr c₁ v
        | .eq => Ordering.gt
        | .gt => Ordering.gt
      else if n₂ < n₁ then
        (match cmpExpr p₂ u with
        | .lt =>
          match cmpExpr q₂ u with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₂
          | .lt => cmpCnfExpr c₂ u
        | .eq => Ordering.gt
        | .gt => Ordering.gt).swap
      else
        match cmpExpr p₁ p₂ with
        | .lt =>
          match cmpExpr q₁ v with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₁
          | .lt => cmpCnfExpr c₁ v
        | .gt =>
          (match cmpExpr q₂ u with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₂
          | .lt => cmpCnfExpr c₂ u).swap
        | .eq =>
          match cmpExpr q₁ q₂ with
          | .lt => cmpCnfExpr c₁ v
          | .gt => (cmpCnfExpr c₂ u).swap
          | .eq => cmpCnf c₁ c₂ := by
  conv_lhs => unfold cmpExpr
  simp only [cmpExprFuel]
  have hp₁v : p₁.wt + (Expr.move n₂ p₂ q₂ c₂).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hq₁v : q₁.wt + (Expr.move n₂ p₂ q₂ c₂).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hc₁v : cnfWt c₁ + (Expr.move n₂ p₂ q₂ c₂).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hp₂u : p₂.wt + (Expr.move n₁ p₁ q₁ c₁).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hq₂u : q₂.wt + (Expr.move n₁ p₁ q₁ c₁).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hc₂u : cnfWt c₂ + (Expr.move n₁ p₁ q₁ c₁).wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hp₁₂ : p₁.wt + p₂.wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hq₁₂ : q₁.wt + q₂.wt < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  have hc₁₂ : cnfWt c₁ + cnfWt c₂ < (Expr.move n₁ p₁ q₁ c₁).wt + (Expr.move n₂ p₂ q₂ c₂).wt := by
    simp only [Expr.wt]; omega
  conv_lhs =>
    rw [cmpExprFuel_eq_cmpExpr hp₁v, cmpExprFuel_eq_cmpExpr hq₁v, cmpCnfExprFuel_eq_cmpCnfExpr hc₁v,
        cmpExprFuel_eq_cmpExpr hp₂u, cmpExprFuel_eq_cmpExpr hq₂u, cmpCnfExprFuel_eq_cmpCnfExpr hc₂u,
        cmpExprFuel_eq_cmpExpr hp₁₂, cmpExprFuel_eq_cmpExpr hq₁₂, cmpCnfFuel_eq_cmpCnf hc₁₂]
  rfl

/-! ## Section 2: `NONote` (`< ε₀`) arithmetic helpers

These elementary `< ε₀` exponent laws are used in `(5)`, `(6)`, and `ordFour_mono`.
Note: Mathlib's `NONote` API expresses `+` and `*` laws via `NONote.repr` (which lives below `ε₀`);
none of this touches the `Mixed`/`Expr` ordinal rank tower (`Jumps`, `Expr.val`, `Mixed.rank`). -/

section NONoteArith

open Ordinal in
theorem nonote_eq_of_repr {a b : NONote} (h : a.repr = b.repr) : a = b :=
  le_antisymm (show a.repr ≤ b.repr from le_of_eq h) (show b.repr ≤ a.repr from le_of_eq h.symm)

open Ordinal in
theorem nonote_zero_le (a : NONote) : (0 : NONote) ≤ a := (bot_le : (0 : Ordinal) ≤ a.repr)

open Ordinal in
theorem nonote_le_add_right (a b : NONote) : a ≤ a + b := by
  change a.repr ≤ (a + b).repr
  rw [NONote.repr_add]
  exact le_self_add

open Ordinal in
theorem nonote_le_add_left (a b : NONote) : b ≤ a + b := by
  change b.repr ≤ (a + b).repr
  rw [NONote.repr_add]
  exact le_add_self

open Ordinal in
theorem nonote_add_le_add_left {a b : NONote} (h : a ≤ b) (c : NONote) : c + a ≤ c + b := by
  change (c + a).repr ≤ (c + b).repr
  rw [NONote.repr_add, NONote.repr_add]
  have h' : a.repr ≤ b.repr := h
  exact add_le_add_right h' c.repr

open Ordinal in
theorem nonote_add_le_add_right {a b : NONote} (h : a ≤ b) (c : NONote) : a + c ≤ b + c := by
  change (a + c).repr ≤ (b + c).repr
  rw [NONote.repr_add, NONote.repr_add]
  have h' : a.repr ≤ b.repr := h
  exact add_le_add_left h' c.repr

open Ordinal in
theorem nonote_lt_add_of_pos_right (a : NONote) {b : NONote} (hb : (0 : NONote) < b) :
    a < a + b := by
  change a.repr < (a + b).repr
  rw [NONote.repr_add]
  exact lt_add_of_pos_right a.repr (hb : (0 : Ordinal) < b.repr)

open Ordinal in
theorem nonote_ofNat_one_repr : (NONote.ofNat 1).repr = 1 := by
  change ONote.repr (ONote.ofNat 1) = 1
  simp

open Ordinal in
theorem nonote_lt_pow (a : NONote) : a < pow a := by
  change a.repr < (pow a).repr
  rw [repr_pow]
  have h : ∀ o : ONote, o.repr < Ordinal.omega0 ^ o.repr := by
    intro o
    induction o with
    | zero =>
      change (0 : Ordinal) < Ordinal.omega0 ^ (0 : Ordinal)
      rw [Ordinal.opow_zero]
      exact zero_lt_one
    | oadd e n r ihe ihr =>
      change Ordinal.omega0 ^ e.repr * (n : ℕ) + r.repr <
        Ordinal.omega0 ^ (Ordinal.omega0 ^ e.repr * (n : ℕ) + r.repr)
      set o' : Ordinal := Ordinal.omega0 ^ e.repr * (n : ℕ) + r.repr
      have h1 : Ordinal.omega0 ^ e.repr * (n : ℕ) < Ordinal.omega0 ^ o' := by
        have hn : ((n : ℕ) : Ordinal) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 (n : ℕ)
        have hlt1 : Ordinal.omega0 ^ e.repr * (n : ℕ) < Ordinal.omega0 ^ (e.repr + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact mul_lt_mul_of_pos_left hn (Ordinal.opow_pos _ Ordinal.omega0_pos)
        have h2 : e.repr + 1 ≤ Ordinal.omega0 ^ e.repr := Order.add_one_le_of_lt ihe
        have hn1 : (1 : Ordinal) ≤ (n : ℕ) := by exact_mod_cast n.pos
        have h3 : Ordinal.omega0 ^ e.repr ≤ o' := by
          calc
            Ordinal.omega0 ^ e.repr = Ordinal.omega0 ^ e.repr * 1 := (mul_one _).symm
            _ ≤ Ordinal.omega0 ^ e.repr * (n : ℕ) := mul_le_mul_right hn1 _
            _ ≤ o' := le_self_add
        exact hlt1.trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (h2.trans h3))
      have h2 : r.repr < Ordinal.omega0 ^ o' :=
        ihr.trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self)
      exact Ordinal.isPrincipal_add_omega0_opow o' h1 h2
  exact h a.val

open Ordinal in
theorem nonote_pow_mono {a b : NONote} (h : a ≤ b) : pow a ≤ pow b := by
  change (pow a).repr ≤ (pow b).repr
  rw [repr_pow, repr_pow]
  exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone h

open Ordinal in
theorem nonote_pow_add (a b : NONote) : pow (a + b) = pow a * pow b := by
  apply nonote_eq_of_repr
  rw [repr_pow, NONote.repr_add, NONote.repr_mul, repr_pow, repr_pow, Ordinal.opow_add]

open Ordinal in
theorem nonote_mul_le_mul {a b c d : NONote} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  change (a * c).repr ≤ (b * d).repr
  rw [NONote.repr_mul, NONote.repr_mul]
  exact mul_le_mul' (h1 : a.repr ≤ b.repr) (h2 : c.repr ≤ d.repr)

open Ordinal in
theorem nonote_le_mul_pow (a b : NONote) : a ≤ a * pow b := by
  change a.repr ≤ (a * pow b).repr
  rw [NONote.repr_mul, repr_pow]
  have h1 : (1 : Ordinal) ≤ Ordinal.omega0 ^ b.repr := by
    simpa [Ordinal.opow_zero] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (bot_le : (0 : Ordinal) ≤ b.repr)
  simpa using mul_le_mul_right h1 a.repr

open Ordinal in
theorem nonote_pow_le_mul_pow {a : NONote} (ha : (0 : NONote) < a) (b : NONote) :
    pow b ≤ a * pow b := by
  change (pow b).repr ≤ (a * pow b).repr
  rw [NONote.repr_mul, repr_pow]
  have ha' : (1 : Ordinal) ≤ a.repr := Order.one_le_iff_pos.mpr ha
  simpa using mul_le_mul_left ha' (Ordinal.omega0 ^ b.repr)

open Ordinal in
theorem nonote_mul_pow_zero (a : NONote) : a * pow 0 = a := by
  apply nonote_eq_of_repr
  rw [NONote.repr_mul, repr_pow]
  change a.repr * Ordinal.omega0 ^ (0 : Ordinal) = a.repr
  rw [Ordinal.opow_zero, mul_one]

open Ordinal in
theorem nonote_one_pos : (0 : NONote) < NONote.ofNat 1 := by
  change (0 : Ordinal) < (NONote.ofNat 1).repr
  rw [nonote_ofNat_one_repr]
  exact zero_lt_one

open Ordinal in
theorem nonote_zero_mul (b : NONote) : (0 : NONote) * b = 0 := by
  apply nonote_eq_of_repr
  rw [NONote.repr_mul]
  change (0 : Ordinal) * b.repr = 0
  exact zero_mul _

open Ordinal in
theorem nonote_pow_zero_eq_one : pow 0 = NONote.ofNat 1 := by
  apply nonote_eq_of_repr
  rw [repr_pow, nonote_ofNat_one_repr]
  change Ordinal.omega0 ^ (0 : Ordinal) = 1
  exact Ordinal.opow_zero _

end NONoteArith

/-! ## Section 3: Comparator Preorder Interface (`CmpPreorder`, L1 of `NOTE.md` §5) -/

/-- The L1 comparator laws (`NOTE.md` §5): total preorder on `Expr` plus the subterm bounds
for `Expr.move`. All `cmpCnf` preorder laws and `cmpExpr_move_mono` are derived from these. -/
structure CmpPreorder : Prop where
  skew : ∀ u v : Expr, cmpExpr u v = (cmpExpr v u).swap
  trans_le : ∀ u v w : Expr, cmpExpr u v ≠ .gt → cmpExpr v w ≠ .gt → cmpExpr u w ≠ .gt
  move_p_lt : ∀ n p q c, cmpExpr p (.move n p q c) = .lt
  move_q_le : ∀ n p q c, cmpExpr q (.move n p q c) ≠ .gt
  move_q_eq_nil : ∀ n p q c, cmpExpr q (.move n p q c) = .eq → c = []
  move_c_le : ∀ n p q c, cmpCnf c [(some (.move n p q c), 0)] ≠ .gt

namespace CmpPreorder

theorem cmpNONote_skew (a b : NONote) : cmpNONote a b = (cmpNONote b a).swap := by
  unfold cmpNONote
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

theorem cmpNONote_refl (a : NONote) : cmpNONote a a = .eq := by
  unfold cmpNONote
  simp

theorem cmpNONote_ne_gt_iff (a b : NONote) : cmpNONote a b ≠ .gt ↔ a ≤ b := by
  unfold cmpNONote
  by_cases h1 : a < b
  · simp [h1, le_of_lt h1]
  · by_cases h2 : b < a
    · simp [h1, h2, not_le_of_gt h2]
    · have heq : a = b := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      simp [heq]

theorem cmpNONote_lt_iff (a b : NONote) : cmpNONote a b = .lt ↔ a < b := by
  unfold cmpNONote
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpNONote_eq_iff (a b : NONote) : cmpNONote a b = .eq ↔ a = b := by
  unfold cmpNONote
  by_cases h1 : a < b
  · simp [h1, ne_of_lt h1]
  · by_cases h2 : b < a
    · simp [h1, h2, ne_of_gt h2]
    · simp [le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)]

variable (L1 : CmpPreorder)
include L1

theorem refl (u : Expr) : cmpExpr u u = .eq := by
  have h := L1.skew u u
  cases he : cmpExpr u u <;> simp [he] at h ⊢

theorem eq_symm {u v : Expr} (h : cmpExpr u v = .eq) : cmpExpr v u = .eq := by
  rw [L1.skew v u, h]; rfl

theorem eq_trans {u v w : Expr} (h1 : cmpExpr u v = .eq) (h2 : cmpExpr v w = .eq) :
    cmpExpr u w = .eq := by
  have hle : cmpExpr u w ≠ .gt := L1.trans_le u v w (by simp [h1]) (by simp [h2])
  have hge : cmpExpr w u ≠ .gt :=
    L1.trans_le w v u (by simp [L1.eq_symm h2]) (by simp [L1.eq_symm h1])
  rw [L1.skew w u] at hge
  cases he : cmpExpr u w <;> simp [he] at hle hge ⊢

theorem lt_of_lt_of_le {u v w : Expr} (h1 : cmpExpr u v = .lt) (h2 : cmpExpr v w ≠ .gt) :
    cmpExpr u w = .lt := by
  have hle : cmpExpr u w ≠ .gt := L1.trans_le u v w (by simp [h1]) h2
  cases he : cmpExpr u w with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have hvu : cmpExpr v u ≠ .gt := L1.trans_le v w u h2 (by simp [L1.eq_symm he])
    rw [L1.skew v u, h1] at hvu
    exact (hvu rfl).elim

theorem lt_of_le_of_lt {u v w : Expr} (h1 : cmpExpr u v ≠ .gt) (h2 : cmpExpr v w = .lt) :
    cmpExpr u w = .lt := by
  have hle : cmpExpr u w ≠ .gt := L1.trans_le u v w h1 (by simp [h2])
  cases he : cmpExpr u w with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have hwv : cmpExpr w v ≠ .gt := L1.trans_le w u v (by simp [L1.eq_symm he]) h1
    rw [L1.skew w v, h2] at hwv
    exact (hwv rfl).elim

theorem lt_trans {u v w : Expr} (h1 : cmpExpr u v = .lt) (h2 : cmpExpr v w = .lt) :
    cmpExpr u w = .lt :=
  L1.lt_of_lt_of_le h1 (by simp [h2])

theorem congr_left {u₁ u₂ v : Expr} (h : cmpExpr u₁ u₂ = .eq) :
    cmpExpr u₁ v = cmpExpr u₂ v := by
  cases he : cmpExpr u₂ v with
  | lt => exact L1.lt_of_le_of_lt (by simp [h]) he
  | eq => exact L1.eq_trans h he
  | gt =>
    have hv2 : cmpExpr v u₂ = .lt := by rw [L1.skew v u₂, he]; rfl
    have hv1 : cmpExpr v u₁ = .lt := L1.lt_of_lt_of_le hv2 (by simp [L1.eq_symm h])
    rw [L1.skew u₁ v, hv1]; rfl

theorem congr_right {u v₁ v₂ : Expr} (h : cmpExpr v₁ v₂ = .eq) :
    cmpExpr u v₁ = cmpExpr u v₂ := by
  rw [L1.skew u v₁, L1.skew u v₂, L1.congr_left h]

theorem cmpOptExp_skew (o₁ : Option Expr) (e₁ : NONote) (o₂ : Option Expr) (e₂ : NONote) :
    cmpOptExp o₁ e₁ o₂ e₂ = (cmpOptExp o₂ e₂ o₁ e₁).swap := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp only [cmpOptExp, cmpHead]; exact cmpNONote_skew e₁ e₂
    | some _ => rfl
  | some a₁ =>
    cases o₂ with
    | none => rfl
    | some a₂ =>
      simp only [cmpOptExp, cmpHead]
      rw [L1.skew a₁ a₂]
      cases cmpExpr a₂ a₁ with
      | lt => rfl
      | gt => rfl
      | eq => exact cmpNONote_skew e₁ e₂

theorem cmpOptExp_refl (o : Option Expr) (e : NONote) : cmpOptExp o e o e = .eq := by
  have h := L1.cmpOptExp_skew o e o e
  cases he : cmpOptExp o e o e <;> simp [he] at h ⊢

theorem cmpOptExp_trans_le {o₁ o₂ o₃ : Option Expr} {e₁ e₂ e₃ : NONote}
    (h1 : cmpOptExp o₁ e₁ o₂ e₂ ≠ .gt) (h2 : cmpOptExp o₂ e₂ o₃ e₃ ≠ .gt) :
    cmpOptExp o₁ e₁ o₃ e₃ ≠ .gt := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      cases o₃ with
      | none =>
        simp only [cmpOptExp, cmpHead, cmpNONote_ne_gt_iff] at h1 h2 ⊢
        exact le_trans h1 h2
      | some _ => simp [cmpOptExp, cmpHead]
    | some _ =>
      cases o₃ with
      | none => simp [cmpOptExp, cmpHead] at h2
      | some _ => simp [cmpOptExp, cmpHead]
  | some a₁ =>
    cases o₂ with
    | none => simp [cmpOptExp, cmpHead] at h1
    | some a₂ =>
      cases o₃ with
      | none => simp [cmpOptExp, cmpHead] at h2
      | some a₃ =>
        simp only [cmpOptExp, cmpHead] at h1 h2 ⊢
        cases c1 : cmpExpr a₁ a₂ <;> rw [c1] at h1
        · cases c2 : cmpExpr a₂ a₃ <;> rw [c2] at h2
          · rw [L1.lt_trans c1 c2]; simp
          · rw [L1.lt_of_lt_of_le c1 (by simp [c2])]; simp
          · exact (h2 rfl).elim
        · cases c2 : cmpExpr a₂ a₃ <;> rw [c2] at h2
          · rw [L1.lt_of_le_of_lt (by simp [c1]) c2]; simp
          · rw [L1.eq_trans c1 c2]
            rw [cmpNONote_ne_gt_iff] at h1 h2 ⊢
            exact le_trans h1 h2
          · exact (h2 rfl).elim
        · exact (h1 rfl).elim

theorem cmpOptExp_lt_of_lt_of_le {o₁ o₂ o₃ : Option Expr} {e₁ e₂ e₃ : NONote}
    (h1 : cmpOptExp o₁ e₁ o₂ e₂ = .lt) (h2 : cmpOptExp o₂ e₂ o₃ e₃ ≠ .gt) :
    cmpOptExp o₁ e₁ o₃ e₃ = .lt := by
  have h1' : cmpOptExp o₁ e₁ o₂ e₂ ≠ .gt := by simp [h1]
  have hle := L1.cmpOptExp_trans_le h1' h2
  cases he : cmpOptExp o₁ e₁ o₃ e₃ with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have h31 : cmpOptExp o₃ e₃ o₁ e₁ = .eq := by rw [L1.cmpOptExp_skew, he]; rfl
    have h31' : cmpOptExp o₃ e₃ o₁ e₁ ≠ .gt := by simp [h31]
    have h21 : cmpOptExp o₂ e₂ o₁ e₁ ≠ .gt := L1.cmpOptExp_trans_le h2 h31'
    rw [L1.cmpOptExp_skew, h1] at h21
    exact (h21 rfl).elim

theorem cmpOptExp_lt_of_le_of_lt {o₁ o₂ o₃ : Option Expr} {e₁ e₂ e₃ : NONote}
    (h1 : cmpOptExp o₁ e₁ o₂ e₂ ≠ .gt) (h2 : cmpOptExp o₂ e₂ o₃ e₃ = .lt) :
    cmpOptExp o₁ e₁ o₃ e₃ = .lt := by
  have h2' : cmpOptExp o₂ e₂ o₃ e₃ ≠ .gt := by simp [h2]
  have hle := L1.cmpOptExp_trans_le h1 h2'
  cases he : cmpOptExp o₁ e₁ o₃ e₃ with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have h31 : cmpOptExp o₃ e₃ o₁ e₁ = .eq := by rw [L1.cmpOptExp_skew, he]; rfl
    have h31' : cmpOptExp o₃ e₃ o₁ e₁ ≠ .gt := by simp [h31]
    have h32 : cmpOptExp o₃ e₃ o₂ e₂ ≠ .gt := L1.cmpOptExp_trans_le h31' h1
    rw [L1.cmpOptExp_skew, h2] at h32
    exact (h32 rfl).elim

theorem cmpOptExp_eq_trans {o₁ o₂ o₃ : Option Expr} {e₁ e₂ e₃ : NONote}
    (h1 : cmpOptExp o₁ e₁ o₂ e₂ = .eq) (h2 : cmpOptExp o₂ e₂ o₃ e₃ = .eq) :
    cmpOptExp o₁ e₁ o₃ e₃ = .eq := by
  have h1' : cmpOptExp o₁ e₁ o₂ e₂ ≠ .gt := by simp [h1]
  have h2' : cmpOptExp o₂ e₂ o₃ e₃ ≠ .gt := by simp [h2]
  have hle := L1.cmpOptExp_trans_le h1' h2'
  have h21 : cmpOptExp o₂ e₂ o₁ e₁ ≠ .gt := by rw [L1.cmpOptExp_skew, h1]; simp
  have h32 : cmpOptExp o₃ e₃ o₂ e₂ ≠ .gt := by rw [L1.cmpOptExp_skew, h2]; simp
  have hge := L1.cmpOptExp_trans_le h32 h21
  rw [L1.cmpOptExp_skew] at hge
  cases he : cmpOptExp o₁ e₁ o₃ e₃ <;> simp [he] at hle hge ⊢

theorem cmpCnf_skew (xs ys : Cnf) : cmpCnf xs ys = (cmpCnf ys xs).swap := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rfl
  | cons hd₁ t₁ ih =>
    cases ys with
    | nil => rfl
    | cons hd₂ t₂ =>
      obtain ⟨o₁, e₁⟩ := hd₁
      obtain ⟨o₂, e₂⟩ := hd₂
      rw [cmpCnf_cons_cons, cmpCnf_cons_cons, L1.cmpOptExp_skew o₁ e₁ o₂ e₂]
      cases cmpOptExp o₂ e₂ o₁ e₁ with
      | lt => rfl
      | gt => rfl
      | eq => exact ih t₂

theorem cmpCnf_refl (xs : Cnf) : cmpCnf xs xs = .eq := by
  have h := L1.cmpCnf_skew xs xs
  cases he : cmpCnf xs xs <;> simp [he] at h ⊢

theorem cmpCnf_trans_le {xs ys zs : Cnf}
    (h1 : cmpCnf xs ys ≠ .gt) (h2 : cmpCnf ys zs ≠ .gt) : cmpCnf xs zs ≠ .gt := by
  induction xs generalizing ys zs with
  | nil =>
    cases zs <;> simp
  | cons hd₁ t₁ ih =>
    cases ys with
    | nil => exact (h1 rfl).elim
    | cons hd₂ t₂ =>
      cases zs with
      | nil => exact (h2 rfl).elim
      | cons hd₃ t₃ =>
        obtain ⟨o₁, e₁⟩ := hd₁
        obtain ⟨o₂, e₂⟩ := hd₂
        obtain ⟨o₃, e₃⟩ := hd₃
        rw [cmpCnf_cons_cons] at h1 h2 ⊢
        cases c1 : cmpOptExp o₁ e₁ o₂ e₂ <;> rw [c1] at h1
        · cases c2 : cmpOptExp o₂ e₂ o₃ e₃ <;> rw [c2] at h2
          · rw [L1.cmpOptExp_lt_of_lt_of_le c1 (by simp [c2])]; simp
          · rw [L1.cmpOptExp_lt_of_lt_of_le c1 (by simp [c2])]; simp
          · exact (h2 rfl).elim
        · cases c2 : cmpOptExp o₂ e₂ o₃ e₃ <;> rw [c2] at h2
          · rw [L1.cmpOptExp_lt_of_le_of_lt (by simp [c1]) c2]; simp
          · rw [L1.cmpOptExp_eq_trans c1 c2]
            exact ih h1 h2
          · exact (h2 rfl).elim
        · exact (h1 rfl).elim

theorem cmpCnf_lt_of_lt_of_le {xs ys zs : Cnf}
    (h1 : cmpCnf xs ys = .lt) (h2 : cmpCnf ys zs ≠ .gt) : cmpCnf xs zs = .lt := by
  have h1' : cmpCnf xs ys ≠ .gt := by simp [h1]
  have hle := L1.cmpCnf_trans_le h1' h2
  cases he : cmpCnf xs zs with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have h31 : cmpCnf zs xs = .eq := by rw [L1.cmpCnf_skew, he]; rfl
    have h31' : cmpCnf zs xs ≠ .gt := by simp [h31]
    have h21 : cmpCnf ys xs ≠ .gt := L1.cmpCnf_trans_le h2 h31'
    rw [L1.cmpCnf_skew, h1] at h21
    exact (h21 rfl).elim

theorem cmpCnf_lt_of_le_of_lt {xs ys zs : Cnf}
    (h1 : cmpCnf xs ys ≠ .gt) (h2 : cmpCnf ys zs = .lt) : cmpCnf xs zs = .lt := by
  have h2' : cmpCnf ys zs ≠ .gt := by simp [h2]
  have hle := L1.cmpCnf_trans_le h1 h2'
  cases he : cmpCnf xs zs with
  | lt => rfl
  | gt => exact (hle he).elim
  | eq =>
    have h31 : cmpCnf zs xs = .eq := by rw [L1.cmpCnf_skew, he]; rfl
    have h31' : cmpCnf zs xs ≠ .gt := by simp [h31]
    have h32 : cmpCnf zs ys ≠ .gt := L1.cmpCnf_trans_le h31' h1
    rw [L1.cmpCnf_skew, h2] at h32
    exact (h32 rfl).elim

theorem cmpCnf_eq_symm {xs ys : Cnf} (h : cmpCnf xs ys = .eq) : cmpCnf ys xs = .eq := by
  rw [L1.cmpCnf_skew, h]; rfl

theorem cmpCnf_eq_trans {xs ys zs : Cnf} (h1 : cmpCnf xs ys = .eq) (h2 : cmpCnf ys zs = .eq) :
    cmpCnf xs zs = .eq := by
  have h1' : cmpCnf xs ys ≠ .gt := by simp [h1]
  have h2' : cmpCnf ys zs ≠ .gt := by simp [h2]
  have hle := L1.cmpCnf_trans_le h1' h2'
  have h21 : cmpCnf ys xs ≠ .gt := by simp [L1.cmpCnf_eq_symm h1]
  have h32 : cmpCnf zs ys ≠ .gt := by simp [L1.cmpCnf_eq_symm h2]
  have hge := L1.cmpCnf_trans_le h32 h21
  rw [L1.cmpCnf_skew] at hge
  cases he : cmpCnf xs zs <;> simp [he] at hle hge ⊢

omit L1 in
theorem cmpCnf_singleton_some (a b : Expr) :
    cmpCnf [(some a, 0)] [(some b, 0)] = cmpExpr a b := by
  rw [cmpCnf_cons_cons]
  simp only [cmpOptExp, cmpHead, cmpNONote_refl, cmpCnf_nil_nil]
  cases cmpExpr a b <;> rfl

/-- Move monotonicity derived directly from `CmpPreorder` (no extra L1 axioms needed). -/
theorem cmpExpr_move_mono {n₁ n₂ : ℕ} {p₁ p₂ q₁ q₂ : Expr} {c₁ c₂ : Cnf}
    (hn : n₁ ≤ n₂) (hp : cmpExpr p₁ p₂ ≠ .gt) (hq : cmpExpr q₁ q₂ ≠ .gt) (hc : cmpCnf c₁ c₂ ≠ .gt) :
    cmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) ≠ .gt := by
  set u := Expr.move n₁ p₁ q₁ c₁
  set v := Expr.move n₂ p₂ q₂ c₂
  have hp1v : cmpExpr p₁ v = .lt := L1.lt_of_le_of_lt hp (L1.move_p_lt n₂ p₂ q₂ c₂)
  have hq1v : cmpExpr q₁ v ≠ .gt := L1.trans_le q₁ q₂ v hq (L1.move_q_le n₂ p₂ q₂ c₂)
  have hc1v : cmpCnfExpr c₁ v ≠ .gt := by
    rw [cmpCnfExpr_eq_cmpCnf]
    exact L1.cmpCnf_trans_le hc (L1.move_c_le n₂ p₂ q₂ c₂)
  have hq1v_nil : cmpExpr q₁ v = .eq → c₁ = [] := by
    intro hqeq
    have hq2v : cmpExpr q₂ v = .eq := by
      have h1 : cmpExpr q₂ v ≠ .gt := L1.move_q_le n₂ p₂ q₂ c₂
      have h2 : cmpExpr v q₂ ≠ .gt := L1.trans_le v q₁ q₂ (by simp [L1.eq_symm hqeq]) hq
      rw [L1.skew v q₂] at h2
      cases he : cmpExpr q₂ v <;> simp [he] at h1 h2 ⊢
    have hc2nil : c₂ = [] := L1.move_q_eq_nil n₂ p₂ q₂ c₂ hq2v
    subst hc2nil
    cases c₁ with
    | nil => rfl
    | cons _ _ => exact (hc rfl).elim
  rw [cmpExpr_move_unfold]
  dsimp only
  by_cases hlt : n₁ < n₂
  · simp only [hlt, ↓reduceIte]
    rw [show cmpExpr p₁ (Expr.move n₂ p₂ q₂ c₂) = .lt from hp1v]
    cases hqcase : cmpExpr q₁ (Expr.move n₂ p₂ q₂ c₂) with
    | gt => exact (hq1v hqcase).elim
    | eq =>
      rw [hq1v_nil hqcase]
      simp [cnfIsNilOrd]
    | lt => exact hc1v
  · have hnotlt2 : ¬ n₂ < n₁ := by omega
    simp only [hlt, hnotlt2, ↓reduceIte]
    cases hpcase : cmpExpr p₁ p₂ with
    | gt => exact (hp hpcase).elim
    | lt =>
      cases hqcase : cmpExpr q₁ (Expr.move n₂ p₂ q₂ c₂) with
      | gt => exact (hq1v hqcase).elim
      | eq =>
        rw [hq1v_nil hqcase]
        simp [cnfIsNilOrd]
      | lt => exact hc1v
    | eq =>
      cases hqcase : cmpExpr q₁ q₂ with
      | gt => exact (hq hqcase).elim
      | lt => exact hc1v
      | eq => exact hc

theorem cmpExpr_move_congr {n : ℕ} {p₁ p₂ q₁ q₂ : Expr} {c₁ c₂ : Cnf}
    (hp : cmpExpr p₁ p₂ = .eq) (hq : cmpExpr q₁ q₂ = .eq) (hc : cmpCnf c₁ c₂ = .eq) :
    cmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) = .eq := by
  have hp1 : cmpExpr p₁ p₂ ≠ .gt := by simp [hp]
  have hq1 : cmpExpr q₁ q₂ ≠ .gt := by simp [hq]
  have hc1 : cmpCnf c₁ c₂ ≠ .gt := by simp [hc]
  have hp2 : cmpExpr p₂ p₁ ≠ .gt := by simp [L1.eq_symm hp]
  have hq2 : cmpExpr q₂ q₁ ≠ .gt := by simp [L1.eq_symm hq]
  have hc2 : cmpCnf c₂ c₁ ≠ .gt := by simp [L1.cmpCnf_eq_symm hc]
  have h1 := L1.cmpExpr_move_mono (le_refl n) hp1 hq1 hc1
  have h2 := L1.cmpExpr_move_mono (le_refl n) hp2 hq2 hc2
  rw [L1.skew] at h2
  cases he : cmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) <;> simp [he] at h1 h2 ⊢

end CmpPreorder

/-! ## Section 4: Chain-sorted `Cnf` & `(5)` -/

/-- A `Cnf` is chain-sorted if consecutive terms are nonincreasing under `cmpOptExp`. -/
def ChainSorted : Cnf → Prop
  | [] => True
  | [_] => True
  | (o₁, e₁) :: (o₂, e₂) :: t =>
    cmpOptExp o₂ e₂ o₁ e₁ ≠ .gt ∧ ChainSorted ((o₂, e₂) :: t)

theorem ChainSorted.tail {x : Option Expr × NONote} {t : Cnf} (h : ChainSorted (x :: t)) :
    ChainSorted t := by
  cases t with
  | nil => trivial
  | cons y t' => exact h.2

theorem ChainSorted.tail_lt {x : Option Expr × NONote} {t : Cnf}
    (h : ChainSorted (x :: t)) : cmpCnf t (x :: t) = .lt := by
  induction t generalizing x with
  | nil => rfl
  | cons y t' ih =>
    obtain ⟨o₁, e₁⟩ := x
    obtain ⟨o₂, e₂⟩ := y
    rw [cmpCnf_cons_cons]
    cases he : cmpOptExp o₂ e₂ o₁ e₁ with
    | lt => rfl
    | gt => exact (h.1 he).elim
    | eq => exact ih h.2

theorem cnfAddOnto_head_le (L1 : CmpPreorder) {o₁ o₂ : Option Expr} {e₁ e₂ : NONote}
    {ys xs : Cnf} (hxs : ChainSorted ((o₁, e₁) :: xs))
    (hge : cmpOptExp o₁ e₁ o₂ e₂ ≠ .lt)
    (hys : ∀ o' e' rest, ys = (o', e') :: rest → cmpOptExp o' e' o₂ e₂ ≠ .gt) :
    ∀ o' e' rest, cnfAddOnto o₂ e₂ ys xs = (o', e') :: rest → cmpOptExp o' e' o₁ e₁ ≠ .gt := by
  intro o' e' rest heq
  have h21 : cmpOptExp o₂ e₂ o₁ e₁ ≠ .gt := by
    rw [L1.cmpOptExp_skew]; intro h; apply hge
    cases c : cmpOptExp o₁ e₁ o₂ e₂ <;> simp [c] at h ⊢
  cases xs with
  | nil =>
    simp only [cnfAddOnto] at heq
    exact L1.cmpOptExp_trans_le (hys o' e' rest heq) h21
  | cons hd t =>
    obtain ⟨oa, ea⟩ := hd
    simp only [cnfAddOnto] at heq
    cases c : cmpOptExp oa ea o₂ e₂ with
    | lt =>
      rw [c] at heq
      exact L1.cmpOptExp_trans_le (hys o' e' rest heq) h21
    | eq =>
      rw [c] at heq
      injection heq with hhd _
      injection hhd with ho he
      subst ho he
      exact hxs.1
    | gt =>
      rw [c] at heq
      injection heq with hhd _
      injection hhd with ho he
      subst ho he
      exact hxs.1

theorem cnfAddOnto_sorted (L1 : CmpPreorder) {o₂ : Option Expr} {e₂ : NONote} {ys' xs : Cnf}
    (hxs : ChainSorted xs) (hys : ChainSorted ((o₂, e₂) :: ys')) :
    ChainSorted (cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') xs) := by
  induction xs with
  | nil => exact hys
  | cons hd t ih =>
    obtain ⟨o₁, e₁⟩ := hd
    simp only [cnfAddOnto]
    cases c : cmpOptExp o₁ e₁ o₂ e₂ with
    | lt => exact hys
    | eq | gt =>
      have iht := ih hxs.tail
      cases hres : cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') t with
      | nil => trivial
      | cons hd' rest =>
        obtain ⟨o', e'⟩ := hd'
        rw [hres] at iht
        refine ⟨?_, iht⟩
        exact cnfAddOnto_head_le L1 hxs (by simp [c])
          (fun o'' e'' _ heq => by
            injection heq with h1 _
            injection h1 with ho he
            subst ho he
            simp [L1.cmpOptExp_refl])
          o' e' rest hres

theorem cnfAdd_sorted (L1 : CmpPreorder) {xs ys : Cnf}
    (hxs : ChainSorted xs) (hys : ChainSorted ys) : ChainSorted (cnfAdd xs ys) := by
  cases ys with
  | nil => exact hxs
  | cons hd ys' =>
    obtain ⟨o₂, e₂⟩ := hd
    exact cnfAddOnto_sorted L1 hxs hys

theorem cnfAddOnto_le_left (L1 : CmpPreorder) (o₂ : Option Expr) (e₂ : NONote) (ys' xs : Cnf) :
    cmpCnf xs (cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') xs) ≠ .gt := by
  induction xs with
  | nil => simp [cnfAddOnto]
  | cons hd t ih =>
    obtain ⟨o₁, e₁⟩ := hd
    simp only [cnfAddOnto]
    cases c : cmpOptExp o₁ e₁ o₂ e₂ with
    | lt =>
      rw [cmpCnf_cons_cons, c]
      simp
    | eq | gt =>
      rw [cmpCnf_cons_cons, L1.cmpOptExp_refl]
      exact ih

theorem cnfAdd_le_left (L1 : CmpPreorder) (xs ys : Cnf) :
    cmpCnf xs (cnfAdd xs ys) ≠ .gt := by
  cases ys with
  | nil => simp [cnfAdd, L1.cmpCnf_refl]
  | cons hd ys' =>
    obtain ⟨o₂, e₂⟩ := hd
    exact cnfAddOnto_le_left L1 o₂ e₂ ys' xs

theorem cnfAddOnto_le_right (L1 : CmpPreorder) {o₂ : Option Expr} {e₂ : NONote} {ys' : Cnf}
    (hys : ChainSorted ((o₂, e₂) :: ys')) (xs : Cnf) :
    cmpCnf ((o₂, e₂) :: ys') (cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') xs) ≠ .gt := by
  induction xs with
  | nil => simp [cnfAddOnto, L1.cmpCnf_refl]
  | cons hd t ih =>
    obtain ⟨o₁, e₁⟩ := hd
    simp only [cnfAddOnto]
    cases c : cmpOptExp o₁ e₁ o₂ e₂ with
    | lt => simp [L1.cmpCnf_refl]
    | gt =>
      rw [cmpCnf_cons_cons, L1.cmpOptExp_skew o₂ e₂ o₁ e₁, c]
      simp
    | eq =>
      rw [cmpCnf_cons_cons, L1.cmpOptExp_skew o₂ e₂ o₁ e₁, c]
      have hlt : cmpCnf ys' ((o₂, e₂) :: ys') = .lt := hys.tail_lt
      exact fun hgt => by
        have hlt2 := L1.cmpCnf_lt_of_lt_of_le hlt ih
        rw [hlt2] at hgt
        exact Ordering.noConfusion hgt

theorem cnfAdd_le_right (L1 : CmpPreorder) {xs ys : Cnf} (hys : ChainSorted ys) :
    cmpCnf ys (cnfAdd xs ys) ≠ .gt := by
  cases ys with
  | nil =>
    cases xs <;> simp [cnfAdd]
  | cons hd ys' =>
    obtain ⟨o₂, e₂⟩ := hd
    exact cnfAddOnto_le_right L1 hys xs

theorem cnfAddOnto_mono_left (L1 : CmpPreorder) {o₂ : Option Expr} {e₂ : NONote} {ys' : Cnf}
    (hys : ChainSorted ((o₂, e₂) :: ys')) {xs₁ xs₂ : Cnf} (h : cmpCnf xs₁ xs₂ ≠ .gt) :
    cmpCnf (cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') xs₁)
      (cnfAddOnto o₂ e₂ ((o₂, e₂) :: ys') xs₂) ≠ .gt := by
  induction xs₁ generalizing xs₂ with
  | nil =>
    exact cnfAddOnto_le_right L1 hys xs₂
  | cons hd₁ t₁ ih =>
    cases xs₂ with
    | nil => exact (h rfl).elim
    | cons hd₂ t₂ =>
      obtain ⟨a₁, f₁⟩ := hd₁
      obtain ⟨a₂, f₂⟩ := hd₂
      rw [cmpCnf_cons_cons] at h
      simp only [cnfAddOnto]
      cases c1 : cmpOptExp a₁ f₁ o₂ e₂ with
      | lt =>
        exact cnfAddOnto_le_right L1 hys ((a₂, f₂) :: t₂)
      | eq | gt =>
        have h12 : cmpOptExp a₁ f₁ a₂ f₂ ≠ .gt := by
          intro hgt; rw [hgt] at h; exact h rfl
        have h2ge : cmpOptExp a₂ f₂ o₂ e₂ ≠ .lt := by
          intro hlt
          have h1lt := L1.cmpOptExp_lt_of_le_of_lt h12 hlt
          rw [c1] at h1lt
          exact Ordering.noConfusion h1lt
        cases c2 : cmpOptExp a₂ f₂ o₂ e₂ with
        | lt => exact (h2ge c2).elim
        | eq | gt =>
          rw [cmpCnf_cons_cons]
          cases c12 : cmpOptExp a₁ f₁ a₂ f₂ with
          | lt => simp
          | gt => exact (h12 c12).elim
          | eq =>
            rw [c12] at h
            exact ih h

theorem cnfAdd_mono_left (L1 : CmpPreorder) {xs₁ xs₂ ys : Cnf}
    (hys : ChainSorted ys) (h : cmpCnf xs₁ xs₂ ≠ .gt) :
    cmpCnf (cnfAdd xs₁ ys) (cnfAdd xs₂ ys) ≠ .gt := by
  cases ys with
  | nil => exact h
  | cons hd ys' =>
    obtain ⟨o₂, e₂⟩ := hd
    exact cnfAddOnto_mono_left L1 hys h

theorem cnfAddOnto_mono_right (L1 : CmpPreorder) {b₁ b₂ : Option Expr} {g₁ g₂ : NONote}
    {r₁ r₂ : Cnf} (h : cmpCnf ((b₁, g₁) :: r₁) ((b₂, g₂) :: r₂) ≠ .gt) (xs : Cnf) :
    cmpCnf (cnfAddOnto b₁ g₁ ((b₁, g₁) :: r₁) xs)
      (cnfAddOnto b₂ g₂ ((b₂, g₂) :: r₂) xs) ≠ .gt := by
  have h12 : cmpOptExp b₁ g₁ b₂ g₂ ≠ .gt := by
    rw [cmpCnf_cons_cons] at h
    intro hgt; rw [hgt] at h; exact h rfl
  induction xs with
  | nil => exact h
  | cons hd t ih =>
    obtain ⟨a, f⟩ := hd
    simp only [cnfAddOnto]
    cases c1 : cmpOptExp a f b₁ g₁ with
    | lt =>
      have c2 : cmpOptExp a f b₂ g₂ = .lt := L1.cmpOptExp_lt_of_lt_of_le c1 h12
      rw [c2]
      exact h
    | eq | gt =>
      cases c2 : cmpOptExp a f b₂ g₂ with
      | lt =>
        rw [cmpCnf_cons_cons, c2]
        simp
      | eq | gt =>
        rw [cmpCnf_cons_cons, L1.cmpOptExp_refl]
        exact ih

theorem cnfAdd_mono_right (L1 : CmpPreorder) {xs ys₁ ys₂ : Cnf}
    (h : cmpCnf ys₁ ys₂ ≠ .gt) :
    cmpCnf (cnfAdd xs ys₁) (cnfAdd xs ys₂) ≠ .gt := by
  cases ys₁ with
  | nil => exact cnfAdd_le_left L1 xs ys₂
  | cons hd₁ r₁ =>
    cases ys₂ with
    | nil => exact (h rfl).elim
    | cons hd₂ r₂ =>
      obtain ⟨b₁, g₁⟩ := hd₁
      obtain ⟨b₂, g₂⟩ := hd₂
      exact cnfAddOnto_mono_right L1 h xs

theorem cnfAdd_mono (L1 : CmpPreorder) {xs₁ xs₂ ys₁ ys₂ : Cnf}
    (hys₁ : ChainSorted ys₁) (hx : cmpCnf xs₁ xs₂ ≠ .gt) (hy : cmpCnf ys₁ ys₂ ≠ .gt) :
    cmpCnf (cnfAdd xs₁ ys₁) (cnfAdd xs₂ ys₂) ≠ .gt :=
  L1.cmpCnf_trans_le (cnfAdd_mono_left L1 hys₁ hx) (cnfAdd_mono_right L1 hy)

theorem cnfMulPow_sorted {xs : Cnf} (hxs : ChainSorted xs) (f : NONote) :
    ChainSorted (cnfMulPow xs f) := by
  cases xs with
  | nil => trivial
  | cons hd t =>
    obtain ⟨o, e⟩ := hd
    simp only [cnfMulPow]
    split_ifs
    · trivial
    · exact hxs

theorem cnfMulPow_le (L1 : CmpPreorder) (xs : Cnf) (f : NONote) :
    cmpCnf xs (cnfMulPow xs f) ≠ .gt := by
  cases xs with
  | nil => simp [cnfMulPow]
  | cons hd t =>
    obtain ⟨o, e⟩ := hd
    simp only [cnfMulPow]
    split_ifs with hpos
    · rw [cmpCnf_cons_cons]
      have hlt : cmpOptExp o e o (e + f) = .lt := by
        cases o with
        | none =>
          simp only [cmpOptExp, cmpHead]
          exact (CmpPreorder.cmpNONote_lt_iff _ _).mpr (nonote_lt_add_of_pos_right e hpos)
        | some a =>
          simp only [cmpOptExp, cmpHead]
          rw [L1.refl a]
          exact (CmpPreorder.cmpNONote_lt_iff _ _).mpr (nonote_lt_add_of_pos_right e hpos)
      rw [hlt]
      simp
    · simp [L1.cmpCnf_refl]

theorem cnfMulPow_mono {xs ys : Cnf} {f g : NONote}
    (hxy : cmpCnf xs ys ≠ .gt) (hfg : f ≤ g) :
    cmpCnf (cnfMulPow xs f) (cnfMulPow ys g) ≠ .gt := by
  cases xs with
  | nil =>
    cases cnfMulPow ys g <;> simp [cnfMulPow]
  | cons hd₁ t₁ =>
    cases ys with
    | nil => exact (hxy rfl).elim
    | cons hd₂ t₂ =>
      obtain ⟨o₁, e₁⟩ := hd₁
      obtain ⟨o₂, e₂⟩ := hd₂
      simp only [cnfMulPow]
      by_cases hf : (0 : NONote) < f
      · have hg : (0 : NONote) < g := lt_of_lt_of_le hf hfg
        simp only [hf, hg, ↓reduceIte]
        rw [cmpCnf_cons_cons] at hxy ⊢
        cases o₁ with
        | none =>
          cases o₂ with
          | none =>
            simp only [cmpOptExp, cmpHead] at hxy ⊢
            have he : e₁ ≤ e₂ := by
              rw [← CmpPreorder.cmpNONote_ne_gt_iff]
              intro hgt; rw [hgt] at hxy; exact hxy rfl
            have hadd : e₁ + f ≤ e₂ + g :=
              le_trans (nonote_add_le_add_right he f) (nonote_add_le_add_left hfg e₂)
            have hne : cmpNONote (e₁ + f) (e₂ + g) ≠ .gt := (CmpPreorder.cmpNONote_ne_gt_iff _ _).mpr hadd
            cases c : cmpNONote (e₁ + f) (e₂ + g) <;> simp [c] at hne ⊢
          | some _ => simp [cmpOptExp, cmpHead]
        | some a₁ =>
          cases o₂ with
          | none => simp [cmpOptExp, cmpHead] at hxy
          | some a₂ =>
            simp only [cmpOptExp, cmpHead] at hxy ⊢
            cases ca : cmpExpr a₁ a₂ with
            | lt => simp
            | gt => rw [ca] at hxy; exact (hxy rfl).elim
            | eq =>
              rw [ca] at hxy
              have he : e₁ ≤ e₂ := by
                rw [← CmpPreorder.cmpNONote_ne_gt_iff]
                intro hgt; rw [hgt] at hxy; exact hxy rfl
              have hadd : e₁ + f ≤ e₂ + g :=
                le_trans (nonote_add_le_add_right he f) (nonote_add_le_add_left hfg e₂)
              have hne : cmpNONote (e₁ + f) (e₂ + g) ≠ .gt := (CmpPreorder.cmpNONote_ne_gt_iff _ _).mpr hadd
              cases c : cmpNONote (e₁ + f) (e₂ + g) <;> simp [c] at hne ⊢
      · by_cases hg : (0 : NONote) < g
        · simp only [hf, hg, ↓reduceIte]
          rw [cmpCnf_cons_cons] at hxy ⊢
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              simp only [cmpOptExp, cmpHead] at hxy ⊢
              have he : e₁ ≤ e₂ := by
                rw [← CmpPreorder.cmpNONote_ne_gt_iff]
                intro hgt; rw [hgt] at hxy; exact hxy rfl
              have hlt : e₁ < e₂ + g := lt_of_le_of_lt he (nonote_lt_add_of_pos_right e₂ hg)
              rw [(CmpPreorder.cmpNONote_lt_iff _ _).mpr hlt]; simp
            | some _ => simp [cmpOptExp, cmpHead]
          | some a₁ =>
            cases o₂ with
            | none => simp [cmpOptExp, cmpHead] at hxy
            | some a₂ =>
              simp only [cmpOptExp, cmpHead] at hxy ⊢
              cases ca : cmpExpr a₁ a₂ with
              | lt => simp
              | gt => rw [ca] at hxy; exact (hxy rfl).elim
              | eq =>
                rw [ca] at hxy
                have he : e₁ ≤ e₂ := by
                  rw [← CmpPreorder.cmpNONote_ne_gt_iff]
                  intro hgt; rw [hgt] at hxy; exact hxy rfl
                have hlt : e₁ < e₂ + g := lt_of_le_of_lt he (nonote_lt_add_of_pos_right e₂ hg)
                rw [(CmpPreorder.cmpNONote_lt_iff _ _).mpr hlt]; simp
        · simp only [hf, hg, ↓reduceIte]
          exact hxy

theorem scriptToCnf_sorted (L1 : CmpPreorder) (d : ℕ) (kids : Fin d → Expr) (s : Script) :
    ChainSorted (scriptToCnf d kids s) := by
  induction s with
  | nil => trivial
  | say p =>
    simp only [scriptToCnf]
    split_ifs <;> trivial
  | seq s t ihs iht =>
    exact cnfAdd_sorted L1 ihs iht
  | loop s t ihs _ =>
    exact cnfMulPow_sorted ihs (cnf t)

theorem scriptToCnf_ne_nil_iff (d : ℕ) (kids : Fin d → Expr) (s : Script) :
    scriptToCnf d kids s ≠ [] ↔ s.live = true := by
  induction s with
  | nil => simp [scriptToCnf, Script.live]
  | say p =>
    simp only [scriptToCnf, Script.live]
    split_ifs <;> simp
  | seq s t ihs iht =>
    simp only [scriptToCnf, Script.live, Bool.or_eq_true]
    rw [← ihs, ← iht]
    cases hxs : scriptToCnf d kids s with
    | nil =>
      cases hys : scriptToCnf d kids t with
      | nil => simp [cnfAdd]
      | cons y ys => simp [cnfAdd, cnfAddOnto]
    | cons x xs =>
      cases hys : scriptToCnf d kids t with
      | nil => simp [cnfAdd]
      | cons y ys =>
        obtain ⟨o₁, e₁⟩ := x
        obtain ⟨o₂, e₂⟩ := y
        simp only [cnfAdd, cnfAddOnto]
        cases cmpOptExp o₁ e₁ o₂ e₂ <;> simp
  | loop s t ihs _ =>
    simp only [scriptToCnf, Script.live]
    rw [← ihs]
    cases scriptToCnf d kids s with
    | nil => simp [cnfMulPow]
    | cons x xs =>
      obtain ⟨o, e⟩ := x
      simp only [cnfMulPow]
      split_ifs <;> simp

theorem scriptToCnf_mono_kids (L1 : CmpPreorder) (d : ℕ) {kids₁ kids₂ : Fin d → Expr}
    (hk : ∀ i, cmpExpr (kids₁ i) (kids₂ i) ≠ .gt) (s : Script) :
    cmpCnf (scriptToCnf d kids₁ s) (scriptToCnf d kids₂ s) ≠ .gt := by
  induction s with
  | nil => simp [scriptToCnf]
  | say p =>
    simp only [scriptToCnf]
    split_ifs with hp
    · rw [CmpPreorder.cmpCnf_singleton_some]
      exact hk ⟨p, hp⟩
    · simp [L1.cmpCnf_refl]
  | seq s t ihs iht =>
    exact cnfAdd_mono L1 (scriptToCnf_sorted L1 d kids₁ t) ihs iht
  | loop s t ihs _ =>
    exact cnfMulPow_mono ihs (le_refl _)

/-! ## Section 5: Pure-sum invariant & Obligation `(6)` (`exponent_below`) — UNCONDITIONAL! -/

/-- Predicate that a `Cnf` contains only `(none, _)` terms and its head exponent `e` (if any)
satisfies `pow e ≤ a`. -/
def PureBound (xs : Cnf) (a : NONote) : Prop :=
  (∀ o e t, xs = (o, e) :: t → o = none ∧ pow e ≤ a) ∧
  (xs = [] ↔ a = 0)

theorem pureBound_cnfAdd {xs ys : Cnf} {a b : NONote}
    (hx : PureBound xs a) (hy : PureBound ys b) :
    PureBound (cnfAdd xs ys) (a + b) := by
  refine ⟨?_, ?_⟩
  · intro o e rest heq
    cases ys with
    | nil =>
      simp only [cnfAdd] at heq
      obtain ⟨rfl, hle⟩ := hx.1 o e rest heq
      exact ⟨rfl, le_trans hle (nonote_le_add_right a b)⟩
    | cons hd₂ ys' =>
      obtain ⟨o₂, e₂⟩ := hd₂
      obtain ⟨rfl, hle₂⟩ := hy.1 o₂ e₂ ys' rfl
      cases xs with
      | nil =>
        simp only [cnfAdd, cnfAddOnto] at heq
        injection heq with h1 _
        injection h1 with ho he
        subst ho he
        exact ⟨rfl, le_trans hle₂ (nonote_le_add_left a b)⟩
      | cons hd₁ xs' =>
        obtain ⟨o₁, e₁⟩ := hd₁
        obtain ⟨rfl, hle₁⟩ := hx.1 o₁ e₁ xs' rfl
        simp only [cnfAdd, cnfAddOnto] at heq
        cases c : cmpOptExp none e₁ none e₂ with
        | lt =>
          rw [c] at heq
          injection heq with h1 _
          injection h1 with ho he
          subst ho he
          exact ⟨rfl, le_trans hle₂ (nonote_le_add_left a b)⟩
        | eq | gt =>
          rw [c] at heq
          injection heq with h1 _
          injection h1 with ho he
          subst ho he
          exact ⟨rfl, le_trans hle₁ (nonote_le_add_right a b)⟩
  · constructor
    · intro hnil
      cases ys with
      | nil =>
        simp only [cnfAdd] at hnil
        have ha : a = 0 := hx.2.mp hnil
        have hb : b = 0 := hy.2.mp rfl
        subst ha hb
        exact nonote_eq_of_repr (by rw [NONote.repr_add]; exact add_zero 0)
      | cons hd₂ ys' =>
        obtain ⟨o₂, e₂⟩ := hd₂
        cases xs with
        | nil => simp [cnfAdd, cnfAddOnto] at hnil
        | cons hd₁ xs' =>
          obtain ⟨o₁, e₁⟩ := hd₁
          simp only [cnfAdd, cnfAddOnto] at hnil
          cases c : cmpOptExp o₁ e₁ o₂ e₂ <;> rw [c] at hnil <;> cases hnil
    · intro hab
      have ha : a = 0 := le_antisymm (le_trans (nonote_le_add_right a b) (le_of_eq hab)) (nonote_zero_le a)
      have hb : b = 0 := le_antisymm (le_trans (nonote_le_add_left a b) (le_of_eq hab)) (nonote_zero_le b)
      rw [hx.2.mpr ha, hy.2.mpr hb]
      rfl

theorem pureBound_cnfMulPow {xs : Cnf} {a b : NONote} (hx : PureBound xs a) :
    PureBound (cnfMulPow xs b) (a * pow b) := by
  refine ⟨?_, ?_⟩
  · intro o e rest heq
    cases xs with
    | nil => simp [cnfMulPow] at heq
    | cons hd xs' =>
      obtain ⟨o₁, e₁⟩ := hd
      obtain ⟨rfl, hle₁⟩ := hx.1 o₁ e₁ xs' rfl
      simp only [cnfMulPow] at heq
      split_ifs at heq with hb
      · injection heq with h1 _
        injection h1 with ho he
        subst ho he
        refine ⟨rfl, ?_⟩
        rw [nonote_pow_add]
        exact nonote_mul_le_mul hle₁ (le_refl _)
      · have hb0 : b = 0 := le_antisymm (le_of_not_gt hb) (nonote_zero_le b)
        subst hb0
        rw [nonote_mul_pow_zero]
        exact hx.1 o e rest heq
  · constructor
    · intro hnil
      cases xs with
      | nil =>
        have ha : a = 0 := hx.2.mp rfl
        subst ha
        exact nonote_zero_mul _
      | cons hd xs' =>
        obtain ⟨o₁, e₁⟩ := hd
        simp only [cnfMulPow] at hnil
        split_ifs at hnil
    · intro hmul
      have ha : a = 0 := le_antisymm (le_trans (nonote_le_mul_pow a b) (le_of_eq hmul)) (nonote_zero_le a)
      rw [hx.2.mpr ha]
      rfl

/-- Pure-sum bound `(C3')`: `scriptToCnf 0 Fin.elim0 t` consists of `(none, _)` terms whose
leading exponent `e` satisfies `pow e ≤ cnf t` (hence `e < cnf t`). Unconditional! -/
theorem scriptToCnf_pureBound (t : Script) :
    PureBound (scriptToCnf 0 Fin.elim0 t) (cnf t) := by
  induction t with
  | nil =>
    exact ⟨fun _ _ _ h => (by cases h), by simp [scriptToCnf, cnf]⟩
  | say p =>
    refine ⟨?_, ?_⟩
    · intro o e rest h
      simp only [scriptToCnf, Nat.not_lt_zero, ↓reduceDIte] at h
      injection h with h1 _
      injection h1 with ho he
      subst ho he
      exact ⟨rfl, by rw [nonote_pow_zero_eq_one]; rfl⟩
    · simp only [scriptToCnf, Nat.not_lt_zero, ↓reduceDIte, cnf, reduceCtorEq, false_iff]
      exact ne_of_gt nonote_one_pos
  | seq s t ihs iht =>
    exact pureBound_cnfAdd ihs iht
  | loop s t ihs _ =>
    exact pureBound_cnfMulPow ihs

/-- General rank-free Obligation `(6)`: any `PureBound` sum `ys` for `b` is `≤ cnfMulPow xs b`
whenever `xs ≠ []`. Needs neither ordinal ranks nor L1! -/
theorem pureBound_le_cnfMulPow {xs ys : Cnf} {b : NONote}
    (hxs : xs ≠ []) (hy : PureBound ys b) :
    cmpCnf ys (cnfMulPow xs b) ≠ .gt := by
  cases ys with
  | nil =>
    cases cnfMulPow xs b <;> simp
  | cons hd₂ ys' =>
    obtain ⟨o₂, e₂⟩ := hd₂
    obtain ⟨rfl, hpow⟩ := hy.1 o₂ e₂ ys' rfl
    have hbpos : (0 : NONote) < b := by
      have hne : b ≠ 0 := fun hb0 => by have := hy.2.mpr hb0; cases this
      exact lt_of_le_of_ne (nonote_zero_le b) (Ne.symm hne)
    cases xs with
    | nil => exact (hxs rfl).elim
    | cons hd₁ xs' =>
      obtain ⟨o₁, e₁⟩ := hd₁
      simp only [cnfMulPow, hbpos, ↓reduceIte]
      rw [cmpCnf_cons_cons]
      unfold cmpOptExp cmpHead
      cases o₁ with
      | some _ => simp
      | none =>
        have hlt : e₂ < e₁ + b :=
          lt_of_lt_of_le (lt_of_lt_of_le (nonote_lt_pow e₂) hpow) (nonote_le_add_left e₁ b)
        simp [cmpNONote, hlt]

/-- **Obligation `(6)` (`exponent_below`)**, rank-free and **unconditional** (needs neither
ordinal ranks nor L1). Matches the exact signature of `RoadFiniteProof.Cmp.exponent_below`. -/
theorem exponent_below_rankfree (d : ℕ) (kids : Fin d → Mixed) (n : ℕ) (s t : Script)
    (l : s.live = true) (k : ℕ)
    (fuel : cnfWt (scriptToCnf 0 Fin.elim0 t) +
      cnfWt (cnfMulPow (scriptToCnf d (fun i => (kids i).toExpr n) s) (cnf t)) < k) :
    cmpCnfFuel k (scriptToCnf 0 Fin.elim0 t)
      (cnfMulPow (scriptToCnf d (fun i => (kids i).toExpr n) s) (cnf t)) ≠ .gt := by
  rw [cmpCnfFuel_eq_cmpCnf fuel]
  exact pureBound_le_cnfMulPow
    ((scriptToCnf_ne_nil_iff d (fun i => (kids i).toExpr n) s).mpr l)
    (scriptToCnf_pureBound t)

/-! ## Section 6: Obligation `(7)` (`stage_step`), rank-free from `CmpPreorder` -/

/-- **Obligation `(7)` (`stage_step`)**, rank-free from `CmpPreorder`.
Matches the exact signature of `RoadFiniteProof.Cmp.stage_step`. -/
theorem stage_step_rankfree (L1 : CmpPreorder) (t : Mixed) (n : ℕ) :
    cmpExpr (t.toExpr n) (t.toExpr (n + 1)) ≠ .gt := by
  induction t generalizing n with
  | seed => simp [Mixed.toExpr, L1.refl]
  | raise t ih => exact ih (n + 1)
  | move p q d kids w ihp ihq ihk =>
    exact L1.cmpExpr_move_mono (Nat.le_succ n) (ihp n) (ihq n)
      (scriptToCnf_mono_kids L1 d (fun i => ihk i n) (Script.read d w))

/-! ## Section 7: Shape-value correspondence `(C0)` & monotonicity `(b*)`, `(b)` -/

/-- Extract the `Expr` from a singleton `(some e, 0)` CNF (defaulting to `.seed`). -/
def headExpr : Cnf → Expr
  | (some e, _) :: _ => e
  | _ => .seed

/-- Executable `< ε₀` ordinal value of an exponent subtree of a `Four` term. -/
def ordFour : Four → NONote
  | .atom p => if p = 1 then NONote.ofNat 1 else 0
  | .branch j x y _ =>
    if j = 0 then ordFour x + ordFour y
    else if j = 1 then ordFour x * pow (ordFour y)
    else 0

/-- Executable `Cnf` value of a `Four` term at base stage `n` (`val_n` of `NOTE.md` §6). -/
def valN (n : ℕ) : Four → Cnf
  | .atom p =>
    if p = 0 then []
    else if p = 1 then [(none, 0)]
    else if p = 2 then [(some .seed, 0)]
    else []
  | .branch j x y z =>
    if j = 0 then cnfAdd (valN n x) (valN n y)
    else if j = 1 then cnfMulPow (valN n x) (ordFour y)
    else if j = 2 then [(some (.move n (headExpr (valN n x)) (headExpr (valN n y)) (valN n z)), 0)]
    else valN (n + 1) z

/-- Exponent subtrees arising in `Four.plug (expand a (fun _ => (1, a)) t)`. -/
inductive ExpSubterm : Four → Prop
  | atom0 : ExpSubterm (.atom 0)
  | atom1 : ExpSubterm (.atom 1)
  | sum {x y : Four} : ExpSubterm x → ExpSubterm y → ExpSubterm (.branch 0 x y (.atom 0))
  | mul {x y : Four} : ExpSubterm x → ExpSubterm y → (0 : NONote) < ordFour x →
      ExpSubterm (.branch 1 x y (.atom 0))

/-- All subtrees arising inside `Mixed.shape` terms. -/
inductive ShapeSubterm : Four → Prop
  | atom0 : ShapeSubterm (.atom 0)
  | atom1 : ShapeSubterm (.atom 1)
  | atom2 : ShapeSubterm (.atom 2)
  | sum {x y : Four} : ShapeSubterm x → ShapeSubterm y →
      ShapeSubterm (.branch 0 x y (.atom 0))
  | mul {x y : Four} : ShapeSubterm x → ExpSubterm y → (∀ n, valN n x ≠ []) →
      ShapeSubterm (.branch 1 x y (.atom 0))
  | move {p q : Mixed} {z : Four} : ShapeSubterm z →
      ShapeSubterm (.branch 2 p.shape q.shape z)
  | raise {t : Mixed} :
      ShapeSubterm (.branch 3 (.atom 0) (.atom 0) t.shape)

theorem emb_atom0 {s : Four} (h : Four.Emb s (.atom 0)) : s = .atom 0 := by
  cases h
  rfl

/-- Monotonicity of `ordFour` under `Four.Emb` on `ExpSubterm`s (rank-free, unconditional). -/
theorem ordFour_mono {x y : Four} (hx : ExpSubterm x) (hy : ExpSubterm y) (h : Four.Emb x y) :
    ordFour x ≤ ordFour y := by
  induction h with
  | atom p => exact le_refl _
  | match3 h1 h2 h3 ih1 ih2 _ =>
    cases hx with
    | sum hx1 hx2 =>
      cases hy with
      | sum hy1 hy2 =>
        simp only [ordFour, ↓reduceIte]
        exact le_trans (nonote_add_le_add_right (ih1 hx1 hy1) _)
          (nonote_add_le_add_left (ih2 hx2 hy2) _)
    | mul hx1 hx2 _ =>
      cases hy with
      | mul hy1 hy2 _ =>
        simp only [ordFour, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        exact nonote_mul_le_mul (ih1 hx1 hy1) (nonote_pow_mono (ih2 hx2 hy2))
  | one h1 ih1 =>
    cases hy with
    | sum hy1 _ =>
      simp only [ordFour, ↓reduceIte]
      exact le_trans (ih1 hx hy1) (nonote_le_add_right _ _)
    | mul hy1 _ _ =>
      simp only [ordFour, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      exact le_trans (ih1 hx hy1) (nonote_le_mul_pow _ _)
  | two h2 ih2 =>
    cases hy with
    | sum _ hy2 =>
      simp only [ordFour, ↓reduceIte]
      exact le_trans (ih2 hx hy2) (nonote_le_add_left _ _)
    | mul _ hy2 hpos =>
      simp only [ordFour, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      exact le_trans (ih2 hx hy2)
        (le_trans (le_of_lt (nonote_lt_pow _)) (nonote_pow_le_mul_pow hpos _))
  | three h3 _ =>
    cases hy with
    | sum _ _ =>
      rw [emb_atom0 h3]
      exact nonote_zero_le _
    | mul _ _ _ =>
      rw [emb_atom0 h3]
      exact nonote_zero_le _

theorem expSubterm_pureBound {x : Four} (hx : ExpSubterm x) (n : ℕ) :
    PureBound (valN n x) (ordFour x) := by
  induction hx with
  | atom0 =>
    exact ⟨fun _ _ _ h => (by cases h), by simp [valN, ordFour]⟩
  | atom1 =>
    refine ⟨?_, ?_⟩
    · intro o e rest h
      simp only [valN, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte] at h
      injection h with h1 _
      injection h1 with ho he
      subst ho he
      exact ⟨rfl, by simp [ordFour, nonote_pow_zero_eq_one]⟩
    · simp only [valN, ordFour, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, reduceCtorEq, false_iff]
      exact ne_of_gt nonote_one_pos
  | sum _ _ ih1 ih2 =>
    simp only [valN, ordFour, ↓reduceIte]
    exact pureBound_cnfAdd ih1 ih2
  | mul _ _ _ ih1 _ =>
    simp only [valN, ordFour, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    exact pureBound_cnfMulPow ih1

theorem expSubterm_shapeSubterm {x : Four} (hx : ExpSubterm x) : ShapeSubterm x := by
  induction hx with
  | atom0 => exact .atom0
  | atom1 => exact .atom1
  | sum _ _ ih1 ih2 => exact .sum ih1 ih2
  | mul hx1 hx2 hpos ih1 _ =>
    refine .mul ih1 hx2 ?_
    intro n hnil
    have h0 := (expSubterm_pureBound hx1 n).2.mp hnil
    exact (ne_of_gt hpos) h0

/-- Exponent-subtree correspondence: `Four.plug (expand a (fun _ => (1, a)) t)` is an `ExpSubterm`
with `ordFour = cnf t` and `valN n = scriptToCnf 0 Fin.elim0 t`. -/
theorem plug_expand_exp (a : Four) (t : Script) :
    let e := Four.plug (expand a (fun _ => (1, a)) t)
    ExpSubterm e ∧ ordFour e = cnf t ∧ ∀ n, valN n e = scriptToCnf 0 Fin.elim0 t := by
  induction t with
  | nil =>
    refine ⟨.atom0, rfl, fun _ => rfl⟩
  | say p =>
    refine ⟨.atom1, rfl, fun _ => by simp [Four.plug, expand, valN, scriptToCnf]⟩
  | seq s t ihs iht =>
    obtain ⟨es, os, vs⟩ := ihs
    obtain ⟨et, ot, vt⟩ := iht
    refine ⟨.sum es et, ?_, ?_⟩
    · simp only [expand, Four.plug, Fin.castSucc_zero, ordFour, ↓reduceIte, os, ot, cnf]
    · intro n
      simp only [expand, Four.plug, Fin.castSucc_zero, valN, ↓reduceIte, vs n, vt n, scriptToCnf]
  | loop s t ihs iht =>
    obtain ⟨es, os, vs⟩ := ihs
    obtain ⟨et, ot, _⟩ := iht
    cases hl : s.live with
    | false =>
      have hnil : scriptToCnf 0 Fin.elim0 s = [] := by
        by_contra hne
        have := (scriptToCnf_ne_nil_iff 0 Fin.elim0 s).mp hne
        rw [hl] at this
        exact Bool.noConfusion this
      have hs0 : cnf s = 0 := (scriptToCnf_pureBound s).2.mp hnil
      refine ⟨by simp [expand, hl, Four.plug]; exact .atom0, ?_, ?_⟩
      · simp [expand, hl, Four.plug, ordFour, cnf, hs0, nonote_zero_mul]
      · intro n
        simp [expand, hl, Four.plug, valN, scriptToCnf, hnil, cnfMulPow]
    | true =>
      have hne : scriptToCnf 0 Fin.elim0 s ≠ [] := (scriptToCnf_ne_nil_iff 0 Fin.elim0 s).mpr hl
      have hspos : (0 : NONote) < cnf s := by
        have hsne : cnf s ≠ 0 := fun h0 => hne ((scriptToCnf_pureBound s).2.mpr h0)
        exact lt_of_le_of_ne (nonote_zero_le _) (Ne.symm hsne)
      refine ⟨?_, ?_, ?_⟩
      · simp only [expand, hl, ↓reduceIte, Four.plug]
        change ExpSubterm (.branch 1 _ _ (.atom 0))
        exact .mul es et (os ▸ hspos)
      · simp only [expand, hl, ↓reduceIte, Four.plug]
        change ordFour (.branch 1 _ _ (.atom 0)) = _
        simp [ordFour, os, ot, cnf]
      · intro n
        simp only [expand, hl, ↓reduceIte, Four.plug]
        change valN n (.branch 1 _ _ (.atom 0)) = _
        simp [valN, vs n, ot, scriptToCnf]

/-- Amount-subtree correspondence: `Four.plug (expand a (symbols d ...) s)` is a `ShapeSubterm`
whose `valN n` equals `scriptToCnf d (fun i => (kids i).toExpr n) s`. -/
theorem plug_expand_symbols (d : ℕ) (kids : Fin d → Mixed)
    (hkS : ∀ i, ShapeSubterm (kids i).shape)
    (hkV : ∀ i n, valN n (kids i).shape = [(some ((kids i).toExpr n), 0)])
    (a : Four) (s : Script) :
    let x := Four.plug (expand a (symbols d (Diagram.fill (.atom 0) (fun i => (kids i).shape))) s)
    ShapeSubterm x ∧ ∀ n, valN n x = scriptToCnf d (fun i => (kids i).toExpr n) s := by
  induction s with
  | nil =>
    exact ⟨.atom0, fun _ => rfl⟩
  | say p =>
    simp only [expand, symbols, Diagram.fill]
    by_cases hp : p < d
    · simp only [hp, ↓reduceIte, ↓reduceDIte, Four.plug, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      exact ⟨hkS ⟨p, hp⟩, fun n => by simp [scriptToCnf, hp, hkV ⟨p, hp⟩ n]⟩
    · simp only [hp, ↓reduceIte, Four.plug, show (1 : Fin 3) ≠ 0 by decide]
      exact ⟨.atom1, fun n => by simp [scriptToCnf, hp, valN]⟩
  | seq s t ihs iht =>
    obtain ⟨xs, vs⟩ := ihs
    obtain ⟨xt, vt⟩ := iht
    refine ⟨?_, ?_⟩
    · simp only [expand, Four.plug, Fin.castSucc_zero]
      exact .sum xs xt
    · intro n
      simp only [expand, Four.plug, Fin.castSucc_zero, valN, ↓reduceIte, vs n, vt n, scriptToCnf]
  | loop s t ihs _ =>
    obtain ⟨xs, vs⟩ := ihs
    obtain ⟨et, ot, _⟩ := plug_expand_exp a t
    cases hl : s.live with
    | false =>
      have hnil : ∀ n, scriptToCnf d (fun i => (kids i).toExpr n) s = [] := by
        intro n
        by_contra hne
        have := (scriptToCnf_ne_nil_iff d (fun i => (kids i).toExpr n) s).mp hne
        rw [hl] at this
        exact Bool.noConfusion this
      refine ⟨by simp [expand, hl, Four.plug]; exact .atom0, fun n => ?_⟩
      simp [expand, hl, Four.plug, valN, scriptToCnf, hnil n, cnfMulPow]
    | true =>
      refine ⟨?_, ?_⟩
      · simp only [expand, hl, ↓reduceIte, Four.plug]
        change ShapeSubterm (.branch 1 _ _ (.atom 0))
        refine .mul xs et ?_
        intro n
        rw [vs n]
        exact (scriptToCnf_ne_nil_iff d (fun i => (kids i).toExpr n) s).mpr hl
      · intro n
        simp only [expand, hl, ↓reduceIte, Four.plug]
        change valN n (.branch 1 _ _ (.atom 0)) = _
        simp [valN, vs n, ot, scriptToCnf]

/-- **Shape-value correspondence `(C0)`**: every `Mixed` term's `shape` is a `ShapeSubterm`
and evaluates via `valN n` to `[(some (p.toExpr n), 0)]`. Unconditional and rank-free! -/
theorem shape_correspondence (p : Mixed) :
    ShapeSubterm p.shape ∧ ∀ n, valN n p.shape = [(some (p.toExpr n), 0)] := by
  induction p with
  | seed =>
    exact ⟨.atom2, fun _ => rfl⟩
  | raise t ih =>
    obtain ⟨_, vt⟩ := ih
    refine ⟨.raise, fun n => ?_⟩
    simp only [Mixed.shape, valN, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, vt (n + 1), Mixed.toExpr]
  | move p q d kids w ihp ihq ihk =>
    obtain ⟨_, vp⟩ := ihp
    obtain ⟨_, vq⟩ := ihq
    obtain ⟨xz, vz⟩ := plug_expand_symbols d kids (fun i => (ihk i).1) (fun i => (ihk i).2)
      (Diagram.fill (.atom 0) (fun i => (kids i).shape) 0) (Script.read d w)
    refine ⟨.move xz, fun n => ?_⟩
    simp only [Mixed.shape, weighted, valN, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte, vp n, vq n, headExpr, vz n, Mixed.toExpr]

theorem shapeSubterm_sorted (L1 : CmpPreorder) {x : Four} (hx : ShapeSubterm x) (n : ℕ) :
    ChainSorted (valN n x) := by
  induction hx generalizing n with
  | atom0 | atom1 | atom2 => trivial
  | sum _ _ ih1 ih2 =>
    simp only [valN, ↓reduceIte]
    exact cnfAdd_sorted L1 (ih1 n) (ih2 n)
  | mul _ _ _ ih1 =>
    simp only [valN, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    exact cnfMulPow_sorted (ih1 n) _
  | move _ _ =>
    simp only [valN, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    trivial
  | raise =>
    simp only [valN, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, (shape_correspondence _).2 (n + 1)]
    trivial

/-- **Subterm embedding monotonicity `(b*)`**: `Four.Emb` on `ShapeSubterm`s is monotone
under `cmpCnf (valN n ·) (valN n ·)`. Rank-free from `CmpPreorder`! -/
theorem emb_valN_mono (L1 : CmpPreorder) {x y : Four}
    (hx : ShapeSubterm x) (hy : ShapeSubterm y) (h : Four.Emb x y) :
    ∀ n, cmpCnf (valN n x) (valN n y) ≠ .gt := by
  induction h with
  | atom p =>
    intro n
    simp [L1.cmpCnf_refl]
  | match3 h1 h2 h3 ih1 ih2 ih3 =>
    intro n
    cases hx with
    | sum hx1 hx2 =>
      cases hy with
      | sum hy1 hy2 =>
        simp only [valN, ↓reduceIte]
        exact cnfAdd_mono L1 (shapeSubterm_sorted L1 hx2 n) (ih1 hx1 hy1 n) (ih2 hx2 hy2 n)
    | mul hx1 hx2 _ =>
      cases hy with
      | mul hy1 hy2 _ =>
        simp only [valN, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        exact cnfMulPow_mono (ih1 hx1 hy1 n) (ordFour_mono hx2 hy2 h2)
    | @move p₁ q₁ z₁ hz₁ =>
      cases hy with
      | @move p₂ q₂ z₂ hz₂ =>
        have hp₁ := (shape_correspondence p₁).2 n
        have hq₁ := (shape_correspondence q₁).2 n
        have hp₂ := (shape_correspondence p₂).2 n
        have hq₂ := (shape_correspondence q₂).2 n
        have hp : cmpExpr (p₁.toExpr n) (p₂.toExpr n) ≠ .gt := by
          have := ih1 (shape_correspondence p₁).1 (shape_correspondence p₂).1 n
          rwa [hp₁, hp₂, CmpPreorder.cmpCnf_singleton_some] at this
        have hq : cmpExpr (q₁.toExpr n) (q₂.toExpr n) ≠ .gt := by
          have := ih2 (shape_correspondence q₁).1 (shape_correspondence q₂).1 n
          rwa [hq₁, hq₂, CmpPreorder.cmpCnf_singleton_some] at this
        have hz : cmpCnf (valN n _) (valN n _) ≠ .gt := ih3 hz₁ hz₂ n
        simp only [valN, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          ↓reduceIte, hp₁, hq₁, hp₂, hq₂, headExpr]
        rw [CmpPreorder.cmpCnf_singleton_some]
        exact L1.cmpExpr_move_mono (le_refl n) hp hq hz
    | @raise t₁ =>
      cases hy with
      | @raise t₂ =>
        simp only [valN, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
        exact ih3 (shape_correspondence t₁).1 (shape_correspondence t₂).1 (n + 1)
  | one h1 ih1 =>
    intro n
    cases hy with
    | sum hy1 hy2 =>
      simp only [valN, ↓reduceIte]
      exact L1.cmpCnf_trans_le (ih1 hx hy1 n) (cnfAdd_le_left L1 _ _)
    | mul hy1 hy2 _ =>
      simp only [valN, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      exact L1.cmpCnf_trans_le (ih1 hx hy1 n) (cnfMulPow_le L1 _ _)
    | @move p q _ _ =>
      have hp := (shape_correspondence p).2 n
      have hq := (shape_correspondence q).2 n
      apply L1.cmpCnf_trans_le (ih1 hx (shape_correspondence p).1 n)
      simp only [valN, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        ↓reduceIte, hp, hq, headExpr]
      rw [CmpPreorder.cmpCnf_singleton_some, L1.move_p_lt]
      simp
    | raise =>
      rw [emb_atom0 h1]
      cases valN n (.branch 3 (.atom 0) (.atom 0) _) <;> simp [valN]
  | two h2 ih2 =>
    intro n
    cases hy with
    | sum hy1 hy2 =>
      simp only [valN, ↓reduceIte]
      exact L1.cmpCnf_trans_le (ih2 hx hy2 n) (cnfAdd_le_right L1 (shapeSubterm_sorted L1 hy2 n))
    | mul hy1 hy2 hne =>
      simp only [valN, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      exact L1.cmpCnf_trans_le (ih2 hx (expSubterm_shapeSubterm hy2) n)
        (pureBound_le_cnfMulPow (hne n) (expSubterm_pureBound hy2 n))
    | @move p q _ _ =>
      have hp := (shape_correspondence p).2 n
      have hq := (shape_correspondence q).2 n
      apply L1.cmpCnf_trans_le (ih2 hx (shape_correspondence q).1 n)
      simp only [valN, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        ↓reduceIte, hp, hq, headExpr]
      rw [CmpPreorder.cmpCnf_singleton_some]
      exact L1.move_q_le n _ _ _
    | raise =>
      rw [emb_atom0 h2]
      cases valN n (.branch 3 (.atom 0) (.atom 0) _) <;> simp [valN]
  | three h3 ih3 =>
    intro n
    cases hy with
    | sum _ _ =>
      rw [emb_atom0 h3]
      cases valN n (.branch 0 _ _ (.atom 0)) <;> simp [valN]
    | mul _ _ _ =>
      rw [emb_atom0 h3]
      cases valN n (.branch 1 _ _ (.atom 0)) <;> simp [valN]
    | @move p q _ hz =>
      have hp := (shape_correspondence p).2 n
      have hq := (shape_correspondence q).2 n
      apply L1.cmpCnf_trans_le (ih3 hx hz n)
      simp only [valN, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        ↓reduceIte, hp, hq, headExpr]
      exact L1.move_c_le n _ _ _
    | @raise t =>
      have hstep : cmpCnf (valN n t.shape) (valN n (.branch 3 (.atom 0) (.atom 0) t.shape)) ≠ .gt := by
        simp only [valN, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
          (shape_correspondence t).2 n, (shape_correspondence t).2 (n + 1)]
        rw [CmpPreorder.cmpCnf_singleton_some]
        exact stage_step_rankfree L1 t n
      exact L1.cmpCnf_trans_le (ih3 hx (shape_correspondence t).1 n) hstep

/-- **Source covering monotonicity `(b)`**, rank-free from `CmpPreorder`! -/
theorem cover_mono_rankfree (L1 : CmpPreorder) {p q : Mixed} (h : Mixed.Cover p q) (n : ℕ) :
    cmpExpr (p.toExpr n) (q.toExpr n) ≠ .gt := by
  have hval := emb_valN_mono L1 (shape_correspondence p).1 (shape_correspondence q).1 h n
  rwa [(shape_correspondence p).2 n, (shape_correspondence q).2 n, CmpPreorder.cmpCnf_singleton_some] at hval

theorem cover_cmp_rankfree (L1 : CmpPreorder) {p q : Mixed} (h : Mixed.Cover p q) :
    p.cmp q ≠ .gt :=
  cover_mono_rankfree L1 h 0

/-! ## Section 8: `(8a)` (`tidy` congruence) & Hereditary Sortedness -/

theorem tidy_pair_eq (L1 : CmpPreorder) (k : ℕ) :
    (∀ u : Expr, u.wt < k → cmpExpr (tidy u) u = .eq) ∧
    (∀ s : Cnf, cnfWt s < k → cmpCnf (tidySum s) s = .eq) := by
  induction k with
  | zero =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨ihE, ihS⟩ := ih
    constructor
    · intro u hu
      cases u with
      | seed => exact L1.refl .seed
      | move i a b s =>
        simp only [Expr.wt] at hu
        have ha := ihE a (by omega)
        have hb := ihE b (by omega)
        have hs := ihS s (by omega)
        have hw : cmpExpr (.move i (tidy a) (tidy b) (tidySum s)) (.move i a b s) = .eq :=
          L1.cmpExpr_move_congr ha hb hs
        simp only [tidy, collapse]
        split
        · rename_i hwb
          exact L1.eq_trans (L1.eq_symm hwb) hw
        · split
          · rename_i hwl
            exact L1.eq_trans (L1.eq_symm hwl) hw
          · exact hw
    · intro s hs
      cases s with
      | nil => rfl
      | cons hd t =>
        obtain ⟨o, f⟩ := hd
        cases o with
        | none =>
          simp only [cnfWt] at hs
          rw [tidySum, cmpCnf_cons_cons, L1.cmpOptExp_refl]
          exact ihS t (by omega)
        | some a =>
          simp only [cnfWt] at hs
          have ha := ihE a (by omega)
          have ht := ihS t (by omega)
          rw [tidySum, cmpCnf_cons_cons]
          have hopt : cmpOptExp (some (tidy a)) f (some a) f = .eq := by
            simp only [cmpOptExp, cmpHead]
            rw [ha, CmpPreorder.cmpNONote_refl]
          rw [hopt]
          exact ht

/-- **Obligation `(8a)`**: `tidy` preserves comparator equivalence on all `Expr`s. -/
theorem tidy_eq (L1 : CmpPreorder) (u : Expr) : cmpExpr (tidy u) u = .eq :=
  (tidy_pair_eq L1 (u.wt + 1)).1 u (Nat.lt_succ_self _)

theorem tidySum_eq (L1 : CmpPreorder) (s : Cnf) : cmpCnf (tidySum s) s = .eq :=
  (tidy_pair_eq L1 (cnfWt s + 1)).2 s (Nat.lt_succ_self _)

/- Hereditary sortedness: every `Cnf` inside an `Expr` is `ChainSorted`. -/
mutual
  def HereditarilySorted : Expr → Prop
    | .seed => True
    | .move _ a b s =>
      HereditarilySorted a ∧ HereditarilySorted b ∧ ChainSorted s ∧ HereditarilySortedSum s

  def HereditarilySortedSum : Cnf → Prop
    | [] => True
    | (none, _) :: t => HereditarilySortedSum t
    | (some a, _) :: t => HereditarilySorted a ∧ HereditarilySortedSum t
end

theorem cnfAddOnto_hsortedSum {o₂ : Option Expr} {e₂ : NONote} {ys xs : Cnf}
    (hxs : HereditarilySortedSum xs) (hys : HereditarilySortedSum ys) :
    HereditarilySortedSum (cnfAddOnto o₂ e₂ ys xs) := by
  induction xs with
  | nil => exact hys
  | cons hd t ih =>
    obtain ⟨o₁, e₁⟩ := hd
    simp only [cnfAddOnto]
    cases cmpOptExp o₁ e₁ o₂ e₂ with
    | lt => exact hys
    | eq | gt =>
      cases o₁ with
      | none => exact ih hxs
      | some a => exact ⟨hxs.1, ih hxs.2⟩

theorem cnfAdd_hsortedSum {xs ys : Cnf}
    (hxs : HereditarilySortedSum xs) (hys : HereditarilySortedSum ys) :
    HereditarilySortedSum (cnfAdd xs ys) := by
  cases ys with
  | nil => exact hxs
  | cons hd ys' =>
    obtain ⟨o₂, e₂⟩ := hd
    exact cnfAddOnto_hsortedSum hxs hys

theorem cnfMulPow_hsortedSum {xs : Cnf} (hxs : HereditarilySortedSum xs) (f : NONote) :
    HereditarilySortedSum (cnfMulPow xs f) := by
  cases xs with
  | nil => trivial
  | cons hd t =>
    obtain ⟨o, e⟩ := hd
    simp only [cnfMulPow]
    split_ifs
    · cases o with
      | none => trivial
      | some a => exact ⟨hxs.1, trivial⟩
    · exact hxs

theorem scriptToCnf_hsortedSum (d : ℕ) {kids : Fin d → Expr}
    (hk : ∀ i, HereditarilySorted (kids i)) (s : Script) :
    HereditarilySortedSum (scriptToCnf d kids s) := by
  induction s with
  | nil => trivial
  | say p =>
    simp only [scriptToCnf]
    split_ifs with hp
    · exact ⟨hk ⟨p, hp⟩, trivial⟩
    · trivial
  | seq s t ihs iht => exact cnfAdd_hsortedSum ihs iht
  | loop s t ihs _ => exact cnfMulPow_hsortedSum ihs _

/-- Every compiled `Mixed` expression `p.toExpr n` is hereditarily sorted. -/
theorem toExpr_hsorted (L1 : CmpPreorder) (p : Mixed) (n : ℕ) :
    HereditarilySorted (p.toExpr n) := by
  induction p generalizing n with
  | seed => trivial
  | raise t ih => exact ih (n + 1)
  | move p q d kids w ihp ihq ihk =>
    exact ⟨ihp n, ihq n, scriptToCnf_sorted L1 d _ _, scriptToCnf_hsortedSum d (fun i => ihk i n) _⟩

theorem tidySum_chainSorted (L1 : CmpPreorder) {s : Cnf} (hs : ChainSorted s) :
    ChainSorted (tidySum s) := by
  induction s with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o₁, e₁⟩ := hd
    cases t with
    | nil =>
      cases o₁ <;> trivial
    | cons hd₂ t' =>
      obtain ⟨o₂, e₂⟩ := hd₂
      have iht := ih hs.2
      have hhead : cmpOptExp (o₂.map tidy) e₂ (o₁.map tidy) e₁ = cmpOptExp o₂ e₂ o₁ e₁ := by
        cases o₂ with
        | none =>
          cases o₁ <;> rfl
        | some a₂ =>
          cases o₁ with
          | none => rfl
          | some a₁ =>
            simp only [cmpOptExp, cmpHead, Option.map]
            rw [L1.congr_left (tidy_eq L1 a₂), L1.congr_right (tidy_eq L1 a₁)]
      cases o₁ <;> cases o₂ <;> simp only [tidySum, Option.map] at hhead iht ⊢
      · exact ⟨hs.1, iht⟩
      · exact ⟨by simpa [hhead] using hs.1, iht⟩
      · exact ⟨by simpa [hhead] using hs.1, iht⟩
      · exact ⟨by simpa [hhead] using hs.1, iht⟩

theorem leading_hsorted {s : Cnf} (hs : HereditarilySortedSum s) :
    HereditarilySorted (leading s) := by
  cases s with
  | nil => trivial
  | cons hd t =>
    obtain ⟨o, f⟩ := hd
    cases o with
    | none => trivial
    | some a => exact hs.1

theorem tidy_pair_hsorted (L1 : CmpPreorder) (k : ℕ) :
    (∀ u : Expr, u.wt < k → HereditarilySorted u → HereditarilySorted (tidy u)) ∧
    (∀ s : Cnf, cnfWt s < k → HereditarilySortedSum s → HereditarilySortedSum (tidySum s)) := by
  induction k with
  | zero =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨ihE, ihS⟩ := ih
    constructor
    · intro u hu hsort
      cases u with
      | seed => trivial
      | move i a b s =>
        simp only [Expr.wt] at hu
        obtain ⟨ha, hb, hcs, hs⟩ := hsort
        have ha' := ihE a (by omega) ha
        have hb' := ihE b (by omega) hb
        have hs' := ihS s (by omega) hs
        have hcs' := tidySum_chainSorted L1 hcs
        simp only [tidy, collapse]
        split
        · exact hb'
        · split
          · exact leading_hsorted hs'
          · exact ⟨ha', hb', hcs', hs'⟩
    · intro s hs hsort
      cases s with
      | nil => trivial
      | cons hd t =>
        obtain ⟨o, f⟩ := hd
        cases o with
        | none =>
          simp only [cnfWt] at hs
          exact ihS t (by omega) hsort
        | some a =>
          simp only [cnfWt] at hs
          exact ⟨ihE a (by omega) hsort.1, ihS t (by omega) hsort.2⟩

/-- `tidy` preserves hereditary sortedness. -/
theorem tidy_hsorted (L1 : CmpPreorder) {u : Expr} (h : HereditarilySorted u) :
    HereditarilySorted (tidy u) :=
  (tidy_pair_hsorted L1 (u.wt + 1)).1 u (Nat.lt_succ_self _) h

/-! ## Section 9: Assembly of `L2`, `Compatible`, and `wo_of_tape_wqo` (rank-free) -/

/-- The `(8b)` print-then-compile hypothesis: realizing a printable, hereditarily sorted
expression at stage 0 and compiling it back preserves comparator equivalence. -/
def RealizeRoundtrip : Prop :=
  ∀ e : Expr, Printable 0 e → HereditarilySorted e → cmpExpr ((realize 0 e).toExpr 0) e = .eq

/-- Convenience constructor: exact syntactic roundtrip `(realize 0 e).toExpr 0 = e` implies
`RealizeRoundtrip`. -/
theorem realizeRoundtrip_of_eq (L1 : CmpPreorder)
    (h : ∀ e : Expr, Printable 0 e → HereditarilySorted e → (realize 0 e).toExpr 0 = e) :
    RealizeRoundtrip := by
  intro e hp hs
  rw [h e hp hs]
  exact L1.refl e

/-- Canonicalization preserves comparator equivalence on legal `Mixed` sources (rank-free). -/
theorem canonical_cmp_eq (L1 : CmpPreorder) (h8b : RealizeRoundtrip)
    {p : Mixed} (hp : p.legal) :
    cmpExpr ((canonical p).toExpr 0) (p.toExpr 0) = .eq := by
  unfold canonical
  have h1 : cmpExpr ((realize 0 (form p)).toExpr 0) (form p) = .eq :=
    h8b (form p) (form_printable hp) (tidy_hsorted L1 (toExpr_hsorted L1 p 0))
  have h2 : cmpExpr (form p) (p.toExpr 0) = .eq := tidy_eq L1 (p.toExpr 0)
  exact L1.eq_trans h1 h2

/-- **Rank-free `L1` (`before_trans`)**: transitivity of `before` on `QiCode`. -/
theorem before_trans_rankfree (L1 : CmpPreorder) (u v w : QiCode)
    (h1 : before u v) (h2 : before v w) : before u w :=
  L1.lt_trans h1 h2

/-- **Rank-free `L2` (`covers_clash`)**: `Covers u.val v.val → ¬ before v u`,
proved completely without ordinal ranks (`K`, `Jumps`, `Expr.val`, `Mixed.rank`,
`Parse.covers_mono`, `qiWellOrder`), parameterized on `L1 : CmpPreorder` and `(8b)`. -/
theorem covers_clash_rankfree (L1 : CmpPreorder) (h8b : RealizeRoundtrip)
    (u v : QiCode) (h : Covers u.val v.val) : ¬ before v u := by
  intro hlt
  have huR : Recognized u.val := code_recognized u
  have hvR : Recognized v.val := code_recognized v
  have hpL : (Parse.source (epsStep 5) u.val).legal := source_legal huR
  have hqL : (Parse.source (epsStep 5) v.val).legal := source_legal hvR
  have hcov : Mixed.Cover (Parse.source (epsStep 5) u.val) (Parse.source (epsStep 5) v.val) :=
    (cover_iff_covers huR hvR).mpr h
  have hle : cmpExpr ((Parse.source (epsStep 5) u.val).toExpr 0)
      ((Parse.source (epsStep 5) v.val).toExpr 0) ≠ .gt :=
    cover_mono_rankfree L1 hcov 0
  have hcu : cmpExpr ((unpack u).toExpr 0) ((Parse.source (epsStep 5) u.val).toExpr 0) = .eq :=
    canonical_cmp_eq L1 h8b hpL
  have hcv : cmpExpr ((unpack v).toExpr 0) ((Parse.source (epsStep 5) v.val).toExpr 0) = .eq :=
    canonical_cmp_eq L1 h8b hqL
  have hvu : cmpExpr ((Parse.source (epsStep 5) v.val).toExpr 0)
      ((Parse.source (epsStep 5) u.val).toExpr 0) = .lt := by
    have hcv' : cmpExpr ((Parse.source (epsStep 5) v.val).toExpr 0) ((unpack v).toExpr 0) ≠ .gt := by
      rw [L1.eq_symm hcv]; simp
    have hcu' : cmpExpr ((unpack u).toExpr 0) ((Parse.source (epsStep 5) u.val).toExpr 0) ≠ .gt := by
      rw [hcu]; simp
    have hstep1 : cmpExpr ((Parse.source (epsStep 5) v.val).toExpr 0) ((unpack u).toExpr 0) = .lt :=
      L1.lt_of_le_of_lt hcv' hlt
    exact L1.lt_of_lt_of_le hstep1 hcu'
  have hgt : cmpExpr ((Parse.source (epsStep 5) u.val).toExpr 0)
      ((Parse.source (epsStep 5) v.val).toExpr 0) = .gt := by
    rw [L1.skew, hvu]; rfl
  exact hle hgt

/-- **Rank-free `Compatible`** packaging `L1` and `L2`. -/
theorem compatible_rankfree (L1 : CmpPreorder) (h8b : RealizeRoundtrip) :
    Compatible (before : QiCode → QiCode → Prop) (fun u v => Covers u.val v.val) :=
  ⟨before_trans_rankfree L1, covers_clash_rankfree L1 h8b⟩

/-- **Rank-free forward reduction**: WQO of recognized tapes implies no descending sequence
of canonical codes (`QiCode`), via `RoadFiniteProof.Reduce.wo_of_wqo`. -/
theorem wo_of_tape_wqo_rankfree (L1 : CmpPreorder) (h8b : RealizeRoundtrip)
    (S : Set (ℕ → Pat))
    (w : ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n + 1)) (a n) := by
  rintro ⟨a, haS, hdesc⟩
  obtain ⟨i, j, hij, hcov⟩ := w _ haS (fun n => code_recognized (a n))
  exact bad_of_descending (compatible_rankfree L1 h8b) a hdesc i j hij hcov

#print axioms cmpFuel_indep
#print axioms CmpPreorder.cmpExpr_move_mono
#print axioms cnfAdd_sorted
#print axioms cnfAdd_mono
#print axioms cnfMulPow_mono
#print axioms scriptToCnf_mono_kids
#print axioms exponent_below_rankfree
#print axioms stage_step_rankfree
#print axioms shape_correspondence
#print axioms emb_valN_mono
#print axioms cover_mono_rankfree
#print axioms tidy_eq
#print axioms toExpr_hsorted
#print axioms tidy_hsorted
#print axioms canonical_cmp_eq
#print axioms covers_clash_rankfree
#print axioms compatible_rankfree
#print axioms wo_of_tape_wqo_rankfree

end LogicUnity.CrossRepo.GeminiFiniteProofL2
