import LogicUnity.CrossRepo.PointerCoverNormalOrder

/-!
# FINITE PROOF (L1): Rank-free syntactic total preorder of `cmpExpr` / `cmpCnf` and transitivity of `before`

Formalizes the paper argument of `lanes/main/agents-2026-12-22/finite-proof-comparator/NOTE.md` §5
directly on the repository's actual `Expr`, `Cnf`, `cmpExprFuel`, `cmpCnfExprFuel`, `cmpCnfFuel`,
`cmpExpr`, `Mixed.cmp`, and `Normal.before` — without using `Expr.val`, `cnfVal`, `Mixed.rank`,
`HasRankRaw`, `Jumps`, `epsilon_jump`, `cmpExpr_spec`, or `cmpFuel_correct`.

Contents:
1. (E0) Fuel independence and unfuelled recursion equations for `cmpExpr`, `cmpCnfExpr`, `cmpCnf`.
2. (E1, E2) Skew-symmetry and reflexivity of `cmpExpr` and `cmpCnf`; exact embedding into `cmpCnf`.
3. (A) The Scan Lemma (`scan1_gt_imp_cmp_gt`, `scan1_eq_imp_cmp_ne_lt`) and subterm bounds (`parts`).
4. (T) Full transitivity of `cmpExpr` and `cmpCnf` (all raw expressions and sums, no normal-form hypothesis)
   plus mixed-chain transitivity.
5. (Mono) Raw monotonicity and congruence of `Expr.move`.
6. (L1) Irreflexivity, asymmetry, and transitivity of `Normal.before` on `Code B` for every base `B`.
-/

namespace LogicUnity.CrossRepo.GeminiFiniteProofL1

open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

/-! ## 0. Ordering, `NONote`, and weight helpers -/

private theorem swap_eq_lt_iff (r : Ordering) : r.swap = .lt ↔ r = .gt := by
  cases r <;> decide

private theorem swap_eq_gt_iff (r : Ordering) : r.swap = .gt ↔ r = .lt := by
  cases r <;> decide

private theorem swap_eq_eq_iff (r : Ordering) : r.swap = .eq ↔ r = .eq := by
  cases r <;> decide

private theorem swap_ne_gt_iff (r : Ordering) : r.swap ≠ .gt ↔ r ≠ .lt := by
  cases r <;> decide

private theorem swap_ne_lt_iff (r : Ordering) : r.swap ≠ .lt ↔ r ≠ .gt := by
  cases r <;> decide

theorem cmpNONote_refl (a : NONote) : cmpNONote a a = .eq := by
  simp [cmpNONote]

theorem cmpNONote_swap (a b : NONote) : cmpNONote a b = (cmpNONote b a).swap := by
  unfold cmpNONote
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

theorem cmpNONote_lt_iff (a b : NONote) : cmpNONote a b = .lt ↔ a < b := by
  unfold cmpNONote
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpNONote_gt_iff (a b : NONote) : cmpNONote a b = .gt ↔ b < a := by
  unfold cmpNONote
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpNONote_eq_iff (a b : NONote) : cmpNONote a b = .eq ↔ a = b := by
  unfold cmpNONote
  by_cases h1 : a < b
  · simp [h1, ne_of_lt h1]
  · by_cases h2 : b < a
    · simp [h1, h2, ne_of_gt h2]
    · have heq : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp [heq]

theorem nonote_zero_le (a : NONote) : (0 : NONote) ≤ a := by
  change (0 : Ordinal) ≤ a.repr
  exact zero_le

theorem nonote_eq_zero_of_not_pos' {a : NONote} (h : ¬ (0 : NONote) < a) : a = 0 :=
  le_antisymm (not_lt.mp h) (nonote_zero_le a)

theorem expr_wt_pos : ∀ u : Expr, 1 ≤ u.wt
  | .seed => le_rfl
  | .move _ _ _ _ => by simp [Expr.wt]; omega

private theorem move_wt (n : ℕ) (p q : Expr) (c : Cnf) :
    (Expr.move n p q c).wt = 1 + p.wt + q.wt + cnfWt c := rfl

private theorem p_wt_lt (n : ℕ) (p q : Expr) (c : Cnf) :
    p.wt < (Expr.move n p q c).wt := by
  have := expr_wt_pos q
  rw [move_wt]; omega

private theorem q_wt_lt (n : ℕ) (p q : Expr) (c : Cnf) :
    q.wt < (Expr.move n p q c).wt := by
  have := expr_wt_pos p
  rw [move_wt]; omega

private theorem c_wt_lt (n : ℕ) (p q : Expr) (c : Cnf) :
    cnfWt c < (Expr.move n p q c).wt := by
  have := expr_wt_pos p
  have := expr_wt_pos q
  rw [move_wt]; omega

private theorem head_wt_lt (a : Expr) (e : NONote) (rest : Cnf) :
    a.wt < cnfWt ((some a, e) :: rest) := by
  simp [cnfWt]; omega

private theorem tail_wt_lt (o : Option Expr) (e : NONote) (rest : Cnf) :
    cnfWt rest < cnfWt ((o, e) :: rest) := by
  cases o with
  | none => simp [cnfWt]
  | some _ => simp [cnfWt]


/-! ## 1. (E0) Fuel independence and unfuelled unfolding equations -/

theorem fuel_indep : ∀ k₁ k₂ : ℕ,
    (∀ u v : Expr, u.wt + v.wt < k₁ → u.wt + v.wt < k₂ →
      cmpExprFuel k₁ u v = cmpExprFuel k₂ u v) ∧
    (∀ c : Cnf, ∀ v : Expr, cnfWt c + v.wt < k₁ → cnfWt c + v.wt < k₂ →
      cmpCnfExprFuel k₁ c v = cmpCnfExprFuel k₂ c v) ∧
    (∀ c₁ c₂ : Cnf, cnfWt c₁ + cnfWt c₂ < k₁ → cnfWt c₁ + cnfWt c₂ < k₂ →
      cmpCnfFuel k₁ c₁ c₂ = cmpCnfFuel k₂ c₁ c₂)
  | 0, _ => ⟨fun _ _ h => by omega, fun _ _ h => by omega, fun _ _ h => by omega⟩
  | _ + 1, 0 => ⟨fun _ _ _ h => by omega, fun _ _ _ h => by omega, fun _ _ _ h => by omega⟩
  | k₁ + 1, k₂ + 1 => by
    obtain ⟨ihE, ihCE, ihC⟩ := fuel_indep k₁ k₂
    refine ⟨?_, ?_, ?_⟩
    · intro u v h1 h2
      cases u with
      | seed =>
        cases v <;> rfl
      | move n₁ p₁ q₁ c₁ =>
        cases v with
        | seed => rfl
        | move n₂ p₂ q₂ c₂ =>
          have hp₁ : p₁.wt < (Expr.move n₁ p₁ q₁ c₁).wt := p_wt_lt n₁ p₁ q₁ c₁
          have hq₁ : q₁.wt < (Expr.move n₁ p₁ q₁ c₁).wt := q_wt_lt n₁ p₁ q₁ c₁
          have hc₁ : cnfWt c₁ < (Expr.move n₁ p₁ q₁ c₁).wt := c_wt_lt n₁ p₁ q₁ c₁
          have hp₂ : p₂.wt < (Expr.move n₂ p₂ q₂ c₂).wt := p_wt_lt n₂ p₂ q₂ c₂
          have hq₂ : q₂.wt < (Expr.move n₂ p₂ q₂ c₂).wt := q_wt_lt n₂ p₂ q₂ c₂
          have hc₂ : cnfWt c₂ < (Expr.move n₂ p₂ q₂ c₂).wt := c_wt_lt n₂ p₂ q₂ c₂
          simp only [cmpExprFuel]
          rw [ihE p₁ (.move n₂ p₂ q₂ c₂) (by omega) (by omega),
              ihE q₁ (.move n₂ p₂ q₂ c₂) (by omega) (by omega),
              ihCE c₁ (.move n₂ p₂ q₂ c₂) (by omega) (by omega),
              ihE p₂ (.move n₁ p₁ q₁ c₁) (by omega) (by omega),
              ihE q₂ (.move n₁ p₁ q₁ c₁) (by omega) (by omega),
              ihCE c₂ (.move n₁ p₁ q₁ c₁) (by omega) (by omega),
              ihE p₁ p₂ (by omega) (by omega),
              ihE q₁ q₂ (by omega) (by omega),
              ihC c₁ c₂ (by omega) (by omega)]
    · intro c v h1 h2
      cases c with
      | nil => rfl
      | cons hd rest =>
        rcases hd with ⟨o, e⟩
        cases o with
        | none => rfl
        | some a =>
          have ha : a.wt < cnfWt ((some a, e) :: rest) := head_wt_lt a e rest
          simp only [cmpCnfExprFuel]
          rw [ihE a v (by omega) (by omega)]
    · intro c₁ c₂ h1 h2
      cases c₁ with
      | nil => cases c₂ <;> rfl
      | cons hd₁ t₁ =>
        cases c₂ with
        | nil => rfl
        | cons hd₂ t₂ =>
          rcases hd₁ with ⟨o₁, e₁⟩
          rcases hd₂ with ⟨o₂, e₂⟩
          have ht₁ : cnfWt t₁ < cnfWt ((o₁, e₁) :: t₁) := tail_wt_lt o₁ e₁ t₁
          have ht₂ : cnfWt t₂ < cnfWt ((o₂, e₂) :: t₂) := tail_wt_lt o₂ e₂ t₂
          simp only [cmpCnfFuel]
          rw [ihC t₁ t₂ (by omega) (by omega)]
          cases o₁ with
          | none => cases o₂ <;> rfl
          | some a₁ =>
            cases o₂ with
            | none => rfl
            | some a₂ =>
              have ha₁ : a₁.wt < cnfWt ((some a₁, e₁) :: t₁) := head_wt_lt a₁ e₁ t₁
              have ha₂ : a₂.wt < cnfWt ((some a₂, e₂) :: t₂) := head_wt_lt a₂ e₂ t₂
              simp only [cmpHead]
              rw [ihE a₁ a₂ (by omega) (by omega)]

/-- Unfuelled CNF-vs-expression comparator. -/
def cmpCnfExpr (c : Cnf) (v : Expr) : Ordering :=
  cmpCnfExprFuel (cnfWt c + v.wt + 1) c v

/-- Unfuelled CNF-vs-CNF comparator. -/
def cmpCnf (c₁ c₂ : Cnf) : Ordering :=
  cmpCnfFuel (cnfWt c₁ + cnfWt c₂ + 1) c₁ c₂

theorem cmpExprFuel_eq {k : ℕ} {u v : Expr} (h : u.wt + v.wt < k) :
    cmpExprFuel k u v = cmpExpr u v :=
  (fuel_indep k (u.wt + v.wt + 1)).1 u v h (by omega)

theorem cmpCnfExprFuel_eq {k : ℕ} {c : Cnf} {v : Expr} (h : cnfWt c + v.wt < k) :
    cmpCnfExprFuel k c v = cmpCnfExpr c v :=
  (fuel_indep k (cnfWt c + v.wt + 1)).2.1 c v h (by omega)

theorem cmpCnfFuel_eq {k : ℕ} {c₁ c₂ : Cnf} (h : cnfWt c₁ + cnfWt c₂ < k) :
    cmpCnfFuel k c₁ c₂ = cmpCnf c₁ c₂ :=
  (fuel_indep k (cnfWt c₁ + cnfWt c₂ + 1)).2.2 c₁ c₂ h (by omega)

theorem cmpExpr_seed_seed : cmpExpr .seed .seed = .eq := rfl

theorem cmpExpr_seed_move (n : ℕ) (p q : Expr) (c : Cnf) :
    cmpExpr .seed (.move n p q c) = .lt := rfl

theorem cmpExpr_move_seed (n : ℕ) (p q : Expr) (c : Cnf) :
    cmpExpr (.move n p q c) .seed = .gt := rfl

theorem cmpExpr_move_move (n₁ : ℕ) (p₁ q₁ : Expr) (c₁ : Cnf)
    (n₂ : ℕ) (p₂ q₂ : Expr) (c₂ : Cnf) :
    cmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) =
      let u := Expr.move n₁ p₁ q₁ c₁
      let v := Expr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then
        match cmpExpr p₁ v with
        | .lt =>
          match cmpExpr q₁ v with
          | .gt => .gt
          | .eq => cnfIsNilOrd c₁
          | .lt => cmpCnfExpr c₁ v
        | .eq => .gt
        | .gt => .gt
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
  have hp₁ := p_wt_lt n₁ p₁ q₁ c₁
  have hq₁ := q_wt_lt n₁ p₁ q₁ c₁
  have hc₁ := c_wt_lt n₁ p₁ q₁ c₁
  have hp₂ := p_wt_lt n₂ p₂ q₂ c₂
  have hq₂ := q_wt_lt n₂ p₂ q₂ c₂
  have hc₂ := c_wt_lt n₂ p₂ q₂ c₂
  conv_lhs => unfold cmpExpr
  simp only [cmpExprFuel]
  rw [cmpExprFuel_eq (by omega), cmpExprFuel_eq (by omega), cmpCnfExprFuel_eq (by omega),
      cmpExprFuel_eq (by omega), cmpExprFuel_eq (by omega), cmpCnfExprFuel_eq (by omega),
      cmpExprFuel_eq (by omega), cmpExprFuel_eq (by omega), cmpCnfFuel_eq (by omega)]
  rfl

theorem cmpCnfExpr_nil (v : Expr) : cmpCnfExpr [] v = .lt := rfl

theorem cmpCnfExpr_none (e : NONote) (rest : Cnf) (v : Expr) :
    cmpCnfExpr ((none, e) :: rest) v = .lt := rfl

theorem cmpCnfExpr_some (a : Expr) (e : NONote) (rest : Cnf) (v : Expr) :
    cmpCnfExpr ((some a, e) :: rest) v =
      match cmpExpr a v with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
        if (0 : NONote) < e then .gt
        else match rest with | [] => .eq | _ :: _ => .gt := by
  have ha := head_wt_lt a e rest
  conv_lhs => unfold cmpCnfExpr
  simp only [cmpCnfExprFuel]
  rw [cmpExprFuel_eq (by omega)]
  rfl

theorem cmpCnf_nil_nil : cmpCnf [] [] = .eq := rfl

theorem cmpCnf_nil_cons (hd : Option Expr × NONote) (t : Cnf) :
    cmpCnf [] (hd :: t) = .lt := rfl

theorem cmpCnf_cons_nil (hd : Option Expr × NONote) (t : Cnf) :
    cmpCnf (hd :: t) [] = .gt := rfl

theorem cmpCnf_cons_cons (o₁ : Option Expr) (e₁ : NONote) (t₁ : Cnf)
    (o₂ : Option Expr) (e₂ : NONote) (t₂ : Cnf) :
    cmpCnf ((o₁, e₁) :: t₁) ((o₂, e₂) :: t₂) =
      match cmpHead cmpExpr o₁ e₁ o₂ e₂ with
      | .eq => cmpCnf t₁ t₂
      | r => r := by
  have ht₁ := tail_wt_lt o₁ e₁ t₁
  have ht₂ := tail_wt_lt o₂ e₂ t₂
  conv_lhs => unfold cmpCnf
  simp only [cmpCnfFuel]
  rw [cmpCnfFuel_eq (by omega)]
  cases o₁ with
  | none => cases o₂ <;> rfl
  | some a₁ =>
    cases o₂ with
    | none => rfl
    | some a₂ =>
      have ha₁ := head_wt_lt a₁ e₁ t₁
      have ha₂ := head_wt_lt a₂ e₂ t₂
      simp only [cmpHead]
      rw [cmpExprFuel_eq (by omega)]
      rfl

/-! ## 2. (E1, E2) Skew-symmetry, reflexivity, and `cmpCnf` embeddings -/

private theorem swap_aux : ∀ m : ℕ,
    (∀ u v : Expr, u.wt + v.wt ≤ m → cmpExpr u v = (cmpExpr v u).swap) ∧
    (∀ c₁ c₂ : Cnf, cnfWt c₁ + cnfWt c₂ ≤ m → cmpCnf c₁ c₂ = (cmpCnf c₂ c₁).swap) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    refine ⟨?_, ?_⟩
    · intro u v hm
      cases u with
      | seed => cases v <;> rfl
      | move n₁ p₁ q₁ c₁ =>
        cases v with
        | seed => rfl
        | move n₂ p₂ q₂ c₂ =>
          have hp₁ := p_wt_lt n₁ p₁ q₁ c₁
          have hq₁ := q_wt_lt n₁ p₁ q₁ c₁
          have hc₁ := c_wt_lt n₁ p₁ q₁ c₁
          have hp₂ := p_wt_lt n₂ p₂ q₂ c₂
          have hq₂ := q_wt_lt n₂ p₂ q₂ c₂
          have hc₂ := c_wt_lt n₂ p₂ q₂ c₂
          rw [cmpExpr_move_move, cmpExpr_move_move]
          by_cases h12 : n₁ < n₂
          · have h21 : ¬ n₂ < n₁ := by omega
            simp only [h12, h21, ↓reduceIte, Ordering.swap_swap]
          · by_cases h21 : n₂ < n₁
            · simp only [h12, h21, ↓reduceIte]
            · simp only [h12, h21, ↓reduceIte]
              have ihp : cmpExpr p₁ p₂ = (cmpExpr p₂ p₁).swap :=
                (ih (p₁.wt + p₂.wt) (by omega)).1 p₁ p₂ le_rfl
              have ihq : cmpExpr q₁ q₂ = (cmpExpr q₂ q₁).swap :=
                (ih (q₁.wt + q₂.wt) (by omega)).1 q₁ q₂ le_rfl
              have ihc : cmpCnf c₁ c₂ = (cmpCnf c₂ c₁).swap :=
                (ih (cnfWt c₁ + cnfWt c₂) (by omega)).2 c₁ c₂ le_rfl
              rw [ihp]
              cases cmpExpr p₂ p₁ with
              | lt => rfl
              | gt => simp only [Ordering.swap_swap]; rfl
              | eq =>
                simp only [Ordering.swap]
                rw [ihq]
                cases cmpExpr q₂ q₁ with
                | lt => rfl
                | gt => cases cmpCnfExpr c₁ (.move n₂ p₂ q₂ c₂) <;> rfl
                | eq => exact ihc
    · intro c₁ c₂ hm
      cases c₁ with
      | nil => cases c₂ <;> rfl
      | cons hd₁ t₁ =>
        cases c₂ with
        | nil => rfl
        | cons hd₂ t₂ =>
          rcases hd₁ with ⟨o₁, e₁⟩
          rcases hd₂ with ⟨o₂, e₂⟩
          have ht₁ := tail_wt_lt o₁ e₁ t₁
          have ht₂ := tail_wt_lt o₂ e₂ t₂
          have iht : cmpCnf t₁ t₂ = (cmpCnf t₂ t₁).swap :=
            (ih (cnfWt t₁ + cnfWt t₂) (by omega)).2 t₁ t₂ le_rfl
          rw [cmpCnf_cons_cons, cmpCnf_cons_cons]
          have hhead : cmpHead cmpExpr o₁ e₁ o₂ e₂ = (cmpHead cmpExpr o₂ e₂ o₁ e₁).swap := by
            cases o₁ with
            | none =>
              cases o₂ with
              | none => exact cmpNONote_swap e₁ e₂
              | some _ => rfl
            | some a₁ =>
              cases o₂ with
              | none => rfl
              | some a₂ =>
                have ha₁ := head_wt_lt a₁ e₁ t₁
                have ha₂ := head_wt_lt a₂ e₂ t₂
                have iha : cmpExpr a₁ a₂ = (cmpExpr a₂ a₁).swap :=
                  (ih (a₁.wt + a₂.wt) (by omega)).1 a₁ a₂ le_rfl
                simp only [cmpHead]
                rw [iha]
                cases cmpExpr a₂ a₁ with
                | lt => rfl
                | gt => rfl
                | eq => exact cmpNONote_swap e₁ e₂
          rw [hhead]
          cases cmpHead cmpExpr o₂ e₂ o₁ e₁ with
          | lt => rfl
          | gt => rfl
          | eq => exact iht

theorem cmpExpr_swap (u v : Expr) : cmpExpr u v = (cmpExpr v u).swap :=
  (swap_aux (u.wt + v.wt)).1 u v le_rfl

theorem cmpCnf_swap (c₁ c₂ : Cnf) : cmpCnf c₁ c₂ = (cmpCnf c₂ c₁).swap :=
  (swap_aux (cnfWt c₁ + cnfWt c₂)).2 c₁ c₂ le_rfl

private theorem eq_of_eq_swap {r : Ordering} (h : r = r.swap) : r = .eq := by
  cases r <;> simp_all [Ordering.swap]

theorem cmpExpr_refl (u : Expr) : cmpExpr u u = .eq :=
  eq_of_eq_swap (cmpExpr_swap u u)

theorem cmpCnf_refl (c : Cnf) : cmpCnf c c = .eq :=
  eq_of_eq_swap (cmpCnf_swap c c)

theorem cmpCnfExpr_eq_cmpCnf (c : Cnf) (v : Expr) :
    cmpCnfExpr c v = cmpCnf c [(some v, 0)] := by
  cases c with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨o, e⟩
    cases o with
    | none =>
      rw [cmpCnfExpr_none, cmpCnf_cons_cons]
      rfl
    | some a =>
      rw [cmpCnfExpr_some, cmpCnf_cons_cons]
      simp only [cmpHead]
      cases h : cmpExpr a v with
      | lt => rfl
      | gt => rfl
      | eq =>
        by_cases hpos : (0 : NONote) < e
        · have hgt : cmpNONote e 0 = .gt := (cmpNONote_gt_iff e 0).mpr hpos
          simp [hpos, hgt]
        · have he0 : e = 0 := nonote_eq_zero_of_not_pos' hpos
          subst he0
          simp only [hpos, ↓reduceIte, cmpNONote_refl]
          cases rest <;> rfl

theorem cmpExpr_eq_cmpCnf (u v : Expr) :
    cmpExpr u v = cmpCnf [(some u, 0)] [(some v, 0)] := by
  rw [cmpCnf_cons_cons]
  simp only [cmpHead]
  cases h : cmpExpr u v <;> simp [cmpNONote_refl, cmpCnf_nil_nil]


/-! ## 3. (A) The Scan Lemma and subterm bounds (`parts`) -/

/-- Level-3 scan of a move `move n p q c` against `x`. -/
def scan3 (c : Cnf) (x : Expr) : Ordering := cmpCnfExpr c x

/-- Level-2 scan of a move `move n p q c` against `x`. -/
def scan2 (q : Expr) (c : Cnf) (x : Expr) : Ordering :=
  match cmpExpr q x with
  | .gt => .gt
  | .eq => cnfIsNilOrd c
  | .lt => cmpCnfExpr c x

/-- Level-1 scan of a move `move n p q c` against `x`. -/
def scan1 (p q : Expr) (c : Cnf) (x : Expr) : Ordering :=
  match cmpExpr p x with
  | .lt => scan2 q c x
  | .eq => .gt
  | .gt => .gt

theorem cmpExpr_move_move_scan (n₁ : ℕ) (p₁ q₁ : Expr) (c₁ : Cnf)
    (n₂ : ℕ) (p₂ q₂ : Expr) (c₂ : Cnf) :
    cmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) =
      let u := Expr.move n₁ p₁ q₁ c₁
      let v := Expr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then scan1 p₁ q₁ c₁ v
      else if n₂ < n₁ then (scan1 p₂ q₂ c₂ u).swap
      else
        match cmpExpr p₁ p₂ with
        | .lt => scan2 q₁ c₁ v
        | .gt => (scan2 q₂ c₂ u).swap
        | .eq =>
          match cmpExpr q₁ q₂ with
          | .lt => scan3 c₁ v
          | .gt => (scan3 c₂ u).swap
          | .eq => cmpCnf c₁ c₂ := by
  rw [cmpExpr_move_move]; rfl

/-! Property (P): monotonicity between scan levels. -/

private theorem scan1_ne_gt_imp_p_lt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x ≠ .gt) : cmpExpr p x = .lt := by
  unfold scan1 at h
  cases hp : cmpExpr p x <;> simp [hp] at h ⊢

private theorem scan1_ne_gt_imp_scan2_ne_gt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x ≠ .gt) : scan2 q c x ≠ .gt := by
  have hp := scan1_ne_gt_imp_p_lt h
  unfold scan1 at h; rw [hp] at h; exact h

private theorem scan1_lt_imp_p_lt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .lt) : cmpExpr p x = .lt :=
  scan1_ne_gt_imp_p_lt (q := q) (c := c) (by simp [h])

private theorem scan1_eq_imp_p_lt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .eq) : cmpExpr p x = .lt :=
  scan1_ne_gt_imp_p_lt (q := q) (c := c) (by simp [h])

private theorem scan1_lt_imp_scan2_lt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .lt) : scan2 q c x = .lt := by
  have hp : cmpExpr p x = .lt := scan1_lt_imp_p_lt h
  unfold scan1 at h; rw [hp] at h; exact h

private theorem scan2_lt_imp_q_lt {q : Expr} {c : Cnf} {x : Expr}
    (h : scan2 q c x = .lt) : cmpExpr q x = .lt := by
  unfold scan2 at h
  cases hq : cmpExpr q x with
  | lt => rfl
  | gt => simp [hq] at h
  | eq =>
    simp only [hq] at h
    cases c <;> simp [cnfIsNilOrd] at h

private theorem scan2_lt_imp_scan3_lt {q : Expr} {c : Cnf} {x : Expr}
    (h : scan2 q c x = .lt) : scan3 c x = .lt := by
  have hq := scan2_lt_imp_q_lt h
  unfold scan2 at h; rw [hq] at h; exact h

private theorem scan2_ne_gt_imp_scan3_ne_gt {q : Expr} {c : Cnf} {x : Expr}
    (h : scan2 q c x ≠ .gt) : scan3 c x ≠ .gt := by
  unfold scan2 at h
  cases hq : cmpExpr q x with
  | gt => simp [hq] at h
  | lt => simp only [hq] at h; exact h
  | eq =>
    simp only [hq] at h
    cases c with
    | nil => simp [scan3, cmpCnfExpr_nil]
    | cons _ _ => simp [cnfIsNilOrd] at h

private theorem scan1_lt_imp_scan3_lt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .lt) : scan3 c x = .lt :=
  scan2_lt_imp_scan3_lt (scan1_lt_imp_scan2_lt h)

private theorem scan1_ne_gt_imp_scan3_ne_gt {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x ≠ .gt) : scan3 c x ≠ .gt :=
  scan2_ne_gt_imp_scan3_ne_gt (scan1_ne_gt_imp_scan2_ne_gt h)

/-! Witness extraction from `scan1`. -/

private theorem scan1_gt_witness {n : ℕ} {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .gt) :
    ∃ y : Expr, y.wt < (Expr.move n p q c).wt ∧
      ((cmpExpr x y = .lt ∧ ∀ z, cmpExpr z y = .lt → scan1 p q c z = .gt) ∨
       (cmpExpr x y ≠ .gt ∧ ∀ z, cmpExpr z y ≠ .gt → scan1 p q c z = .gt)) := by
  have hp_wt := p_wt_lt n p q c
  have hq_wt := q_wt_lt n p q c
  have hc_wt := c_wt_lt n p q c
  unfold scan1 at h
  cases hp : cmpExpr p x with
  | eq =>
    refine ⟨p, hp_wt, Or.inr ⟨?_, ?_⟩⟩
    · rw [cmpExpr_swap, hp]; decide
    · intro z hz
      have hzp : cmpExpr p z ≠ .lt := by
        rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
      unfold scan1
      cases hpz : cmpExpr p z <;> simp_all
  | gt =>
    refine ⟨p, hp_wt, Or.inr ⟨?_, ?_⟩⟩
    · rw [cmpExpr_swap, hp]; decide
    · intro z hz
      have hzp : cmpExpr p z ≠ .lt := by
        rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
      unfold scan1
      cases hpz : cmpExpr p z <;> simp_all
  | lt =>
    simp only [hp] at h
    unfold scan2 at h
    cases hq : cmpExpr q x with
    | gt =>
      refine ⟨q, hq_wt, Or.inl ⟨?_, ?_⟩⟩
      · rw [cmpExpr_swap, hq]; rfl
      · intro z hz
        have hqz : cmpExpr q z = .gt := by
          rw [cmpExpr_swap, hz]; rfl
        unfold scan1 scan2
        cases cmpExpr p z <;> simp [hqz]
    | eq =>
      simp only [hq] at h
      have hcne : c ≠ [] := by
        intro hc0; subst hc0; simp [cnfIsNilOrd] at h
      refine ⟨q, hq_wt, Or.inr ⟨?_, ?_⟩⟩
      · rw [cmpExpr_swap, hq]; decide
      · intro z hz
        have hqz : cmpExpr q z ≠ .lt := by
          rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
        unfold scan1 scan2
        cases cmpExpr p z with
        | eq => rfl
        | gt => rfl
        | lt =>
          cases hqz' : cmpExpr q z with
          | lt => exact absurd hqz' hqz
          | gt => rfl
          | eq =>
            cases c with
            | nil => exact absurd rfl hcne
            | cons _ _ => rfl
    | lt =>
      simp only [hq] at h
      cases c with
      | nil => simp [cmpCnfExpr_nil] at h
      | cons hd rest =>
        rcases hd with ⟨o, e⟩
        cases o with
        | none => simp [cmpCnfExpr_none] at h
        | some a =>
          have ha_wt : a.wt < (Expr.move n p q ((some a, e) :: rest)).wt :=
            lt_trans (head_wt_lt a e rest) hc_wt
          rw [cmpCnfExpr_some] at h
          cases ha : cmpExpr a x with
          | lt => simp [ha] at h
          | gt =>
            refine ⟨a, ha_wt, Or.inl ⟨?_, ?_⟩⟩
            · rw [cmpExpr_swap, ha]; rfl
            · intro z hz
              have haz : cmpExpr a z = .gt := by
                rw [cmpExpr_swap, hz]; rfl
              unfold scan1 scan2
              cases cmpExpr p z with
              | eq => rfl
              | gt => rfl
              | lt =>
                cases cmpExpr q z with
                | gt => rfl
                | eq => rfl
                | lt => rw [cmpCnfExpr_some, haz]
          | eq =>
            simp only [ha] at h
            refine ⟨a, ha_wt, Or.inr ⟨?_, ?_⟩⟩
            · rw [cmpExpr_swap, ha]; decide
            · intro z hz
              have haz : cmpExpr a z ≠ .lt := by
                rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
              unfold scan1 scan2
              cases cmpExpr p z with
              | eq => rfl
              | gt => rfl
              | lt =>
                cases cmpExpr q z with
                | gt => rfl
                | eq => rfl
                | lt =>
                  rw [cmpCnfExpr_some]
                  cases haz' : cmpExpr a z with
                  | lt => exact absurd haz' haz
                  | gt => rfl
                  | eq => exact h

private theorem scan1_eq_witness {n : ℕ} {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x = .eq) :
    ∃ y : Expr, y.wt < (Expr.move n p q c).wt ∧
      cmpExpr x y = .eq ∧
      (∀ z, cmpExpr z y = .lt → scan1 p q c z = .gt) ∧
      (∀ z, cmpExpr z y = .eq → scan1 p q c z ≠ .lt) := by
  have hq_wt := q_wt_lt n p q c
  have hc_wt := c_wt_lt n p q c
  have hp : cmpExpr p x = .lt := scan1_eq_imp_p_lt h
  unfold scan1 at h; rw [hp] at h
  unfold scan2 at h
  cases hq : cmpExpr q x with
  | gt => simp [hq] at h
  | eq =>
    simp only [hq] at h
    have hc0 : c = [] := by
      cases c with
      | nil => rfl
      | cons _ _ => simp [cnfIsNilOrd] at h
    subst hc0
    refine ⟨q, hq_wt, ?_, ?_, ?_⟩
    · rw [cmpExpr_swap, hq]; rfl
    · intro z hz
      have hqz : cmpExpr q z = .gt := by rw [cmpExpr_swap, hz]; rfl
      unfold scan1 scan2
      cases cmpExpr p z <;> simp [hqz]
    · intro z hz
      have hqz : cmpExpr q z = .eq := by rw [cmpExpr_swap, hz]; rfl
      unfold scan1 scan2
      cases cmpExpr p z <;> simp [hqz, cnfIsNilOrd]
  | lt =>
    simp only [hq] at h
    cases c with
    | nil => simp [cmpCnfExpr_nil] at h
    | cons hd rest =>
      rcases hd with ⟨o, e⟩
      cases o with
      | none => simp [cmpCnfExpr_none] at h
      | some a =>
        have ha_wt : a.wt < (Expr.move n p q ((some a, e) :: rest)).wt :=
          lt_trans (head_wt_lt a e rest) hc_wt
        rw [cmpCnfExpr_some] at h
        cases ha : cmpExpr a x with
        | lt => simp [ha] at h
        | gt => simp [ha] at h
        | eq =>
          simp only [ha] at h
          have he0 : ¬ (0 : NONote) < e := by
            intro hpos; simp [hpos] at h
          have hrest : rest = [] := by
            simp only [he0, ↓reduceIte] at h
            cases rest with
            | nil => rfl
            | cons _ _ => simp at h
          subst hrest
          refine ⟨a, ha_wt, ?_, ?_, ?_⟩
          · rw [cmpExpr_swap, ha]; rfl
          · intro z hz
            have haz : cmpExpr a z = .gt := by rw [cmpExpr_swap, hz]; rfl
            unfold scan1 scan2
            cases cmpExpr p z with
            | eq => rfl
            | gt => rfl
            | lt =>
              cases cmpExpr q z with
              | gt => rfl
              | eq => rfl
              | lt => rw [cmpCnfExpr_some, haz]
          · intro z hz
            have haz : cmpExpr a z = .eq := by rw [cmpExpr_swap, hz]; rfl
            unfold scan1 scan2
            cases cmpExpr p z with
            | eq => simp
            | gt => simp
            | lt =>
              cases cmpExpr q z with
              | gt => simp
              | eq => simp [cnfIsNilOrd]
              | lt => rw [cmpCnfExpr_some, haz]; simp [he0]

/-- Main induction for the Scan Lemma (A). Uses only (E0) and (E1) — no transitivity. -/
private theorem scan_aux : ∀ m : ℕ,
    ∀ n p q c x, (Expr.move n p q c).wt + x.wt ≤ m →
      (scan1 p q c x = .gt → cmpExpr (.move n p q c) x = .gt) ∧
      (scan1 p q c x = .eq → cmpExpr (.move n p q c) x ≠ .lt) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n p q c x hm
    have ih_gt : ∀ n₁ p₁ q₁ c₁ x₁, (Expr.move n₁ p₁ q₁ c₁).wt + x₁.wt < m →
        scan1 p₁ q₁ c₁ x₁ = .gt → cmpExpr (.move n₁ p₁ q₁ c₁) x₁ = .gt :=
      fun n₁ p₁ q₁ c₁ x₁ hlt => (ih _ hlt n₁ p₁ q₁ c₁ x₁ le_rfl).1
    have ih_eq : ∀ n₁ p₁ q₁ c₁ x₁, (Expr.move n₁ p₁ q₁ c₁).wt + x₁.wt < m →
        scan1 p₁ q₁ c₁ x₁ = .eq → cmpExpr (.move n₁ p₁ q₁ c₁) x₁ ≠ .lt :=
      fun n₁ p₁ q₁ c₁ x₁ hlt => (ih _ hlt n₁ p₁ q₁ c₁ x₁ le_rfl).2
    have ih_bwd_ne_gt : ∀ n₁ p₁ q₁ c₁ x₁, (Expr.move n₁ p₁ q₁ c₁).wt + x₁.wt < m →
        cmpExpr (.move n₁ p₁ q₁ c₁) x₁ ≠ .gt → scan1 p₁ q₁ c₁ x₁ ≠ .gt := by
      intro n₁ p₁ q₁ c₁ x₁ hlt hcmp hscan
      exact hcmp (ih_gt n₁ p₁ q₁ c₁ x₁ hlt hscan)
    have ih_bwd_lt : ∀ n₁ p₁ q₁ c₁ x₁, (Expr.move n₁ p₁ q₁ c₁).wt + x₁.wt < m →
        cmpExpr (.move n₁ p₁ q₁ c₁) x₁ = .lt → scan1 p₁ q₁ c₁ x₁ = .lt := by
      intro n₁ p₁ q₁ c₁ x₁ hlt hcmp
      cases hs : scan1 p₁ q₁ c₁ x₁ with
      | lt => rfl
      | gt => exact absurd (ih_gt n₁ p₁ q₁ c₁ x₁ hlt hs) (by simp [hcmp])
      | eq => exact absurd hcmp (ih_eq n₁ p₁ q₁ c₁ x₁ hlt hs)
    cases x with
    | seed =>
      exact ⟨fun _ => cmpExpr_move_seed n p q c,
             fun _ => by rw [cmpExpr_move_seed]; decide⟩
    | move n' p' q' c' =>
      have hp_wt : p.wt < (Expr.move n p q c).wt := p_wt_lt n p q c
      have hq_wt : q.wt < (Expr.move n p q c).wt := q_wt_lt n p q c
      have hc_wt : cnfWt c < (Expr.move n p q c).wt := c_wt_lt n p q c
      have hp'_wt : p'.wt < (Expr.move n' p' q' c').wt := p_wt_lt n' p' q' c'
      have hq'_wt : q'.wt < (Expr.move n' p' q' c').wt := q_wt_lt n' p' q' c'
      have hc'_wt : cnfWt c' < (Expr.move n' p' q' c').wt := c_wt_lt n' p' q' c'
      have hD1 : scan1 p q c (Expr.move n' p' q' c') = .gt → scan1 p' q' c' (Expr.move n p q c) = .lt := by
        intro hs
        obtain ⟨y, hy_wt, hy⟩ := scan1_gt_witness (n := n) hs
        rcases hy with ⟨hxy_lt, hpush⟩ | ⟨hxy_ne_gt, hpush⟩
        · have hsc : scan1 p' q' c' y = .lt := ih_bwd_lt n' p' q' c' y (by omega) hxy_lt
          have hp'y : cmpExpr p' y = .lt := scan1_lt_imp_p_lt hsc
          have hq'y : cmpExpr q' y = .lt := scan2_lt_imp_q_lt (scan1_lt_imp_scan2_lt hsc)
          have hc'y : cmpCnfExpr c' y = .lt := scan1_lt_imp_scan3_lt hsc
          have hp'u : cmpExpr p' (Expr.move n p q c) = .lt := by
            rw [cmpExpr_swap, ih_gt n p q c p' (by omega) (hpush p' hp'y)]; rfl
          have hq'u : cmpExpr q' (Expr.move n p q c) = .lt := by
            rw [cmpExpr_swap, ih_gt n p q c q' (by omega) (hpush q' hq'y)]; rfl
          have hc'u : cmpCnfExpr c' (Expr.move n p q c) = .lt := by
            cases c' with
            | nil => rfl
            | cons hd' rest' =>
              rcases hd' with ⟨o', e'⟩
              cases o' with
              | none => rfl
              | some a' =>
                have ha'_wt : a'.wt < (Expr.move n' p' q' ((some a', e') :: rest')).wt := lt_trans (head_wt_lt a' e' rest') hc'_wt
                rw [cmpCnfExpr_some] at hc'y ⊢
                have ha'y : cmpExpr a' y = .lt := by
                  cases h : cmpExpr a' y with
                  | lt => rfl
                  | gt => simp [h] at hc'y
                  | eq =>
                    simp only [h] at hc'y
                    by_cases hpos : (0 : NONote) < e'
                    · simp [hpos] at hc'y
                    · simp only [hpos, ↓reduceIte] at hc'y
                      cases rest' <;> simp at hc'y
                have ha'u : cmpExpr a' (Expr.move n p q c) = .lt := by
                  rw [cmpExpr_swap, ih_gt n p q c a' (by omega) (hpush a' ha'y)]; rfl
                rw [ha'u]
          simp [scan1, scan2, hp'u, hq'u, hc'u]
        · have hsc : scan1 p' q' c' y ≠ .gt := ih_bwd_ne_gt n' p' q' c' y (by omega) hxy_ne_gt
          have hp'y : cmpExpr p' y = .lt := scan1_ne_gt_imp_p_lt hsc
          have hp'u : cmpExpr p' (Expr.move n p q c) = .lt := by
            rw [cmpExpr_swap, ih_gt n p q c p' (by omega) (hpush p' (by simp [hp'y]))]; rfl
          have hsc2 : scan2 q' c' y ≠ .gt := scan1_ne_gt_imp_scan2_ne_gt hsc
          have hq'y : cmpExpr q' y ≠ .gt := by
            unfold scan2 at hsc2
            cases h : cmpExpr q' y <;> simp_all
          have hq'u : cmpExpr q' (Expr.move n p q c) = .lt := by
            rw [cmpExpr_swap, ih_gt n p q c q' (by omega) (hpush q' hq'y)]; rfl
          have hc'y : cmpCnfExpr c' y ≠ .gt := scan2_ne_gt_imp_scan3_ne_gt hsc2
          have hc'u : cmpCnfExpr c' (Expr.move n p q c) = .lt := by
            cases c' with
            | nil => rfl
            | cons hd' rest' =>
              rcases hd' with ⟨o', e'⟩
              cases o' with
              | none => rfl
              | some a' =>
                have ha'_wt : a'.wt < (Expr.move n' p' q' ((some a', e') :: rest')).wt := lt_trans (head_wt_lt a' e' rest') hc'_wt
                rw [cmpCnfExpr_some] at hc'y ⊢
                have ha'y : cmpExpr a' y ≠ .gt := by
                  cases h : cmpExpr a' y <;> simp_all
                have ha'u : cmpExpr a' (Expr.move n p q c) = .lt := by
                  rw [cmpExpr_swap, ih_gt n p q c a' (by omega) (hpush a' ha'y)]; rfl
                rw [ha'u]
          simp [scan1, scan2, hp'u, hq'u, hc'u]
      have hD2 : scan1 p q c (Expr.move n' p' q' c') = .eq → scan1 p' q' c' (Expr.move n p q c) ≠ .gt := by
        intro hs
        obtain ⟨y, hy_wt, hxy_eq, hpush_lt, hpush_eq⟩ := scan1_eq_witness (n := n) hs
        have hsc : scan1 p' q' c' y ≠ .gt :=
          ih_bwd_ne_gt n' p' q' c' y (by omega) (by rw [hxy_eq]; decide)
        have hp'y : cmpExpr p' y = .lt := scan1_ne_gt_imp_p_lt hsc
        have hp'u : cmpExpr p' (Expr.move n p q c) = .lt := by
          rw [cmpExpr_swap, ih_gt n p q c p' (by omega) (hpush_lt p' hp'y)]; rfl
        have hsc2 : scan2 q' c' y ≠ .gt := scan1_ne_gt_imp_scan2_ne_gt hsc
        unfold scan1; rw [hp'u]
        unfold scan2 at hsc2 ⊢
        cases hq'y : cmpExpr q' y with
        | gt => simp [hq'y] at hsc2
        | eq =>
          simp only [hq'y] at hsc2
          have hc'0 : c' = [] := by
            cases c' with
            | nil => rfl
            | cons _ _ => simp [cnfIsNilOrd] at hsc2
          subst hc'0
          have hq'u_ne_gt : cmpExpr q' (Expr.move n p q c) ≠ .gt := by
            rw [cmpExpr_swap]
            refine (swap_ne_gt_iff _).mpr ?_
            cases hsq : scan1 p q c q' with
            | lt => exact absurd hsq (hpush_eq q' hq'y)
            | eq => exact ih_eq n p q c q' (by omega) hsq
            | gt => rw [ih_gt n p q c q' (by omega) hsq]; decide
          cases hq'u : cmpExpr q' (Expr.move n p q c) with
          | gt => exact absurd hq'u hq'u_ne_gt
          | eq => simp [cnfIsNilOrd]
          | lt => simp [cmpCnfExpr_nil]
        | lt =>
          simp only [hq'y] at hsc2
          have hq'u : cmpExpr q' (Expr.move n p q c) = .lt := by
            rw [cmpExpr_swap, ih_gt n p q c q' (by omega) (hpush_lt q' hq'y)]; rfl
          rw [hq'u]
          cases c' with
          | nil => simp [cmpCnfExpr_nil]
          | cons hd' rest' =>
            rcases hd' with ⟨o', e'⟩
            cases o' with
            | none => simp [cmpCnfExpr_none]
            | some a' =>
              have ha'_wt : a'.wt < (Expr.move n' p' q' ((some a', e') :: rest')).wt := lt_trans (head_wt_lt a' e' rest') hc'_wt
              rw [cmpCnfExpr_some] at hsc2 ⊢
              cases ha'y : cmpExpr a' y with
              | gt => simp [ha'y] at hsc2
              | lt =>
                have ha'u : cmpExpr a' (Expr.move n p q c) = .lt := by
                  rw [cmpExpr_swap, ih_gt n p q c a' (by omega) (hpush_lt a' ha'y)]; rfl
                simp [ha'u]
              | eq =>
                simp only [ha'y] at hsc2
                have he'0 : ¬ (0 : NONote) < e' := by
                  intro hpos; simp [hpos] at hsc2
                have hrest'0 : rest' = [] := by
                  simp only [he'0, ↓reduceIte] at hsc2
                  cases rest' with
                  | nil => rfl
                  | cons _ _ => simp at hsc2
                subst hrest'0
                have ha'u_ne_gt : cmpExpr a' (Expr.move n p q c) ≠ .gt := by
                  rw [cmpExpr_swap]
                  refine (swap_ne_gt_iff _).mpr ?_
                  cases hsa : scan1 p q c a' with
                  | lt => exact absurd hsa (hpush_eq a' ha'y)
                  | eq => exact ih_eq n p q c a' (by omega) hsa
                  | gt => rw [ih_gt n p q c a' (by omega) hsa]; decide
                cases ha'u : cmpExpr a' (Expr.move n p q c) with
                | gt => exact absurd ha'u ha'u_ne_gt
                | lt => simp
                | eq => simp [he'0]
      have hbranch_eq : n = n' → cmpExpr p p' = .eq → cmpExpr q q' = .eq →
          (scan1 p q c (Expr.move n' p' q' c') = .gt → cmpCnf c c' = .gt) ∧
          (scan1 p q c (Expr.move n' p' q' c') = .eq → cmpCnf c c' ≠ .lt) := by
        intro _ hpp hqq
        have hpx : cmpExpr p (Expr.move n' p' q' c') = .lt := by
          have hp'p : cmpExpr p' p = .eq := by rw [cmpExpr_swap, hpp]; rfl
          have hsp : scan1 p' q' c' p = .gt := by simp [scan1, hp'p]
          rw [cmpExpr_swap, ih_gt n' p' q' c' p (by omega) hsp]; rfl
        have hqx_info : cmpExpr q (Expr.move n' p' q' c') ≠ .gt ∧ (cmpExpr q (Expr.move n' p' q' c') = .eq → c' = []) := by
          have hq'q : cmpExpr q' q = .eq := by rw [cmpExpr_swap, hqq]; rfl
          cases c' with
          | nil =>
            have hsq_ne_lt : scan1 p' q' [] q ≠ .lt := by
              unfold scan1 scan2
              cases cmpExpr p' q <;> simp [hq'q, cnfIsNilOrd]
            have hxq_ne_lt : cmpExpr (Expr.move n' p' q' []) q ≠ .lt := by
              cases hsq : scan1 p' q' [] q with
              | lt => exact absurd hsq hsq_ne_lt
              | eq => exact ih_eq n' p' q' [] q (by omega) hsq
              | gt => rw [ih_gt n' p' q' [] q (by omega) hsq]; decide
            exact ⟨by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hxq_ne_lt, fun _ => rfl⟩
          | cons hd' t' =>
            have hsq : scan1 p' q' (hd' :: t') q = .gt := by
              unfold scan1 scan2
              cases cmpExpr p' q <;> simp [hq'q, cnfIsNilOrd]
            have hqx_lt : cmpExpr q (Expr.move n' p' q' (hd' :: t')) = .lt := by
              rw [cmpExpr_swap, ih_gt n' p' q' (hd' :: t') q (by omega) hsq]; rfl
            exact ⟨by simp [hqx_lt], fun h => by simp [hqx_lt] at h⟩
        refine ⟨?_, ?_⟩
        · intro hs
          unfold scan1 at hs; rw [hpx] at hs
          unfold scan2 at hs
          cases hqx : cmpExpr q (Expr.move n' p' q' c') with
          | gt => exact absurd hqx hqx_info.1
          | eq =>
            have hc'0 := hqx_info.2 hqx
            subst hc'0
            simp only [hqx] at hs
            cases c with
            | nil => simp [cnfIsNilOrd] at hs
            | cons _ _ => exact cmpCnf_cons_nil _ _
          | lt =>
            simp only [hqx] at hs
            cases c with
            | nil => simp [cmpCnfExpr_nil] at hs
            | cons hd rest =>
              rcases hd with ⟨o, e⟩
              cases o with
              | none => simp [cmpCnfExpr_none] at hs
              | some a =>
                have ha_wt : a.wt < (Expr.move n p q ((some a, e) :: rest)).wt := lt_trans (head_wt_lt a e rest) hc_wt
                rw [cmpCnfExpr_some] at hs
                cases c' with
                | nil => exact cmpCnf_cons_nil _ _
                | cons hd' rest' =>
                  rcases hd' with ⟨o', e'⟩
                  cases o' with
                  | none =>
                    rw [cmpCnf_cons_cons]; rfl
                  | some a' =>
                    rw [cmpCnf_cons_cons]
                    cases hax : cmpExpr a (Expr.move n' p' q' ((some a', e') :: rest')) with
                    | lt => simp [hax] at hs
                    | gt =>
                      have hxa : cmpExpr (Expr.move n' p' q' ((some a', e') :: rest')) a = .lt := by rw [cmpExpr_swap, hax]; rfl
                      have hc'a : cmpCnfExpr ((some a', e') :: rest') a = .lt :=
                        scan1_lt_imp_scan3_lt (ih_bwd_lt n' p' q' ((some a', e') :: rest') a (by omega) hxa)
                      rw [cmpCnfExpr_some] at hc'a
                      have ha'a : cmpExpr a' a = .lt := by
                        cases h : cmpExpr a' a with
                        | lt => rfl
                        | gt => simp [h] at hc'a
                        | eq =>
                          simp only [h] at hc'a
                          by_cases hpos : (0 : NONote) < e'
                          · simp [hpos] at hc'a
                          · simp only [hpos, ↓reduceIte] at hc'a
                            cases rest' <;> simp at hc'a
                      have haa' : cmpExpr a a' = .gt := by rw [cmpExpr_swap, ha'a]; rfl
                      simp [cmpHead, haa']
                    | eq =>
                      simp only [hax] at hs
                      have hxa : cmpExpr (Expr.move n' p' q' ((some a', e') :: rest')) a = .eq := by rw [cmpExpr_swap, hax]; rfl
                      have hc'a : cmpCnfExpr ((some a', e') :: rest') a ≠ .gt :=
                        scan1_ne_gt_imp_scan3_ne_gt
                          (ih_bwd_ne_gt n' p' q' ((some a', e') :: rest') a (by omega) (by rw [hxa]; decide))
                      rw [cmpCnfExpr_some] at hc'a
                      cases ha'a : cmpExpr a' a with
                      | gt => simp [ha'a] at hc'a
                      | lt =>
                        have haa' : cmpExpr a a' = .gt := by rw [cmpExpr_swap, ha'a]; rfl
                        simp [cmpHead, haa']
                      | eq =>
                        simp only [ha'a] at hc'a
                        have he'0 : e' = 0 := nonote_eq_zero_of_not_pos' (by
                          intro hpos; simp [hpos] at hc'a)
                        have hrest'0 : rest' = [] := by
                          subst he'0
                          have hnotpos : ¬ (0 : NONote) < 0 := lt_irrefl 0
                          simp only [hnotpos, ↓reduceIte] at hc'a
                          cases rest' with
                          | nil => rfl
                          | cons _ _ => simp at hc'a
                        subst he'0; subst hrest'0
                        have haa' : cmpExpr a a' = .eq := by rw [cmpExpr_swap, ha'a]; rfl
                        simp only [cmpHead, haa']
                        by_cases hpos : (0 : NONote) < e
                        · have hgt : cmpNONote e 0 = .gt := (cmpNONote_gt_iff e 0).mpr hpos
                          simp [hgt]
                        · have he0 : e = 0 := nonote_eq_zero_of_not_pos' hpos
                          subst he0
                          simp only [hpos, ↓reduceIte] at hs
                          simp only [cmpNONote_refl]
                          cases rest with
                          | nil => simp at hs
                          | cons _ _ => exact cmpCnf_cons_nil _ _
        · intro hs
          unfold scan1 at hs; rw [hpx] at hs
          unfold scan2 at hs
          cases hqx : cmpExpr q (Expr.move n' p' q' c') with
          | gt => exact absurd hqx hqx_info.1
          | eq =>
            have hc'0 := hqx_info.2 hqx
            subst hc'0
            cases c <;> simp [cmpCnf_nil_nil, cmpCnf_cons_nil]
          | lt =>
            simp only [hqx] at hs
            cases c with
            | nil => simp [cmpCnfExpr_nil] at hs
            | cons hd rest =>
              rcases hd with ⟨o, e⟩
              cases o with
              | none => simp [cmpCnfExpr_none] at hs
              | some a =>
                have ha_wt : a.wt < (Expr.move n p q ((some a, e) :: rest)).wt := lt_trans (head_wt_lt a e rest) hc_wt
                rw [cmpCnfExpr_some] at hs
                cases hax : cmpExpr a (Expr.move n' p' q' c') with
                | lt => simp [hax] at hs
                | gt => simp [hax] at hs
                | eq =>
                  simp only [hax] at hs
                  have he0 : e = 0 := nonote_eq_zero_of_not_pos' (by
                    intro hpos; simp [hpos] at hs)
                  have hrest0 : rest = [] := by
                    subst he0
                    have hnotpos : ¬ (0 : NONote) < 0 := lt_irrefl 0
                    simp only [hnotpos, ↓reduceIte] at hs
                    cases rest with
                    | nil => rfl
                    | cons _ _ => simp at hs
                  subst he0; subst hrest0
                  cases c' with
                  | nil => rw [cmpCnf_cons_nil]; decide
                  | cons hd' rest' =>
                    rcases hd' with ⟨o', e'⟩
                    cases o' with
                    | none => rw [cmpCnf_cons_cons]; simp [cmpHead]
                    | some a' =>
                      rw [cmpCnf_cons_cons]
                      have hxa : cmpExpr (Expr.move n' p' q' ((some a', e') :: rest')) a = .eq := by rw [cmpExpr_swap, hax]; rfl
                      have hc'a : cmpCnfExpr ((some a', e') :: rest') a ≠ .gt :=
                        scan1_ne_gt_imp_scan3_ne_gt
                          (ih_bwd_ne_gt n' p' q' ((some a', e') :: rest') a (by omega) (by rw [hxa]; decide))
                      rw [cmpCnfExpr_some] at hc'a
                      cases ha'a : cmpExpr a' a with
                      | gt => simp [ha'a] at hc'a
                      | lt =>
                        have haa' : cmpExpr a a' = .gt := by rw [cmpExpr_swap, ha'a]; rfl
                        simp [cmpHead, haa']
                      | eq =>
                        simp only [ha'a] at hc'a
                        have he'0 : e' = 0 := nonote_eq_zero_of_not_pos' (by
                          intro hpos; simp [hpos] at hc'a)
                        have hrest'0 : rest' = [] := by
                          subst he'0
                          have hnotpos : ¬ (0 : NONote) < 0 := lt_irrefl 0
                          simp only [hnotpos, ↓reduceIte] at hc'a
                          cases rest' with
                          | nil => rfl
                          | cons _ _ => simp at hc'a
                        subst he'0; subst hrest'0
                        have haa' : cmpExpr a a' = .eq := by rw [cmpExpr_swap, ha'a]; rfl
                        simp [cmpHead, haa', cmpNONote_refl, cmpCnf_nil_nil]
      refine ⟨?_, ?_⟩
      · intro hs
        rw [cmpExpr_move_move_scan]
        by_cases h12 : n < n'
        · simp [h12, hs]
        · by_cases h21 : n' < n
          · simp only [h12, h21, ↓reduceIte]
            rw [hD1 hs]; rfl
          · have hneq : n = n' := by omega
            simp only [h12, h21, ↓reduceIte]
            cases hpp : cmpExpr p p' with
            | gt =>
              rw [scan1_lt_imp_scan2_lt (hD1 hs)]; rfl
            | lt =>
              have hp'p : cmpExpr p' p = .gt := by rw [cmpExpr_swap, hpp]; rfl
              have hpx : cmpExpr p (Expr.move n' p' q' c') = .lt := by
                rw [cmpExpr_swap, ih_gt n' p' q' c' p (by omega) (by simp [scan1, hp'p])]; rfl
              unfold scan1 at hs; rw [hpx] at hs; exact hs
            | eq =>
              cases hqq : cmpExpr q q' with
              | gt =>
                rw [scan1_lt_imp_scan3_lt (hD1 hs)]; rfl
              | lt =>
                have hp'p : cmpExpr p' p = .eq := by rw [cmpExpr_swap, hpp]; rfl
                have hpx : cmpExpr p (Expr.move n' p' q' c') = .lt := by
                  rw [cmpExpr_swap, ih_gt n' p' q' c' p (by omega) (by simp [scan1, hp'p])]; rfl
                have hq'q : cmpExpr q' q = .gt := by rw [cmpExpr_swap, hqq]; rfl
                have hsq : scan1 p' q' c' q = .gt := by
                  unfold scan1 scan2; cases cmpExpr p' q <;> simp [hq'q]
                have hqx : cmpExpr q (Expr.move n' p' q' c') = .lt := by
                  rw [cmpExpr_swap, ih_gt n' p' q' c' q (by omega) hsq]; rfl
                unfold scan1 scan2 at hs; rw [hpx, hqx] at hs; exact hs
              | eq => exact (hbranch_eq hneq hpp hqq).1 hs
      · intro hs
        rw [cmpExpr_move_move_scan]
        by_cases h12 : n < n'
        · simp [h12, hs]
        · by_cases h21 : n' < n
          · simp only [h12, h21, ↓reduceIte]
            exact (swap_ne_lt_iff _).mpr (hD2 hs)
          · have hneq : n = n' := by omega
            simp only [h12, h21, ↓reduceIte]
            cases hpp : cmpExpr p p' with
            | gt =>
              exact (swap_ne_lt_iff _).mpr (scan1_ne_gt_imp_scan2_ne_gt (hD2 hs))
            | lt =>
              have hp'p : cmpExpr p' p = .gt := by rw [cmpExpr_swap, hpp]; rfl
              have hpx : cmpExpr p (Expr.move n' p' q' c') = .lt := by
                rw [cmpExpr_swap, ih_gt n' p' q' c' p (by omega) (by simp [scan1, hp'p])]; rfl
              unfold scan1 at hs; rw [hpx] at hs; dsimp at hs ⊢; rw [hs]; decide
            | eq =>
              cases hqq : cmpExpr q q' with
              | gt =>
                exact (swap_ne_lt_iff _).mpr (scan1_ne_gt_imp_scan3_ne_gt (hD2 hs))
              | lt =>
                have hp'p : cmpExpr p' p = .eq := by rw [cmpExpr_swap, hpp]; rfl
                have hpx : cmpExpr p (Expr.move n' p' q' c') = .lt := by
                  rw [cmpExpr_swap, ih_gt n' p' q' c' p (by omega) (by simp [scan1, hp'p])]; rfl
                have hq'q : cmpExpr q' q = .gt := by rw [cmpExpr_swap, hqq]; rfl
                have hsq : scan1 p' q' c' q = .gt := by
                  unfold scan1 scan2; cases cmpExpr p' q <;> simp [hq'q]
                have hqx : cmpExpr q (Expr.move n' p' q' c') = .lt := by
                  rw [cmpExpr_swap, ih_gt n' p' q' c' q (by omega) hsq]; rfl
                unfold scan1 scan2 at hs; rw [hpx, hqx] at hs; dsimp at hs ⊢; change cmpCnfExpr c (Expr.move n' p' q' c') ≠ .lt; rw [hs]; decide
              | eq => exact (hbranch_eq hneq hpp hqq).2 hs

/-- Scan Lemma (A), strict form: `scan1 p q c x = .gt → cmpExpr (move n p q c) x = .gt`. -/
theorem scan1_gt_imp_cmp_gt (n : ℕ) (p q : Expr) (c : Cnf) (x : Expr)
    (h : scan1 p q c x = .gt) : cmpExpr (.move n p q c) x = .gt :=
  (scan_aux ((Expr.move n p q c).wt + x.wt) n p q c x le_rfl).1 h

/-- Scan Lemma (A), equality form: `scan1 p q c x = .eq → cmpExpr (move n p q c) x ≠ .lt`. -/
theorem scan1_eq_imp_cmp_ne_lt (n : ℕ) (p q : Expr) (c : Cnf) (x : Expr)
    (h : scan1 p q c x = .eq) : cmpExpr (.move n p q c) x ≠ .lt :=
  (scan_aux ((Expr.move n p q c).wt + x.wt) n p q c x le_rfl).2 h

/-- Scan Lemma (A), non-strict form: `scan1 p q c x ≠ .lt → cmpExpr (move n p q c) x ≠ .lt`. -/
theorem scan1_ne_lt_imp_cmp_ne_lt (n : ℕ) (p q : Expr) (c : Cnf) (x : Expr)
    (h : scan1 p q c x ≠ .lt) : cmpExpr (.move n p q c) x ≠ .lt := by
  cases hs : scan1 p q c x with
  | lt => exact absurd hs h
  | eq => exact scan1_eq_imp_cmp_ne_lt n p q c x hs
  | gt => rw [scan1_gt_imp_cmp_gt n p q c x hs]; decide

/-- Scan Lemma (A), backwards non-strict form. -/
theorem cmp_ne_gt_imp_scan1_ne_gt {n : ℕ} {p q : Expr} {c : Cnf} {x : Expr}
    (h : cmpExpr (.move n p q c) x ≠ .gt) : scan1 p q c x ≠ .gt :=
  fun hs => h (scan1_gt_imp_cmp_gt n p q c x hs)

/-- Scan Lemma (A), backwards strict form. -/
theorem cmp_lt_imp_scan1_lt {n : ℕ} {p q : Expr} {c : Cnf} {x : Expr}
    (h : cmpExpr (.move n p q c) x = .lt) : scan1 p q c x = .lt := by
  cases hs : scan1 p q c x with
  | lt => rfl
  | gt => exact absurd (scan1_gt_imp_cmp_gt n p q c x hs) (by simp [h])
  | eq => exact absurd h (scan1_eq_imp_cmp_ne_lt n p q c x hs)

/-! Subterm bounds (`parts`), corollaries of (A) and (E2). -/

theorem parts_p_lt (n : ℕ) (p q : Expr) (c : Cnf) :
    cmpExpr p (.move n p q c) = .lt := by
  have h : cmpExpr (.move n p q c) (.move n p q c) ≠ .gt := by rw [cmpExpr_refl]; decide
  exact scan1_ne_gt_imp_p_lt (cmp_ne_gt_imp_scan1_ne_gt h)

theorem parts_q_le (n : ℕ) (p q : Expr) (c : Cnf) :
    cmpExpr q (.move n p q c) ≠ .gt := by
  have h0 : cmpExpr (.move n p q c) (.move n p q c) ≠ .gt := by rw [cmpExpr_refl]; decide
  have h := scan1_ne_gt_imp_scan2_ne_gt (cmp_ne_gt_imp_scan1_ne_gt h0)
  unfold scan2 at h
  cases hq : cmpExpr q (.move n p q c) <;> simp_all

theorem parts_q_eq_imp_c_nil {n : ℕ} {p q : Expr} {c : Cnf}
    (hq : cmpExpr q (.move n p q c) = .eq) : c = [] := by
  have h0 : cmpExpr (.move n p q c) (.move n p q c) ≠ .gt := by rw [cmpExpr_refl]; decide
  have h := scan1_ne_gt_imp_scan2_ne_gt (cmp_ne_gt_imp_scan1_ne_gt h0)
  unfold scan2 at h; rw [hq] at h
  cases c with
  | nil => rfl
  | cons _ _ => simp [cnfIsNilOrd] at h

theorem parts_c_le (n : ℕ) (p q : Expr) (c : Cnf) :
    cmpCnfExpr c (.move n p q c) ≠ .gt := by
  have h0 : cmpExpr (.move n p q c) (.move n p q c) ≠ .gt := by rw [cmpExpr_refl]; decide
  exact scan1_ne_gt_imp_scan3_ne_gt (cmp_ne_gt_imp_scan1_ne_gt h0)


/-! ## 4. (T) Transitivity of `cmpExpr`, `cmpCnf`, and mixed chains -/

/-- Lexicographic key comparison `(n, p, q)` for two `Expr.move` nodes. -/
def cmpKey (n₁ : ℕ) (p₁ q₁ : Expr) (n₂ : ℕ) (p₂ q₂ : Expr) : Ordering :=
  if n₁ < n₂ then .lt
  else if n₂ < n₁ then .gt
  else
    match cmpExpr p₁ p₂ with
    | .eq => cmpExpr q₁ q₂
    | r => r

private theorem scan1_ne_lt_witness {n : ℕ} {p q : Expr} {c : Cnf} {x : Expr}
    (h : scan1 p q c x ≠ .lt) :
    ∃ y : Expr, y.wt < (Expr.move n p q c).wt ∧
      cmpExpr x y ≠ .gt ∧
      (∀ z, cmpExpr z y ≠ .gt → scan1 p q c z ≠ .lt) := by
  have hp_wt := p_wt_lt n p q c
  have hq_wt := q_wt_lt n p q c
  have hc_wt := c_wt_lt n p q c
  unfold scan1 at h
  cases hp : cmpExpr p x with
  | eq =>
    refine ⟨p, hp_wt, by rw [cmpExpr_swap, hp]; decide, fun z hz => ?_⟩
    have hpz : cmpExpr p z ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
    unfold scan1; cases hpz' : cmpExpr p z <;> simp_all
  | gt =>
    refine ⟨p, hp_wt, by rw [cmpExpr_swap, hp]; decide, fun z hz => ?_⟩
    have hpz : cmpExpr p z ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
    unfold scan1; cases hpz' : cmpExpr p z <;> simp_all
  | lt =>
    simp only [hp] at h
    unfold scan2 at h
    cases hq : cmpExpr q x with
    | gt =>
      refine ⟨q, hq_wt, by rw [cmpExpr_swap, hq]; decide, fun z hz => ?_⟩
      have hqz : cmpExpr q z ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
      unfold scan1 scan2
      cases cmpExpr p z with
      | eq => simp
      | gt => simp
      | lt =>
        cases hqz' : cmpExpr q z with
        | lt => exact absurd hqz' hqz
        | gt => simp
        | eq => cases c <;> simp [cnfIsNilOrd]
    | eq =>
      refine ⟨q, hq_wt, by rw [cmpExpr_swap, hq]; decide, fun z hz => ?_⟩
      have hqz : cmpExpr q z ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
      unfold scan1 scan2
      cases cmpExpr p z with
      | eq => simp
      | gt => simp
      | lt =>
        cases hqz' : cmpExpr q z with
        | lt => exact absurd hqz' hqz
        | gt => simp
        | eq => cases c <;> simp [cnfIsNilOrd]
    | lt =>
      simp only [hq] at h
      cases c with
      | nil => simp [cmpCnfExpr_nil] at h
      | cons hd rest =>
        rcases hd with ⟨o, e⟩
        cases o with
        | none => simp [cmpCnfExpr_none] at h
        | some a =>
          have ha_wt : a.wt < (Expr.move n p q ((some a, e) :: rest)).wt :=
            lt_trans (head_wt_lt a e rest) hc_wt
          rw [cmpCnfExpr_some] at h
          have hax : cmpExpr a x ≠ .lt := by
            cases ha' : cmpExpr a x <;> simp_all
          refine ⟨a, ha_wt, by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hax, fun z hz => ?_⟩
          have haz : cmpExpr a z ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hz
          unfold scan1 scan2
          cases cmpExpr p z with
          | eq => simp
          | gt => simp
          | lt =>
            cases cmpExpr q z with
            | gt => simp
            | eq => simp [cnfIsNilOrd]
            | lt =>
              rw [cmpCnfExpr_some]
              cases haz' : cmpExpr a z with
              | lt => exact absurd haz' haz
              | gt => simp
              | eq =>
                by_cases hpos : (0 : NONote) < e
                · simp [hpos]
                · simp only [hpos, ↓reduceIte]
                  cases rest <;> simp

private theorem scan1_ne_gt_witness_le {p q : Expr} {c : Cnf} {w : Expr}
    (h : scan1 p q c w ≠ .gt) :
    cmpExpr p w ≠ .gt ∧ cmpExpr q w ≠ .gt ∧
    (∀ a e rest, c = (some a, e) :: rest → cmpExpr a w ≠ .gt) := by
  have hp : cmpExpr p w = .lt := scan1_ne_gt_imp_p_lt h
  have hsc2 : scan2 q c w ≠ .gt := scan1_ne_gt_imp_scan2_ne_gt h
  have hq : cmpExpr q w ≠ .gt := by
    unfold scan2 at hsc2; cases hq' : cmpExpr q w <;> simp_all
  have hsc3 : cmpCnfExpr c w ≠ .gt := scan2_ne_gt_imp_scan3_ne_gt hsc2
  refine ⟨by simp [hp], hq, ?_⟩
  intro a e rest hc
  subst hc
  rw [cmpCnfExpr_some] at hsc3
  cases ha : cmpExpr a w <;> simp_all

/-- Strong-induction transitivity of `cmpCnf` given expression transitivity below `M`. -/
private theorem cmpCnf_trans_le_of_ih {M : ℕ}
    (ihE : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
      cmpExpr a b ≠ .gt → cmpExpr b c ≠ .gt → cmpExpr a c ≠ .gt) :
    ∀ c₁ c₂ c₃ : Cnf, cnfWt c₁ + cnfWt c₂ + cnfWt c₃ ≤ M →
      cmpCnf c₁ c₂ ≠ .gt → cmpCnf c₂ c₃ ≠ .gt → cmpCnf c₁ c₃ ≠ .gt := by
  have ihE_lt_le : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
      cmpExpr a b = .lt → cmpExpr b c ≠ .gt → cmpExpr a c = .lt := by
    intro a b c hm hab hbc
    by_contra hne
    have hca : cmpExpr c a ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
    have hba : cmpExpr b a ≠ .gt := ihE b c a (by omega) hbc hca
    have hab' : cmpExpr a b ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hba
    exact hab' hab
  have ihE_le_lt : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
      cmpExpr a b ≠ .gt → cmpExpr b c = .lt → cmpExpr a c = .lt := by
    intro a b c hm hab hbc
    by_contra hne
    have hca : cmpExpr c a ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
    have hcb : cmpExpr c b ≠ .gt := ihE c a b (by omega) hca hab
    have hbc' : cmpExpr b c ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hcb
    exact hbc' hbc
  intro c₁
  induction c₁ with
  | nil =>
    intro c₂ c₃ _ _ _
    cases c₃ <;> simp [cmpCnf_nil_nil, cmpCnf_nil_cons]
  | cons hd₁ t₁ ih =>
    intro c₂ c₃ hm h12 h23
    cases c₂ with
    | nil => simp [cmpCnf_cons_nil] at h12
    | cons hd₂ t₂ =>
      cases c₃ with
      | nil => simp [cmpCnf_cons_nil] at h23
      | cons hd₃ t₃ =>
        rcases hd₁ with ⟨o₁, e₁⟩
        rcases hd₂ with ⟨o₂, e₂⟩
        rcases hd₃ with ⟨o₃, e₃⟩
        have ht₁ := tail_wt_lt o₁ e₁ t₁
        have ht₂ := tail_wt_lt o₂ e₂ t₂
        have ht₃ := tail_wt_lt o₃ e₃ t₃
        rw [cmpCnf_cons_cons] at h12 h23 ⊢
        -- Head comparison transitivity:
        have hhead : ∀ (r₁₂ r₂₃ : Ordering),
            cmpHead cmpExpr o₁ e₁ o₂ e₂ = r₁₂ →
            cmpHead cmpExpr o₂ e₂ o₃ e₃ = r₂₃ →
            r₁₂ ≠ .gt → r₂₃ ≠ .gt →
            cmpHead cmpExpr o₁ e₁ o₃ e₃ ≠ .gt ∧
            (r₁₂ = .lt ∨ r₂₃ = .lt → cmpHead cmpExpr o₁ e₁ o₃ e₃ = .lt) := by
          intro r₁₂ r₂₃ h1 h2 hr1 hr2
          subst h1; subst h2
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              cases o₃ with
              | none =>
                simp only [cmpHead] at hr1 hr2 ⊢
                have he12 : e₁ ≤ e₂ := not_lt.mp fun h => hr1 ((cmpNONote_gt_iff _ _).mpr h)
                have he23 : e₂ ≤ e₃ := not_lt.mp fun h => hr2 ((cmpNONote_gt_iff _ _).mpr h)
                have he13 : e₁ ≤ e₃ := le_trans he12 he23
                refine ⟨fun h => not_lt.mpr he13 ((cmpNONote_gt_iff _ _).mp h), fun hlt => ?_⟩
                rcases hlt with h1 | h2
                · exact (cmpNONote_lt_iff _ _).mpr (lt_of_lt_of_le ((cmpNONote_lt_iff _ _).mp h1) he23)
                · exact (cmpNONote_lt_iff _ _).mpr (lt_of_le_of_lt he12 ((cmpNONote_lt_iff _ _).mp h2))
              | some _ => simp [cmpHead]
            | some _ =>
              cases o₃ with
              | none => simp [cmpHead] at hr2
              | some _ => simp [cmpHead]
          | some a₁ =>
            cases o₂ with
            | none => simp [cmpHead] at hr1
            | some a₂ =>
              cases o₃ with
              | none => simp [cmpHead] at hr2
              | some a₃ =>
                have ha₁ := head_wt_lt a₁ e₁ t₁
                have ha₂ := head_wt_lt a₂ e₂ t₂
                have ha₃ := head_wt_lt a₃ e₃ t₃
                simp only [cmpHead] at hr1 hr2 ⊢
                cases ha12 : cmpExpr a₁ a₂ with
                | gt => simp [ha12] at hr1
                | lt =>
                  cases ha23 : cmpExpr a₂ a₃ with
                  | gt => simp [ha23] at hr2
                  | lt =>
                    rw [ihE_lt_le a₁ a₂ a₃ (by omega) ha12 (by simp [ha23])]; simp
                  | eq =>
                    rw [ihE_lt_le a₁ a₂ a₃ (by omega) ha12 (by simp [ha23])]; simp
                | eq =>
                  simp only [ha12] at hr1
                  cases ha23 : cmpExpr a₂ a₃ with
                  | gt => simp [ha23] at hr2
                  | lt =>
                    rw [ihE_le_lt a₁ a₂ a₃ (by omega) (by simp [ha12]) ha23]; simp
                  | eq =>
                    simp only [ha23] at hr2
                    have ha13_le : cmpExpr a₁ a₃ ≠ .gt :=
                      ihE a₁ a₂ a₃ (by omega) (by simp [ha12]) (by simp [ha23])
                    have ha31_le : cmpExpr a₃ a₁ ≠ .gt :=
                      ihE a₃ a₂ a₁ (by omega) (by rw [cmpExpr_swap, ha23]; decide)
                        (by rw [cmpExpr_swap, ha12]; decide)
                    have ha13 : cmpExpr a₁ a₃ = .eq := by
                      cases h : cmpExpr a₁ a₃ with
                      | eq => rfl
                      | gt => exact absurd h ha13_le
                      | lt =>
                        rw [cmpExpr_swap, h] at ha31_le
                        exact absurd rfl ha31_le
                    rw [ha13]
                    have he12 : e₁ ≤ e₂ := not_lt.mp fun h => hr1 ((cmpNONote_gt_iff _ _).mpr h)
                    have he23 : e₂ ≤ e₃ := not_lt.mp fun h => hr2 ((cmpNONote_gt_iff _ _).mpr h)
                    have he13 : e₁ ≤ e₃ := le_trans he12 he23
                    refine ⟨fun h => not_lt.mpr he13 ((cmpNONote_gt_iff _ _).mp h), fun hlt => ?_⟩
                    rcases hlt with h1 | h2
                    · exact (cmpNONote_lt_iff _ _).mpr (lt_of_lt_of_le ((cmpNONote_lt_iff _ _).mp h1) he23)
                    · exact (cmpNONote_lt_iff _ _).mpr (lt_of_le_of_lt he12 ((cmpNONote_lt_iff _ _).mp h2))
        cases hr12 : cmpHead cmpExpr o₁ e₁ o₂ e₂ with
        | gt => simp [hr12] at h12
        | lt =>
          cases hr23 : cmpHead cmpExpr o₂ e₂ o₃ e₃ with
          | gt => simp [hr23] at h23
          | lt =>
            rw [(hhead .lt .lt hr12 hr23 (by decide) (by decide)).2 (Or.inl rfl)]; simp
          | eq =>
            rw [(hhead .lt .eq hr12 hr23 (by decide) (by decide)).2 (Or.inl rfl)]; simp
        | eq =>
          simp only [hr12] at h12
          cases hr23 : cmpHead cmpExpr o₂ e₂ o₃ e₃ with
          | gt => simp [hr23] at h23
          | lt =>
            rw [(hhead .eq .lt hr12 hr23 (by decide) (by decide)).2 (Or.inr rfl)]; simp
          | eq =>
            simp only [hr23] at h23
            have h13 := (hhead .eq .eq hr12 hr23 (by decide) (by decide)).1
            cases hr13 : cmpHead cmpExpr o₁ e₁ o₃ e₃ with
            | gt => exact absurd hr13 h13
            | lt => simp
            | eq => exact ih t₂ t₃ (by omega) h12 h23

/-- Main strong induction for Transitivity (T) on raw `Expr`. -/
private theorem trans_aux : ∀ M : ℕ,
    ∀ u v w : Expr, u.wt + v.wt + w.wt ≤ M →
      cmpExpr u v ≠ .gt → cmpExpr v w ≠ .gt → cmpExpr u w ≠ .gt := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    have ihE : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
        cmpExpr a b ≠ .gt → cmpExpr b c ≠ .gt → cmpExpr a c ≠ .gt :=
      fun a b c hlt => ih _ hlt a b c le_rfl
    have ihE_lt_le : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
        cmpExpr a b = .lt → cmpExpr b c ≠ .gt → cmpExpr a c = .lt := by
      intro a b c hlt hab hbc
      by_contra hne
      have hca : cmpExpr c a ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
      have hba : cmpExpr b a ≠ .gt := ihE b c a (by omega) hbc hca
      have hab' : cmpExpr a b ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hba
      exact hab' hab
    have ihE_le_lt : ∀ a b c : Expr, a.wt + b.wt + c.wt < M →
        cmpExpr a b ≠ .gt → cmpExpr b c = .lt → cmpExpr a c = .lt := by
      intro a b c hlt hab hbc
      by_contra hne
      have hca : cmpExpr c a ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
      have hcb : cmpExpr c b ≠ .gt := ihE c a b (by omega) hca hab
      have hbc' : cmpExpr b c ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hcb
      exact hbc' hbc
    intro u v w hM huv hvw
    cases u with
    | seed =>
      cases w <;> simp [cmpExpr_seed_seed, cmpExpr_seed_move]
    | move n₁ p₁ q₁ c₁ =>
      cases v with
      | seed => simp [cmpExpr_move_seed] at huv
      | move n₂ p₂ q₂ c₂ =>
        cases w with
        | seed => simp [cmpExpr_move_seed] at hvw
        | move n₃ p₃ q₃ c₃ =>
          have hp₁ := p_wt_lt n₁ p₁ q₁ c₁
          have hq₁ := q_wt_lt n₁ p₁ q₁ c₁
          have hc₁ := c_wt_lt n₁ p₁ q₁ c₁
          have hp₂ := p_wt_lt n₂ p₂ q₂ c₂
          have hq₂ := q_wt_lt n₂ p₂ q₂ c₂
          have hc₂ := c_wt_lt n₂ p₂ q₂ c₂
          have hp₃ := p_wt_lt n₃ p₃ q₃ c₃
          have hq₃ := q_wt_lt n₃ p₃ q₃ c₃
          have hc₃ := c_wt_lt n₃ p₃ q₃ c₃
          -- Case 1: cmpKey (Expr.move n₁ p₁ q₁ c₁) (Expr.move n₂ p₂ q₂ c₂) = .gt
          by_cases hk12 : cmpKey n₁ p₁ q₁ n₂ p₂ q₂ = .gt
          · have hsc2 : scan1 p₂ q₂ c₂ (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := by
              rw [cmpExpr_move_move_scan] at huv
              unfold cmpKey at hk12
              by_cases h12 : n₁ < n₂
              · simp [h12] at hk12
              · by_cases h21 : n₂ < n₁
                · simp only [h12, h21, ↓reduceIte] at huv
                  exact (swap_ne_gt_iff _).mp huv
                · simp only [h12, h21, ↓reduceIte] at hk12 huv
                  cases hpp : cmpExpr p₁ p₂ with
                  | lt => simp [hpp] at hk12
                  | gt =>
                    simp only [hpp] at huv
                    have h2 : scan2 q₂ c₂ (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := (swap_ne_gt_iff _).mp huv
                    exact fun hlt => h2 (scan1_lt_imp_scan2_lt hlt)
                  | eq =>
                    simp only [hpp] at hk12 huv
                    rw [hk12] at huv
                    have h3 : scan3 c₂ (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := (swap_ne_gt_iff _).mp huv
                    exact fun hlt => h3 (scan1_lt_imp_scan3_lt hlt)
            obtain ⟨y, hy_wt, huy, _⟩ := scan1_ne_lt_witness (n := n₂) hsc2
            -- Every component y of (Expr.move n₂ p₂ q₂ c₂) satisfies y ≤ (Expr.move n₃ p₃ q₃ c₃) via (A) on ((Expr.move n₂ p₂ q₂ c₂), (Expr.move n₃ p₃ q₃ c₃)):
            have hscv : scan1 p₂ q₂ c₂ (Expr.move n₃ p₃ q₃ c₃) ≠ .gt := cmp_ne_gt_imp_scan1_ne_gt hvw
            -- Better: check directly from `scan1_ne_lt_witness`? We need `cmpExpr y (Expr.move n₃ p₃ q₃ c₃) ≠ .gt`,
            -- so let's re-extract y with `cmpExpr y (Expr.move n₃ p₃ q₃ c₃) ≠ .gt` from `hsc2` and `hscv`:
            have ⟨hp₂w, hq₂w, ha₂w⟩ := scan1_ne_gt_witness_le hscv
            have hex : ∃ y : Expr, y.wt < (Expr.move n₂ p₂ q₂ c₂).wt ∧ cmpExpr (Expr.move n₁ p₁ q₁ c₁) y ≠ .gt ∧ cmpExpr y (Expr.move n₃ p₃ q₃ c₃) ≠ .gt := by
              unfold scan1 at hsc2
              cases hp : cmpExpr p₂ (Expr.move n₁ p₁ q₁ c₁) with
              | eq => exact ⟨p₂, hp₂, by rw [cmpExpr_swap, hp]; decide, hp₂w⟩
              | gt => exact ⟨p₂, hp₂, by rw [cmpExpr_swap, hp]; decide, hp₂w⟩
              | lt =>
                simp only [hp] at hsc2
                unfold scan2 at hsc2
                cases hq : cmpExpr q₂ (Expr.move n₁ p₁ q₁ c₁) with
                | gt => exact ⟨q₂, hq₂, by rw [cmpExpr_swap, hq]; decide, hq₂w⟩
                | eq => exact ⟨q₂, hq₂, by rw [cmpExpr_swap, hq]; decide, hq₂w⟩
                | lt =>
                  simp only [hq] at hsc2
                  cases c₂ with
                  | nil => simp [cmpCnfExpr_nil] at hsc2
                  | cons hd₂ rest₂ =>
                    rcases hd₂ with ⟨o₂, e₂⟩
                    cases o₂ with
                    | none => simp [cmpCnfExpr_none] at hsc2
                    | some a₂ =>
                      have ha₂_wt : a₂.wt < (Expr.move n₂ p₂ q₂ ((some a₂, e₂) :: rest₂)).wt := lt_trans (head_wt_lt a₂ e₂ rest₂) hc₂
                      rw [cmpCnfExpr_some] at hsc2
                      have ha₂u : cmpExpr a₂ (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := by
                        cases h : cmpExpr a₂ (Expr.move n₁ p₁ q₁ c₁) <;> simp_all
                      exact ⟨a₂, ha₂_wt, by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr ha₂u,
                             ha₂w a₂ e₂ rest₂ rfl⟩
            obtain ⟨y', hy'_wt, huy', hy'w⟩ := hex
            exact ihE (Expr.move n₁ p₁ q₁ c₁) y' (Expr.move n₃ p₃ q₃ c₃) (by omega) huy' hy'w
          -- Case 2: cmpKey (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) = .gt
          · by_cases hk23 : cmpKey n₂ p₂ q₂ n₃ p₃ q₃ = .gt
            · have hsc3 : scan1 p₃ q₃ c₃ (Expr.move n₂ p₂ q₂ c₂) ≠ .lt := by
                rw [cmpExpr_move_move_scan] at hvw
                unfold cmpKey at hk23
                by_cases h23 : n₂ < n₃
                · simp [h23] at hk23
                · by_cases h32 : n₃ < n₂
                  · simp only [h23, h32, ↓reduceIte] at hvw
                    exact (swap_ne_gt_iff _).mp hvw
                  · simp only [h23, h32, ↓reduceIte] at hk23 hvw
                    cases hpp : cmpExpr p₂ p₃ with
                    | lt => simp [hpp] at hk23
                    | gt =>
                      simp only [hpp] at hvw
                      have h2 : scan2 q₃ c₃ (Expr.move n₂ p₂ q₂ c₂) ≠ .lt := (swap_ne_gt_iff _).mp hvw
                      exact fun hlt => h2 (scan1_lt_imp_scan2_lt hlt)
                    | eq =>
                      simp only [hpp] at hk23 hvw
                      rw [hk23] at hvw
                      have h3 : scan3 c₃ (Expr.move n₂ p₂ q₂ c₂) ≠ .lt := (swap_ne_gt_iff _).mp hvw
                      exact fun hlt => h3 (scan1_lt_imp_scan3_lt hlt)
              obtain ⟨y, hy_wt, hvy, hpush⟩ := scan1_ne_lt_witness (n := n₃) hsc3
              have huy : cmpExpr (Expr.move n₁ p₁ q₁ c₁) y ≠ .gt := ihE (Expr.move n₁ p₁ q₁ c₁) (Expr.move n₂ p₂ q₂ c₂) y (by omega) huv hvy
              have hsc3u : scan1 p₃ q₃ c₃ (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := hpush (Expr.move n₁ p₁ q₁ c₁) huy
              have hwu : cmpExpr (Expr.move n₃ p₃ q₃ c₃) (Expr.move n₁ p₁ q₁ c₁) ≠ .lt := scan1_ne_lt_imp_cmp_ne_lt n₃ p₃ q₃ c₃ (Expr.move n₁ p₁ q₁ c₁) hsc3u
              rw [cmpExpr_swap]
              exact (swap_ne_gt_iff _).mpr hwu
            -- Case 3: cmpKey (Expr.move n₁ p₁ q₁ c₁) (Expr.move n₂ p₂ q₂ c₂) ≠ .gt ∧ cmpKey (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) ≠ .gt
            · -- First prove (M): scan1 p₁ q₁ c₁ (Expr.move n₃ p₃ q₃ c₃) ≠ .gt from scan1 p₁ q₁ c₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt and (Expr.move n₂ p₂ q₂ c₂) ≤ (Expr.move n₃ p₃ q₃ c₃).
              have hM_scan : scan1 p₁ q₁ c₁ (Expr.move n₃ p₃ q₃ c₃) ≠ .gt := by
                have hsc1v : scan1 p₁ q₁ c₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt := cmp_ne_gt_imp_scan1_ne_gt huv
                have hp₁v : cmpExpr p₁ (Expr.move n₂ p₂ q₂ c₂) = .lt := scan1_ne_gt_imp_p_lt hsc1v
                have hp₁w : cmpExpr p₁ (Expr.move n₃ p₃ q₃ c₃) = .lt := ihE_lt_le p₁ (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) (by omega) hp₁v hvw
                have hsc2v : scan2 q₁ c₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt := scan1_ne_gt_imp_scan2_ne_gt hsc1v
                unfold scan1; rw [hp₁w]
                unfold scan2 at hsc2v ⊢
                cases hq₁v : cmpExpr q₁ (Expr.move n₂ p₂ q₂ c₂) with
                | gt => simp [hq₁v] at hsc2v
                | eq =>
                  simp only [hq₁v] at hsc2v
                  have hc₁0 : c₁ = [] := by
                    cases c₁ with
                    | nil => rfl
                    | cons _ _ => simp [cnfIsNilOrd] at hsc2v
                  subst hc₁0
                  have hq₁w : cmpExpr q₁ (Expr.move n₃ p₃ q₃ c₃) ≠ .gt := ihE q₁ (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) (by omega) (by simp [hq₁v]) hvw
                  cases hq₁w' : cmpExpr q₁ (Expr.move n₃ p₃ q₃ c₃) with
                  | gt => exact absurd hq₁w' hq₁w
                  | eq => simp [cnfIsNilOrd]
                  | lt => simp [cmpCnfExpr_nil]
                | lt =>
                  simp only [hq₁v] at hsc2v
                  have hq₁w : cmpExpr q₁ (Expr.move n₃ p₃ q₃ c₃) = .lt := ihE_lt_le q₁ (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) (by omega) hq₁v hvw
                  rw [hq₁w]
                  cases c₁ with
                  | nil => simp [cmpCnfExpr_nil]
                  | cons hd₁ rest₁ =>
                    rcases hd₁ with ⟨o₁, e₁⟩
                    cases o₁ with
                    | none => simp [cmpCnfExpr_none]
                    | some a₁ =>
                      have ha₁_wt : a₁.wt < (Expr.move n₁ p₁ q₁ ((some a₁, e₁) :: rest₁)).wt := lt_trans (head_wt_lt a₁ e₁ rest₁) hc₁
                      rw [cmpCnfExpr_some] at hsc2v ⊢
                      cases ha₁v : cmpExpr a₁ (Expr.move n₂ p₂ q₂ c₂) with
                      | gt => simp [ha₁v] at hsc2v
                      | lt =>
                        rw [ihE_lt_le a₁ (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) (by omega) ha₁v hvw]; simp
                      | eq =>
                        simp only [ha₁v] at hsc2v
                        have he₁0 : ¬ (0 : NONote) < e₁ := by
                          intro hpos; simp [hpos] at hsc2v
                        have hrest₁0 : rest₁ = [] := by
                          simp only [he₁0, ↓reduceIte] at hsc2v
                          cases rest₁ with
                          | nil => rfl
                          | cons _ _ => simp at hsc2v
                        subst hrest₁0
                        have ha₁w : cmpExpr a₁ (Expr.move n₃ p₃ q₃ c₃) ≠ .gt :=
                          ihE a₁ (Expr.move n₂ p₂ q₂ c₂) (Expr.move n₃ p₃ q₃ c₃) (by omega) (by simp [ha₁v]) hvw
                        cases ha₁w' : cmpExpr a₁ (Expr.move n₃ p₃ q₃ c₃) with
                        | gt => exact absurd ha₁w' ha₁w
                        | lt => simp
                        | eq => simp [he₁0]
              -- Now unfold cmpExpr (Expr.move n₁ p₁ q₁ c₁) (Expr.move n₃ p₃ q₃ c₃) and dispatch on the key comparison (n₁, p₁, q₁) vs (n₃, p₃, q₃):
              unfold cmpKey at hk12 hk23
              have hn12 : n₁ ≤ n₂ := by
                by_contra h; push Not at h
                have : ¬ n₁ < n₂ := by omega
                simp [this, h] at hk12
              have hn23 : n₂ ≤ n₃ := by
                by_contra h; push Not at h
                have : ¬ n₂ < n₃ := by omega
                simp [this, h] at hk23
              rw [cmpExpr_move_move_scan]
              by_cases h13 : n₁ < n₃
              · simp only [h13, ↓reduceIte]; exact hM_scan
              · have h31 : ¬ n₃ < n₁ := by omega
                have hn12_eq : n₁ = n₂ := by omega
                have hn23_eq : n₂ = n₃ := by omega
                have h12_nlt : ¬ n₁ < n₂ := by omega
                have h21_nlt : ¬ n₂ < n₁ := by omega
                have h23_nlt : ¬ n₂ < n₃ := by omega
                have h32_nlt : ¬ n₃ < n₂ := by omega
                simp only [h12_nlt, h21_nlt, ↓reduceIte] at hk12
                simp only [h23_nlt, h32_nlt, ↓reduceIte] at hk23
                simp only [h13, h31, ↓reduceIte]
                have hp12 : cmpExpr p₁ p₂ ≠ .gt := by
                  cases h : cmpExpr p₁ p₂ <;> simp [h] at hk12 ⊢
                have hp23 : cmpExpr p₂ p₃ ≠ .gt := by
                  cases h : cmpExpr p₂ p₃ <;> simp [h] at hk23 ⊢
                have hp13 : cmpExpr p₁ p₃ ≠ .gt := ihE p₁ p₂ p₃ (by omega) hp12 hp23
                cases hp13' : cmpExpr p₁ p₃ with
                | gt => exact absurd hp13' hp13
                | lt => exact scan1_ne_gt_imp_scan2_ne_gt hM_scan
                | eq =>
                  -- p₁ ≡ p₃ forces p₁ ≡ p₂ and p₂ ≡ p₃:
                  have hp12_eq : cmpExpr p₁ p₂ = .eq := by
                    cases h : cmpExpr p₁ p₂ with
                    | eq => rfl
                    | gt => exact absurd h hp12
                    | lt =>
                      have := ihE_lt_le p₁ p₂ p₃ (by omega) h hp23
                      simp [hp13'] at this
                  have hp23_eq : cmpExpr p₂ p₃ = .eq := by
                    cases h : cmpExpr p₂ p₃ with
                    | eq => rfl
                    | gt => exact absurd h hp23
                    | lt =>
                      have := ihE_le_lt p₁ p₂ p₃ (by omega) hp12 h
                      simp [hp13'] at this
                  simp only [hp12_eq] at hk12
                  simp only [hp23_eq] at hk23
                  have hq13 : cmpExpr q₁ q₃ ≠ .gt := ihE q₁ q₂ q₃ (by omega) hk12 hk23
                  cases hq13' : cmpExpr q₁ q₃ with
                  | gt => exact absurd hq13' hq13
                  | lt => exact scan1_ne_gt_imp_scan3_ne_gt hM_scan
                  | eq =>
                    have hq12_eq : cmpExpr q₁ q₂ = .eq := by
                      cases h : cmpExpr q₁ q₂ with
                      | eq => rfl
                      | gt => exact absurd h hk12
                      | lt =>
                        have := ihE_lt_le q₁ q₂ q₃ (by omega) h hk23
                        simp [hq13'] at this
                    have hq23_eq : cmpExpr q₂ q₃ = .eq := by
                      cases h : cmpExpr q₂ q₃ with
                      | eq => rfl
                      | gt => exact absurd h hk23
                      | lt =>
                        have := ihE_le_lt q₁ q₂ q₃ (by omega) hk12 h
                        simp [hq13'] at this
                    rw [cmpExpr_move_move_scan] at huv hvw
                    simp only [h12_nlt, h21_nlt, ↓reduceIte, hp12_eq, hq12_eq] at huv
                    simp only [h23_nlt, h32_nlt, ↓reduceIte, hp23_eq, hq23_eq] at hvw
                    exact cmpCnf_trans_le_of_ih ihE c₁ c₂ c₃ (by omega) huv hvw

/-- (T) Full transitivity of `cmpExpr` (non-strict) on all raw expressions. -/
theorem cmpExpr_trans_le {u v w : Expr}
    (huv : cmpExpr u v ≠ .gt) (hvw : cmpExpr v w ≠ .gt) : cmpExpr u w ≠ .gt :=
  trans_aux (u.wt + v.wt + w.wt) u v w le_rfl huv hvw

/-- (T) Strict-left transitivity of `cmpExpr` on all raw expressions. -/
theorem cmpExpr_trans_lt_le {u v w : Expr}
    (huv : cmpExpr u v = .lt) (hvw : cmpExpr v w ≠ .gt) : cmpExpr u w = .lt := by
  by_contra hne
  have hwu : cmpExpr w u ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
  have hvu : cmpExpr v u ≠ .gt := cmpExpr_trans_le hvw hwu
  have huv' : cmpExpr u v ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hvu
  exact huv' huv

/-- (T) Strict-right transitivity of `cmpExpr` on all raw expressions. -/
theorem cmpExpr_trans_le_lt {u v w : Expr}
    (huv : cmpExpr u v ≠ .gt) (hvw : cmpExpr v w = .lt) : cmpExpr u w = .lt := by
  by_contra hne
  have hwu : cmpExpr w u ≠ .gt := by rw [cmpExpr_swap]; exact (swap_ne_gt_iff _).mpr hne
  have hwv : cmpExpr w v ≠ .gt := cmpExpr_trans_le hwu huv
  have hvw' : cmpExpr v w ≠ .lt := by rw [cmpExpr_swap]; exact (swap_ne_lt_iff _).mpr hwv
  exact hvw' hvw

/-- (T) Strict transitivity of `cmpExpr` on all raw expressions. -/
theorem cmpExpr_trans_lt {u v w : Expr}
    (huv : cmpExpr u v = .lt) (hvw : cmpExpr v w = .lt) : cmpExpr u w = .lt :=
  cmpExpr_trans_lt_le huv (by simp [hvw])

/-- (T) Equivalence transitivity of `cmpExpr` on all raw expressions. -/
theorem cmpExpr_trans_eq {u v w : Expr}
    (huv : cmpExpr u v = .eq) (hvw : cmpExpr v w = .eq) : cmpExpr u w = .eq := by
  have h1 : cmpExpr u w ≠ .gt := cmpExpr_trans_le (v := v) (by simp [huv]) (by simp [hvw])
  have h2 : cmpExpr w u ≠ .gt :=
    cmpExpr_trans_le (by rw [cmpExpr_swap, hvw]; decide) (by rw [cmpExpr_swap, huv]; decide)
  cases h : cmpExpr u w with
  | eq => rfl
  | gt => exact absurd h h1
  | lt => rw [cmpExpr_swap, h] at h2; exact absurd rfl h2

/-- (T) Full transitivity of `cmpCnf` (non-strict) on all raw sums. -/
theorem cmpCnf_trans_le {c₁ c₂ c₃ : Cnf}
    (h12 : cmpCnf c₁ c₂ ≠ .gt) (h23 : cmpCnf c₂ c₃ ≠ .gt) : cmpCnf c₁ c₃ ≠ .gt :=
  cmpCnf_trans_le_of_ih (M := cnfWt c₁ + cnfWt c₂ + cnfWt c₃)
    (fun _ _ _ _ => cmpExpr_trans_le) c₁ c₂ c₃ le_rfl h12 h23

/-- (T) Strict-left transitivity of `cmpCnf` on all raw sums. -/
theorem cmpCnf_trans_lt_le {c₁ c₂ c₃ : Cnf}
    (h12 : cmpCnf c₁ c₂ = .lt) (h23 : cmpCnf c₂ c₃ ≠ .gt) : cmpCnf c₁ c₃ = .lt := by
  by_contra hne
  have h31 : cmpCnf c₃ c₁ ≠ .gt := by rw [cmpCnf_swap]; exact (swap_ne_gt_iff _).mpr hne
  have h21 : cmpCnf c₂ c₁ ≠ .gt := cmpCnf_trans_le h23 h31
  have h12' : cmpCnf c₁ c₂ ≠ .lt := by rw [cmpCnf_swap]; exact (swap_ne_lt_iff _).mpr h21
  exact h12' h12

/-- (T) Strict-right transitivity of `cmpCnf` on all raw sums. -/
theorem cmpCnf_trans_le_lt {c₁ c₂ c₃ : Cnf}
    (h12 : cmpCnf c₁ c₂ ≠ .gt) (h23 : cmpCnf c₂ c₃ = .lt) : cmpCnf c₁ c₃ = .lt := by
  by_contra hne
  have h31 : cmpCnf c₃ c₁ ≠ .gt := by rw [cmpCnf_swap]; exact (swap_ne_gt_iff _).mpr hne
  have h32 : cmpCnf c₃ c₂ ≠ .gt := cmpCnf_trans_le h31 h12
  have h23' : cmpCnf c₂ c₃ ≠ .lt := by rw [cmpCnf_swap]; exact (swap_ne_lt_iff _).mpr h32
  exact h23' h23

/-- (T) Strict transitivity of `cmpCnf` on all raw sums. -/
theorem cmpCnf_trans_lt {c₁ c₂ c₃ : Cnf}
    (h12 : cmpCnf c₁ c₂ = .lt) (h23 : cmpCnf c₂ c₃ = .lt) : cmpCnf c₁ c₃ = .lt :=
  cmpCnf_trans_lt_le h12 (by simp [h23])

/-- Mixed-chain transitivity: `c₁ ≤ c₂` and `c₂ ≤ v` imply `c₁ ≤ v`. -/
theorem cmpCnf_cmpCnfExpr_trans_le {c₁ c₂ : Cnf} {v : Expr}
    (h12 : cmpCnf c₁ c₂ ≠ .gt) (h2v : cmpCnfExpr c₂ v ≠ .gt) : cmpCnfExpr c₁ v ≠ .gt := by
  rw [cmpCnfExpr_eq_cmpCnf] at h2v ⊢
  exact cmpCnf_trans_le h12 h2v

/-- Mixed-chain transitivity: `c ≤ u` and `u ≤ v` imply `c ≤ v`. -/
theorem cmpCnfExpr_cmpExpr_trans_le {c : Cnf} {u v : Expr}
    (hcu : cmpCnfExpr c u ≠ .gt) (huv : cmpExpr u v ≠ .gt) : cmpCnfExpr c v ≠ .gt := by
  rw [cmpCnfExpr_eq_cmpCnf] at hcu ⊢
  rw [cmpExpr_eq_cmpCnf] at huv
  exact cmpCnf_trans_le hcu huv

/-! ## 5. (Mono) Raw monotonicity and congruence of `Expr.move` -/

theorem move_mono {n₁ n₂ : ℕ} {p₁ p₂ q₁ q₂ : Expr} {c₁ c₂ : Cnf}
    (hn : n₁ ≤ n₂) (hp : cmpExpr p₁ p₂ ≠ .gt) (hq : cmpExpr q₁ q₂ ≠ .gt)
    (hc : cmpCnf c₁ c₂ ≠ .gt) :
    cmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) ≠ .gt := by
  have hp₁v : cmpExpr p₁ (Expr.move n₂ p₂ q₂ c₂) = .lt := cmpExpr_trans_le_lt hp (parts_p_lt n₂ p₂ q₂ c₂)
  have hq₁v : cmpExpr q₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt := cmpExpr_trans_le hq (parts_q_le n₂ p₂ q₂ c₂)
  have hc₁v : cmpCnfExpr c₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt := cmpCnf_cmpCnfExpr_trans_le hc (parts_c_le n₂ p₂ q₂ c₂)
  have hsc1 : scan1 p₁ q₁ c₁ (Expr.move n₂ p₂ q₂ c₂) ≠ .gt := by
    unfold scan1; rw [hp₁v]
    unfold scan2
    cases hq₁v' : cmpExpr q₁ (Expr.move n₂ p₂ q₂ c₂) with
    | gt => exact absurd hq₁v' hq₁v
    | lt => exact hc₁v
    | eq =>
      have hq₂v_eq : cmpExpr q₂ (Expr.move n₂ p₂ q₂ c₂) = .eq := by
        cases hq₂v' : cmpExpr q₂ (Expr.move n₂ p₂ q₂ c₂) with
        | eq => rfl
        | gt => exact absurd hq₂v' (parts_q_le n₂ p₂ q₂ c₂)
        | lt =>
          have := cmpExpr_trans_le_lt hq hq₂v'
          simp [hq₁v'] at this
      have hc₂0 : c₂ = [] := parts_q_eq_imp_c_nil hq₂v_eq
      subst hc₂0
      cases c₁ with
      | nil => simp [cnfIsNilOrd]
      | cons _ _ => simp [cmpCnf_cons_nil] at hc
  rw [cmpExpr_move_move_scan]
  by_cases h12 : n₁ < n₂
  · simp only [h12, ↓reduceIte]; exact hsc1
  · have h21 : ¬ n₂ < n₁ := by omega
    simp only [h12, h21, ↓reduceIte]
    cases hp' : cmpExpr p₁ p₂ with
    | gt => exact absurd hp' hp
    | lt => exact scan1_ne_gt_imp_scan2_ne_gt hsc1
    | eq =>
      cases hq' : cmpExpr q₁ q₂ with
      | gt => exact absurd hq' hq
      | lt => exact scan1_ne_gt_imp_scan3_ne_gt hsc1
      | eq => exact hc

theorem move_congr {n : ℕ} {p₁ p₂ q₁ q₂ : Expr} {c₁ c₂ : Cnf}
    (hp : cmpExpr p₁ p₂ = .eq) (hq : cmpExpr q₁ q₂ = .eq) (hc : cmpCnf c₁ c₂ = .eq) :
    cmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) = .eq := by
  have h1 : cmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) ≠ .gt :=
    move_mono le_rfl (by simp [hp]) (by simp [hq]) (by simp [hc])
  have h2 : cmpExpr (.move n p₂ q₂ c₂) (.move n p₁ q₁ c₁) ≠ .gt :=
    move_mono le_rfl (by rw [cmpExpr_swap, hp]; decide)
      (by rw [cmpExpr_swap, hq]; decide) (by rw [cmpCnf_swap, hc]; decide)
  cases h : cmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) with
  | eq => rfl
  | gt => exact absurd h h1
  | lt => rw [cmpExpr_swap, h] at h2; exact absurd rfl h2

/-! ## 6. (L1) Total preorder on `Mixed` and strict order of `Normal.before` -/

theorem mixed_cmp_refl (u : Mixed) : u.cmp u = .eq :=
  cmpExpr_refl (u.toExpr 0)

theorem mixed_cmp_swap (u v : Mixed) : u.cmp v = (v.cmp u).swap :=
  cmpExpr_swap (u.toExpr 0) (v.toExpr 0)

theorem mixed_cmp_trans_le {u v w : Mixed}
    (huv : u.cmp v ≠ .gt) (hvw : v.cmp w ≠ .gt) : u.cmp w ≠ .gt :=
  cmpExpr_trans_le huv hvw

theorem mixed_cmp_trans_lt {u v w : Mixed}
    (huv : u.cmp v = .lt) (hvw : v.cmp w = .lt) : u.cmp w = .lt :=
  cmpExpr_trans_lt huv hvw

theorem mixed_cmp_trans_lt_le {u v w : Mixed}
    (huv : u.cmp v = .lt) (hvw : v.cmp w ≠ .gt) : u.cmp w = .lt :=
  cmpExpr_trans_lt_le huv hvw

theorem mixed_cmp_trans_le_lt {u v w : Mixed}
    (huv : u.cmp v ≠ .gt) (hvw : v.cmp w = .lt) : u.cmp w = .lt :=
  cmpExpr_trans_le_lt huv hvw

theorem mixed_cmp_trans_eq {u v w : Mixed}
    (huv : u.cmp v = .eq) (hvw : v.cmp w = .eq) : u.cmp w = .eq :=
  cmpExpr_trans_eq huv hvw

/-- Rank-free irreflexivity of `Normal.before` on `Code B` for every base `B`. -/
theorem before_irrefl (B : LogicUnity.TrackA.Raw.Pat) (u : Normal.Code B) : ¬ Normal.before u u := by
  unfold Normal.before
  rw [mixed_cmp_refl]
  decide

/-- Rank-free asymmetry of `Normal.before` on `Code B` for every base `B`. -/
theorem before_asymm (B : LogicUnity.TrackA.Raw.Pat) {u v : Normal.Code B} (h : Normal.before u v) : ¬ Normal.before v u := by
  unfold Normal.before at h ⊢
  rw [mixed_cmp_swap, h]
  decide

/-- Rank-free transitivity of `Normal.before` on `Code B` for every base `B` (L1). -/
theorem before_trans (B : LogicUnity.TrackA.Raw.Pat) {u v w : Normal.Code B}
    (huv : Normal.before u v) (hvw : Normal.before v w) : Normal.before u w :=
  mixed_cmp_trans_lt huv hvw

/-- Rank-free `IsStrictOrder` instance for `Normal.before` on `Code B` for every base `B`. -/
theorem before_isStrictOrder (B : LogicUnity.TrackA.Raw.Pat) : IsStrictOrder (Normal.Code B) Normal.before := by
  haveI : Std.Irrefl (Normal.before (B := B)) := ⟨before_irrefl B⟩
  haveI : IsTrans (Normal.Code B) (Normal.before (B := B)) := ⟨fun _ _ _ => before_trans B⟩
  exact ⟨⟩

/-- Rank-free comparability of `Normal.before` whenever `unpack u` and `unpack v` are not cmp-equal. -/
theorem before_trichotomous_of_cmp_ne_eq (B : LogicUnity.TrackA.Raw.Pat) {u v : Normal.Code B}
    (h : (Normal.unpack u).cmp (Normal.unpack v) ≠ .eq) : Normal.before u v ∨ Normal.before v u := by
  unfold Normal.before
  cases hc : (Normal.unpack u).cmp (Normal.unpack v) with
  | eq => exact absurd hc h
  | lt => exact Or.inl rfl
  | gt => exact Or.inr (by rw [mixed_cmp_swap, hc]; rfl)

#print axioms fuel_indep
#print axioms cmpExpr_swap
#print axioms cmpExpr_refl
#print axioms cmpCnf_swap
#print axioms cmpCnf_refl
#print axioms scan1_gt_imp_cmp_gt
#print axioms scan1_eq_imp_cmp_ne_lt
#print axioms parts_p_lt
#print axioms parts_q_le
#print axioms parts_q_eq_imp_c_nil
#print axioms parts_c_le
#print axioms cmpExpr_trans_le
#print axioms cmpExpr_trans_lt
#print axioms cmpCnf_trans_le
#print axioms cmpCnf_trans_lt
#print axioms move_mono
#print axioms move_congr
#print axioms before_irrefl
#print axioms before_asymm
#print axioms before_trans
#print axioms before_isStrictOrder

end LogicUnity.CrossRepo.GeminiFiniteProofL1
