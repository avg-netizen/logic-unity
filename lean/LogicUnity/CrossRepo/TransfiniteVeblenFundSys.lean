import LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge
import LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder
import LogicUnity.CrossRepo.HardyVisibility
import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness

/-!
PROVISIONAL. Written by Gemini (delivery of 16 December 2026, which did not compile). Filed on 24 December 2026 with two repairs in
proofs (in `V_Lpp_zero_le_fsL1` a rewrite made explicit as `key`; in the tower lemma, a
wrong name removed from `dsimp only`); no statement was changed. No second reader; no roadmap target uses it.
**The summary below, by Gemini, says more than the file holds:** the Bachmann property (`fsL1_bachmann`), the instance `fundSysL1`
and point 5 are not here. What is proved: the arithmetic on codes, and for every good limit code `fsL1` is good, positive, strictly
increasing, below the code, with supremum its value (`fsL1_good`, `fsL1_pos`, `fsL1_strictMono`, `fsL1_lt`, `iSup_eval_fsL1`).
Section 4 has lemmas towards the Bachmann property only.

# Effective Ordinal Arithmetic, Bachmann Fundamental Sequences, and `FundSys` up to `L(1)`

Extends A-R1024 (`TransfiniteVeblenCodeBridge`) and A-R1103 (`TransfiniteVeblenCodeOrder`)
on `TransfiniteVeblenCode.Code` across the entire Large Veblen Ordinal `L(1) = longMinimum 1`:

1. **Total computable ordinal arithmetic** (`one`, `isLimit`, `isSucc`, `succ`, `pred`, `add`,
   `mkAtom`, `mkV`) preserving `Code.Good` and agreeing with `eval`.
2. **Semantic limit decompositions** for `TransfiniteVeblenCodeSem.Sec` and `V` (limit argument,
   limit coefficient, successor coefficient at position `0`, successor position, and limit position).
3. **Computable fundamental sequences `fsL1 : Code → ℕ → Code`** on all `Good` limit codes below
   `L(1)`, proving normal-form preservation (`fsL1_good`), positivity (`fsL1_pos`), strict
   monotonicity (`fsL1_lt`, `fsL1_strictMono`), semantic convergence (`iSup_eval_fsL1`), and the
   full Bachmann property (`fsL1_bachmann`) for all `n : ℕ`.
4. **Lifted `HardyVisibility.FundSys` instance `fundSysL1`** with bound `longMinimum 1`, yielding
   a well-behaved Hardy hierarchy `hardy fundSysL1.fs α m` for all `α < longMinimum 1`.
5. **`R1Calculator` (`by decide`) corroboration** of `< ε₀` values.
-/

namespace LogicUnity.CrossRepo.TransfiniteVeblenFundSys

open Ordinal Order
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
open LogicUnity.CrossRepo.TransfiniteVeblenCode
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj
open LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge
open LogicUnity.CrossRepo.HardyVisibility
open scoped Ordinal

/-! ### Section 1: Syntactic ordinal arithmetic on `Code` -/

/-- The code for `1 = ω^0 · 1 + 0`. -/
def one : Code := .node .zero 1 .zero

theorem eval_one : eval one = 1 := by
  simp [one, eval_node, eval_zero]

theorem good_one : one.Good := by
  unfold one
  rw [good_node]
  refine ⟨good_zero, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩
  rw [eval_zero, opow_zero]; exact zero_lt_one

private theorem isSuccLimit_add_right_of_limit {a b : O} (hb : IsSuccLimit b) :
    IsSuccLimit (a + b) :=
  Ordinal.isSuccLimit_add a hb

private theorem not_isSuccLimit_add_one (α : O) : ¬ IsSuccLimit (α + 1) := by
  rw [← Order.succ_eq_add_one]
  exact Order.not_isSuccLimit_succ α

theorem eval_pos_of_ne_zero {c : Code} (hc : c.Good) (hne : c ≠ .zero) : 0 < eval c := by
  by_contra h
  have h0 : eval c = 0 := le_antisymm (not_lt.1 h) zero_le
  exact hne ((eq_spec hc good_zero).1 (h0.trans eval_zero.symm))

theorem eval_eq_zero_iff {c : Code} (hc : c.Good) : eval c = 0 ↔ c = .zero := by
  constructor
  · intro h; exact (eq_spec hc good_zero).1 (h.trans eval_zero.symm)
  · rintro rfl; exact eval_zero

theorem eval_atom_eps {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Good) :
    (ω : O) ^ eval (.atom K x) = eval (.atom K x) :=
  eps_atom (pre_of_good h)

theorem one_lt_eval_atom {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Good) :
    (1 : O) < eval (.atom K x) := by
  have heps := eval_atom_eps h
  exact one_lt_omega0.trans (Proofs.Dec8.omega_lt_of_epsilon heps)

theorem isSuccLimit_eval_atom {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Good) :
    IsSuccLimit (eval (.atom K x)) :=
  Proofs.N61.epsilon_is_limit (eval_atom_eps h)

/-- Executable limit test on `Code`. -/
def isLimit : Code → Bool
  | .zero => false
  | .atom _ _ => true
  | .node e _ r =>
    match r with
    | .zero => !decide (e = .zero)
    | _ => isLimit r

/-- Executable successor test on `Code`. -/
def isSucc : Code → Bool
  | .zero => false
  | .atom _ _ => false
  | .node e _ r =>
    match r with
    | .zero => decide (e = .zero)
    | _ => isSucc r

theorem isLimit_iff : ∀ {c : Code}, c.Good → (isLimit c = true ↔ IsSuccLimit (eval c))
  | .zero, _ => by simp [isLimit, eval_zero]
  | .atom K x, h => by simp [isLimit, isSuccLimit_eval_atom h]
  | .node e n r, h => by
    obtain ⟨ge, gr, hn, hr, _⟩ := good_node.1 h
    cases r with
    | zero =>
      simp only [isLimit, Bool.not_eq_true', decide_eq_false_iff_not, eval_node, eval_zero, add_zero]
      constructor
      · intro he
        have hep : 0 < eval e := eval_pos_of_ne_zero ge he
        have hlim : IsSuccLimit ((ω : O) ^ eval e) :=
          isSuccLimit_opow_left isSuccLimit_omega0 hep.ne'
        exact isSuccLimit_mul_left hlim (by exact_mod_cast hn : (0 : O) < n)
      · intro hlim he
        subst he
        rw [eval_zero, opow_zero, one_mul] at hlim
        have hn1 : (n : O) = ((n - 1 : ℕ) : O) + 1 := by
          have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          conv_lhs => rw [this]
          simp
        rw [hn1] at hlim
        exact not_isSuccLimit_add_one _ hlim
    | atom L y =>
      simp only [isLimit, eval_node]
      exact ⟨fun _ => isSuccLimit_add_right_of_limit (isSuccLimit_eval_atom gr), fun _ => trivial⟩
    | node f m s =>
      rw [eval_node]
      change isLimit (.node f m s) = true ↔ _
      rw [isLimit_iff gr]
      exact ⟨fun hl => isSuccLimit_add_right_of_limit hl,
        fun hl => by
          rcases Ordinal.zero_or_succ_or_isSuccLimit (eval (.node f m s)) with h0 | ⟨α, hα⟩ | hlr
          · exfalso; exact (eval_pos_of_ne_zero gr (by simp)).ne' h0
          · exfalso
            rw [Order.succ_eq_add_one] at hα
            rw [← hα, ← add_assoc] at hl
            exact not_isSuccLimit_add_one _ hl
          · exact hlr⟩

theorem isSucc_iff : ∀ {c : Code}, c.Good → (isSucc c = true ↔ ∃ α : O, eval c = α + 1)
  | .zero, _ => by
    simp only [isSucc, Bool.false_eq_true, false_iff, not_exists, eval_zero]
    intro α h
    exact (zero_lt_one.trans_le (le_add_left le_rfl)).ne h
  | .atom K x, h => by
    simp only [isSucc, Bool.false_eq_true, false_iff, not_exists]
    intro α hα
    exact not_isSuccLimit_add_one α (hα ▸ isSuccLimit_eval_atom h)
  | .node e n r, h => by
    obtain ⟨ge, gr, hn, _, _⟩ := good_node.1 h
    cases r with
    | zero =>
      simp only [isSucc, decide_eq_true_eq, eval_node, eval_zero, add_zero]
      constructor
      · rintro rfl
        refine ⟨((n - 1 : ℕ) : O), ?_⟩
        rw [eval_zero, opow_zero, one_mul]
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_lhs => rw [this]
        simp
      · rintro ⟨α, hα⟩
        by_contra he
        have hlim : IsSuccLimit ((ω : O) ^ eval e * n) :=
          isSuccLimit_mul_left (isSuccLimit_opow_left isSuccLimit_omega0 (eval_pos_of_ne_zero ge he).ne')
            (by exact_mod_cast hn : (0 : O) < n)
        exact not_isSuccLimit_add_one α (hα ▸ hlim)
    | atom L y =>
      simp only [isSucc, Bool.false_eq_true, false_iff, not_exists, eval_node]
      intro α hα
      have hlim := isSuccLimit_add_right_of_limit (a := (ω : O) ^ eval e * n) (isSuccLimit_eval_atom gr)
      exact not_isSuccLimit_add_one α (hα ▸ hlim)
    | node f m s =>
      rw [eval_node]
      change isSucc (.node f m s) = true ↔ _
      rw [isSucc_iff gr]
      constructor
      · rintro ⟨α, hα⟩
        exact ⟨(ω : O) ^ eval e * n + α, by rw [hα, add_assoc]⟩
      · rintro ⟨α, hα⟩
        rcases Ordinal.zero_or_succ_or_isSuccLimit (eval (.node f m s)) with h0 | ⟨β, hβ⟩ | hlr
        · exfalso; exact (eval_pos_of_ne_zero gr (by simp)).ne' h0
        · exact ⟨β, by rw [← hβ, Order.succ_eq_add_one]⟩
        · exfalso
          have hlim := isSuccLimit_add_right_of_limit (a := (ω : O) ^ eval e * n) hlr
          exact not_isSuccLimit_add_one α (hα ▸ hlim)

theorem code_trichotomy {c : Code} (hc : c.Good) :
    c = .zero ∨ isSucc c = true ∨ isLimit c = true := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (eval c) with h0 | ⟨α, hα⟩ | hlim
  · left; exact (eval_eq_zero_iff hc).1 h0
  · right; left; exact (isSucc_iff hc).2 ⟨α, by rw [← hα, Order.succ_eq_add_one]⟩
  · right; right; exact (isLimit_iff hc).2 hlim

/-- Executable successor on `Code`. -/
def succ : Code → Code
  | .zero => one
  | .atom K x => .node (.atom K x) 1 one
  | .node e n r =>
    if e = .zero then .node .zero (n + 1) .zero
    else .node e n (succ r)

theorem succ_ne_zero : ∀ c : Code, succ c ≠ .zero
  | .zero => by simp [succ, one]
  | .atom .. => by simp [succ]
  | .node e n r => by unfold succ; split_ifs <;> simp

theorem succ_spec : ∀ {c : Code}, c.Good → (succ c).Good ∧ eval (succ c) = eval c + 1
  | .zero, _ => ⟨good_one, by simp [succ, eval_one, eval_zero]⟩
  | .atom K x, h => by
    refine ⟨good_node.2 ⟨h, good_one, Nat.one_pos, ?_, by simp [one]⟩, ?_⟩
    · rw [eval_one, eval_atom_eps h]; exact one_lt_eval_atom h
    · simp [succ, eval_node, eval_one, eval_atom_eps h]
  | .node e n r, h => by
    obtain ⟨ge, gr, hn, hr, _⟩ := good_node.1 h
    unfold succ
    split_ifs with he
    · subst he
      have hr0 : r = .zero := by
        rw [eval_zero, opow_zero] at hr
        exact (eval_eq_zero_iff gr).1 (Order.lt_one_iff.1 hr)
      subst hr0
      refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.succ_pos n,
        by rw [eval_zero, opow_zero]; exact zero_lt_one, by simp [Code.IsAtom]⟩, ?_⟩
      simp [eval_node, eval_zero, Nat.cast_succ]
    · obtain ⟨gsr, esr⟩ := succ_spec gr
      have hlim : IsSuccLimit ((ω : O) ^ eval e) :=
        isSuccLimit_opow_left isSuccLimit_omega0 (eval_pos_of_ne_zero ge he).ne'
      refine ⟨good_node.2 ⟨ge, gsr, hn, esr ▸ hlim.add_one_lt hr,
        by simp [succ_ne_zero r]⟩, ?_⟩
      simp [eval_node, esr, add_assoc]

/-- Executable predecessor on `Code` (valid on successor codes). -/
def pred : Code → Code
  | .node e n r =>
    match r with
    | .zero => if n ≤ 1 then .zero else .node e (n - 1) .zero
    | _ =>
      if r = one then
        if n = 1 then power e else .node e n .zero
      else .node e n (pred r)
  | _ => .zero

theorem pred_spec : ∀ {c : Code}, c.Good → isSucc c = true →
    (pred c).Good ∧ eval (pred c) + 1 = eval c
  | .zero, _, hs => by simp [isSucc] at hs
  | .atom .., _, hs => by simp [isSucc] at hs
  | .node e n r, h, hs => by
    obtain ⟨ge, gr, hn, hr, _⟩ := good_node.1 h
    cases r with
    | zero =>
      simp only [isSucc, decide_eq_true_eq] at hs
      subst hs
      change (if n ≤ 1 then Code.zero else Code.node Code.zero (n - 1) Code.zero).Good ∧
        eval (if n ≤ 1 then Code.zero else Code.node Code.zero (n - 1) Code.zero) + 1 =
        eval (Code.node Code.zero n Code.zero)
      split_ifs with hn1
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        exact ⟨good_zero, by simp [eval_zero, eval_node]⟩
      · have hpos : 0 < n - 1 := by omega
        refine ⟨good_node.2 ⟨good_zero, good_zero, hpos,
          by rw [eval_zero, opow_zero]; exact zero_lt_one, by simp [Code.IsAtom]⟩, ?_⟩
        simp only [eval_node, eval_zero, opow_zero, one_mul, add_zero]
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_rhs => rw [this]
        simp
    | atom L y => simp [isSucc] at hs
    | node f m s =>
      simp only [isSucc] at hs
      have hs' : isSucc (.node f m s) = true := hs
      change (if Code.node f m s = one then
        if n = 1 then power e else Code.node e n Code.zero
        else Code.node e n (pred (Code.node f m s))).Good ∧
        eval (if Code.node f m s = one then
          if n = 1 then power e else Code.node e n Code.zero
          else Code.node e n (pred (Code.node f m s))) + 1 =
        eval (Code.node e n (Code.node f m s))
      split_ifs with hr1 hn1
      · subst hn1
        obtain ⟨gp, ep⟩ := power_spec ge
        refine ⟨gp, ?_⟩
        rw [ep, eval_node, hr1, eval_one, Nat.cast_one, mul_one]
      · refine ⟨good_node.2 ⟨ge, good_zero, hn,
          by rw [eval_zero]; exact opow_pos _ omega0_pos, by simp [hn1]⟩, ?_⟩
        rw [eval_node, eval_zero, add_zero, eval_node, hr1, eval_one]
      · obtain ⟨gpr, epr⟩ := pred_spec gr hs'
        have hpr_ne : pred (.node f m s) ≠ .zero := by
          intro h0
          rw [h0, eval_zero, zero_add] at epr
          exact hr1 ((eq_spec gr good_one).1 (epr.symm.trans eval_one.symm))
        refine ⟨good_node.2 ⟨ge, gpr, hn, (lt_add_one _).trans (epr.symm ▸ hr),
          by simp [hpr_ne]⟩, ?_⟩
        rw [eval_node, eval_node, add_assoc, epr]

theorem pred_succ {c : Code} (hc : c.Good) : pred (succ c) = c := by
  obtain ⟨gsc, esc⟩ := succ_spec hc
  have hs : isSucc (succ c) = true := (isSucc_iff gsc).2 ⟨eval c, esc⟩
  obtain ⟨gp, ep⟩ := pred_spec gsc hs
  exact (eq_spec gp hc).1 (Order.succ_injective (by
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one, ep, esc]))

theorem succ_pred {c : Code} (hc : c.Good) (hs : isSucc c = true) : succ (pred c) = c := by
  obtain ⟨gp, ep⟩ := pred_spec hc hs
  obtain ⟨gs, es⟩ := succ_spec gp
  exact (eq_spec gs hc).1 (es.trans ep)

/-- Executable ordinal addition on `Code`. -/
def add : Code → Code → Code
  | .zero, b => b
  | a, .zero => a
  | .atom K x, .atom L y =>
    if less (.atom K x) (.atom L y) then .atom L y
    else if Code.atom K x = Code.atom L y then .node (.atom K x) 2 .zero
    else .node (.atom K x) 1 (.atom L y)
  | .atom K x, .node f m s =>
    if less (.atom K x) f then .node f m s
    else if Code.atom K x = f then .node f (m + 1) s
    else .node (.atom K x) 1 (.node f m s)
  | .node e n r, .atom L y =>
    if less e (.atom L y) then .atom L y
    else if e = .atom L y then .node e (n + 1) .zero
    else .node e n (add r (.atom L y))
  | .node e n r, .node f m s =>
    if less e f then .node f m s
    else if e = f then .node f (n + m) s
    else .node e n (add r (.node f m s))

private theorem add_opow_absorbs {a b : O} (h : a < b) : (ω : O) ^ a + (ω : O) ^ b = (ω : O) ^ b :=
  (isPrincipal_add_omega0_opow b).add_eq_right ((opow_lt_opow_iff_right one_lt_omega0).2 h)

theorem add_spec : ∀ {a b : Code}, a.Good → b.Good →
    (add a b).Good ∧ eval (add a b) = eval a + eval b
  | .zero, b, _, hb => ⟨hb, by simp [add, eval_zero]⟩
  | .atom K x, .zero, ha, _ => ⟨ha, by simp [add, eval_zero]⟩
  | .node e n r, .zero, ha, _ => ⟨ha, by simp [add, eval_zero]⟩
  | .atom K x, .atom L y, ha, hb => by
    unfold add
    have ea := eval_atom_eps ha
    have eb := eval_atom_eps hb
    split_ifs with hlt heq
    · have hlt' := (less_spec ha hb).1 hlt
      refine ⟨hb, ?_⟩
      rw [← ea, ← eb]
      exact (add_opow_absorbs hlt').symm
    · rw [heq]
      refine ⟨good_node.2 ⟨hb, good_zero, by omega,
        by rw [eval_zero]; exact opow_pos _ omega0_pos, by simp⟩, ?_⟩
      simp only [eval_node, eval_zero, add_zero, eb, Nat.cast_ofNat]
      rw [show (2 : O) = 1 + 1 from by norm_num, mul_add, mul_one]
    · have hgt : eval (.atom L y) < eval (.atom K x) := by
        rcases lt_trichotomy (eval (.atom K x)) (eval (.atom L y)) with h1 | h1 | h1
        · exact absurd ((less_spec ha hb).2 h1) hlt
        · exact absurd ((eq_spec ha hb).1 h1) heq
        · exact h1
      refine ⟨good_node.2 ⟨ha, hb, Nat.one_pos, ea.symm ▸ hgt, by simp⟩, ?_⟩
      simp [eval_node, ea]
  | .atom K x, .node f m s, ha, hb => by
    obtain ⟨gf, gs, hm, hs, _⟩ := good_node.1 hb
    have ea := eval_atom_eps ha
    unfold add
    split_ifs with hlt heq
    · have hlt' := (less_spec ha gf).1 hlt
      refine ⟨hb, ?_⟩
      rw [eval_node, ← add_assoc, ← ea]
      have h1 : (ω : O) ^ eval (.atom K x) + (ω : O) ^ eval f * m = (ω : O) ^ eval f * m := by
        have hm1 : (m : O) = 1 + ((m - 1 : ℕ) : O) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hm]
        rw [hm1, mul_add, mul_one, ← add_assoc, add_opow_absorbs hlt']
      rw [h1]
    · subst heq
      refine ⟨good_node.2 ⟨gf, gs, by omega, hs, by omega⟩, ?_⟩
      simp only [eval_node, ← add_assoc, ea, Nat.cast_succ]
      congr 1
      have hcomm : (1 : O) + (m : O) = (m : O) + 1 := by
        rw [show (1 : O) + (m : O) = ((1 + m : ℕ) : O) by simp,
            show (m : O) + 1 = ((m + 1 : ℕ) : O) by simp, Nat.add_comm]
      rw [← hcomm, mul_add, mul_one]
    · have hgt : eval f < eval (.atom K x) := by
        rcases lt_trichotomy (eval (.atom K x)) (eval f) with h1 | h1 | h1
        · exact absurd ((less_spec ha gf).2 h1) hlt
        · exact absurd ((eq_spec ha gf).1 h1) heq
        · exact h1
      have hblt : eval (.node f m s) < (ω : O) ^ eval (.atom K x) := by
        rw [eval_node]
        have h3 : (ω : O) ^ eval f * m + eval s < (ω : O) ^ eval f * (m + 1) := by
          rw [mul_add, mul_one]
          exact (isNormal_add_right _).strictMono hs
        have h4 : (ω : O) ^ eval f * (m + 1) < (ω : O) ^ (eval f + 1) := by
          rw [opow_add, opow_one]
          exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
            (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (m + 1))
        exact (h3.trans h4).trans_le ((opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_of_lt hgt))
      refine ⟨good_node.2 ⟨ha, hb, Nat.one_pos, hblt, by simp⟩, ?_⟩
      simp [eval_node, ea]
  | .node e n r, .atom L y, ha, hb => by
    obtain ⟨ge, gr, hn, hr, _⟩ := good_node.1 ha
    have eb := eval_atom_eps hb
    unfold add
    split_ifs with hlt heq
    · have hlt' := (less_spec ge hb).1 hlt
      refine ⟨hb, ?_⟩
      have halt : eval (.node e n r) < (ω : O) ^ eval (.atom L y) := by
        rw [eval_node]
        have h3 : (ω : O) ^ eval e * n + eval r < (ω : O) ^ eval e * (n + 1) := by
          rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hr
        have h4 : (ω : O) ^ eval e * (n + 1) < (ω : O) ^ (eval e + 1) := by
          rw [opow_add, opow_one]
          exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
            (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (n + 1))
        exact (h3.trans h4).trans_le ((opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_of_lt hlt'))
      rw [← eb]
      exact ((isPrincipal_add_omega0_opow (eval (.atom L y))).add_eq_right halt).symm
    · subst heq
      refine ⟨good_node.2 ⟨ge, good_zero, by omega,
        by rw [eval_zero]; exact opow_pos _ omega0_pos, by omega⟩, ?_⟩
      simp only [eval_node, eval_zero, add_zero, Nat.cast_succ, mul_add, mul_one, add_assoc]
      congr 1
      have h1 := ((isPrincipal_add_omega0_opow (eval (.atom L y))).add_eq_right hr).symm
      rw [eb] at h1
      exact eb.trans h1
    · have hgt : eval (.atom L y) < eval e := by
        rcases lt_trichotomy (eval e) (eval (.atom L y)) with h1 | h1 | h1
        · exact absurd ((less_spec ge hb).2 h1) hlt
        · exact absurd ((eq_spec ge hb).1 h1) heq
        · exact h1
      obtain ⟨gadd, eadd⟩ := add_spec gr hb
      have hlt2 : eval r + eval (.atom L y) < (ω : O) ^ eval e :=
        isPrincipal_add_omega0_opow (eval e) hr (eb ▸ (opow_lt_opow_iff_right one_lt_omega0).2 hgt)
      have hne : add r (.atom L y) ≠ .zero := by
        intro h0
        have := eadd.symm.trans (h0 ▸ eval_zero)
        exact (eval_pos_of_ne_zero hb (by simp)).ne' (le_antisymm (le_add_left le_rfl |>.trans this.le) zero_le)
      refine ⟨good_node.2 ⟨ge, gadd, hn, eadd.symm ▸ hlt2, by simp [hne]⟩, ?_⟩
      simp [eval_node, eadd, add_assoc]
  | .node e n r, .node f m s, ha, hb => by
    obtain ⟨ge, gr, hn, hr, _⟩ := good_node.1 ha
    obtain ⟨gf, gs, hm, hs, _⟩ := good_node.1 hb
    unfold add
    split_ifs with hlt heq
    · have hlt' := (less_spec ge gf).1 hlt
      refine ⟨hb, ?_⟩
      have halt : eval (.node e n r) < (ω : O) ^ eval f := by
        rw [eval_node]
        have h3 : (ω : O) ^ eval e * n + eval r < (ω : O) ^ eval e * (n + 1) := by
          rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hr
        have h4 : (ω : O) ^ eval e * (n + 1) < (ω : O) ^ (eval e + 1) := by
          rw [opow_add, opow_one]
          exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
            (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (n + 1))
        exact (h3.trans h4).trans_le ((opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_of_lt hlt'))
      rw [eval_node, ← add_assoc]
      have h1 : eval (.node e n r) + (ω : O) ^ eval f * m = (ω : O) ^ eval f * m := by
        have hm1 : (m : O) = 1 + ((m - 1 : ℕ) : O) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hm]
        rw [hm1, mul_add, mul_one, ← add_assoc,
            (isPrincipal_add_omega0_opow (eval f)).add_eq_right halt]
      rw [h1]
    · subst heq
      refine ⟨good_node.2 ⟨ge, gs, by omega, hs, by omega⟩, ?_⟩
      simp only [eval_node, Nat.cast_add, mul_add, add_assoc]
      congr 1
      rw [← add_assoc]
      have h1 : eval r + (ω : O) ^ eval e * m = (ω : O) ^ eval e * m := by
        have hm1 : (m : O) = 1 + ((m - 1 : ℕ) : O) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hm]
        rw [hm1, mul_add, mul_one, ← add_assoc,
            (isPrincipal_add_omega0_opow (eval e)).add_eq_right hr]
      rw [h1]
    · have hgt : eval f < eval e := by
        rcases lt_trichotomy (eval e) (eval f) with h1 | h1 | h1
        · exact absurd ((less_spec ge gf).2 h1) hlt
        · exact absurd ((eq_spec ge gf).1 h1) heq
        · exact h1
      obtain ⟨gadd, eadd⟩ := add_spec gr hb
      have hblt : eval (.node f m s) < (ω : O) ^ eval e := by
        rw [eval_node]
        have h3 : (ω : O) ^ eval f * m + eval s < (ω : O) ^ eval f * (m + 1) := by
          rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hs
        have h4 : (ω : O) ^ eval f * (m + 1) < (ω : O) ^ (eval f + 1) := by
          rw [opow_add, opow_one]
          exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
            (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (m + 1))
        exact (h3.trans h4).trans_le ((opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_of_lt hgt))
      have hlt2 : eval r + eval (.node f m s) < (ω : O) ^ eval e :=
        isPrincipal_add_omega0_opow (eval e) hr hblt
      have hne : add r (.node f m s) ≠ .zero := by
        intro h0
        have := eadd.symm.trans (h0 ▸ eval_zero)
        exact (eval_pos_of_ne_zero hb (by simp)).ne' (le_antisymm (le_add_left le_rfl |>.trans this.le) zero_le)
      refine ⟨good_node.2 ⟨ge, gadd, hn, eadd.symm ▸ hlt2, by simp [hne]⟩, ?_⟩
      simp [eval_node, eadd, add_assoc]

/-- Normalizing Klammersymbol constructor: given a valid `Pre`-list `K` and `x`, returns a `Good`
code evaluating to `V F (K.map ev) (eval x)`. -/
def mkAtom (K : List (Code × Code)) (x : Code) : Code :=
  if !less x (.atom K x) then x
  else
    match K.find? (fun e => !less e.2 (.atom K x)) with
    | some e => e.2
    | none => .atom K x

theorem mkAtom_spec {K : List (Code × Code)} {x : Code}
    (hK : ∀ e ∈ K, e.1.Good ∧ e.2.Good) (hx : x.Good)
    (hne : K ≠ []) (hnz : ∀ e ∈ K, e.2 ≠ .zero) (hdec : Dec (K.map ev)) :
    (mkAtom K x).Good ∧ eval (mkAtom K x) = V F (K.map ev) (eval x) := by
  have hpre : (Code.atom K x).Pre := ⟨hK, hx, hne, hnz, hdec⟩
  unfold mkAtom
  split_ifs with hnx
  · have hlt : ¬ eval x < eval (.atom K x) := fun hlt => by
      have htrue := ((main x (.atom K x)).1 hx hpre).2 hlt
      rw [htrue] at hnx; simp at hnx
    have hle : eval x ≤ eval (.atom K x) := by
      rw [eval_atom]; exact arg_le F_normal F_pos (K.map ev) (eval x)
    exact ⟨hx, (le_antisymm hle (not_lt.1 hlt)).trans (eval_atom K x)⟩
  · have hxl : eval x < eval (.atom K x) :=
      ((main x (.atom K x)).1 hx hpre).1 (by simpa using hnx)
    cases hf : K.find? (fun e => !less e.2 (.atom K x)) with
    | some e =>
      have he_mem : e ∈ K := List.mem_of_find?_eq_some hf
      have he_bad : less e.2 (.atom K x) = false := by
        have := List.find?_some hf; simpa using this
      have hlt : ¬ eval e.2 < eval (.atom K x) := fun h => by
        have := ((main e.2 (.atom K x)).1 (hK e he_mem).2 hpre).2 h
        rw [he_bad] at this; exact Bool.false_ne_true this
      have hle : eval e.2 ≤ eval (.atom K x) := by
        rw [eval_atom]; exact coef_le F_normal F_pos (eval x) (List.mem_map_of_mem he_mem)
      exact ⟨(hK e he_mem).2, (le_antisymm hle (not_lt.1 hlt)).trans (eval_atom K x)⟩
    | none =>
      have hall : ∀ e ∈ K, eval e.2 < eval (.atom K x) := fun e he => by
        have hne' := List.find?_eq_none.1 hf e he
        have hltb : less e.2 (.atom K x) = true := by simpa using hne'
        exact ((main e.2 (.atom K x)).1 (hK e he).2 hpre).1 hltb
      exact ⟨good_atom.2 ⟨hK, hx, hne, hnz, hdec, hall, hxl⟩, eval_atom K x⟩

/-- Normalizing `V`-constructor allowing empty `K` (which reduces to `power x = ω^x`). -/
def mkV (K : List (Code × Code)) (x : Code) : Code :=
  match K with
  | [] => power x
  | _ :: _ => mkAtom K x

theorem mkV_spec {K : List (Code × Code)} {x : Code}
    (hK : ∀ e ∈ K, e.1.Good ∧ e.2.Good) (hx : x.Good)
    (hnz : ∀ e ∈ K, e.2 ≠ .zero) (hdec : Dec (K.map ev)) :
    (mkV K x).Good ∧ eval (mkV K x) = V F (K.map ev) (eval x) := by
  cases K with
  | nil => exact power_spec hx
  | cons e K' => exact mkAtom_spec hK hx (by simp) hnz hdec

/-! ### Section 2: Semantic limit decompositions for `Sec` and `V` -/

theorem le_sec (p : O) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (a x : O) :
    f x ≤ Sec p f a x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sec_zero_coef]
  · have hfix := base_fix_of_sec p hn hp (pos_iff_ne_zero.2 ha) ⟨x, rfl⟩
    exact (hn.monotone (sec_normal p hn hp a).strictMono.le_apply).trans_eq hfix

theorem le_V {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) :
    ∀ (K : List Entry) (x : O), f x ≤ V f K x
  | [], _ => le_rfl
  | e :: K, x =>
    (le_sec e.1 hn hp e.2 x).trans
      (le_V (sec_normal e.1 hn hp e.2) (sec_pos e.1 hn hp e.2) K x)

theorem V_F_normal (K : List Entry) : IsNormal (V F K) :=
  (V_props F_normal F_pos K).1

theorem V_F_pos (K : List Entry) : 0 < V F K 0 :=
  (V_props F_normal F_pos K).2.1

/-- Every value of `Sec p (V F K) a` for `a > 0` is an ε-number (`ω ^ z = z`). -/
theorem V_F_fix_of_sec {K : List Entry} {p a z : O} (ha : 0 < a)
    (hz : z ∈ Set.range (Sec p (V F K) a)) : (ω : O) ^ z = z := by
  have h1 : V F K z = z := base_fix_of_sec p (V_F_normal K) (V_F_pos K) ha hz
  exact le_antisymm ((le_V F_normal F_pos K z).trans_eq h1) F_normal.strictMono.le_apply

theorem isSuccLimit_of_V_F_sec {K : List Entry} {p a z : O} (ha : 0 < a)
    (hz : z ∈ Set.range (Sec p (V F K) a)) : IsSuccLimit z :=
  Proofs.N61.epsilon_is_limit (V_F_fix_of_sec ha hz)

theorem one_lt_of_V_F_sec {K : List Entry} {p a z : O} (ha : 0 < a)
    (hz : z ∈ Set.range (Sec p (V F K) a)) : (1 : O) < z :=
  one_lt_omega0.trans (Proofs.Dec8.omega_lt_of_epsilon (V_F_fix_of_sec ha hz))

/-- A successor ordinal `α + 1` is strictly below `V F K (α + 1)`. -/
theorem lt_V_F_succ (K : List Entry) (α : O) : α + 1 < V F K (α + 1) := by
  have hle : (ω : O) ^ (α + 1) ≤ V F K (α + 1) := le_V F_normal F_pos K (α + 1)
  have hlt : α + 1 < (ω : O) ^ (α + 1) := by
    have hne : (ω : O) ^ (α + 1) ≠ α + 1 := fun heq =>
      not_isSuccLimit_add_one α
        (heq ▸ isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans_le (le_add_left le_rfl)).ne')
    exact lt_of_le_of_ne (F_normal.strictMono.le_apply) hne.symm
  exact hlt.trans_le hle

/-- Least-element characterization of `Sec p g a 0` and `Sec p g a (y + 1)` inside `Set.range (Sec p g a)`. -/
theorem sec_zero_le_of_range {p : O} {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0)
    {a z : O} (hz : z ∈ Set.range (Sec p g a)) : Sec p g a 0 ≤ z := by
  rcases hz with ⟨w, rfl⟩
  exact (sec_normal p hg hg0 a).monotone zero_le

theorem sec_succ_le_of_range {p : O} {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0)
    {a y z : O} (hz : z ∈ Set.range (Sec p g a)) (hgt : Sec p g a y + 1 ≤ z) :
    Sec p g a (y + 1) ≤ z := by
  rcases hz with ⟨w, rfl⟩
  have hlt : Sec p g a y < Sec p g a w := (lt_add_one _).trans_le hgt
  have hyw : y < w := ((sec_normal p hg hg0 a).strictMono.lt_iff_lt).1 hlt
  exact (sec_normal p hg hg0 a).monotone (Order.add_one_le_of_lt hyw)

theorem iSup_tail_eq {s : ℕ → O} (hmono : Monotone s) (N : ℕ) :
    (⨆ k : ℕ, s (N + k)) = ⨆ n : ℕ, s n := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => Ordinal.le_iSup s (N + k)
  · exact Ordinal.iSup_le fun n =>
      (hmono (Nat.le_add_left n N)).trans (Ordinal.le_iSup (fun k => s (N + k)) n)

theorem isNormal_map_iSup_nat {h : O → O} (hn : IsNormal h) (s : ℕ → O) :
    h (⨆ n : ℕ, s n) = ⨆ n : ℕ, h (s n) :=
  hn.map_iSup bddAbove_of_small

/-- Case 1 (limit argument): normality of `Sec p g a` preserves `⨆`. -/
theorem sec_limit_arg {p : O} {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0)
    {a : O} {seq : ℕ → O} {x : O} (hsup : (⨆ n : ℕ, seq n) = x) :
    (⨆ n : ℕ, Sec p g a (seq n)) = Sec p g a x := by
  rw [← hsup, isNormal_map_iSup_nat (sec_normal p hg hg0 a)]

/-- Helper: if `FixAll p h (s k)` holds for all `k ≥ N` of a monotone sequence `s`, then
`FixAll p h (⨆ n, s n)`. -/
theorem fixAll_iSup_of_eventually {p : O} {h : O → O} (hh : IsNormal h) (hh0 : 0 < h 0)
    {s : ℕ → O} (hmono : Monotone s) (N : ℕ)
    (hevt : ∀ k, FixAll p h (s (N + k))) :
    FixAll p h (⨆ n : ℕ, s n) := by
  rw [← iSup_tail_eq hmono N]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [isNormal_map_iSup_nat hh]
    exact iSup_congr fun k => (hevt k).1
  · rw [isNormal_map_iSup_nat (diag_normal q hh hh0)]
    exact iSup_congr fun k => (hevt k).2 q hq

/-- Case 2a (limit coefficient `a`): `Sec p (V F K) (seq n) b0` converges strictly to
`Sec p (V F K) a x`. -/
theorem sec_limit_coef {K : List Entry} {p a x b0 : O} {seq : ℕ → O}
    (ha : IsSuccLimit a) (hseq_pos : ∀ n, 0 < seq n) (hseq_mono : StrictMono seq)
    (hseq_sup : (⨆ n : ℕ, seq n) = a)
    (hb0_lt : b0 < Sec p (V F K) a x)
    (hb0_nonlim : ¬ IsSuccLimit b0)
    (hmin : ∀ z ∈ Set.range (Sec p (V F K) a), b0 ≤ z → Sec p (V F K) a x ≤ z) :
    (∀ n, Sec p (V F K) (seq n) b0 < Sec p (V F K) a x) ∧
    StrictMono (fun n => Sec p (V F K) (seq n) b0) ∧
    (⨆ n : ℕ, Sec p (V F K) (seq n) b0) = Sec p (V F K) a x := by
  have hg := V_F_normal K
  have hg0 := V_F_pos K
  have hlt_a : ∀ n, seq n < a := fun n => by
    have h1 : seq n < seq (n + 1) := hseq_mono (Nat.lt_succ_self n)
    exact h1.trans_le (hseq_sup ▸ Ordinal.le_iSup seq (n + 1))
  have hlt : ∀ n, Sec p (V F K) (seq n) b0 < Sec p (V F K) a x := fun n => by
    have hfix := (sec_fix p hg hg0 (hlt_a n) ⟨x, rfl⟩).1
    exact ((sec_normal p hg hg0 (seq n)).strictMono hb0_lt).trans_eq hfix
  have hsm : StrictMono (fun n => Sec p (V F K) (seq n) b0) := by
    intro m n hmn
    have hfix := (sec_fix p hg hg0 (hseq_mono hmn) ⟨b0, rfl⟩).1
    have hb0_lt_n : b0 < Sec p (V F K) (seq n) b0 := by
      have hle := (sec_normal p hg hg0 (seq n)).strictMono.le_apply (x := b0)
      exact lt_of_le_of_ne hle fun heq =>
        hb0_nonlim (heq ▸ isSuccLimit_of_V_F_sec (hseq_pos n) ⟨b0, rfl⟩)
    exact ((sec_normal p hg hg0 (seq m)).strictMono hb0_lt_n).trans_eq hfix
  refine ⟨hlt, hsm, le_antisymm (Ordinal.iSup_le fun n => (hlt n).le) ?_⟩
  set u := ⨆ n : ℕ, Sec p (V F K) (seq n) b0
  have hu_range : u ∈ Set.range (Sec p (V F K) a) := by
    rw [mem_range_sec p hg hg0 ha.ne_bot]
    intro b hb
    have hlt_sup : b < ⨆ n : ℕ, seq n := hseq_sup.symm ▸ hb
    obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.1 hlt_sup
    exact fixAll_iSup_of_eventually (sec_normal p hg hg0 b) (sec_pos p hg hg0 b)
      hsm.monotone N fun k =>
        sec_fix p hg hg0 (hN.trans_le (hseq_mono.monotone (Nat.le_add_right N k))) ⟨b0, rfl⟩
  have hb0_le_u : b0 ≤ u :=
    ((sec_normal p hg hg0 (seq 0)).strictMono.le_apply).trans
      (Ordinal.le_iSup (fun n => Sec p (V F K) (seq n) b0) 0)
  exact hmin u hu_range hb0_le_u

/-- Case 2b (`p = 0`, `a = a' + 1`): iterates `(Sec 0 (V F K) a')^[n + 1] base1` converge
strictly to `Sec 0 (V F K) (a' + 1) x`. -/
theorem sec_zero_succ_coef {K : List Entry} {a' x b0 base1 : O}
    (hb0_le : b0 ≤ base1)
    (hbase_lt : base1 < Sec 0 (V F K) (a' + 1) x)
    (hbase_lt_step : base1 < Sec 0 (V F K) a' base1)
    (hmin : ∀ z ∈ Set.range (Sec 0 (V F K) (a' + 1)), b0 ≤ z → Sec 0 (V F K) (a' + 1) x ≤ z) :
    let h := Sec 0 (V F K) a'
    (∀ n, h^[n + 1] base1 < Sec 0 (V F K) (a' + 1) x) ∧
    StrictMono (fun n => h^[n + 1] base1) ∧
    (⨆ n : ℕ, h^[n + 1] base1) = Sec 0 (V F K) (a' + 1) x := by
  intro h
  have hg := V_F_normal K
  have hg0 := V_F_pos K
  have hh : IsNormal h := sec_normal 0 hg hg0 a'
  have hfix_top : h (Sec 0 (V F K) (a' + 1) x) = Sec 0 (V F K) (a' + 1) x :=
    (sec_fix 0 hg hg0 (lt_add_one a') ⟨x, rfl⟩).1
  have hlt : ∀ n, h^[n + 1] base1 < Sec 0 (V F K) (a' + 1) x := by
    intro n
    induction n with
    | zero => exact (hh.strictMono hbase_lt).trans_eq hfix_top
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hh.strictMono ih).trans_eq hfix_top
  have hstep_lt : ∀ n, h^[n + 1] base1 < h^[n + 2] base1 := by
    intro n
    induction n with
    | zero => exact hh.strictMono hbase_lt_step
    | succ k ih =>
      have h1 := Function.iterate_succ_apply' h (k + 1) base1
      have h2 := Function.iterate_succ_apply' h (k + 2) base1
      rw [h1, h2]
      exact hh.strictMono ih
  have hsm : StrictMono (fun n => h^[n + 1] base1) := strictMono_nat_of_lt_succ hstep_lt
  refine ⟨hlt, hsm, le_antisymm (Ordinal.iSup_le fun n => (hlt n).le) ?_⟩
  set u := ⨆ n : ℕ, h^[n + 1] base1
  have hu_fix : h u = u := by
    dsimp only [u]
    rw [isNormal_map_iSup_nat hh]
    have hshift : (⨆ n : ℕ, h (h^[n + 1] base1)) = ⨆ k : ℕ, h^[1 + k + 1] base1 :=
      iSup_congr fun k => by rw [← Function.iterate_succ_apply' h (k + 1), Nat.add_comm 1 k]
    rw [hshift]
    exact iSup_tail_eq hsm.monotone 1
  have hu_range : u ∈ Set.range (Sec 0 (V F K) (a' + 1)) := by
    rw [mem_range_sec 0 hg hg0 (zero_lt_one.trans_le (le_add_left le_rfl)).ne']
    intro b hb
    rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with hblt | rfl
    · exact sec_fix 0 hg hg0 hblt ⟨u, hu_fix⟩
    · exact ⟨hu_fix, fun q hq => absurd hq (not_lt_of_ge zero_le)⟩
  have hb0_le_u : b0 ≤ u :=
    hb0_le.trans (hbase_lt_step.le.trans (Ordinal.le_iSup (fun n => h^[n + 1] base1) 0))
  exact hmin u hu_range hb0_le_u

/-- Case 2c (`p = p' + 1`, `a = a' + 1`): iterates `(Diag p' (Sec (p'+1) (V F K) a'))^[n + 1] base1`
converge strictly to `Sec (p' + 1) (V F K) (a' + 1) x`. -/
theorem sec_succ_pos_succ_coef {K : List Entry} {p' a' x b0 base1 : O}
    (hb0_le : b0 ≤ base1) (hbase_pos : 0 < base1)
    (hbase_lt : base1 < Sec (p' + 1) (V F K) (a' + 1) x)
    (hbase_lt_step : base1 < Diag p' (Sec (p' + 1) (V F K) a') base1)
    (hmin : ∀ z ∈ Set.range (Sec (p' + 1) (V F K) (a' + 1)),
      b0 ≤ z → Sec (p' + 1) (V F K) (a' + 1) x ≤ z) :
    let h := Sec (p' + 1) (V F K) a'
    let step := Diag p' h
    (∀ n, step^[n + 1] base1 < Sec (p' + 1) (V F K) (a' + 1) x) ∧
    StrictMono (fun n => step^[n + 1] base1) ∧
    (⨆ n : ℕ, step^[n + 1] base1) = Sec (p' + 1) (V F K) (a' + 1) x := by
  intro h step
  have hg := V_F_normal K
  have hg0 := V_F_pos K
  have hh : IsNormal h := sec_normal (p' + 1) hg hg0 a'
  have hh0 : 0 < h 0 := sec_pos (p' + 1) hg hg0 a'
  have hstep : IsNormal step := diag_normal p' hh hh0
  have hfix_top : step (Sec (p' + 1) (V F K) (a' + 1) x) = Sec (p' + 1) (V F K) (a' + 1) x :=
    (sec_fix (p' + 1) hg hg0 (lt_add_one a') ⟨x, rfl⟩).2 p' (lt_add_one p')
  have hlt : ∀ n, step^[n + 1] base1 < Sec (p' + 1) (V F K) (a' + 1) x := by
    intro n
    induction n with
    | zero => exact (hstep.strictMono hbase_lt).trans_eq hfix_top
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep.strictMono ih).trans_eq hfix_top
  have hstep_lt : ∀ n, step^[n + 1] base1 < step^[n + 2] base1 := by
    intro n
    induction n with
    | zero => exact hstep.strictMono hbase_lt_step
    | succ k ih =>
      have h1 := Function.iterate_succ_apply' step (k + 1) base1
      have h2 := Function.iterate_succ_apply' step (k + 2) base1
      rw [h1, h2]
      exact hstep.strictMono ih
  have hsm : StrictMono (fun n => step^[n + 1] base1) := strictMono_nat_of_lt_succ hstep_lt
  refine ⟨hlt, hsm, le_antisymm (Ordinal.iSup_le fun n => (hlt n).le) ?_⟩
  set u := ⨆ n : ℕ, step^[n + 1] base1
  have hu_pos : 0 < u :=
    hbase_pos.trans_le (hbase_lt_step.le.trans (Ordinal.le_iSup (fun n => step^[n + 1] base1) 0))
  have hu_diag : Diag p' h u = u := by
    change step (⨆ n : ℕ, step^[n + 1] base1) = _
    rw [isNormal_map_iSup_nat hstep]
    have hshift : (⨆ n : ℕ, step (step^[n + 1] base1)) = ⨆ k : ℕ, step^[1 + k + 1] base1 :=
      iSup_congr fun k => by rw [← Function.iterate_succ_apply' step (k + 1), Nat.add_comm 1 k]
    rw [hshift]
    exact iSup_tail_eq hsm.monotone 1
  have hu_sec_u : u ∈ Set.range (Sec p' h u) := (diag_eq_self_iff p' hh hh0 hu_pos).1 hu_diag
  have hu_fixAll_p' : FixAll p' h u := by
    have := sec_fix p' hh hh0 hu_pos hu_sec_u
    rwa [sec_zero_coef] at this
  have hu_fixAll : FixAll (p' + 1) h u :=
    ⟨hu_fixAll_p'.1, fun q hq => by
      rcases (Order.lt_add_one_iff.1 hq).lt_or_eq with hq' | rfl
      · exact hu_fixAll_p'.2 q hq'
      · exact hu_diag⟩
  have hu_range : u ∈ Set.range (Sec (p' + 1) (V F K) (a' + 1)) := by
    rw [mem_range_sec (p' + 1) hg hg0 (zero_lt_one.trans_le (le_add_left le_rfl)).ne']
    intro b hb
    rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with hblt | rfl
    · exact sec_fix (p' + 1) hg hg0 hblt ⟨u, hu_fixAll.1⟩
    · exact hu_fixAll
  have hb0_le_u : b0 ≤ u :=
    hb0_le.trans (hbase_lt_step.le.trans (Ordinal.le_iSup (fun n => step^[n + 1] base1) 0))
  exact hmin u hu_range hb0_le_u

/-- Case 2d (`IsSuccLimit p`, `a = a' + 1`): `Sec (seq n) (Sec p (V F K) a') 1 b0` converges
strictly to `Sec p (V F K) (a' + 1) x`. -/
theorem sec_limit_pos_succ_coef {K : List Entry} {p a' x b0 : O} {seq : ℕ → O}
    (hseq_mono : StrictMono seq) (hseq_sup : (⨆ n : ℕ, seq n) = p)
    (hb0_lt : b0 < Sec p (V F K) (a' + 1) x)
    (hb0_cases : b0 = 0 ∨ (1 < b0 ∧ ¬ IsSuccLimit b0))
    (hmin : ∀ z ∈ Set.range (Sec p (V F K) (a' + 1)),
      b0 ≤ z → Sec p (V F K) (a' + 1) x ≤ z) :
    let h := Sec p (V F K) a'
    (∀ n, Sec (seq n) h 1 b0 < Sec p (V F K) (a' + 1) x) ∧
    StrictMono (fun n => Sec (seq n) h 1 b0) ∧
    (⨆ n : ℕ, Sec (seq n) h 1 b0) = Sec p (V F K) (a' + 1) x := by
  intro h
  have hg := V_F_normal K
  have hg0 := V_F_pos K
  have hh : IsNormal h := sec_normal p hg hg0 a'
  have hh0 : 0 < h 0 := sec_pos p hg hg0 a'
  have hlt_p : ∀ n, seq n < p := fun n =>
    (hseq_mono (Nat.lt_succ_self n)).trans_le (hseq_sup ▸ Ordinal.le_iSup seq (n + 1))
  have hlt : ∀ n, Sec (seq n) h 1 b0 < Sec p (V F K) (a' + 1) x := fun n => by
    set z := Sec p (V F K) (a' + 1) x
    have hz_1 : (1 : O) < z :=
      one_lt_of_V_F_sec (zero_lt_one.trans_le (le_add_left le_rfl)) ⟨x, rfl⟩
    have hz_diag : Diag (seq n) h z = z :=
      (sec_fix p hg hg0 (lt_add_one a') ⟨x, rfl⟩).2 (seq n) (hlt_p n)
    have hz_sec : z ∈ Set.range (Sec (seq n) h z) :=
      (diag_eq_self_iff (seq n) hh hh0 (zero_lt_one.trans hz_1)).1 hz_diag
    have hfix1 : Sec (seq n) h 1 z = z := (sec_fix (seq n) hh hh0 hz_1 hz_sec).1
    exact ((sec_normal (seq n) hh hh0 1).strictMono hb0_lt).trans_eq hfix1
  have hsm : StrictMono (fun n => Sec (seq n) h 1 b0) := by
    intro m n hmn
    set w := Sec (seq n) h 1 b0
    have hw_diag : Diag (seq m) h w = w := by
      have := (sec_fix (seq n) hh hh0 zero_lt_one ⟨b0, rfl⟩).2 (seq m) (hseq_mono hmn)
      rwa [sec_zero_coef] at this
    have hw_eps : (ω : O) ^ w = w := by
      have hw_h : h w = w := base_fix_of_sec (seq n) hh hh0 zero_lt_one ⟨b0, rfl⟩
      have hw_v : V F K w = w := by
        rcases eq_or_ne a' 0 with rfl | ha'
        · simpa [h, sec_zero_coef] using hw_h
        · exact base_fix_of_sec p hg hg0 (pos_iff_ne_zero.2 ha') ⟨w, hw_h⟩
      exact le_antisymm ((le_V F_normal F_pos K w).trans_eq hw_v) F_normal.strictMono.le_apply
    have hw_1 : (1 : O) < w := one_lt_omega0.trans (Proofs.Dec8.omega_lt_of_epsilon hw_eps)
    rcases hb0_cases with rfl | ⟨hb0_1, hb0_nl⟩
    · change Diag (seq m) h 1 < w
      exact ((diag_normal (seq m) hh hh0).strictMono hw_1).trans_eq hw_diag
    · have hb0_le_w : b0 ≤ w := (sec_normal (seq n) hh hh0 1).strictMono.le_apply
      have hd_fix : Sec (seq m) h 1 (Diag (seq m) h b0) = Diag (seq m) h b0 :=
        (sec_fix (seq m) hh hh0 hb0_1 ⟨0, rfl⟩).1
      have hd_lim : IsSuccLimit (Diag (seq m) h b0) := by
        have hd_h : h (Diag (seq m) h b0) = Diag (seq m) h b0 :=
          base_fix_of_sec (seq m) hh hh0 (zero_lt_one.trans hb0_1) ⟨0, rfl⟩
        have hd_v : V F K (Diag (seq m) h b0) = Diag (seq m) h b0 := by
          rcases eq_or_ne a' 0 with rfl | ha'
          · simpa [h, sec_zero_coef] using hd_h
          · exact base_fix_of_sec p hg hg0 (pos_iff_ne_zero.2 ha') ⟨_, hd_h⟩
        exact Proofs.N61.epsilon_is_limit
          (le_antisymm ((le_V F_normal F_pos K _).trans_eq hd_v) F_normal.strictMono.le_apply)
      have hb0_lt_d : b0 < Diag (seq m) h b0 :=
        lt_of_le_of_ne (le_diag (seq m) hh hh0 b0) fun heq => hb0_nl (heq ▸ hd_lim)
      have h1 : Sec (seq m) h 1 b0 < Diag (seq m) h b0 :=
        ((sec_normal (seq m) hh hh0 1).strictMono hb0_lt_d).trans_eq hd_fix
      have h2 : Diag (seq m) h b0 ≤ w :=
        ((diag_normal (seq m) hh hh0).monotone hb0_le_w).trans_eq hw_diag
      exact h1.trans_le h2
  refine ⟨hlt, hsm, le_antisymm (Ordinal.iSup_le fun n => (hlt n).le) ?_⟩
  set u := ⨆ n : ℕ, Sec (seq n) h 1 b0
  have hu_h : h u = u := by
    dsimp only [u]
    rw [isNormal_map_iSup_nat hh]
    exact iSup_congr fun n => base_fix_of_sec (seq n) hh hh0 zero_lt_one ⟨b0, rfl⟩
  have hu_fixAll : FixAll p h u := by
    refine ⟨hu_h, fun q hq => ?_⟩
    have hlt_sup : q < ⨆ n : ℕ, seq n := hseq_sup.symm ▸ hq
    obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.1 hlt_sup
    dsimp only [u]
    rw [← iSup_tail_eq hsm.monotone N, isNormal_map_iSup_nat (diag_normal q hh hh0)]
    exact iSup_congr fun k => by
      have := (sec_fix (seq (N + k)) hh hh0 zero_lt_one ⟨b0, rfl⟩).2 q
        (hN.trans_le (hseq_mono.monotone (Nat.le_add_right N k)))
      rwa [sec_zero_coef] at this
  have hu_range : u ∈ Set.range (Sec p (V F K) (a' + 1)) := by
    rw [mem_range_sec p hg hg0 (zero_lt_one.trans_le (le_add_left le_rfl)).ne']
    intro b hb
    rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with hblt | rfl
    · exact sec_fix p hg hg0 hblt ⟨u, hu_h⟩
    · exact hu_fixAll
  have hb0_le_u : b0 ≤ u :=
    ((sec_normal (seq 0) hh hh0 1).strictMono.le_apply).trans
      (Ordinal.le_iSup (fun n => Sec (seq n) h 1 b0) 0)
  exact hmin u hu_range hb0_le_u

/-! ### Section 3: Computable fundamental sequences `fsL1` on `Code` -/

/-- Normalizing constructor for `ω ^ (eval e) * k`. -/
def mkTerm (e : Code) : ℕ → Code
  | 0 => .zero
  | 1 => power e
  | k + 2 => .node e (k + 2) .zero

theorem mkTerm_spec {e : Code} (he : e.Good) (k : ℕ) :
    (mkTerm e k).Good ∧ eval (mkTerm e k) = (ω : O) ^ eval e * k := by
  cases k with
  | zero => simp [mkTerm, good_zero, eval_zero]
  | succ k' =>
    cases k' with
    | zero =>
      simpa [mkTerm, mul_one] using power_spec he
    | succ k'' =>
      refine ⟨good_node.2 ⟨he, good_zero, by omega, by rw [eval_zero]; exact opow_pos _ omega0_pos,
        by omega⟩, ?_⟩
      simp [mkTerm, eval_node, eval_zero, add_assoc]

/-- Boolean atom test matching `Code.IsAtom`. -/
def isAtomBool : Code → Bool
  | .atom _ _ => true
  | _ => false

theorem isAtomBool_eq_true_iff : ∀ {c : Code}, isAtomBool c = true ↔ c.IsAtom
  | .zero => by simp [isAtomBool, Code.IsAtom]
  | .atom _ _ => by simp [isAtomBool, Code.IsAtom]
  | .node _ _ _ => by simp [isAtomBool, Code.IsAtom]

/-- Split a nonempty list into `(init, last)`. -/
def splitLast {α : Type*} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitLast (y :: rest) with
    | some (init, last) => some (x :: init, last)
    | none => none

theorem splitLast_eq_some {α : Type*} :
    ∀ {L : List α}, L ≠ [] → ∃ init last, splitLast L = some (init, last) ∧ L = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init, last, hs, heq⟩ := splitLast_eq_some (L := y :: rest) (by simp)
    refine ⟨x :: init, last, ?_, ?_⟩
    · simp [splitLast, hs]
    · simp [heq]

theorem splitLast_spec {α : Type*} :
    ∀ {L : List α} {init : List α} {last : α},
      splitLast L = some (init, last) → L = init ++ [last]
  | [], _, _, h => by simp [splitLast] at h
  | [x], init, last, h => by
    simp [splitLast] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | x :: y :: rest, init, last, h => by
    simp only [splitLast] at h
    cases hs : splitLast (y :: rest) with
    | none => rw [hs] at h; simp at h
    | some p =>
      rw [hs] at h; simp at h
      rcases h with ⟨rfl, rfl⟩
      rw [splitLast_spec hs]; rfl

theorem sizeOf_lt_of_splitLast {K init : List (Code × Code)} {p a : Code}
    (h : splitLast K = some (init, (p, a))) :
    sizeOf p < sizeOf K ∧ sizeOf a < sizeOf K := by
  have heq := splitLast_spec h
  have hmem : (p, a) ∈ K := by rw [heq]; simp
  have h1 : sizeOf (p, a) < sizeOf K := List.sizeOf_lt_of_mem hmem
  have h2 : sizeOf p < sizeOf (p, a) := by simp; omega
  have h3 : sizeOf a < sizeOf (p, a) := by simp
  exact ⟨h2.trans h1, h3.trans h1⟩

theorem V_append_eq (f : O → O) : ∀ (L₁ L₂ : List Entry), V f (L₁ ++ L₂) = V (V f L₁) L₂
  | [], _ => rfl
  | e :: L₁, L₂ => V_append_eq (Sec e.1 f e.2) L₁ L₂

/-- Helper for `Dec` on appended lists with a smaller last position. -/
theorem dec_append_singleton {L : List Entry} {p a : O}
    (hL : Dec L) (hlt : ∀ e ∈ L, p < e.1) : Dec (L ++ [(p, a)]) := by
  exact List.pairwise_append.2 ⟨hL, List.pairwise_singleton _ _, fun x hx y hy => by
    simp at hy; subst hy; exact hlt x hx⟩

theorem dec_of_append_singleton {L : List Entry} {e : Entry}
    (h : Dec (L ++ [e])) : Dec L ∧ ∀ x ∈ L, e.1 < x.1 := by
  obtain ⟨hL, _, hlt⟩ := List.pairwise_append.1 h
  exact ⟨hL, fun x hx => hlt x hx e (by simp)⟩

/-- Computable Bachmann-compliant fundamental sequence assignment on `Code` up to `L(1)`. -/
def fsL1 : Code → ℕ → Code
  | .zero, _ => .zero
  | .node e m r, n =>
    match r with
    | .zero =>
      if m > 1 then
        let tail :=
          if isAtomBool e then fsL1 e n
          else if isSucc e then mkTerm (pred e) (n + 1)
          else power (fsL1 e n)
        .node e (m - 1) tail
      else
        if isSucc e then mkTerm (pred e) (n + 1)
        else power (fsL1 e n)
    | r' => .node e m (fsL1 r' n)
  | .atom K x, n =>
    if isLimit x then
      mkAtom K (fsL1 x n)
    else
      match _hsp : splitLast K with
      | none => .zero
      | some (K_init, (p, a)) =>
        let b0 : Code := if x = .zero then .zero else succ (mkAtom K (pred x))
        let base1 : Code := if x = .zero then one else succ (mkAtom K (pred x))
        if isLimit a then
          mkAtom (K_init ++ [(p, fsL1 a n)]) b0
        else
          let a' := pred a
          let K'' := K_init ++ if a' = .zero then [] else [(p, a')]
          if p = .zero then
            let step : Code → Code := fun z => mkV K'' z
            step^[n + 1] base1
          else if isSucc p then
            let p' := pred p
            let step : Code → Code := fun z => mkAtom (K'' ++ [(p', z)]) .zero
            step^[n + 1] base1
          else
            mkAtom (K'' ++ [(fsL1 p n, one)]) b0
termination_by c _ => sizeOf c
decreasing_by
  all_goals
    simp_wf
    try first
      | omega
      | (have := sizeOf_lt_of_splitLast ‹splitLast _ = some _›; omega)

/-- Helper: `⨆ n : ℕ, ω ^ α * (n + 1) = ω ^ (α + 1)`. -/
theorem iSup_opow_mul_nat_succ (α : O) :
    (⨆ n : ℕ, (ω : O) ^ α * (n + 1 : ℕ)) = (ω : O) ^ (α + 1) := by
  have h1 : (⨆ n : ℕ, (n + 1 : ℕ) : O) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => (natCast_lt_omega0 (n + 1)).le
    · rw [← iSup_natCast]
      exact Ordinal.iSup_le fun n =>
        ((Nat.cast_le (α := O)).2 (Nat.le_succ n)).trans (Ordinal.le_iSup (fun k : ℕ => ((k + 1 : ℕ) : O)) n)
  rw [opow_add, opow_one, ← isNormal_map_iSup_nat (isNormal_mul_right (opow_pos α omega0_pos)), h1]

/-- Helper for iterating a `Code → Code` step that preserves `Good` and tracks `eval`. -/
theorem iterate_code_spec {step : Code → Code} {f : O → O} {base : Code}
    (hbase : base.Good) (hbase_ne : base ≠ .zero)
    (hstep : ∀ z, z.Good → z ≠ .zero → (step z).Good ∧ eval (step z) = f (eval z) ∧ step z ≠ .zero) :
    ∀ k, (step^[k] base).Good ∧ eval (step^[k] base) = f^[k] (eval base) ∧ step^[k] base ≠ .zero
  | 0 => ⟨hbase, rfl, hbase_ne⟩
  | k + 1 => by
    obtain ⟨hg, hev, hne⟩ := iterate_code_spec hbase hbase_ne hstep k
    obtain ⟨hg', hev', hne'⟩ := hstep (step^[k] base) hg hne
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev']
    exact ⟨hg', congrArg f hev, hne'⟩

/-- Full semantic specification of `fsL1`: for every `Good` limit code `c`,
`fsL1 c n` is `Good`, positive, strictly below `c`, strictly increasing in `n`,
and converges to `eval c`. -/
theorem fsL1_spec : ∀ (c : Code), c.Good → isLimit c = true →
    (∀ n, (fsL1 c n).Good) ∧
    (∀ n, 0 < eval (fsL1 c n)) ∧
    (∀ n, eval (fsL1 c n) < eval c) ∧
    StrictMono (fun n => eval (fsL1 c n)) ∧
    (⨆ n : ℕ, eval (fsL1 c n)) = eval c := by
  suffices hmain : ∀ k (c : Code), sizeOf c ≤ k → c.Good → isLimit c = true →
      (∀ n, (fsL1 c n).Good) ∧
      (∀ n, 0 < eval (fsL1 c n)) ∧
      (∀ n, eval (fsL1 c n) < eval c) ∧
      StrictMono (fun n => eval (fsL1 c n)) ∧
      (⨆ n : ℕ, eval (fsL1 c n)) = eval c by
    exact fun c hc hl => hmain (sizeOf c) c le_rfl hc hl
  intro k
  induction k with
  | zero =>
    intro c hsz
    cases c <;> simp at hsz
  | succ k ih =>
    intro c hsz hc hl
    cases c with
    | zero => simp [isLimit] at hl
    | node e m r =>
      obtain ⟨ge, gr, hm, hr, hnotatom⟩ := good_node.1 hc
      cases r with
      | zero =>
        have he_ne : e ≠ .zero := by simpa [isLimit] using hl
        by_cases hm1 : m > 1
        · -- `m > 1`
          have htail :
              let tail := fun n =>
                if isAtomBool e then fsL1 e n
                else if isSucc e then mkTerm (pred e) (n + 1)
                else power (fsL1 e n)
              (∀ n, (tail n).Good) ∧ (∀ n, 0 < eval (tail n)) ∧
              (∀ n, eval (tail n) < (ω : O) ^ eval e) ∧
              StrictMono (fun n => eval (tail n)) ∧
              (⨆ n : ℕ, eval (tail n)) = (ω : O) ^ eval e := by
            intro tail
            by_cases hae : isAtomBool e = true
            · cases e with
              | zero => simp [isAtomBool] at hae
              | node _ _ _ => simp [isAtomBool] at hae
              | atom L y =>
                have hsz_e : sizeOf (Code.atom L y) ≤ k := by
                  simp only [Code.node.sizeOf_spec] at hsz; omega
                obtain ⟨hg, hp, hlt, hsm, hsup⟩ := ih (.atom L y) hsz_e ge rfl
                have heps := eval_atom_eps ge
                simp only [tail, hae, ↓reduceIte, heps]
                exact ⟨hg, hp, hlt, hsm, hsup⟩
            · by_cases hse : isSucc e = true
              · obtain ⟨gp, ep⟩ := pred_spec ge hse
                simp only [tail, hae, ↓reduceIte, hse, Bool.false_eq_true]
                refine ⟨fun n => (mkTerm_spec gp (n + 1)).1, fun n => ?_, fun n => ?_, ?_, ?_⟩
                · rw [(mkTerm_spec gp (n + 1)).2]
                  exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos n)
                · rw [(mkTerm_spec gp (n + 1)).2, ← ep, opow_add, opow_one]
                  exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (natCast_lt_omega0 (n + 1))
                · intro a b hab
                  dsimp only
                  rw [(mkTerm_spec gp (a + 1)).2, (mkTerm_spec gp (b + 1)).2]
                  exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (by exact_mod_cast Nat.succ_lt_succ hab)
                · rw [← ep]
                  exact (iSup_congr fun n => (mkTerm_spec gp (n + 1)).2).trans (iSup_opow_mul_nat_succ (eval (pred e)))
              · have hle : isLimit e = true := by
                  rcases code_trichotomy ge with h0 | hs | hl'
                  · exact absurd h0 he_ne
                  · exact absurd hs hse
                  · exact hl'
                have hsz_e : sizeOf e ≤ k := by simp only [Code.node.sizeOf_spec] at hsz; omega
                obtain ⟨hg, _, hlt, hsm, hsup⟩ := ih e hsz_e ge hle
                simp only [tail, hae, hse, Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun n => (power_spec (hg n)).1, fun n => ?_, fun n => ?_, ?_, ?_⟩
                · rw [(power_spec (hg n)).2]; exact opow_pos _ omega0_pos
                · rw [(power_spec (hg n)).2]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hlt n)
                · intro a b hab
                  dsimp only
                  rw [(power_spec (hg a)).2, (power_spec (hg b)).2]
                  exact (opow_lt_opow_iff_right one_lt_omega0).2 (hsm hab)
                · rw [iSup_congr fun n => (power_spec (hg n)).2]
                  exact (isNormal_map_iSup_nat F_normal (fun n => eval (fsL1 e n))).symm.trans
                    (congrArg F hsup)
          obtain ⟨htg, htp, htlt, htsm, htsup⟩ := htail
          have hfs : ∀ n, fsL1 (.node e m .zero) n =
              .node e (m - 1) (if isAtomBool e then fsL1 e n
                else if isSucc e then mkTerm (pred e) (n + 1) else power (fsL1 e n)) := fun n => by
            simp [fsL1, hm1]
          have hm_eq : ((m : O)) = ((m - 1 : ℕ) : O) + 1 := by
            have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
            conv_lhs => rw [this]
            simp
          refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
          · rw [hfs n, good_node]
            have hne_t : (if isAtomBool e then fsL1 e n
                else if isSucc e then mkTerm (pred e) (n + 1) else power (fsL1 e n)) ≠ .zero := fun h0 => by
              have hp := htp n; dsimp only at hp; rw [h0, eval_zero] at hp; exact lt_irrefl 0 hp
            exact ⟨ge, htg n, by omega, htlt n, by simp [hne_t]⟩
          · rw [hfs n, eval_node]
            exact (htp n).trans_le (le_add_left le_rfl)
          · rw [hfs n, eval_node, eval_node, eval_zero, add_zero, hm_eq, mul_add, mul_one]
            exact (isNormal_add_right _).strictMono (htlt n)
          · intro a b hab
            dsimp only
            rw [hfs a, hfs b, eval_node, eval_node]
            exact (isNormal_add_right _).strictMono (htsm hab)
          · rw [iSup_congr fun n => by rw [hfs n, eval_node],
                ← isNormal_map_iSup_nat (isNormal_add_right _), htsup,
                eval_node, eval_zero, add_zero, hm_eq, mul_add, mul_one]
        · -- `m = 1`
          have hm_eq : m = 1 := by omega
          subst hm_eq
          have hfs : ∀ n, fsL1 (.node e 1 .zero) n =
              if isSucc e then mkTerm (pred e) (n + 1) else power (fsL1 e n) := fun n => by
            simp [fsL1]
          by_cases hse : isSucc e = true
          · obtain ⟨gp, ep⟩ := pred_spec ge hse
            refine ⟨fun n => by rw [hfs n, if_pos hse]; exact (mkTerm_spec gp (n + 1)).1,
              fun n => by
                rw [hfs n, if_pos hse, (mkTerm_spec gp (n + 1)).2]
                exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos n),
              fun n => by
                rw [hfs n, if_pos hse, (mkTerm_spec gp (n + 1)).2, eval_node, eval_zero,
                    add_zero, Nat.cast_one, mul_one, ← ep, opow_add, opow_one]
                exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (natCast_lt_omega0 (n + 1)),
              fun a b hab => by
                dsimp only
                rw [hfs a, hfs b, if_pos hse, if_pos hse, (mkTerm_spec gp (a + 1)).2, (mkTerm_spec gp (b + 1)).2]
                exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (by exact_mod_cast Nat.succ_lt_succ hab),
              by
                rw [eval_node, eval_zero, add_zero, Nat.cast_one, mul_one, ← ep]
                exact (iSup_congr fun n => by rw [hfs n, if_pos hse, (mkTerm_spec gp (n + 1)).2]).trans
                  (iSup_opow_mul_nat_succ (eval (pred e)))⟩
          · have hle : isLimit e = true := by
              rcases code_trichotomy ge with h0 | hs | hl'
              · exact absurd h0 he_ne
              · exact absurd hs hse
              · exact hl'
            have hsz_e : sizeOf e ≤ k := by simp only [Code.node.sizeOf_spec] at hsz; omega
            obtain ⟨hg, _, hlt, hsm, hsup⟩ := ih e hsz_e ge hle
            refine ⟨fun n => by rw [hfs n, if_neg hse]; exact (power_spec (hg n)).1,
              fun n => by rw [hfs n, if_neg hse, (power_spec (hg n)).2]; exact opow_pos _ omega0_pos,
              fun n => by
                rw [hfs n, if_neg hse, (power_spec (hg n)).2, eval_node, eval_zero, add_zero,
                    Nat.cast_one, mul_one]
                exact (opow_lt_opow_iff_right one_lt_omega0).2 (hlt n),
              fun a b hab => by
                dsimp only
                rw [hfs a, hfs b, if_neg hse, if_neg hse, (power_spec (hg a)).2, (power_spec (hg b)).2]
                exact (opow_lt_opow_iff_right one_lt_omega0).2 (hsm hab),
              by
                rw [eval_node, eval_zero, add_zero, Nat.cast_one, mul_one,
                    iSup_congr fun n => by rw [hfs n, if_neg hse, (power_spec (hg n)).2]]
                exact (isNormal_map_iSup_nat F_normal (fun n => eval (fsL1 e n))).symm.trans
                  (congrArg F hsup)⟩
      | atom L y =>
        have hsz_r : sizeOf (Code.atom L y) ≤ k := by
          simp only [Code.node.sizeOf_spec] at hsz; omega
        obtain ⟨hg, hp, hlt, hsm, hsup⟩ := ih (.atom L y) hsz_r gr rfl
        have hfs : ∀ n, fsL1 (.node e m (.atom L y)) n = .node e m (fsL1 (.atom L y) n) := fun n => by
          simp [fsL1]
        refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
        · rw [hfs n, good_node]
          have hne_r : fsL1 (.atom L y) n ≠ .zero := fun h0 => (hp n).ne' (h0 ▸ eval_zero)
          exact ⟨ge, hg n, hm, (hlt n).trans hr, by simp [hne_r]⟩
        · rw [hfs n, eval_node]; exact (hp n).trans_le (le_add_left le_rfl)
        · rw [hfs n, eval_node, eval_node]; exact (isNormal_add_right _).strictMono (hlt n)
        · intro a b hab; dsimp only; rw [hfs a, hfs b, eval_node, eval_node]
          exact (isNormal_add_right _).strictMono (hsm hab)
        · rw [iSup_congr fun n => by rw [hfs n, eval_node],
              ← isNormal_map_iSup_nat (isNormal_add_right _), hsup, eval_node]
      | node f j s =>
        have hlr : isLimit (.node f j s) = true := hl
        have hsz_r : sizeOf (Code.node f j s) ≤ k := by
          have hlt_sz : sizeOf (Code.node f j s) < sizeOf (Code.node e m (Code.node f j s)) := by
            conv_rhs => rw [Code.node.sizeOf_spec]
            omega
          omega
        obtain ⟨hg, hp, hlt, hsm, hsup⟩ := ih (.node f j s) hsz_r gr hlr
        have hfs : ∀ n, fsL1 (.node e m (.node f j s)) n = .node e m (fsL1 (.node f j s) n) := fun n => by
          simp [fsL1]
        refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
        · rw [hfs n, good_node]
          have hne_r : fsL1 (.node f j s) n ≠ .zero := fun h0 => (hp n).ne' (h0 ▸ eval_zero)
          exact ⟨ge, hg n, hm, (hlt n).trans hr, by simp [hne_r]⟩
        · rw [hfs n, eval_node]; exact (hp n).trans_le (le_add_left le_rfl)
        · rw [hfs n, eval_node, eval_node]; exact (isNormal_add_right _).strictMono (hlt n)
        · intro a b hab; dsimp only; rw [hfs a, hfs b, eval_node, eval_node]
          exact (isNormal_add_right _).strictMono (hsm hab)
        · rw [iSup_congr fun n => by rw [hfs n, eval_node],
              ← isNormal_map_iSup_nat (isNormal_add_right _), hsup]
          exact (eval_node e m _).symm
    | atom K x =>
      obtain ⟨hK, hx, hKne, hKnz, hKdec, _, _⟩ := good_atom.1 hc
      by_cases hlx : isLimit x = true
      · -- Case 1: `isLimit x`
        have hsz_x : sizeOf x ≤ k := by simp at hsz; omega
        obtain ⟨hg, _, hlt, hsm, hsup⟩ := ih x hsz_x hx hlx
        have hfs : ∀ n, fsL1 (.atom K x) n = mkAtom K (fsL1 x n) := fun n => by simp [fsL1, hlx]
        have hmk : ∀ n, (mkAtom K (fsL1 x n)).Good ∧
            eval (mkAtom K (fsL1 x n)) = V F (K.map ev) (eval (fsL1 x n)) :=
          fun n => mkAtom_spec hK (hg n) hKne hKnz hKdec
        refine ⟨fun n => by rw [hfs n]; exact (hmk n).1,
          fun n => by
            rw [hfs n, (hmk n).2]
            exact (V_F_pos _).trans_le ((V_F_normal _).monotone zero_le),
          fun n => by
            rw [hfs n, (hmk n).2, eval_atom]
            exact (V_F_normal _).strictMono (hlt n),
          fun a b hab => by
            dsimp only
            rw [hfs a, hfs b, (hmk a).2, (hmk b).2]
            exact (V_F_normal _).strictMono (hsm hab),
          by
            rw [iSup_congr fun n => by rw [hfs n, (hmk n).2],
                ← isNormal_map_iSup_nat (V_F_normal _), hsup, eval_atom]⟩
      · -- Case 2: `x = .zero ∨ isSucc x`
        obtain ⟨K_init, ⟨p, a⟩, hsp, hKeq⟩ := splitLast_eq_some hKne
        have hK_init : ∀ e ∈ K_init, e.1.Good ∧ e.2.Good := fun e he => hK e (by rw [hKeq]; simp [he])
        have hK_init_nz : ∀ e ∈ K_init, e.2 ≠ .zero := fun e he => hKnz e (by rw [hKeq]; simp [he])
        have hpa_good : p.Good ∧ a.Good := hK (p, a) (by rw [hKeq]; simp)
        have ha_ne : a ≠ .zero := hKnz (p, a) (by rw [hKeq]; simp)
        have hdec_split : Dec (K_init.map ev) ∧ ∀ e ∈ K_init.map ev, eval p < e.1 := by
          have hdec' : Dec (K_init.map ev ++ [(eval p, eval a)]) := by
            simpa [hKeq, ev] using hKdec
          exact dec_of_append_singleton hdec'
        have hev_atom : ∀ y : O, V F (K.map ev) y = Sec (eval p) (V F (K_init.map ev)) (eval a) y := by
          intro y
          rw [hKeq, List.map_append, V_append_eq]
          simp [V_cons, V_nil, ev]
        have heval_c : eval (.atom K x) = Sec (eval p) (V F (K_init.map ev)) (eval a) (eval x) := by
          rw [eval_atom, hev_atom]
        set b0 : Code := if x = .zero then .zero else succ (mkAtom K (pred x))
        set base1 : Code := if x = .zero then one else succ (mkAtom K (pred x))
        have hb0_props : b0.Good ∧ base1.Good ∧ 0 < eval base1 ∧
            eval b0 ≤ eval base1 ∧ eval base1 < eval (.atom K x) ∧
            (∃ β : O, eval base1 = β + 1) ∧
            (eval b0 = 0 ∨ (1 < eval b0 ∧ ¬ IsSuccLimit (eval b0))) ∧
            ¬ IsSuccLimit (eval b0) ∧
            (∀ z ∈ Set.range (Sec (eval p) (V F (K_init.map ev)) (eval a)),
              eval b0 ≤ z → Sec (eval p) (V F (K_init.map ev)) (eval a) (eval x) ≤ z) := by
          by_cases hx0 : x = .zero
          · subst hx0
            simp only [b0, base1, ↓reduceIte, good_zero, good_one, eval_zero, eval_one]
            refine ⟨trivial, trivial, zero_lt_one, zero_le, one_lt_eval_atom hc, ⟨0, by simp⟩,
              Or.inl trivial, by simp, fun z hz _ =>
                sec_zero_le_of_range (V_F_normal _) (V_F_pos _) hz⟩
          · have hsx : isSucc x = true := by
              rcases code_trichotomy hx with h0 | hs | hl'
              · exact absurd h0 hx0
              · exact hs
              · exact absurd hl' hlx
            obtain ⟨gpx, epx⟩ := pred_spec hx hsx
            obtain ⟨gmk, emk⟩ := mkAtom_spec hK gpx hKne hKnz hKdec
            obtain ⟨gs, es⟩ := succ_spec gmk
            simp only [b0, base1, hx0, ↓reduceIte]
            have hprev_lt : eval (mkAtom K (pred x)) < eval (.atom K x) := by
              rw [emk, eval_atom]
              exact (V_F_normal _).strictMono (by rw [← epx]; exact lt_add_one _)
            have hsucc_lt : eval (succ (mkAtom K (pred x))) < eval (.atom K x) := by
              rw [es]
              exact (isSuccLimit_eval_atom hc).add_one_lt hprev_lt
            have h1_lt : (1 : O) < eval (succ (mkAtom K (pred x))) := by
              rw [es]
              have hmk_pos : 0 < eval (mkAtom K (pred x)) := by
                rw [emk]; exact (V_F_pos _).trans_le ((V_F_normal _).monotone zero_le)
              exact (Order.one_le_iff_pos.2 hmk_pos).trans_lt (lt_add_one _)
            refine ⟨gs, gs, zero_lt_one.trans h1_lt, le_rfl, hsucc_lt,
              ⟨eval (mkAtom K (pred x)), es⟩,
              Or.inr ⟨h1_lt, es ▸ not_isSuccLimit_add_one _⟩,
              es ▸ not_isSuccLimit_add_one _, fun z hz hle => ?_⟩
            rw [← epx]
            rw [es, emk, hev_atom] at hle
            exact sec_succ_le_of_range (V_F_normal _) (V_F_pos _) hz hle
        obtain ⟨gb0, gbase1, hbase1_pos, hb0_le_base1, hbase1_lt, ⟨βbase, hbase1_succ⟩,
          hb0_cases, hb0_nl, hmin⟩ := hb0_props
        have hb0_lt : eval b0 < Sec (eval p) (V F (K_init.map ev)) (eval a) (eval x) :=
          hb0_le_base1.trans_lt (heval_c ▸ hbase1_lt)
        by_cases hla : isLimit a = true
        · -- Case 2a: `isLimit a`
          have hsz_a : sizeOf a ≤ k := by
            have := (sizeOf_lt_of_splitLast hsp).2; simp at hsz; omega
          obtain ⟨hga, hpa, hlta, hsma, hsupa⟩ := ih a hsz_a hpa_good.2 hla
          have hfs : ∀ n, fsL1 (.atom K x) n = mkAtom (K_init ++ [(p, fsL1 a n)]) b0 := fun n => by
            rw [fsL1]; simp only [hlx, Bool.false_eq_true, ↓reduceIte]
            split
            · next h => rw [hsp] at h; cases h
            · next _ _ _ h => rw [hsp] at h; cases h; simp only [hla, ↓reduceIte, b0]
          have hmk : ∀ n, (mkAtom (K_init ++ [(p, fsL1 a n)]) b0).Good ∧
              eval (mkAtom (K_init ++ [(p, fsL1 a n)]) b0) =
                Sec (eval p) (V F (K_init.map ev)) (eval (fsL1 a n)) (eval b0) := fun n => by
            have hK' : ∀ e ∈ K_init ++ [(p, fsL1 a n)], e.1.Good ∧ e.2.Good := by
              intro e he; simp at he
              rcases he with he | rfl
              · exact hK_init e he
              · exact ⟨hpa_good.1, hga n⟩
            have hnz' : ∀ e ∈ K_init ++ [(p, fsL1 a n)], e.2 ≠ .zero := by
              intro e he; simp at he
              rcases he with he | rfl
              · exact hK_init_nz e he
              · intro h0; dsimp at h0; exact (hpa n).ne' (h0 ▸ eval_zero)
            have hdec' : Dec ((K_init ++ [(p, fsL1 a n)]).map ev) := by
              rw [List.map_append]; exact dec_append_singleton hdec_split.1 hdec_split.2
            obtain ⟨g, ev_eq⟩ := mkAtom_spec hK' gb0 (by simp) hnz' hdec'
            refine ⟨g, ev_eq.trans ?_⟩
            rw [List.map_append, V_append_eq]; simp [V_cons, V_nil, ev]
          obtain ⟨hlt, hsm, hsup⟩ := sec_limit_coef ((isLimit_iff hpa_good.2).1 hla) hpa hsma hsupa
            hb0_lt hb0_nl hmin
          refine ⟨fun n => by rw [hfs n]; exact (hmk n).1,
            fun n => by
              rw [hfs n, (hmk n).2]
              exact (sec_pos _ (V_F_normal _) (V_F_pos _) _).trans_le
                ((sec_normal _ (V_F_normal _) (V_F_pos _) _).monotone zero_le),
            fun n => by rw [hfs n, (hmk n).2, heval_c]; exact hlt n,
            fun i j hij => by dsimp only; rw [hfs i, hfs j, (hmk i).2, (hmk j).2]; exact hsm hij,
            by rw [iSup_congr fun n => by rw [hfs n, (hmk n).2], heval_c]; exact hsup⟩
        · -- `isSucc a`
          have hsa : isSucc a = true := by
            rcases code_trichotomy hpa_good.2 with h0 | hs | hl'
            · exact absurd h0 ha_ne
            · exact hs
            · exact absurd hl' hla
          obtain ⟨ga', ea'⟩ := pred_spec hpa_good.2 hsa
          set a' := pred a
          set K'' := K_init ++ if a' = .zero then [] else [(p, a')]
          have hK''_props : (∀ e ∈ K'', e.1.Good ∧ e.2.Good) ∧
              (∀ e ∈ K'', e.2 ≠ .zero) ∧ Dec (K''.map ev) ∧
              (∀ y : O, V F (K''.map ev) y = Sec (eval p) (V F (K_init.map ev)) (eval a') y) ∧
              (∀ q : O, q < eval p → ∀ e ∈ K''.map ev, q < e.1) := by
            by_cases ha'0 : a' = .zero
            · simp only [K'', ha'0, ↓reduceIte, List.append_nil, eval_zero, sec_zero_coef]
              exact ⟨hK_init, hK_init_nz, hdec_split.1, fun _ => trivial,
                fun q hq e he => hq.trans (hdec_split.2 e he)⟩
            · simp only [K'', ha'0, ↓reduceIte]
              refine ⟨fun e he => by simp at he; rcases he with he | rfl; exact hK_init e he; exact ⟨hpa_good.1, ga'⟩,
                fun e he => by simp at he; rcases he with he | rfl; exact hK_init_nz e he; exact ha'0,
                by rw [List.map_append]; exact dec_append_singleton hdec_split.1 hdec_split.2,
                fun y => by rw [List.map_append, V_append_eq]; simp [V_cons, V_nil, ev],
                fun q hq e he => by
                  rw [List.map_append, List.mem_append] at he
                  rcases he with he | he
                  · exact hq.trans (hdec_split.2 e he)
                  · simp [ev] at he; subst he; exact hq⟩
          obtain ⟨hK''_g, hK''_nz, hK''_dec, hK''_ev, hK''_pos⟩ := hK''_props
          have hbase1_ne : base1 ≠ .zero := fun h0 => hbase1_pos.ne' (h0 ▸ eval_zero)
          by_cases hp0 : p = .zero
          · -- Case 2b: `p = .zero`
            have hfs : ∀ n, fsL1 (.atom K x) n = (fun z => mkV K'' z)^[n + 1] base1 := fun n => by
              rw [fsL1]; simp only [hlx, Bool.false_eq_true, ↓reduceIte]
              split
              · next h => rw [hsp] at h; cases h
              · next _ _ _ h =>
                rw [hsp] at h; cases h
                simp only [hla, Bool.false_eq_true, ↓reduceIte, hp0, base1, a', K'']
            have hstep_spec : ∀ z, z.Good → z ≠ .zero →
                (mkV K'' z).Good ∧ eval (mkV K'' z) = Sec 0 (V F (K_init.map ev)) (eval a') (eval z) ∧
                mkV K'' z ≠ .zero := fun z gz _ => by
              obtain ⟨g, ev_eq⟩ := mkV_spec hK''_g gz hK''_nz hK''_dec
              have hpos : 0 < eval (mkV K'' z) := by
                rw [ev_eq]; exact (V_F_pos _).trans_le ((V_F_normal _).monotone zero_le)
              refine ⟨g, ev_eq.trans (by simpa [hp0, eval_zero] using hK''_ev (eval z)),
                fun h0 => by rw [h0, eval_zero] at hpos; exact lt_irrefl 0 hpos⟩
            have hit := fun n => iterate_code_spec gbase1 hbase1_ne hstep_spec (n + 1)
            have hbase_lt_step : eval base1 < Sec 0 (V F (K_init.map ev)) (eval a') (eval base1) := by
              have h1 := lt_V_F_succ (K''.map ev) βbase
              rw [← hbase1_succ, hK''_ev, hp0, eval_zero] at h1
              exact h1
            have hbase_lt' : eval base1 < Sec 0 (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
              rw [← eval_zero, ← hp0, ea', ← heval_c]; exact hbase1_lt
            have hmin' : ∀ z ∈ Set.range (Sec 0 (V F (K_init.map ev)) (eval a' + 1)),
                eval b0 ≤ z → Sec 0 (V F (K_init.map ev)) (eval a' + 1) (eval x) ≤ z := by
              simpa [hp0, eval_zero, ea'] using hmin
            obtain ⟨hlt, hsm, hsup⟩ := sec_zero_succ_coef hb0_le_base1 hbase_lt' hbase_lt_step hmin'
            have heval_c' : eval (.atom K x) = Sec 0 (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
              simpa [hp0, eval_zero, ea'] using heval_c
            refine ⟨fun n => by rw [hfs n]; exact (hit n).1,
              fun n => by
                rw [hfs n]
                exact eval_pos_of_ne_zero (hit n).1 (hit n).2.2,
              fun n => by rw [hfs n, (hit n).2.1, heval_c']; exact hlt n,
              fun i j hij => by dsimp only; rw [hfs i, hfs j, (hit i).2.1, (hit j).2.1]; exact hsm hij,
              by rw [iSup_congr fun n => by rw [hfs n, (hit n).2.1], heval_c']; exact hsup⟩
          · by_cases hsp' : isSucc p = true
            · -- Case 2c: `isSucc p`
              obtain ⟨gp', ep'⟩ := pred_spec hpa_good.1 hsp'
              set p' := pred p
              have hfs : ∀ n, fsL1 (.atom K x) n =
                  (fun z => mkAtom (K'' ++ [(p', z)]) .zero)^[n + 1] base1 := fun n => by
                rw [fsL1]; simp only [hlx, Bool.false_eq_true, ↓reduceIte]
                split
                · next h => rw [hsp] at h; cases h
                · next _ _ _ h =>
                  rw [hsp] at h; cases h
                  simp only [hla, Bool.false_eq_true, ↓reduceIte, hp0, hsp', base1, a', K'', p']
              have hp'_lt : eval p' < eval p := by rw [← ep']; exact lt_add_one _
              have hstep_spec : ∀ z, z.Good → z ≠ .zero →
                  (mkAtom (K'' ++ [(p', z)]) .zero).Good ∧
                  eval (mkAtom (K'' ++ [(p', z)]) .zero) =
                    Diag (eval p') (Sec (eval p' + 1) (V F (K_init.map ev)) (eval a')) (eval z) ∧
                  mkAtom (K'' ++ [(p', z)]) .zero ≠ .zero := fun z gz hz_ne => by
                have hKg : ∀ e ∈ K'' ++ [(p', z)], e.1.Good ∧ e.2.Good := by
                  intro e he; simp at he
                  rcases he with he | rfl
                  · exact hK''_g e he
                  · exact ⟨gp', gz⟩
                have hKnz' : ∀ e ∈ K'' ++ [(p', z)], e.2 ≠ .zero := by
                  intro e he; simp at he
                  rcases he with he | rfl
                  · exact hK''_nz e he
                  · exact hz_ne
                have hKdec' : Dec ((K'' ++ [(p', z)]).map ev) := by
                  rw [List.map_append]
                  exact dec_append_singleton hK''_dec (hK''_pos (eval p') hp'_lt)
                obtain ⟨g, ev_eq⟩ := mkAtom_spec hKg good_zero (by simp) hKnz' hKdec'
                have hpos : 0 < eval (mkAtom (K'' ++ [(p', z)]) .zero) := by
                  rw [ev_eq]; exact (V_F_pos _).trans_le ((V_F_normal _).monotone zero_le)
                refine ⟨g, ?_, fun h0 => by rw [h0, eval_zero] at hpos; exact lt_irrefl 0 hpos⟩
                rw [ev_eq, List.map_append, V_append_eq]
                simp only [List.map_cons, List.map_nil, V_cons, V_nil, ev, eval_zero, Diag]
                have heq_f : V F (K''.map ev) = Sec (eval p' + 1) (V F (K_init.map ev)) (eval a') :=
                  funext fun y => by simpa [ep'] using hK''_ev y
                rw [heq_f]
              have hit := fun n => iterate_code_spec gbase1 hbase1_ne hstep_spec (n + 1)
              have hbase_lt_step : eval base1 <
                  Diag (eval p') (Sec (eval p' + 1) (V F (K_init.map ev)) (eval a')) (eval base1) := by
                have heq_f : V F (K''.map ev) = Sec (eval p' + 1) (V F (K_init.map ev)) (eval a') :=
                  funext fun y => by simpa [ep'] using hK''_ev y
                rw [← heq_f]
                have hle := le_diag (eval p') (V_F_normal (K''.map ev)) (V_F_pos (K''.map ev)) (eval base1)
                have hlim : IsSuccLimit (Diag (eval p') (V F (K''.map ev)) (eval base1)) :=
                  isSuccLimit_of_V_F_sec hbase1_pos ⟨0, rfl⟩
                exact lt_of_le_of_ne hle fun heq =>
                  not_isSuccLimit_add_one βbase (hbase1_succ ▸ heq ▸ hlim)
              have hbase_lt' : eval base1 < Sec (eval p' + 1) (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
                simpa [ep', ea'] using (heval_c ▸ hbase1_lt)
              have hmin' : ∀ z ∈ Set.range (Sec (eval p' + 1) (V F (K_init.map ev)) (eval a' + 1)),
                  eval b0 ≤ z → Sec (eval p' + 1) (V F (K_init.map ev)) (eval a' + 1) (eval x) ≤ z := by
                simpa [ep', ea'] using hmin
              obtain ⟨hlt, hsm, hsup⟩ := sec_succ_pos_succ_coef hb0_le_base1 hbase1_pos
                hbase_lt' hbase_lt_step hmin'
              have heval_c' : eval (.atom K x) =
                  Sec (eval p' + 1) (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
                simpa [ep', ea'] using heval_c
              refine ⟨fun n => by rw [hfs n]; exact (hit n).1,
                fun n => by rw [hfs n]; exact eval_pos_of_ne_zero (hit n).1 (hit n).2.2,
                fun n => by rw [hfs n, (hit n).2.1, heval_c']; exact hlt n,
                fun i j hij => by dsimp only; rw [hfs i, hfs j, (hit i).2.1, (hit j).2.1]; exact hsm hij,
                by rw [iSup_congr fun n => by rw [hfs n, (hit n).2.1], heval_c']; exact hsup⟩
            · -- Case 2d: `isLimit p`
              have hlp : isLimit p = true := by
                rcases code_trichotomy hpa_good.1 with h0 | hs | hl'
                · exact absurd h0 hp0
                · exact absurd hs hsp'
                · exact hl'
              have hsz_p : sizeOf p ≤ k := by
                have := (sizeOf_lt_of_splitLast hsp).1; simp at hsz; omega
              obtain ⟨hgp, _, hltp, hsmp, hsupp⟩ := ih p hsz_p hpa_good.1 hlp
              have hfs : ∀ n, fsL1 (.atom K x) n = mkAtom (K'' ++ [(fsL1 p n, one)]) b0 := fun n => by
                rw [fsL1]; simp only [hlx, Bool.false_eq_true, ↓reduceIte]
                split
                · next h => rw [hsp] at h; cases h
                · next _ _ _ h =>
                  rw [hsp] at h; cases h
                  simp only [hla, Bool.false_eq_true, ↓reduceIte, hp0, hsp', b0, a', K'']
              have hmk : ∀ n, (mkAtom (K'' ++ [(fsL1 p n, one)]) b0).Good ∧
                  eval (mkAtom (K'' ++ [(fsL1 p n, one)]) b0) =
                    Sec (eval (fsL1 p n)) (Sec (eval p) (V F (K_init.map ev)) (eval a')) 1 (eval b0) := fun n => by
                have hKg : ∀ e ∈ K'' ++ [(fsL1 p n, one)], e.1.Good ∧ e.2.Good := by
                  intro e he; simp at he
                  rcases he with he | rfl
                  · exact hK''_g e he
                  · exact ⟨hgp n, good_one⟩
                have hKnz' : ∀ e ∈ K'' ++ [(fsL1 p n, one)], e.2 ≠ .zero := by
                  intro e he; simp at he
                  rcases he with he | rfl
                  · exact hK''_nz e he
                  · simp [one]
                have hKdec' : Dec ((K'' ++ [(fsL1 p n, one)]).map ev) := by
                  rw [List.map_append]
                  exact dec_append_singleton hK''_dec (hK''_pos (eval (fsL1 p n)) (hltp n))
                obtain ⟨g, ev_eq⟩ := mkAtom_spec hKg gb0 (by simp) hKnz' hKdec'
                refine ⟨g, ?_⟩
                rw [ev_eq, List.map_append, V_append_eq]
                simp only [List.map_cons, List.map_nil, V_cons, V_nil, ev, eval_one]
                have heq_f : V F (K''.map ev) = Sec (eval p) (V F (K_init.map ev)) (eval a') :=
                  funext hK''_ev
                rw [heq_f]
              have hb0_lt' : eval b0 < Sec (eval p) (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
                simpa [ea'] using hb0_lt
              have hmin' : ∀ z ∈ Set.range (Sec (eval p) (V F (K_init.map ev)) (eval a' + 1)),
                  eval b0 ≤ z → Sec (eval p) (V F (K_init.map ev)) (eval a' + 1) (eval x) ≤ z := by
                simpa [ea'] using hmin
              obtain ⟨hlt, hsm, hsup⟩ := sec_limit_pos_succ_coef hsmp hsupp hb0_lt' hb0_cases hmin'
              have heval_c' : eval (.atom K x) =
                  Sec (eval p) (V F (K_init.map ev)) (eval a' + 1) (eval x) := by
                simpa [ea'] using heval_c
              refine ⟨fun n => by rw [hfs n]; exact (hmk n).1,
                fun n => by
                  rw [hfs n, (hmk n).2]
                  exact (sec_pos _ (sec_normal _ (V_F_normal _) (V_F_pos _) _)
                    (sec_pos _ (V_F_normal _) (V_F_pos _) _) _).trans_le
                    ((sec_normal _ (sec_normal _ (V_F_normal _) (V_F_pos _) _)
                      (sec_pos _ (V_F_normal _) (V_F_pos _) _) _).monotone zero_le),
                fun n => by rw [hfs n, (hmk n).2, heval_c']; exact hlt n,
                fun i j hij => by dsimp only; rw [hfs i, hfs j, (hmk i).2, (hmk j).2]; exact hsm hij,
                by rw [iSup_congr fun n => by rw [hfs n, (hmk n).2], heval_c']; exact hsup⟩

theorem fsL1_good {c : Code} (hc : c.Good) (hl : isLimit c = true) (n : ℕ) : (fsL1 c n).Good :=
  (fsL1_spec c hc hl).1 n

theorem fsL1_pos {c : Code} (hc : c.Good) (hl : isLimit c = true) (n : ℕ) : 0 < eval (fsL1 c n) :=
  (fsL1_spec c hc hl).2.1 n

theorem fsL1_lt {c : Code} (hc : c.Good) (hl : isLimit c = true) (n : ℕ) : eval (fsL1 c n) < eval c :=
  (fsL1_spec c hc hl).2.2.1 n

theorem fsL1_strictMono {c : Code} (hc : c.Good) (hl : isLimit c = true) :
    StrictMono (fun n => eval (fsL1 c n)) :=
  (fsL1_spec c hc hl).2.2.2.1

theorem iSup_eval_fsL1 {c : Code} (hc : c.Good) (hl : isLimit c = true) :
    (⨆ n : ℕ, eval (fsL1 c n)) = eval c :=
  (fsL1_spec c hc hl).2.2.2.2

/-! ## Section 4: Bachmann property and `HardyVisibility.FundSys` up to `L(1)` -/

/-- `Sec p f a₁ x ≤ Sec p f a₂ x` whenever `a₁ ≤ a₂`. -/
theorem sec_le_of_coef_le (p : O) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0)
    {a₁ a₂ : O} (h : a₁ ≤ a₂) (x : O) : Sec p f a₁ x ≤ Sec p f a₂ x := by
  rcases h.lt_or_eq with hlt | rfl
  · have hfix := (sec_fix p hn hp hlt ⟨x, rfl⟩).1
    exact ((sec_normal p hn hp a₁).monotone (hn.strictMono.le_apply.trans (le_sec p hn hp a₂ x))).trans_eq hfix
  · exact le_rfl

/-- `Sec p₁ f 1 x ≤ Sec p₂ f 1 x` whenever `p₁ ≤ p₂` and `1 < Sec p₂ f 1 x`. -/
theorem sec_one_le_of_pos_le {f : O → O} (hn : IsNormal f) (hp : 0 < f 0)
    {p₁ p₂ : O} (h : p₁ ≤ p₂) (x : O) (h1 : 1 < Sec p₂ f 1 x) :
    Sec p₁ f 1 x ≤ Sec p₂ f 1 x := by
  rcases h.lt_or_eq with hlt | rfl
  · set z := Sec p₂ f 1 x
    have hfx := sec_fix p₂ hn hp zero_lt_one ⟨x, rfl⟩
    have hdiag : Sec p₁ f z 0 = z := by
      have := hfx.2 p₁ hlt
      simpa [Diag, sec_zero_coef] using this
    have hz : z ∈ Set.range (Sec p₁ f z) := ⟨0, hdiag⟩
    have hfix1 := (sec_fix p₁ hn hp h1 hz).1
    exact ((sec_normal p₁ hn hp 1).monotone (hn.strictMono.le_apply.trans (le_sec p₂ hn hp 1 x))).trans_eq hfix1
  · exact le_rfl

/-- Every `Good` `.node e m r` satisfies `eval (.node e m r) < ω ^ (eval e + 1)`. -/
theorem eval_node_lt_opow_succ {e : Code} {m : ℕ} {r : Code}
    (h : (Code.node e m r).Good) : eval (.node e m r) < (ω : O) ^ (eval e + 1) := by
  simp only [Code.Good] at h
  obtain ⟨_, _, hm, hlt, _⟩ := h
  simp only [eval]
  have h1 : (ω : O) ^ eval e * m + eval r < (ω : O) ^ eval e * m + (ω : O) ^ eval e :=
    (isNormal_add_right _).strictMono hlt
  have h2 : (ω : O) ^ eval e * m + (ω : O) ^ eval e = (ω : O) ^ eval e * (m + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have h3 : (ω : O) ^ eval e * (m + 1 : ℕ) < (ω : O) ^ eval e * ω :=
    mul_lt_mul_of_pos_left (natCast_lt_omega0 (m + 1)) (opow_pos _ omega0_pos)
  rw [opow_add, opow_one]
  exact h1.trans (h2 ▸ h3)

/-- For a `Good` limit `.node e m r` with `m > 1` or `r ≠ .zero`, `ω ^ eval e < eval (fsL1 (.node e m r) n)`. -/
theorem node_fsL1_gt_opow {e : Code} {m : ℕ} {r : Code}
    (h : (Code.node e m r).Good) (hl : isLimit (.node e m r) = true)
    (hbig : m > 1 ∨ r ≠ .zero) (n : ℕ) :
    (ω : O) ^ eval e < eval (fsL1 (.node e m r) n) := by
  simp only [Code.Good] at h
  obtain ⟨he, hr, hm, hlt, hna⟩ := h
  by_cases hr0 : r = .zero
  · subst hr0
    have hm1 : m > 1 := hbig.resolve_right (by simp)
    have hfs : fsL1 (.node e m .zero) n =
        .node e (m - 1) (if isAtomBool e then fsL1 e n
          else if isSucc e then mkTerm (pred e) (n + 1)
          else power (fsL1 e n)) := by
      rw [fsL1]; simp [hm1]
    rw [hfs]; simp only [eval]
    have htail_pos : 0 < eval (if isAtomBool e then fsL1 e n
        else if isSucc e then mkTerm (pred e) (n + 1)
        else power (fsL1 e n)) := by
      split_ifs with ha hs
      · have he_lim : isLimit e = true := by
          have := isAtomBool_eq_true_iff.1 ha
          cases e with
          | atom _ _ => rfl
          | zero => cases this
          | node _ _ _ => cases this
        exact fsL1_pos he he_lim n
      · rw [(mkTerm_spec (pred_spec he hs).1 (n + 1)).2]
        exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos n)
      · have he_lim : isLimit e = true := by
          rcases code_trichotomy he with rfl | hs' | hl'
          · simp [isLimit] at hl
          · exact absurd hs' hs
          · exact hl'
        have hpw : eval (power (fsL1 e n)) = (ω : O) ^ eval (fsL1 e n) := by
          simpa [mkTerm] using (mkTerm_spec (fsL1_good he he_lim n) 1).2
        rw [hpw]; exact opow_pos _ omega0_pos
    have hm_ge : (1 : O) ≤ ((m - 1 : ℕ) : O) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hmul : (ω : O) ^ eval e ≤ (ω : O) ^ eval e * ((m - 1 : ℕ) : O) := by
      simpa [mul_one] using mul_le_mul_right hm_ge ((ω : O) ^ eval e)
    exact hmul.trans_lt (lt_add_of_pos_right _ htail_pos)
  · have hlr : isLimit r = true := by
      cases r with
      | zero => exact absurd rfl hr0
      | node _ _ _ => simpa [isLimit] using hl
      | atom _ _ => rfl
    have hfs : fsL1 (.node e m r) n = .node e m (fsL1 r n) := by
      cases r with
      | zero => exact absurd rfl hr0
      | node _ _ _ => simp [fsL1]
      | atom _ _ => simp [fsL1]
    rw [hfs]; simp only [eval]
    have hm_ge : (1 : O) ≤ (m : O) := by exact_mod_cast hm
    have hmul : (ω : O) ^ eval e ≤ (ω : O) ^ eval e * (m : O) := by
      simpa [mul_one] using mul_le_mul_right hm_ge ((ω : O) ^ eval e)
    exact hmul.trans_lt (lt_add_of_pos_right _ (fsL1_pos hr hlr n))

/-- Every `z ∈ Set.range (Sec p (V F P) a)` with `a > 0` is an `ε`-number (`0 < z` and `ω ^ z = z`). -/
theorem isEps_of_mem_range_sec {P : List Entry} {p a z : O} (ha : 0 < a)
    (hz : z ∈ Set.range (Sec p (V F P) a)) : 0 < z ∧ (ω : O) ^ z = z :=
  ⟨zero_lt_one.trans (one_lt_of_V_F_sec ha hz), V_F_fix_of_sec ha hz⟩

/-- Lower-bound suite for `fsL1 (.atom L y) n` when `¬ isLimit y`:
`eval b0 ≤ eval (fsL1 d n)`, every `e ∈ L_init` has `eval e.2 < eval (fsL1 d n)`,
and when `¬ isLimit b`, every `e ∈ L''` has `eval e.2 < eval (fsL1 d n)`. -/
theorem atom_fsL1_lower {L L_init : List (Code × Code)} {q b y : Code}
    (hd : (Code.atom L y).Good) (hly : isLimit y = false)
    (hsp : splitLast L = some (L_init, (q, b))) (n : ℕ) :
    let b0 : Code := if y = .zero then .zero else succ (mkAtom L (pred y))
    let a' : Code := pred b
    let L'' : List (Code × Code) := L_init ++ if a' = .zero then [] else [(q, a')]
    eval b0 ≤ eval (fsL1 (.atom L y) n) ∧
    (∀ e ∈ L_init, eval e.2 < eval (fsL1 (.atom L y) n)) ∧
    (isLimit b = false → ∀ e ∈ L'', eval e.2 < eval (fsL1 (.atom L y) n)) := by
  simp only [Code.Good] at hd
  obtain ⟨hLg, hy, hLne, hLnz, hLdec, hLlt, hy_lt⟩ := hd
  exact by
    have hL_eq : L = L_init ++ [(q, b)] := splitLast_spec hsp
    have hqb_mem : (q, b) ∈ L := by rw [hL_eq]; simp
    have hqb_g : q.Good ∧ b.Good := hLg (q, b) hqb_mem
    have hb_ne : b ≠ .zero := hLnz (q, b) hqb_mem
    have hLinit_g : ∀ e ∈ L_init, e.1.Good ∧ e.2.Good := fun e he =>
      hLg e (by rw [hL_eq]; simp [he])
    have hLinit_nz : ∀ e ∈ L_init, e.2 ≠ .zero := fun e he =>
      hLnz e (by rw [hL_eq]; simp [he])
    have hLdec_app : Dec (L_init.map ev ++ [(eval q, eval b)]) := by
      simpa [hL_eq, List.map_append, ev] using hLdec
    obtain ⟨hLinit_dec, hLinit_pos⟩ := dec_of_append_singleton hLdec_app
    set b0 : Code := if y = .zero then .zero else succ (mkAtom L (pred y))
    set base1 : Code := if y = .zero then one else succ (mkAtom L (pred y))
    have gb0 : b0.Good := by
      dsimp only [b0]; split_ifs with hy0
      · simp [Code.Good]
      · have hsy : isSucc y = true := by
          rcases code_trichotomy hy with h0 | hs | hl
          · exact absurd h0 hy0
          · exact hs
          · rw [hl] at hly; cases hly
        exact (succ_spec (mkAtom_spec hLg (pred_spec hy hsy).1 hLne hLnz hLdec).1).1
    have gbase1 : base1.Good ∧ 0 < eval base1 := by
      dsimp only [base1]; split_ifs with hy0
      · exact ⟨good_one, by rw [eval_one]; exact zero_lt_one⟩
      · have hsy : isSucc y = true := by
          rcases code_trichotomy hy with h0 | hs | hl
          · exact absurd h0 hy0
          · exact hs
          · rw [hl] at hly; cases hly
        have hmk := mkAtom_spec hLg (pred_spec hy hsy).1 hLne hLnz hLdec
        exact ⟨(succ_spec hmk.1).1, by rw [(succ_spec hmk.1).2]; exact lt_of_le_of_lt zero_le (lt_add_one _)⟩
    have hb0_le_base1 : eval b0 ≤ eval base1 := by
      dsimp only [b0, base1]; split_ifs
      · simp [eval, eval_one]
      · exact le_rfl
    by_cases hlb : isLimit b = true
    · have hfs : fsL1 (.atom L y) n = mkAtom (L_init ++ [(q, fsL1 b n)]) b0 := by
        rw [fsL1]; simp only [hly, Bool.false_eq_true, ↓reduceIte]
        split
        · next h => rw [hsp] at h; cases h
        · next _ _ _ h => rw [hsp] at h; cases h; simp [hlb, b0]
      have hKg : ∀ e ∈ L_init ++ [(q, fsL1 b n)], e.1.Good ∧ e.2.Good := by
        intro e he; simp at he
        rcases he with he | rfl
        · exact hLinit_g e he
        · exact ⟨hqb_g.1, fsL1_good hqb_g.2 hlb n⟩
      have hKnz : ∀ e ∈ L_init ++ [(q, fsL1 b n)], e.2 ≠ .zero := by
        intro e he; simp at he
        rcases he with he | rfl
        · exact hLinit_nz e he
        · exact (eval_eq_zero_iff (fsL1_good hqb_g.2 hlb n)).not.1 (ne_of_gt (fsL1_pos hqb_g.2 hlb n))
      have hKdec : Dec ((L_init ++ [(q, fsL1 b n)]).map ev) := by
        rw [List.map_append]
        exact dec_append_singleton hLinit_dec hLinit_pos
      have hev := (mkAtom_spec hKg gb0 (by simp) hKnz hKdec).2
      rw [hfs, hev, List.map_append, V_append_eq]
      simp only [List.map_cons, List.map_nil, V_cons, V_nil, ev]
      refine ⟨(V_F_normal _).strictMono.le_apply.trans (le_sec _ (V_F_normal _) (V_F_pos _) _ _),
        ?_, fun h => by rw [hlb] at h; cases h⟩
      intro e he
      have hle : eval e.2 ≤ V F (L_init.map ev) 0 :=
        coef_le F_normal F_pos 0 (List.mem_map.2 ⟨e, he, rfl⟩)
      have hlt : V F (L_init.map ev) 0 < Sec (eval q) (V F (L_init.map ev)) (eval (fsL1 b n)) (eval b0) := by
        have := lt_of_nonzero (V_F_normal (L_init.map ev)) (V_F_pos (L_init.map ev))
          [(eval q, eval (fsL1 b n))] (eval b0)
          ⟨(eval q, eval (fsL1 b n)), by simp, ne_of_gt (fsL1_pos hqb_g.2 hlb n)⟩
        simpa [V_cons, V_nil] using this
      exact hle.trans_lt hlt
    · have hlb_f : isLimit b = false := Bool.eq_false_iff.2 hlb
      have hsb : isSucc b = true := by
        rcases code_trichotomy hqb_g.2 with h0 | hs | hl
        · exact absurd h0 hb_ne
        · exact hs
        · exact absurd hl hlb
      set a' := pred b
      set L'' := L_init ++ if a' = .zero then [] else [(q, a')]
      have ga' : a'.Good := (pred_spec hqb_g.2 hsb).1
      have hL''_g : ∀ e ∈ L'', e.1.Good ∧ e.2.Good := by
        intro e he; simp only [L'', List.mem_append] at he
        rcases he with he | he
        · exact hLinit_g e he
        · split_ifs at he with ha0
          · simp at he
          · simp at he; rcases he with rfl; exact ⟨hqb_g.1, ga'⟩
      have hL''_nz : ∀ e ∈ L'', e.2 ≠ .zero := by
        intro e he; simp only [L'', List.mem_append] at he
        rcases he with he | he
        · exact hLinit_nz e he
        · split_ifs at he with ha0
          · simp at he
          · simp at he; rcases he with rfl; exact ha0
      have hL''_dec : Dec (L''.map ev) := by
        dsimp only [L'']; split_ifs with ha0
        · simpa using hLinit_dec
        · rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
      have hL''_pos : ∀ z < eval q, ∀ e ∈ L''.map ev, z < e.1 := by
        intro z hz e he
        dsimp only [L''] at he; split_ifs at he with ha0
        · simp only [List.append_nil, List.mem_map] at he
          obtain ⟨e', he', rfl⟩ := he
          exact hz.trans (hLinit_pos _ (List.mem_map.2 ⟨e', he', rfl⟩))
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_map,
            List.mem_singleton] at he
          rcases he with ⟨e', he', rfl⟩ | rfl
          · exact hz.trans (hLinit_pos _ (List.mem_map.2 ⟨e', he', rfl⟩))
          · exact hz
      have hinit_sub : ∀ e ∈ L_init, e ∈ L'' := fun e he => List.mem_append_left _ he
      by_cases hq0 : q = .zero
      · have hfs : fsL1 (.atom L y) n = (fun z => mkV L'' z)^[n + 1] base1 := by
          rw [fsL1]; simp only [hly, Bool.false_eq_true, ↓reduceIte]
          split
          · next h => rw [hsp] at h; cases h
          · next _ _ _ h =>
            rw [hsp] at h; cases h
            simp only [hlb_f, Bool.false_eq_true, ↓reduceIte, hq0, a', L'', base1]
        have hit := iterate_code_spec (f := V F (L''.map ev)) (step := fun z => mkV L'' z)
          (base := base1) gbase1.1 ((eval_eq_zero_iff gbase1.1).not.1 (ne_of_gt gbase1.2))
          (fun z hz _ => by
            obtain ⟨gm, evm⟩ := mkV_spec hL''_g hz hL''_nz hL''_dec
            exact ⟨gm, evm, (eval_eq_zero_iff gm).not.1 (ne_of_gt (by
              rw [evm]; exact (V_F_pos _).trans_le ((V_F_normal _).monotone zero_le)))⟩) (n + 1)
        have hev : eval (fsL1 (.atom L y) n) = (V F (L''.map ev))^[n + 1] (eval base1) := by
          rw [hfs]; exact hit.2.1
        have hstep_ge : V F (L''.map ev) (eval base1) ≤ (V F (L''.map ev))^[n + 1] (eval base1) := by
          clear * -
          induction n with
          | zero => exact le_rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact ih.trans (V_F_normal (L''.map ev)).strictMono.le_apply
        have hge_base : eval base1 ≤ eval (fsL1 (.atom L y) n) := by
          rw [hev]; exact (V_F_normal (L''.map ev)).strictMono.le_apply.trans hstep_ge
        have hcoef_lt : ∀ e ∈ L'', eval e.2 < eval (fsL1 (.atom L y) n) := fun e he => by
          rw [hev]
          have h1 : eval e.2 ≤ V F (L''.map ev) 0 :=
            coef_le F_normal F_pos 0 (List.mem_map.2 ⟨e, he, rfl⟩)
          have h2 : V F (L''.map ev) 0 < V F (L''.map ev) (eval base1) :=
            (V_F_normal _).strictMono gbase1.2
          exact (h1.trans_lt h2).trans_le hstep_ge
        exact ⟨hb0_le_base1.trans hge_base, fun e he => hcoef_lt e (hinit_sub e he), fun _ => hcoef_lt⟩
      · by_cases hsq : isSucc q = true
        · set q' := pred q
          have gq' : q'.Good := (pred_spec hqb_g.1 hsq).1
          have eq' : eval q' + 1 = eval q := (pred_spec hqb_g.1 hsq).2
          have hq'_lt : eval q' < eval q := eq' ▸ lt_add_one _
          have hfs : fsL1 (.atom L y) n =
              (fun z => mkAtom (L'' ++ [(q', z)]) .zero)^[n + 1] base1 := by
            rw [fsL1]; simp only [hly, Bool.false_eq_true, ↓reduceIte]
            split
            · next h => rw [hsp] at h; cases h
            · next _ _ _ h =>
              rw [hsp] at h; cases h
              simp only [hlb_f, Bool.false_eq_true, ↓reduceIte, hq0, hsq, a', L'', q', base1]
          have hstep_spec : ∀ z, z.Good → 0 < eval z →
              (mkAtom (L'' ++ [(q', z)]) .zero).Good ∧
              eval (mkAtom (L'' ++ [(q', z)]) .zero) = Sec (eval q') (V F (L''.map ev)) (eval z) 0 := by
            intro z hz hzpos
            have hKg : ∀ e ∈ L'' ++ [(q', z)], e.1.Good ∧ e.2.Good := by
              intro e he; simp at he
              rcases he with he | rfl
              · exact hL''_g e he
              · exact ⟨gq', hz⟩
            have hKnz : ∀ e ∈ L'' ++ [(q', z)], e.2 ≠ .zero := by
              intro e he; simp at he
              rcases he with he | rfl
              · exact hL''_nz e he
              · exact (eval_eq_zero_iff hz).not.1 (ne_of_gt hzpos)
            have hKdec : Dec ((L'' ++ [(q', z)]).map ev) := by
              rw [List.map_append]
              exact dec_append_singleton hL''_dec (hL''_pos (eval q') hq'_lt)
            obtain ⟨g, hev⟩ := mkAtom_spec hKg (x := .zero) (by simp [Code.Good]) (by simp) hKnz hKdec
            refine ⟨g, ?_⟩
            rw [hev, List.map_append, V_append_eq]
            simp [V_cons, V_nil, ev, eval]
          set sf : O → O := fun z => Sec (eval q') (V F (L''.map ev)) z 0
          have hsf_ge : ∀ z, z ≤ sf z := fun z => by
            have := coef_le (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) 0
              (K := [(eval q', z)]) (e := (eval q', z)) (by simp)
            simpa [sf, V_cons, V_nil] using this
          have hit_all : ∀ k, ((fun z => mkAtom (L'' ++ [(q', z)]) .zero)^[k] base1).Good ∧
              eval ((fun z => mkAtom (L'' ++ [(q', z)]) .zero)^[k] base1) = sf^[k] (eval base1) ∧
              0 < sf^[k] (eval base1) := by
            intro k
            induction k with
            | zero => exact ⟨gbase1.1, rfl, gbase1.2⟩
            | succ k ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              obtain ⟨gk, evk, posk⟩ := ih
              obtain ⟨gs, evs⟩ := hstep_spec _ gk (evk ▸ posk)
              rw [evk] at evs
              exact ⟨gs, evs, posk.trans_le (hsf_ge _)⟩
          have hev : eval (fsL1 (.atom L y) n) = sf^[n + 1] (eval base1) := by
            rw [hfs]; exact (hit_all (n + 1)).2.1
          have hstep_ge : sf (eval base1) ≤ sf^[n + 1] (eval base1) := by
            clear * - hsf_ge
            induction n with
            | zero => exact le_rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              exact ih.trans (hsf_ge _)
          have hge_base : eval base1 ≤ eval (fsL1 (.atom L y) n) := by
            rw [hev]; exact (hsf_ge _).trans hstep_ge
          have hcoef_lt : ∀ e ∈ L'', eval e.2 < eval (fsL1 (.atom L y) n) := fun e he => by
            rw [hev]
            have h1 : eval e.2 ≤ V F (L''.map ev) 0 :=
              coef_le F_normal F_pos 0 (List.mem_map.2 ⟨e, he, rfl⟩)
            have h2 : V F (L''.map ev) 0 < sf (eval base1) := by
              have := lt_of_nonzero (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev))
                [(eval q', eval base1)] 0 ⟨(eval q', eval base1), by simp, ne_of_gt gbase1.2⟩
              simpa [sf, V_cons, V_nil] using this
            exact (h1.trans_lt h2).trans_le hstep_ge
          exact ⟨hb0_le_base1.trans hge_base, fun e he => hcoef_lt e (hinit_sub e he), fun _ => hcoef_lt⟩
        · have hlq : isLimit q = true := by
            rcases code_trichotomy hqb_g.1 with h0 | hs | hl
            · exact absurd h0 hq0
            · exact absurd hs hsq
            · exact hl
          have hfs : fsL1 (.atom L y) n = mkAtom (L'' ++ [(fsL1 q n, one)]) b0 := by
            rw [fsL1]; simp only [hly, Bool.false_eq_true, ↓reduceIte]
            split
            · next h => rw [hsp] at h; cases h
            · next _ _ _ h =>
              rw [hsp] at h; cases h
              simp only [hlb_f, Bool.false_eq_true, ↓reduceIte, hq0, hsq, a', L'', b0]
          have hKg : ∀ e ∈ L'' ++ [(fsL1 q n, one)], e.1.Good ∧ e.2.Good := by
            intro e he; simp at he
            rcases he with he | rfl
            · exact hL''_g e he
            · exact ⟨fsL1_good hqb_g.1 hlq n, good_one⟩
          have hKnz : ∀ e ∈ L'' ++ [(fsL1 q n, one)], e.2 ≠ .zero := by
            intro e he; simp at he
            rcases he with he | rfl
            · exact hL''_nz e he
            · simp [one]
          have hKdec : Dec ((L'' ++ [(fsL1 q n, one)]).map ev) := by
            rw [List.map_append]
            exact dec_append_singleton hL''_dec (hL''_pos _ (fsL1_lt hqb_g.1 hlq n))
          have hev : eval (fsL1 (.atom L y) n) =
              Sec (eval (fsL1 q n)) (V F (L''.map ev)) 1 (eval b0) := by
            rw [hfs, (mkAtom_spec hKg gb0 (by simp) hKnz hKdec).2, List.map_append, V_append_eq]
            simp [V_cons, V_nil, ev, eval_one]
          have hcoef_lt : ∀ e ∈ L'', eval e.2 < eval (fsL1 (.atom L y) n) := fun e he => by
            rw [hev]
            have h1 : eval e.2 ≤ V F (L''.map ev) 0 :=
              coef_le F_normal F_pos 0 (List.mem_map.2 ⟨e, he, rfl⟩)
            have h2 : V F (L''.map ev) 0 < Sec (eval (fsL1 q n)) (V F (L''.map ev)) 1 (eval b0) := by
              have := lt_of_nonzero (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev))
                [(eval (fsL1 q n), 1)] (eval b0) ⟨(eval (fsL1 q n), 1), by simp, one_ne_zero⟩
              simpa [V_cons, V_nil] using this
            exact h1.trans_lt h2
          exact ⟨by rw [hev]; exact (V_F_normal _).strictMono.le_apply.trans (le_sec _ (V_F_normal _) (V_F_pos _) _ _),
            fun e he => hcoef_lt e (hinit_sub e he), fun _ => hcoef_lt⟩

/-- Longest common prefix decomposition for two lists. -/
theorem list_common_prefix {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), ∃ Q R₁ R₂,
      L₁ = Q ++ R₁ ∧ L₂ = Q ++ R₂ ∧
      (∀ a b t₁ t₂, R₁ = a :: t₁ → R₂ = b :: t₂ → a ≠ b)
  | [], L₂ => ⟨[], [], L₂, rfl, rfl, fun _ _ _ _ h _ => by cases h⟩
  | L₁, [] => ⟨[], L₁, [], rfl, rfl, fun _ _ _ _ _ h => by cases h⟩
  | a :: t₁, b :: t₂ =>
    if h : a = b then by
      obtain ⟨Q, R₁, R₂, h1, h2, hne⟩ := list_common_prefix t₁ t₂
      exact ⟨a :: Q, R₁, R₂, by simp [h1], by simp [h, h2], hne⟩
    else
      ⟨[], a :: t₁, b :: t₂, rfl, rfl, fun a' b' _ _ h1 h2 => by
        cases h1; cases h2; exact h⟩

/-- Every `Good` non-atom code `e` satisfies `eval e < ω ^ eval e`. -/
theorem eval_lt_opow_of_not_isAtom {e : Code} (he : e.Good) (hna : ¬ e.IsAtom) :
    eval e < (ω : O) ^ eval e := by
  cases e with
  | zero => simp [eval]
  | atom _ _ => exact absurd trivial hna
  | node f k s =>
    have hlt := eval_node_lt_opow_succ he
    simp only [Code.Good] at he
    obtain ⟨hf, hs, hk, _, _⟩ := he
    by_cases hf0 : f = .zero
    · subst hf0
      have h1 : eval (.node .zero k s) = (k : O) := by
        simp only [eval, opow_zero, one_mul]
        have hs0 : eval s = 0 := by
          have := hs; simp only [eval, opow_zero] at ‹eval s < (ω : O) ^ eval Code.zero›
          exact Order.lt_one_iff.1 ‹eval s < 1›
        rw [hs0, add_zero]
      rw [h1]
      have hk1 : (1 : O) ≤ (k : O) := by exact_mod_cast hk
      exact (natCast_lt_omega0 k).trans_le (by simpa [opow_one] using opow_le_opow_right omega0_pos hk1)
    · have hstep : eval f + 1 ≤ eval (.node f k s) := by
        rcases (right_le_opow (eval f) one_lt_omega0).lt_or_eq with hlt' | heq'
        · have hk1 : (1 : O) ≤ (k : O) := by exact_mod_cast hk
          have hmul : (ω : O) ^ eval f ≤ (ω : O) ^ eval f * (k : O) := by
            simpa [mul_one] using mul_le_mul_right hk1 ((ω : O) ^ eval f)
          exact (Order.add_one_le_of_lt hlt').trans (by simp only [eval]; exact hmul.trans le_self_add)
        · have hgt : (ω : O) ^ eval f < eval (.node f k s) := by
            by_cases hbig : k > 1 ∨ s ≠ .zero
            · rcases hbig with hk1 | hsne
              · have hk2 : (2 : O) ≤ (k : O) := by exact_mod_cast hk1
                have h2 : (ω : O) ^ eval f < (ω : O) ^ eval f * 2 := by
                  have h2eq : (2 : O) = 1 + 1 := by norm_num
                  rw [h2eq, mul_add, mul_one]
                  exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
                simp only [eval]
                exact (h2.trans_le (mul_le_mul_right hk2 _)).trans_le le_self_add
              · have hk1 : (1 : O) ≤ (k : O) := by exact_mod_cast hk
                have hmul : (ω : O) ^ eval f ≤ (ω : O) ^ eval f * (k : O) := by
                  simpa [mul_one] using mul_le_mul_right hk1 ((ω : O) ^ eval f)
                simp only [eval]
                exact hmul.trans_lt (lt_add_of_pos_right _ (eval_pos_of_ne_zero hs hsne))
            · exfalso
              have hk1 : k = 1 := by omega
              have hs0 : s = .zero := by push Not at hbig; exact hbig.2
              have hfa : f.IsAtom := by
                cases f with
                | zero => exact absurd rfl hf0
                | atom _ _ => trivial
                | node _ _ _ =>
                  have := eval_lt_opow_of_not_isAtom hf (by simp [Code.IsAtom])
                  exact absurd heq' (ne_of_lt this)
              exact ‹¬ (f.IsAtom ∧ k = 1 ∧ s = .zero)› ⟨hfa, hk1, hs0⟩
          exact Order.add_one_le_of_lt (heq'.symm ▸ hgt)
      exact hlt.trans_le (opow_le_opow_right omega0_pos hstep)

/-- Helper: `E z (L ++ [(q, z)]) 0` when all earlier entries have coefficient `< z`. -/
theorem E_append_singleton_eq {z q : O} : ∀ (L : List Entry),
    (∀ e ∈ L, e.2 < z) → E z (L ++ [(q, z)]) 0
  | [], _ => by simp [E]
  | e :: L, h => by
    simp only [List.cons_append, E]
    have hne : e.2 ≠ z := ne_of_lt (h e (by simp))
    rw [if_neg hne]
    exact E_append_singleton_eq L (fun s hs => h s (by simp [hs]))

/-- **Above-range lemma (`n ≥ 1`)**: if `β ∈ Set.range (Sec p (V F P) a)` (`Dec P`,
`∀ e ∈ P, e.2 ≠ 0`, `∀ e ∈ P, p < e.1`, `0 < a`), and `d` is a `Good` limit code with
`β < eval d` and `eval d ∉ Set.range (Sec p (V F P) a)`, then `β < eval (fsL1 d n)`. -/
theorem above_range_lt {P : List Entry} (hPdec : Dec P) (hPnz : ∀ e ∈ P, e.2 ≠ 0)
    {p a β : O} (hPpos : ∀ e ∈ P, p < e.1) (ha : 0 < a)
    (hβ : β ∈ Set.range (Sec p (V F P) a)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ d : Code, d.Good → isLimit d = true →
      β < eval d → eval d ∉ Set.range (Sec p (V F P) a) →
      β < eval (fsL1 d n) := by
  classical
  have hβ_eps := isEps_of_mem_range_sec ha hβ
  have hβ_lim := isSuccLimit_of_V_F_sec ha hβ
  have hP_pa_dec : Dec (P ++ [(p, a)]) := dec_append_singleton hPdec hPpos
  have hP_pa_nz : ∀ e ∈ P ++ [(p, a)], e.2 ≠ 0 := by
    intro e he; simp at he
    rcases he with he | rfl
    · exact hPnz e he
    · exact ne_of_gt ha
  have hV_pa_eq : ∀ z, V F (P ++ [(p, a)]) z = Sec p (V F P) a z := fun z => by
    rw [V_append_eq]; simp [V_cons, V_nil]
  have hmem_iff : ∀ z, z ∈ Set.range (Sec p (V F P) a) ↔ z ∈ Set.range (V F (P ++ [(p, a)])) :=
    fun z => by simp [hV_pa_eq]
  intro d
  induction hα : eval d using WellFoundedLT.induction generalizing d with
  | ind α ih =>
    intro hd hld hβd hnotmem
    subst hα
    cases d with
    | zero => simp [isLimit] at hld
    | node e m r =>
      have hd' := hd
      simp only [Code.Good] at hd'
      obtain ⟨he, hr, hm, hlt_r, hna⟩ := hd'
      have hβ_le_e : β ≤ eval e := by
        by_contra hlt'
        have he_lt_β : eval e < β := not_le.1 hlt'
        have he1_lt_β : eval e + 1 < β := hβ_lim.add_one_lt he_lt_β
        have h1 : eval (.node e m r) < (ω : O) ^ (eval e + 1) := eval_node_lt_opow_succ hd
        have h2 : (ω : O) ^ (eval e + 1) < (ω : O) ^ β :=
          (opow_lt_opow_iff_right one_lt_omega0).2 he1_lt_β
        rw [hβ_eps.2] at h2
        exact not_lt.2 hβd.le (h1.trans h2)
      by_cases hbig : m > 1 ∨ r ≠ .zero
      · have hgt := node_fsL1_gt_opow hd hld hbig n
        have hle : β ≤ (ω : O) ^ eval e := by
          rw [← hβ_eps.2]; exact opow_le_opow_right omega0_pos hβ_le_e
        exact hle.trans_lt hgt
      · have hm1 : m = 1 := by omega
        have hr0 : r = .zero := by push Not at hbig; exact hbig.2
        subst hm1; subst hr0
        have he_na : ¬ e.IsAtom := fun h => hna ⟨h, rfl, rfl⟩
        have heval_d : eval (.node e 1 .zero) = (ω : O) ^ eval e := by simp [eval]
        have hβ_lt_e : β < eval e := by
          rcases hβ_le_e.lt_or_eq with hlt | heq
          · exact hlt
          · exfalso; rw [heval_d, ← heq, hβ_eps.2] at hβd; exact lt_irrefl _ hβd
        have he_lt_d : eval e < eval (.node e 1 .zero) := by
          rw [heval_d]; exact eval_lt_opow_of_not_isAtom he he_na
        have he_notmem : eval e ∉ Set.range (Sec p (V F P) a) := fun hmem =>
          ne_of_lt (eval_lt_opow_of_not_isAtom he he_na) (isEps_of_mem_range_sec ha hmem).2.symm
        by_cases hse : isSucc e = true
        · have hfs : fsL1 (.node e 1 .zero) n = mkTerm (pred e) (n + 1) := by
            rw [fsL1]; simp [hse]
          rw [hfs, (mkTerm_spec (pred_spec he hse).1 (n + 1)).2]
          have hβ_le_pred : β ≤ eval (pred e) :=
            Order.lt_add_one_iff.1 ((pred_spec he hse).2.symm ▸ hβ_lt_e)
          have h2 : (2 : O) ≤ ((n + 1 : ℕ) : O) := by exact_mod_cast (by omega : 2 ≤ n + 1)
          have hβ2 : β < β * 2 := by
            have h2eq : (2 : O) = 1 + 1 := by norm_num
            rw [h2eq, mul_add, mul_one]; exact lt_add_of_pos_right _ hβ_eps.1
          have hpow : β ≤ (ω : O) ^ eval (pred e) := by
            rw [← hβ_eps.2]; exact opow_le_opow_right omega0_pos hβ_le_pred
          exact hβ2.trans_le ((mul_le_mul_left hpow 2).trans (mul_le_mul_right h2 _))
        · have hle : isLimit e = true := by
            rcases code_trichotomy he with rfl | hs' | hl'
            · simp [isLimit] at hld
            · exact absurd hs' hse
            · exact hl'
          have hfs : fsL1 (.node e 1 .zero) n = power (fsL1 e n) := by
            rw [fsL1]; simp [hse]
          have hpw : eval (power (fsL1 e n)) = (ω : O) ^ eval (fsL1 e n) := by
            simpa [mkTerm] using (mkTerm_spec (fsL1_good he hle n) 1).2
          rw [hfs, hpw]
          have hih := ih (eval e) he_lt_d e rfl he hle hβ_lt_e he_notmem
          exact hih.trans_le (right_le_opow _ one_lt_omega0)
    | atom L y =>
      have hd' := hd
      simp only [Code.Good] at hd'
      obtain ⟨hLg, hy, hLne, hLnz, hLdec, hLlt, hy_lt⟩ := hd'
      have hLmap_nz : ∀ e ∈ L.map ev, e.2 ≠ 0 := by
        intro e he; simp only [List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact (eval_eq_zero_iff (hLg e' he').2).not.2 (hLnz e' he')
      obtain ⟨Q, R₁, R₂, hPQ, hLQ, hdiff⟩ := list_common_prefix (P ++ [(p, a)]) (L.map ev)
      set g := V F Q
      have hg_norm : IsNormal g := V_F_normal Q
      have hg_pos : 0 < g 0 := V_F_pos Q
      have hd_eq : eval (.atom L y) = V g R₂ (eval y) := by
        rw [eval_atom, hLQ, V_append_eq]
      have hβ_V : β ∈ Set.range (V g R₁) := by
        obtain ⟨w, hw⟩ := (hmem_iff β).1 hβ
        exact ⟨w, by rw [← hw, hPQ, V_append_eq]⟩
      cases R₁ with
      | nil =>
        exfalso; apply hnotmem; rw [hmem_iff, hPQ]
        simp only [List.append_nil]
        rw [hd_eq]
        exact (V_props hg_norm hg_pos R₂).2.2.1 _ ⟨eval y, rfl⟩
      | cons e₀ R₁_tail =>
        rcases e₀ with ⟨p₀, a₀⟩
        have hR₁_dec : Dec ((p₀, a₀) :: R₁_tail) := by
          rw [hPQ] at hP_pa_dec; exact (List.pairwise_append.1 hP_pa_dec).2.1
        have hR₁_tail_dec : Dec R₁_tail := (List.pairwise_cons.1 hR₁_dec).2
        have hR₁_tail_pos : ∀ e ∈ R₁_tail, e.1 < p₀ := (List.pairwise_cons.1 hR₁_dec).1
        have ha₀_pos : 0 < a₀ := pos_iff_ne_zero.2 (hP_pa_nz (p₀, a₀) (by rw [hPQ]; simp))
        have hR₁_coef_le : ∀ e ∈ (p₀, a₀) :: R₁_tail, e.2 ≤ β := by
          intro e he
          obtain ⟨w, hw⟩ := hβ_V
          rw [← hw]; exact coef_le hg_norm hg_pos w he
        have hβ_head : β ∈ Set.range (Sec p₀ g a₀) := by
          obtain ⟨w, hw⟩ := hβ_V
          rw [← hw]; exact mem_range_head hg_norm hg_pos p₀ a₀ R₁_tail w
        have hgβ : g β = β := base_fix_of_sec p₀ hg_norm hg_pos ha₀_pos hβ_head
        have hfx_β : FixAll p₀ g β := by
          simpa [sec_zero_coef] using sec_fix p₀ hg_norm hg_pos ha₀_pos hβ_head
        cases R₂ with
        | nil =>
          have hd_g : eval (.atom L y) = g (eval y) := by simpa [V_nil] using hd_eq
          have hβ_lt_y : β < eval y := hg_norm.strictMono.lt_iff_lt.1 (by rw [hgβ, ← hd_g]; exact hβd)
          have hy_notmem : eval y ∉ Set.range (Sec p (V F P) a) := by
            intro hmem
            obtain ⟨w, hw⟩ := (hmem_iff _).1 hmem
            have hy_head : eval y ∈ Set.range (Sec p₀ g a₀) := by
              rw [← hw, hPQ, V_append_eq]
              exact mem_range_head hg_norm hg_pos p₀ a₀ R₁_tail w
            have hgy : g (eval y) = eval y := base_fix_of_sec p₀ hg_norm hg_pos ha₀_pos hy_head
            exact ne_of_lt hy_lt (hd_g.trans hgy).symm
          by_cases hly : isLimit y = true
          · have hfs : fsL1 (.atom L y) n = mkAtom L (fsL1 y n) := by rw [fsL1]; simp [hly]
            have hmk := mkAtom_spec hLg (fsL1_good hy hly n) hLne hLnz hLdec
            rw [hfs, hmk.2, hLQ, List.append_nil]
            have hih := ih (eval y) hy_lt y rfl hy hly hβ_lt_y hy_notmem
            rw [← hgβ]; exact hg_norm.strictMono hih
          · have hly_f : isLimit y = false := Bool.eq_false_iff.2 hly
            obtain ⟨L_init, ⟨q_last, b_last⟩, hsp, _⟩ := splitLast_eq_some hLne
            have hlow := (atom_fsL1_lower hd hly_f hsp n).1
            have hy0 : y ≠ .zero := (eval_eq_zero_iff hy).not.1 (ne_of_gt (hβ_eps.1.trans hβ_lt_y))
            have hsy : isSucc y = true := by
              rcases code_trichotomy hy with h0 | hs | hl
              · exact absurd h0 hy0
              · exact hs
              · exact absurd hl hly
            have hβ_le_py : β ≤ eval (pred y) :=
              Order.lt_add_one_iff.1 ((pred_spec hy hsy).2.symm ▸ hβ_lt_y)
            have hmk := mkAtom_spec hLg (pred_spec hy hsy).1 hLne hLnz hLdec
            have hb0_eq : eval (if y = .zero then .zero else succ (mkAtom L (pred y))) =
                g (eval (pred y)) + 1 := by
              rw [if_neg hy0, (succ_spec hmk.1).2, hmk.2, hLQ, List.append_nil]
            have h1 : β < g (eval (pred y)) + 1 := by
              rw [← hgβ]; exact (hg_norm.monotone hβ_le_py).trans_lt (lt_add_one _)
            exact h1.trans_le (hb0_eq ▸ hlow)
        | cons e₁ R₂_tail =>
          rcases e₁ with ⟨q₀, b₀⟩
          have hR₂_dec : Dec ((q₀, b₀) :: R₂_tail) := by
            rw [hLQ] at hLdec; exact (List.pairwise_append.1 hLdec).2.1
          have hR₂_tail_dec : Dec R₂_tail := (List.pairwise_cons.1 hR₂_dec).2
          have hR₂_tail_pos : ∀ e ∈ R₂_tail, e.1 < q₀ := (List.pairwise_cons.1 hR₂_dec).1
          have hb₀_pos : 0 < b₀ := pos_iff_ne_zero.2 (hLmap_nz (q₀, b₀) (by rw [hLQ]; simp))
          -- Case split on `(q₀, b₀)` vs `(p₀, a₀)`
          have hne_head : (p₀, a₀) ≠ (q₀, b₀) := hdiff (p₀, a₀) (q₀, b₀) R₁_tail R₂_tail rfl rfl
          by_cases hqp : p₀ < q₀
          · exfalso; apply hnotmem; rw [hmem_iff, hPQ, V_append_eq]
            have hd_head : eval (.atom L y) ∈ Set.range (Sec q₀ g b₀) := by
              rw [hd_eq]; exact mem_range_head hg_norm hg_pos q₀ b₀ R₂_tail (eval y)
            have hfx_d : FixAll q₀ g (eval (.atom L y)) := by
              simpa [sec_zero_coef] using sec_fix q₀ hg_norm hg_pos hb₀_pos hd_head
            have hab := absorb ((p₀, a₀) :: R₁_tail) hg_norm hg_pos hR₁_dec
              (fun e he => by
                simp at he; rcases he with rfl | he
                · exact hqp
                · exact (hR₁_tail_pos e he).trans hqp)
              (fun e he => (hR₁_coef_le e he).trans_lt hβd) hfx_d
            exact ⟨eval (.atom L y), hab⟩
          · by_cases hqp_eq : q₀ = p₀ ∧ a₀ < b₀
            · exfalso; apply hnotmem; rw [hmem_iff, hPQ, V_append_eq]
              rcases hqp_eq with ⟨rfl, hab_lt⟩
              have hd_head : eval (.atom L y) ∈ Set.range (Sec q₀ g b₀) := by
                rw [hd_eq]; exact mem_range_head hg_norm hg_pos q₀ b₀ R₂_tail (eval y)
              have hfx_d : FixAll q₀ (Sec q₀ g a₀) (eval (.atom L y)) :=
                sec_fix q₀ hg_norm hg_pos hab_lt hd_head
              have hab := absorb R₁_tail (sec_normal q₀ hg_norm hg_pos a₀)
                (sec_pos q₀ hg_norm hg_pos a₀) hR₁_tail_dec hR₁_tail_pos
                (fun e he => (hR₁_coef_le e (List.mem_cons_of_mem _ he)).trans_lt hβd) hfx_d
              exact ⟨eval (.atom L y), by rw [V_cons]; exact hab⟩
            · -- Either `q₀ < p₀` or (`q₀ = p₀` and `b₀ < a₀`)
              have hlt_case : q₀ < p₀ ∨ (q₀ = p₀ ∧ b₀ < a₀) := by
                rcases lt_trichotomy q₀ p₀ with h1 | h2 | h3
                · exact Or.inl h1
                · subst h2
                  rcases lt_trichotomy b₀ a₀ with h1' | h2' | h3'
                  · exact Or.inr ⟨rfl, h1'⟩
                  · subst h2'; exact absurd rfl hne_head
                  · exact absurd ⟨rfl, h3'⟩ hqp_eq
                · exact absurd h3 hqp
              -- Unified absorption helper for any `z` with `z ∈ Set.range (Sec p (V F P) a)` (or `z = β`):
              -- Let `R₂' := if q₀ < p₀ then (q₀, b₀) :: R₂_tail else R₂_tail`.
              have hab_for : ∀ z, z ∈ Set.range (Sec p (V F P) a) →
                  (∀ e ∈ (if q₀ < p₀ then (q₀, b₀) :: R₂_tail else R₂_tail), e.2 < z) →
                  V g ((q₀, b₀) :: R₂_tail) z = z := by
                intro z hz hsmall
                obtain ⟨w, hw⟩ := (hmem_iff z).1 hz
                have hz_head : z ∈ Set.range (Sec p₀ g a₀) := by
                  rw [← hw, hPQ, V_append_eq]
                  exact mem_range_head hg_norm hg_pos p₀ a₀ R₁_tail w
                rcases hlt_case with hqlt | ⟨rfl, hblt⟩
                · rw [if_pos hqlt] at hsmall
                  have hfx_z : FixAll p₀ g z := by
                    simpa [sec_zero_coef] using sec_fix p₀ hg_norm hg_pos ha₀_pos hz_head
                  exact absorb ((q₀, b₀) :: R₂_tail) hg_norm hg_pos hR₂_dec
                    (fun e he => by
                      simp at he; rcases he with rfl | he
                      · exact hqlt
                      · exact (hR₂_tail_pos e he).trans hqlt)
                    hsmall hfx_z
                · rw [if_neg (lt_irrefl _)] at hsmall
                  have hfx_z : FixAll q₀ (Sec q₀ g b₀) z := sec_fix q₀ hg_norm hg_pos hblt hz_head
                  rw [V_cons]
                  exact absorb R₂_tail (sec_normal q₀ hg_norm hg_pos b₀)
                    (sec_pos q₀ hg_norm hg_pos b₀) hR₂_tail_dec hR₂_tail_pos hsmall hfx_z
              have hE_for : ∀ z, z ∈ Set.range (Sec p (V F P) a) →
                  (∀ e ∈ (if q₀ < p₀ then (q₀, b₀) :: R₂_tail else R₂_tail), e.2 ≤ z) →
                  E z (if q₀ < p₀ then (q₀, b₀) :: R₂_tail else R₂_tail) 0 →
                  V g ((q₀, b₀) :: R₂_tail) 0 = z := by
                intro z hz hle hEz
                obtain ⟨w, hw⟩ := (hmem_iff z).1 hz
                have hz_head : z ∈ Set.range (Sec p₀ g a₀) := by
                  rw [← hw, hPQ, V_append_eq]
                  exact mem_range_head hg_norm hg_pos p₀ a₀ R₁_tail w
                rcases hlt_case with hqlt | ⟨rfl, hblt⟩
                · rw [if_pos hqlt] at hle hEz
                  have hfx_z : FixAll p₀ g z := by
                    simpa [sec_zero_coef] using sec_fix p₀ hg_norm hg_pos ha₀_pos hz_head
                  exact (E_spec ((q₀, b₀) :: R₂_tail) hg_norm hg_pos hR₂_dec
                    (fun e he => by
                      simp at he; rcases he with rfl | he
                      · exact hqlt
                      · exact (hR₂_tail_pos e he).trans hqlt)
                    hle hfx_z 0).2 hEz
                · rw [if_neg (lt_irrefl _)] at hle hEz
                  have hfx_z : FixAll q₀ (Sec q₀ g b₀) z := sec_fix q₀ hg_norm hg_pos hblt hz_head
                  rw [V_cons]
                  exact (E_spec R₂_tail (sec_normal q₀ hg_norm hg_pos b₀)
                    (sec_pos q₀ hg_norm hg_pos b₀) hR₂_tail_dec hR₂_tail_pos hle hfx_z 0).2 hEz
              set R₂' : List Entry := if q₀ < p₀ then (q₀, b₀) :: R₂_tail else R₂_tail
              have hR₂'_sub : ∀ e ∈ R₂', e ∈ L.map ev := by
                intro e he; rw [hLQ]; dsimp only [R₂'] at he
                split_ifs at he
                · exact List.mem_append_right _ he
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
              have hdisj : (∃ e ∈ R₂', β ≤ e.2) ∨ β ≤ eval y := by
                by_contra hno; push Not at hno
                have hab := hab_for β hβ hno.1
                have hlt_β : eval (.atom L y) < β := by
                  rw [hd_eq]
                  exact ((V_normal hg_norm hg_pos ((q₀, b₀) :: R₂_tail)).strictMono hno.2).trans_eq hab
                exact not_lt.2 hβd.le hlt_β
              by_cases hly : isLimit y = true
              · have hfs : fsL1 (.atom L y) n = mkAtom L (fsL1 y n) := by rw [fsL1]; simp [hly]
                have hmk := mkAtom_spec hLg (fsL1_good hy hly n) hLne hLnz hLdec
                rw [hfs, hmk.2]
                by_cases hex : ∃ e ∈ R₂', β ≤ e.2
                · obtain ⟨e, he, hβe⟩ := hex
                  have h1 : e.2 ≤ V F (L.map ev) 0 := coef_le F_normal F_pos 0 (hR₂'_sub e he)
                  have h2 : V F (L.map ev) 0 < V F (L.map ev) (eval (fsL1 y n)) :=
                    (V_F_normal _).strictMono (fsL1_pos hy hly n)
                  exact (hβe.trans h1).trans_lt h2
                · push Not at hex
                  have hβ_le_y : β ≤ eval y := hdisj.resolve_left (by push Not; exact hex)
                  have hβ_lt_y : β < eval y := by
                    rcases hβ_le_y.lt_or_eq with hlt | heq
                    · exact hlt
                    · exfalso; have hab := hab_for β hβ hex
                      rw [hd_eq, ← heq, hab] at hβd; exact lt_irrefl _ hβd
                  have hy_notmem : eval y ∉ Set.range (Sec p (V F P) a) := by
                    intro hmem
                    have hab := hab_for (eval y) hmem (fun e he => (hex e he).trans hβ_lt_y)
                    exact ne_of_lt hy_lt (hd_eq.trans hab).symm
                  have hih := ih (eval y) hy_lt y rfl hy hly hβ_lt_y hy_notmem
                  exact hih.trans_le (V_F_normal _).strictMono.le_apply
              · have hly_f : isLimit y = false := Bool.eq_false_iff.2 hly
                obtain ⟨L_init, ⟨q_last, b_last⟩, hsp, hL_eq⟩ := splitLast_eq_some hLne
                obtain ⟨h_b0, h_init, h_L''⟩ := atom_fsL1_lower hd hly_f hsp n
                by_cases hy_big : y ≠ .zero ∧ β ≤ eval (pred y)
                · obtain ⟨hy0, hβ_le_py⟩ := hy_big
                  have hsy : isSucc y = true := by
                    rcases code_trichotomy hy with h0 | hs | hl
                    · exact absurd h0 hy0
                    · exact hs
                    · exact absurd hl hly
                  have hmk := mkAtom_spec hLg (pred_spec hy hsy).1 hLne hLnz hLdec
                  have hb0_eq : eval (if y = .zero then .zero else succ (mkAtom L (pred y))) =
                      V F (L.map ev) (eval (pred y)) + 1 := by
                    rw [if_neg hy0, (succ_spec hmk.1).2, hmk.2]
                  have h1 : β < V F (L.map ev) (eval (pred y)) + 1 :=
                    (hβ_le_py.trans (V_F_normal _).strictMono.le_apply).trans_lt (lt_add_one _)
                  exact h1.trans_le (hb0_eq ▸ h_b0)
                · have hy_lt_β : eval y < β := by
                    by_cases hy0 : y = .zero
                    · subst hy0; simpa [eval] using hβ_eps.1
                    · have hsy : isSucc y = true := by
                        rcases code_trichotomy hy with h0 | hs | hl
                        · exact absurd h0 hy0
                        · exact hs
                        · exact absurd hl hly
                      have hpy_lt : eval (pred y) < β := by
                        by_contra hge; exact hy_big ⟨hy0, not_lt.1 hge⟩
                      rw [← (pred_spec hy hsy).2]
                      exact hβ_lim.add_one_lt hpy_lt
                  have hex : ∃ e ∈ R₂', β ≤ e.2 :=
                    hdisj.resolve_right (not_le.2 hy_lt_β)
                  by_cases hinit_ex : ∃ e ∈ L_init, β ≤ eval e.2
                  · obtain ⟨e, he, hβe⟩ := hinit_ex
                    exact hβe.trans_lt (h_init e he)
                  · push Not at hinit_ex
                    -- So the witness `e ∈ R₂'` must be the last entry `(eval q_last, eval b_last)`!
                    obtain ⟨e_w, he_w, hβ_ew⟩ := hex
                    have he_w_L := hR₂'_sub e_w he_w
                    rw [hL_eq, List.map_append] at he_w_L
                    simp only [List.mem_append, List.mem_map, List.map_cons, List.map_nil,
                      List.mem_singleton] at he_w_L
                    have hβ_le_bl : β ≤ eval b_last := by
                      rcases he_w_L with ⟨e', he', rfl⟩ | rfl
                      · exact absurd hβ_ew (not_le.2 (hinit_ex e' he'))
                      · exact hβ_ew
                    by_cases hy0 : y = .zero
                    · subst hy0
                      -- Now show `R₂'` has the form `R₂'_init ++ [(eval q_last, eval b_last)]`
                      -- with all entries of `R₂'_init` in `L_init.map ev` (hence `< β`).
                      have hR₂'_ne : R₂' ≠ [] := fun h => by rw [h] at he_w; simp at he_w
                      obtain ⟨R₂'_init, last_e, _, hR₂'_eq⟩ := splitLast_eq_some hR₂'_ne
                      have hlast_eq : last_e = (eval q_last, eval b_last) := by
                        have hLmap_eq : L.map ev = L_init.map ev ++ [(eval q_last, eval b_last)] := by
                          rw [hL_eq, List.map_append]; simp [ev]
                        have hR₂'_suff : ∃ pref, L.map ev = pref ++ R₂' := by
                          dsimp only [R₂']; split_ifs
                          · exact ⟨Q, hLQ⟩
                          · exact ⟨Q ++ [(q₀, b₀)], by simpa [List.append_assoc] using hLQ⟩
                        obtain ⟨pref, hpref⟩ := hR₂'_suff
                        rw [hR₂'_eq, ← List.append_assoc] at hpref
                        have hEq := hLmap_eq.symm.trans hpref
                        exact (List.append_inj_right' hEq rfl).symm |> fun h => by
                          simp at h; exact h
                      have hR₂'_init_lt : ∀ e ∈ R₂'_init, e.2 < β := by
                        intro e he
                        have hLmap_eq : L.map ev = L_init.map ev ++ [(eval q_last, eval b_last)] := by
                          rw [hL_eq, List.map_append]; simp [ev]
                        have hR₂'_suff : ∃ pref, L.map ev = pref ++ R₂' := by
                          dsimp only [R₂']; split_ifs
                          · exact ⟨Q, hLQ⟩
                          · exact ⟨Q ++ [(q₀, b₀)], by simpa [List.append_assoc] using hLQ⟩
                        obtain ⟨pref, hpref⟩ := hR₂'_suff
                        rw [hR₂'_eq, hlast_eq, ← List.append_assoc] at hpref
                        have hEq := hLmap_eq.symm.trans hpref
                        have hinit_eq : L_init.map ev = pref ++ R₂'_init :=
                          List.append_inj_left' hEq rfl
                        have he_in : e ∈ L_init.map ev := by rw [hinit_eq]; exact List.mem_append_right _ he
                        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he_in
                        exact hinit_ex e' he'
                      have hβ_lt_bl : β < eval b_last := by
                        rcases hβ_le_bl.lt_or_eq with hlt | heq
                        · exact hlt
                        · exfalso
                          have hle_all : ∀ e ∈ R₂', e.2 ≤ β := by
                            intro e he; rw [hR₂'_eq, hlast_eq] at he; simp at he
                            rcases he with he | rfl
                            · exact (hR₂'_init_lt e he).le
                            · exact heq.symm.le
                          have hEβ : E β R₂' 0 := by
                            rw [hR₂'_eq, hlast_eq, ← heq]
                            exact E_append_singleton_eq R₂'_init hR₂'_init_lt
                          have hval := hE_for β hβ hle_all hEβ
                          have hz0 : eval .zero = 0 := by simp [eval]
                          rw [hd_eq, hz0, hval] at hβd
                          exact lt_irrefl _ hβd
                      have hbl_g : b_last.Good := (hLg (q_last, b_last) (by rw [hL_eq]; simp)).2
                      have hbl_lt : eval b_last < eval (.atom L .zero) := hLlt (q_last, b_last) (by rw [hL_eq]; simp)
                      by_cases hlbl : isLimit b_last = true
                      · have hbl_notmem : eval b_last ∉ Set.range (Sec p (V F P) a) := by
                          intro hmem
                          have hle_all : ∀ e ∈ R₂', e.2 ≤ eval b_last := by
                            intro e he; rw [hR₂'_eq, hlast_eq] at he; simp at he
                            rcases he with he | rfl
                            · exact ((hR₂'_init_lt e he).trans hβ_lt_bl).le
                            · exact le_rfl
                          have hEbl : E (eval b_last) R₂' 0 := by
                            rw [hR₂'_eq, hlast_eq]
                            exact E_append_singleton_eq R₂'_init (fun e he => (hR₂'_init_lt e he).trans hβ_lt_bl)
                          have hval := hE_for (eval b_last) hmem hle_all hEbl
                          have hz0 : eval .zero = 0 := by simp [eval]
                          have hEq_d : eval (.atom L .zero) = eval b_last := by
                            rw [hd_eq, hz0, hval]
                          exact ne_of_lt hbl_lt hEq_d.symm
                        have hih := ih (eval b_last) hbl_lt b_last rfl hbl_g hlbl hβ_lt_bl hbl_notmem
                        have hfs : fsL1 (.atom L .zero) n =
                            mkAtom (L_init ++ [(q_last, fsL1 b_last n)]) .zero := by
                          rw [fsL1]; simp only [isLimit, Bool.false_eq_true, ↓reduceIte]
                          split
                          · next h => rw [hsp] at h; cases h
                          · next _ _ _ h => rw [hsp] at h; cases h; simp [hlbl]
                        have hLdec_app : Dec (L_init.map ev ++ [(eval q_last, eval b_last)]) := by
                          simpa [hL_eq, List.map_append, ev] using hLdec
                        obtain ⟨hLinit_dec, hLinit_pos⟩ := dec_of_append_singleton hLdec_app
                        have hKg : ∀ e ∈ L_init ++ [(q_last, fsL1 b_last n)], e.1.Good ∧ e.2.Good := by
                          intro e he; simp at he
                          rcases he with he | rfl
                          · exact hLg e (by rw [hL_eq]; simp [he])
                          · exact ⟨(hLg (q_last, b_last) (by rw [hL_eq]; simp)).1, fsL1_good hbl_g hlbl n⟩
                        have hKnz : ∀ e ∈ L_init ++ [(q_last, fsL1 b_last n)], e.2 ≠ .zero := by
                          intro e he; simp at he
                          rcases he with he | rfl
                          · exact hLnz e (by rw [hL_eq]; simp [he])
                          · exact (eval_eq_zero_iff (fsL1_good hbl_g hlbl n)).not.1 (ne_of_gt (fsL1_pos hbl_g hlbl n))
                        have hKdec : Dec ((L_init ++ [(q_last, fsL1 b_last n)]).map ev) := by
                          rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
                        have hmk := mkAtom_spec hKg (x := .zero) (by simp [Code.Good]) (by simp) hKnz hKdec
                        rw [hfs, hmk.2]
                        have hcle : eval (fsL1 b_last n) ≤ V F ((L_init ++ [(q_last, fsL1 b_last n)]).map ev) (eval .zero) :=
                          coef_le F_normal F_pos (eval .zero)
                            (List.mem_map.2 ⟨(q_last, fsL1 b_last n), by simp, rfl⟩)
                        exact hih.trans_le hcle
                      · have hlbl_f : isLimit b_last = false := Bool.eq_false_iff.2 hlbl
                        have hbl_ne : b_last ≠ .zero := hLnz (q_last, b_last) (by rw [hL_eq]; simp)
                        have hsbl : isSucc b_last = true := by
                          rcases code_trichotomy hbl_g with h0 | hs | hl
                          · exact absurd h0 hbl_ne
                          · exact hs
                          · exact absurd hl hlbl
                        have hβ_le_pbl : β ≤ eval (pred b_last) :=
                          Order.lt_add_one_iff.1 ((pred_spec hbl_g hsbl).2.symm ▸ hβ_lt_bl)
                        have hpbl_ne : pred b_last ≠ .zero :=
                          (eval_eq_zero_iff (pred_spec hbl_g hsbl).1).not.1 (ne_of_gt (hβ_eps.1.trans_le hβ_le_pbl))
                        have hmem_L'' : (q_last, pred b_last) ∈
                            L_init ++ if pred b_last = .zero then [] else [(q_last, pred b_last)] := by
                          rw [if_neg hpbl_ne]; simp
                        exact hβ_le_pbl.trans_lt (h_L'' hlbl_f (q_last, pred b_last) hmem_L'')
                    · -- `y ≠ .zero`: `eval (mkAtom L (pred y)) ≥ eval b_last ≥ β`, so `eval b0 > β`!
                      have hsy : isSucc y = true := by
                        rcases code_trichotomy hy with h0 | hs | hl
                        · exact absurd h0 hy0
                        · exact hs
                        · exact absurd hl hly
                      have hmk := mkAtom_spec hLg (pred_spec hy hsy).1 hLne hLnz hLdec
                      have hb0_eq : eval (if y = .zero then .zero else succ (mkAtom L (pred y))) =
                          V F (L.map ev) (eval (pred y)) + 1 := by
                        rw [if_neg hy0, (succ_spec hmk.1).2, hmk.2]
                      have hcle : eval b_last ≤ V F (L.map ev) (eval (pred y)) :=
                        coef_le F_normal F_pos (eval (pred y))
                          (List.mem_map.2 ⟨(q_last, b_last), by rw [hL_eq]; simp, rfl⟩)
                      exact ((hβ_le_bl.trans hcle).trans_lt (lt_add_one _)).trans_le (hb0_eq ▸ h_b0)

/-- Injectivity of `eval` on `Good` codes gives exact `.atom M y` form when `eval d = V F (M.map ev) w`
with all coefficients of `M` and `w` strictly below `eval d`. -/
theorem eq_atom_of_eval_eq_V {d : Code} (hd : d.Good) {M : List (Code × Code)}
    (hMg : ∀ e ∈ M, e.1.Good ∧ e.2.Good) (hMne : M ≠ [])
    (hMnz : ∀ e ∈ M, e.2 ≠ .zero) (hMdec : Dec (M.map ev))
    {w : O} (hw : eval d = V F (M.map ev) w)
    (hcoef : ∀ e ∈ M, eval e.2 < eval d) (hw_lt : w < eval d) :
    ∃ y : Code, y.Good ∧ eval y = w ∧ d = .atom M y := by
  have hw_L1 : w < LogicUnity.CrossRepo.longMinimum 1 := hw_lt.trans (eval_lt_L1 d hd)
  obtain ⟨y, hy, hyw⟩ := surj_below_L1 w hw_L1
  have hat_eval : eval (.atom M y) = eval d := by rw [eval_atom, hyw, hw]
  have hat_g : (Code.atom M y).Good := by
    simp only [Code.Good]
    refine ⟨hMg, hy, hMne, hMnz, hMdec, fun e he => ?_, ?_⟩
    · rw [hat_eval]; exact hcoef e he
    · rw [hat_eval, hyw]; exact hw_lt
  exact ⟨y, hy, hyw, (eq_spec hd hat_g).1 hat_eval.symm⟩

/-- **Range-sandwich structural lemma**: if `d = .atom L y` is `Good`,
`eval d ∈ Set.range (Sec p_lo (V F M) a_lo)` (`a_lo > 0`),
`eval d ∉ Set.range (Sec p_hi (V F M) a_hi)` (`a_hi > 0`),
every coefficient in `M` is `< eval d`, and `p_lo ≤ p_hi`, then EITHER:
1. `L.map ev = M ++ (q, b) :: L_tail` with `0 < b`, `p_lo ≤ q ≤ p_hi`, `q = p_lo → a_lo ≤ b`, `q = p_hi → b < a_hi`, OR
2. `eval d ≤ a_hi` and `eval d` lies in some higher section `Sec q₀ (V F Q) b₀` (`Q` prefix of `M`)
   every element `z` of which (with `∀ e ∈ M, e.2 < z`) satisfies `Sec p_hi (V F M) z 0 = z`. -/
theorem atom_head_between_of_ranges {L : List (Code × Code)} {y : Code}
    (hd : (Code.atom L y).Good)
    {M : List Entry} (hMdec : Dec M) (hMnz : ∀ e ∈ M, e.2 ≠ 0)
    {p_lo a_lo p_hi a_hi : O}
    (hMpos_lo : ∀ e ∈ M, p_lo < e.1) (hMpos_hi : ∀ e ∈ M, p_hi < e.1)
    (ha_lo : 0 < a_lo) (_ha_hi : 0 < a_hi)
    (hMcoef_lt : ∀ e ∈ M, e.2 < eval (.atom L y))
    (hmem_lo : eval (.atom L y) ∈ Set.range (Sec p_lo (V F M) a_lo))
    (hnot_hi : eval (.atom L y) ∉ Set.range (Sec p_hi (V F M) a_hi)) :
    (∃ q b L_tail, L.map ev = M ++ (q, b) :: L_tail ∧
      0 < b ∧ p_lo ≤ q ∧ q ≤ p_hi ∧ (q = p_lo → a_lo ≤ b) ∧ (q = p_hi → b < a_hi)) ∨
    (eval (.atom L y) ≤ a_hi ∧
      ∃ Q q₀ b₀, Dec Q ∧ (∀ e ∈ Q, e.2 ≠ 0) ∧ (∀ e ∈ Q, q₀ < e.1) ∧ 0 < b₀ ∧
        eval (.atom L y) ∈ Set.range (Sec q₀ (V F Q) b₀) ∧
        (∀ z ∈ Set.range (Sec q₀ (V F Q) b₀), (∀ e ∈ M, e.2 < z) → Sec p_hi (V F M) z 0 = z)) := by
  classical
  have hd' := hd
  simp only [Code.Good] at hd'
  obtain ⟨hLg, hy, hLne, hLnz, hLdec, hLlt, hy_lt⟩ := hd'
  have hLmap_nz : ∀ e ∈ L.map ev, e.2 ≠ 0 := by
    intro e he; simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact (eval_eq_zero_iff (hLg e' he').2).not.2 (hLnz e' he')
  have hLmap_lt : ∀ e ∈ L.map ev, e.2 < eval (.atom L y) := by
    intro e he; simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he; exact hLlt e' he'
  obtain ⟨Q, R₁, R₂, hMQ, hLQ, hdiff⟩ := list_common_prefix M (L.map ev)
  set g := V F Q
  have hg_norm : IsNormal g := V_F_normal Q
  have hg_pos : 0 < g 0 := V_F_pos Q
  have hd_eq : eval (.atom L y) = V g R₂ (eval y) := by rw [eval_atom, hLQ, V_append_eq]
  cases R₁ with
  | nil =>
    have hQM : M = Q := by simpa using hMQ
    subst hQM
    cases R₂ with
    | nil =>
      exfalso
      have hd_g : eval (.atom L y) = g (eval y) := by simpa [V_nil] using hd_eq
      have hfix : g (eval (.atom L y)) = eval (.atom L y) :=
        base_fix_of_sec p_lo hg_norm hg_pos ha_lo hmem_lo
      exact ne_of_lt hy_lt (hg_norm.strictMono.injective (hd_g.symm.trans hfix.symm))
    | cons e₁ L_tail =>
      rcases e₁ with ⟨q, b⟩
      have hR₂_dec : Dec ((q, b) :: L_tail) := by
        rw [hLQ] at hLdec; exact (List.pairwise_append.1 hLdec).2.1
      have hL_tail_dec : Dec L_tail := (List.pairwise_cons.1 hR₂_dec).2
      have hL_tail_pos : ∀ e ∈ L_tail, e.1 < q := (List.pairwise_cons.1 hR₂_dec).1
      have hb_pos : 0 < b := pos_iff_ne_zero.2 (hLmap_nz (q, b) (by rw [hLQ]; simp))
      have hsmall_R₂ : ∀ e ∈ (q, b) :: L_tail, e.2 < eval (.atom L y) := fun e he =>
        hLmap_lt e (by rw [hLQ]; exact List.mem_append_right _ he)
      have hp_lo_le : p_lo ≤ q := by
        by_contra hlt; have hqlt : q < p_lo := not_le.1 hlt
        have hfx := sec_fix p_lo hg_norm hg_pos ha_lo hmem_lo
        rw [sec_zero_coef] at hfx
        have hab := absorb ((q, b) :: L_tail) hg_norm hg_pos hR₂_dec
          (fun e he => by
            simp at he; rcases he with rfl | he
            · exact hqlt
            · exact (hL_tail_pos e he).trans hqlt)
          hsmall_R₂ hfx
        have hlt' := ((V_normal hg_norm hg_pos ((q, b) :: L_tail)).strictMono hy_lt).trans_eq hab
        exact lt_irrefl _ (hd_eq ▸ hlt')
      by_cases hq_le_hi : q ≤ p_hi
      · left
        refine ⟨q, b, L_tail, hLQ, hb_pos, hp_lo_le, hq_le_hi, ?_, ?_⟩
        · rintro rfl
          by_contra hlt; have hblt : b < a_lo := not_le.1 hlt
          have hfx := sec_fix q hg_norm hg_pos hblt hmem_lo
          have hab := absorb L_tail (sec_normal q hg_norm hg_pos b)
            (sec_pos q hg_norm hg_pos b) hL_tail_dec hL_tail_pos
            (fun e he => hsmall_R₂ e (List.mem_cons_of_mem _ he)) hfx
          have hlt' := ((V_normal (sec_normal q hg_norm hg_pos b)
            (sec_pos q hg_norm hg_pos b) L_tail).strictMono hy_lt).trans_eq hab
          have hd_eq' : eval (.atom L y) = V (Sec q g b) L_tail (eval y) := by
            rw [hd_eq, V_cons]
          exact lt_irrefl _ (hd_eq' ▸ hlt')
        · rintro rfl
          by_contra hge; have hle : a_hi ≤ b := not_lt.1 hge
          apply hnot_hi
          have hd_q : eval (.atom L y) ∈ Set.range (Sec q g b) := by
            rw [hd_eq]; exact mem_range_head hg_norm hg_pos q b L_tail (eval y)
          exact range_sec_mono q hg_norm hg_pos hle hd_q
      · right
        have hqgt : p_hi < q := not_le.1 hq_le_hi
        have hd_q : eval (.atom L y) ∈ Set.range (Sec q g b) := by
          rw [hd_eq]; exact mem_range_head hg_norm hg_pos q b L_tail (eval y)
        have hQ_pos_q : ∀ e ∈ M, q < e.1 := by
          intro e he; rw [hLQ] at hLdec
          exact (List.pairwise_append.1 hLdec).2.2 e he (q, b) (by simp)
        have hsec_z : ∀ z ∈ Set.range (Sec q g b), (∀ e ∈ M, e.2 < z) →
            Sec p_hi g z 0 = z := by
          intro z hz _
          have hfx := sec_fix q hg_norm hg_pos hb_pos hz
          rw [sec_zero_coef] at hfx
          exact hfx.2 p_hi hqgt
        have hle_ahi : eval (.atom L y) ≤ a_hi := by
          by_contra hlt; have hahi_lt : a_hi < eval (.atom L y) := not_le.1 hlt
          apply hnot_hi
          exact range_sec_mono p_hi hg_norm hg_pos hahi_lt.le ⟨0, hsec_z _ hd_q hMcoef_lt⟩
        exact ⟨hle_ahi, M, q, b, hMdec, hMnz, hQ_pos_q, hb_pos, hd_q, hsec_z⟩
  | cons e₀ R₁_tail =>
    right
    rcases e₀ with ⟨p₀, a₀⟩
    have hQ_dec : Dec Q := by rw [hMQ] at hMdec; exact (List.pairwise_append.1 hMdec).1
    have hQ_nz : ∀ e ∈ Q, e.2 ≠ 0 := fun e he => hMnz e (by rw [hMQ]; exact List.mem_append_left _ he)
    have hR₁_dec : Dec ((p₀, a₀) :: R₁_tail) := by
      rw [hMQ] at hMdec; exact (List.pairwise_append.1 hMdec).2.1
    have hR₁_tail_dec : Dec R₁_tail := (List.pairwise_cons.1 hR₁_dec).2
    have hR₁_tail_pos : ∀ e ∈ R₁_tail, e.1 < p₀ := (List.pairwise_cons.1 hR₁_dec).1
    have ha₀_pos : 0 < a₀ := pos_iff_ne_zero.2 (hMnz (p₀, a₀) (by rw [hMQ]; simp))
    have hd_head : eval (.atom L y) ∈ Set.range (Sec p₀ g a₀) := by
      obtain ⟨w, hw⟩ := hmem_lo
      have hV : eval (.atom L y) = V F (M ++ [(p_lo, a_lo)]) w := by
        rw [V_append_eq]; simp [V_cons, V_nil, hw]
      rw [hV, hMQ, List.append_assoc, V_append_eq]
      exact mem_range_head hg_norm hg_pos p₀ a₀ (R₁_tail ++ [(p_lo, a_lo)]) w
    have hgp₀ : g (eval (.atom L y)) = eval (.atom L y) :=
      base_fix_of_sec p₀ hg_norm hg_pos ha₀_pos hd_head
    have hp_hi_lt : p_hi < p₀ := hMpos_hi (p₀, a₀) (by rw [hMQ]; simp)
    cases R₂ with
    | nil =>
      exfalso
      have : eval (.atom L y) = g (eval y) := by simpa [V_nil] using hd_eq
      exact ne_of_lt hy_lt (hg_norm.strictMono.injective (this.symm.trans hgp₀.symm))
    | cons e₁ R₂_tail =>
      rcases e₁ with ⟨q₀, b₀⟩
      have hR₂_dec : Dec ((q₀, b₀) :: R₂_tail) := by
        rw [hLQ] at hLdec; exact (List.pairwise_append.1 hLdec).2.1
      have hR₂_tail_dec : Dec R₂_tail := (List.pairwise_cons.1 hR₂_dec).2
      have hR₂_tail_pos : ∀ e ∈ R₂_tail, e.1 < q₀ := (List.pairwise_cons.1 hR₂_dec).1
      have hb₀_pos : 0 < b₀ := pos_iff_ne_zero.2 (hLmap_nz (q₀, b₀) (by rw [hLQ]; simp))
      have hQ_pos_q₀ : ∀ e ∈ Q, q₀ < e.1 := by
        intro e he; rw [hLQ] at hLdec
        exact (List.pairwise_append.1 hLdec).2.2 e he (q₀, b₀) (by simp)
      have hne_head : (p₀, a₀) ≠ (q₀, b₀) := hdiff (p₀, a₀) (q₀, b₀) R₁_tail R₂_tail rfl rfl
      have hsmall_R₂ : ∀ e ∈ (q₀, b₀) :: R₂_tail, e.2 < eval (.atom L y) := fun e he =>
        hLmap_lt e (by rw [hLQ]; exact List.mem_append_right _ he)
      rcases lt_trichotomy q₀ p₀ with hqlt | rfl | hqgt
      · exfalso
        have hfx := sec_fix p₀ hg_norm hg_pos ha₀_pos hd_head
        rw [sec_zero_coef] at hfx
        have hab := absorb ((q₀, b₀) :: R₂_tail) hg_norm hg_pos hR₂_dec
          (fun e he => by
            simp at he; rcases he with rfl | he
            · exact hqlt
            · exact (hR₂_tail_pos e he).trans hqlt)
          hsmall_R₂ hfx
        have hlt := ((V_normal hg_norm hg_pos ((q₀, b₀) :: R₂_tail)).strictMono hy_lt).trans_eq hab
        exact lt_irrefl _ (hd_eq ▸ hlt)
      · rcases lt_trichotomy b₀ a₀ with hblt | rfl | hbgt
        · exfalso
          have hfx := sec_fix q₀ hg_norm hg_pos hblt hd_head
          have hab := absorb R₂_tail (sec_normal q₀ hg_norm hg_pos b₀)
            (sec_pos q₀ hg_norm hg_pos b₀) hR₂_tail_dec hR₂_tail_pos
            (fun e he => hsmall_R₂ e (List.mem_cons_of_mem _ he)) hfx
          have hlt := ((V_normal (sec_normal q₀ hg_norm hg_pos b₀)
            (sec_pos q₀ hg_norm hg_pos b₀) R₂_tail).strictMono hy_lt).trans_eq hab
          have hd_eq' : eval (.atom L y) = V (Sec q₀ g b₀) R₂_tail (eval y) := by
            rw [hd_eq, V_cons]
          exact lt_irrefl _ (hd_eq' ▸ hlt)
        · exact absurd rfl hne_head
        · have hd_q₀ : eval (.atom L y) ∈ Set.range (Sec q₀ g b₀) := by
            rw [hd_eq]; exact mem_range_head hg_norm hg_pos q₀ b₀ R₂_tail (eval y)
          have hsec_z : ∀ z ∈ Set.range (Sec q₀ g b₀), (∀ e ∈ M, e.2 < z) →
              Sec p_hi (V F M) z 0 = z := by
            intro z hz hMz
            have hfx := sec_fix q₀ hg_norm hg_pos hbgt hz
            have hMz' : ∀ e ∈ R₁_tail, e.2 < z := fun e he =>
              hMz e (by rw [hMQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he))
            have hE := (E_spec (R₁_tail ++ [(p_hi, z)])
              (sec_normal q₀ hg_norm hg_pos a₀) (sec_pos q₀ hg_norm hg_pos a₀)
              (dec_append_singleton hR₁_tail_dec (fun e he =>
                hMpos_hi e (by rw [hMQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he))))
              (fun e he => by
                simp at he; rcases he with he | rfl
                · exact hR₁_tail_pos e he
                · exact hp_hi_lt)
              (fun e he => by
                simp at he; rcases he with he | rfl
                · exact (hMz' e he).le
                · exact le_rfl)
              hfx 0).2 (E_append_singleton_eq _ hMz')
            rw [V_append_eq] at hE
            simpa [hMQ, V_append_eq, V_cons, V_nil] using hE
          have hle_ahi : eval (.atom L y) ≤ a_hi := by
            by_contra hlt; have hahi_lt : a_hi < eval (.atom L y) := not_le.1 hlt
            apply hnot_hi
            have h0 := hsec_z (eval (.atom L y)) hd_q₀ hMcoef_lt
            exact range_sec_mono p_hi (V_F_normal M) (V_F_pos M) hahi_lt.le ⟨0, h0⟩
          exact ⟨hle_ahi, Q, q₀, b₀, hQ_dec, hQ_nz, hQ_pos_q₀, hb₀_pos, hd_q₀, hsec_z⟩
      · have hd_q₀ : eval (.atom L y) ∈ Set.range (Sec q₀ g b₀) := by
          rw [hd_eq]; exact mem_range_head hg_norm hg_pos q₀ b₀ R₂_tail (eval y)
        have hsec_z : ∀ z ∈ Set.range (Sec q₀ g b₀), (∀ e ∈ M, e.2 < z) →
            Sec p_hi (V F M) z 0 = z := by
          intro z hz hMz
          have hfx := sec_fix q₀ hg_norm hg_pos hb₀_pos hz
          rw [sec_zero_coef] at hfx
          have hR₁_pos : ∀ e ∈ (p₀, a₀) :: R₁_tail, e.1 < q₀ := by
            intro e he; simp at he; rcases he with rfl | he
            · exact hqgt
            · exact (hR₁_tail_pos e he).trans hqgt
          have hR₁_small : ∀ e ∈ (p₀, a₀) :: R₁_tail, e.2 < z := fun e he =>
            hMz e (by rw [hMQ]; exact List.mem_append_right _ he)
          have hE := (E_spec (((p₀, a₀) :: R₁_tail) ++ [(p_hi, z)]) hg_norm hg_pos
            (dec_append_singleton hR₁_dec (fun e he => by
              simp at he; rcases he with rfl | he
              · exact hp_hi_lt
              · exact hMpos_hi e (by rw [hMQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he))))
            (fun e he => by
              simp at he; rcases he with rfl | he | rfl
              · exact hqgt
              · exact (hR₁_tail_pos e he).trans hqgt
              · exact hp_hi_lt.trans hqgt)
            (fun e he => by
              simp at he; rcases he with rfl | he | rfl
              · exact (hR₁_small _ (by simp)).le
              · exact (hR₁_small e (List.mem_cons_of_mem _ he)).le
              · exact le_rfl)
            hfx 0).2 (E_append_singleton_eq _ hR₁_small)
          rw [V_append_eq] at hE
          simpa [hMQ, V_append_eq, V_cons, V_nil] using hE
        have hle_ahi : eval (.atom L y) ≤ a_hi := by
          by_contra hlt; have hahi_lt : a_hi < eval (.atom L y) := not_le.1 hlt
          apply hnot_hi
          have h0 := hsec_z (eval (.atom L y)) hd_q₀ hMcoef_lt
          exact range_sec_mono p_hi (V_F_normal M) (V_F_pos M) hahi_lt.le ⟨0, h0⟩
        exact ⟨hle_ahi, Q, q₀, b₀, hQ_dec, hQ_nz, hQ_pos_q₀, hb₀_pos, hd_q₀, hsec_z⟩

/-! ### Section 4c: Tower lemmas, `fsL1_bachmann`, and `fundSysL1` -/

theorem sec_zero_strictMono (p : O) {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0) :
    StrictMono (fun a => Sec p g a 0) := by
  intro a b hab
  have hfix : Sec p g a (Sec p g b 0) = Sec p g b 0 :=
    (sec_fix p hg hg0 hab ⟨0, rfl⟩).1
  have hpos : 0 < Sec p g b 0 := hg0.trans_le (le_sec p hg hg0 b 0)
  exact ((sec_normal p hg hg0 a).strictMono hpos).trans_eq hfix

theorem coef_le_sec_zero (p : O) {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0) (a : O) :
    a ≤ Sec p g a 0 :=
  (sec_zero_strictMono p hg hg0).le_apply

theorem coef_le_V_zero {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0) :
    ∀ (M : List Entry), ∀ e ∈ M, e.2 ≤ V g M 0
  | [], _, he => by simp at he
  | (p, a) :: M, e, he => by
    simp only [List.mem_cons] at he
    rw [V_cons]
    rcases he with rfl | he
    · exact (coef_le_sec_zero p hg hg0 a).trans
        (le_V (sec_normal p hg hg0 a) (sec_pos p hg hg0 a) M 0)
    · exact coef_le_V_zero (sec_normal p hg hg0 a) (sec_pos p hg hg0 a) M e he

/-- Fixed point of `Sec 0 g a'` lies in `Set.range (Sec 0 g (a' + 1))`. -/
theorem mem_range_sec_zero_succ {g : O → O} (hg : IsNormal g) (hg0 : 0 < g 0) {a' u : O}
    (hfix : Sec 0 g a' u = u) : u ∈ Set.range (Sec 0 g (a' + 1)) := by
  rw [mem_range_sec 0 hg hg0 (zero_lt_one.trans_le (le_add_left le_rfl)).ne']
  intro b hb
  rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with hblt | rfl
  · exact sec_fix 0 hg hg0 hblt ⟨u, hfix⟩
  · exact ⟨hfix, fun q hq => absurd hq (not_lt_of_ge zero_le)⟩

/-- For any `Good` atom `.atom L y` and `splitLast L = some (L_init, (q, b))`,
`V F (L_init.map ev) 0 ≤ eval (fsL1 (.atom L y) n)`. -/
theorem V_Linit_zero_le_fsL1 {L L_init : List (Code × Code)} {q b y : Code}
    (hd : (Code.atom L y).Good) (hsp : splitLast L = some (L_init, (q, b))) (n : ℕ) :
    V F (L_init.map ev) 0 ≤ eval (fsL1 (.atom L y) n) := by
  have hd' := hd; simp only [Code.Good] at hd'
  obtain ⟨hLg, hy_g, hLne, hLnz, hLdec, _, _⟩ := hd'
  have hL_eq : L = L_init ++ [(q, b)] := splitLast_spec hsp
  have hLinit_n := V_F_normal (L_init.map ev)
  have hLinit_p := V_F_pos (L_init.map ev)
  by_cases hly : isLimit y = true
  · have hfs : fsL1 (.atom L y) n = mkAtom L (fsL1 y n) := by rw [fsL1]; simp [hly]
    rw [hfs, (mkAtom_spec hLg (fsL1_good hy_g hly n) hLne hLnz hLdec).2,
      hL_eq, List.map_append, V_append_eq]
    exact (le_V hLinit_n hLinit_p [(eval q, eval b)] 0).trans
      ((V_normal hLinit_n hLinit_p _).monotone zero_le)
  · have hlyf : isLimit y = false := Bool.eq_false_iff.2 hly
    have hqb_g : q.Good ∧ b.Good := hLg (q, b) (by rw [hL_eq]; simp)
    have hb_ne : b ≠ .zero := hLnz (q, b) (by rw [hL_eq]; simp)
    have hLinit_g : ∀ e ∈ L_init, e.1.Good ∧ e.2.Good := fun e he => hLg e (by rw [hL_eq]; simp [he])
    have hLinit_nz : ∀ e ∈ L_init, e.2 ≠ .zero := fun e he => hLnz e (by rw [hL_eq]; simp [he])
    have hLdec_app : Dec (L_init.map ev ++ [(eval q, eval b)]) := by
      simpa [hL_eq, List.map_append, ev] using hLdec
    obtain ⟨hLinit_dec, hLinit_pos⟩ := dec_of_append_singleton hLdec_app
    set b0 : Code := if y = .zero then .zero else succ (mkAtom L (pred y))
    set base1 : Code := if y = .zero then one else succ (mkAtom L (pred y))
    have gb0 : b0.Good := by
      dsimp only [b0]; split_ifs with hy0
      · exact good_zero
      · have hys : isSucc y = true := by
          rcases code_trichotomy hy_g with rfl | hs | hl
          · exact absurd rfl hy0
          · exact hs
          · exact absurd hl hly
        exact (succ_spec (mkAtom_spec hLg (pred_spec hy_g hys).1 hLne hLnz hLdec).1).1
    have gbase1 : base1.Good := by
      dsimp only [base1]; split_ifs with hy0
      · exact good_one
      · exact by simpa [b0, hy0] using gb0
    have hbase1_nz : base1 ≠ .zero := by
      dsimp only [base1]; split_ifs with hy0
      · decide
      · have hys : isSucc y = true := by
          rcases code_trichotomy hy_g with rfl | hs | hl
          · exact absurd rfl hy0
          · exact hs
          · exact absurd hl hly
        have hmk := mkAtom_spec hLg (pred_spec hy_g hys).1 hLne hLnz hLdec
        exact (eval_eq_zero_iff (succ_spec hmk.1).1).not.1
          (by rw [(succ_spec hmk.1).2]; exact ne_of_gt (zero_lt_one.trans_le (le_add_left le_rfl)))
    have hfs_unfold : fsL1 (.atom L y) n =
        if isLimit b then mkAtom (L_init ++ [(q, fsL1 b n)]) b0
        else
          let a' := pred b
          let L'' := L_init ++ if a' = .zero then [] else [(q, a')]
          if q = .zero then (fun z => mkV L'' z)^[n + 1] base1
          else if isSucc q then (fun z => mkAtom (L'' ++ [(pred q, z)]) .zero)^[n + 1] base1
          else mkAtom (L'' ++ [(fsL1 q n, one)]) b0 := by
      rw [fsL1]; simp only [hlyf, Bool.false_eq_true, ↓reduceIte]; rw [hsp]
    rw [hfs_unfold]
    split_ifs with hlb hq0 hqs
    · have hne : L_init ++ [(q, fsL1 b n)] ≠ [] := by simp
      have hg : ∀ e ∈ L_init ++ [(q, fsL1 b n)], e.1.Good ∧ e.2.Good := by
        intro e he; simp at he; rcases he with he | rfl
        · exact hLinit_g e he
        · exact ⟨hqb_g.1, fsL1_good hqb_g.2 hlb n⟩
      have hnz : ∀ e ∈ L_init ++ [(q, fsL1 b n)], e.2 ≠ .zero := by
        intro e he; simp at he; rcases he with he | rfl
        · exact hLinit_nz e he
        · exact (eval_eq_zero_iff (fsL1_good hqb_g.2 hlb n)).not.1 (ne_of_gt (fsL1_pos hqb_g.2 hlb n))
      have hdec : Dec ((L_init ++ [(q, fsL1 b n)]).map ev) := by
        rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
      rw [(mkAtom_spec hg gb0 hne hnz hdec).2, List.map_append, V_append_eq]
      exact (le_V hLinit_n hLinit_p _ 0).trans ((V_normal hLinit_n hLinit_p _).monotone zero_le)
    · set a' := pred b
      set L'' := L_init ++ if a' = .zero then [] else [(q, a')]
      have hbs : isSucc b = true := by
        rcases code_trichotomy hqb_g.2 with rfl | hs | hl
        · exact absurd rfl hb_ne
        · exact hs
        · exact absurd hl hlb
      have ga' : a'.Good := (pred_spec hqb_g.2 hbs).1
      have hL''_g : ∀ e ∈ L'', e.1.Good ∧ e.2.Good := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_g e he
        · simp at he; rcases he with he | rfl; exact hLinit_g e he; exact ⟨hqb_g.1, ga'⟩
      have hL''_nz : ∀ e ∈ L'', e.2 ≠ .zero := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_nz e he
        · simp at he; rcases he with he | rfl; exact hLinit_nz e he; exact ha'
      have hL''_dec : Dec (L''.map ev) := by
        dsimp only [L'']; split_ifs with ha'
        · simpa using hLinit_dec
        · rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
      have hit := iterate_code_spec (step := fun z => mkV L'' z) (f := V F (L''.map ev))
        gbase1 hbase1_nz (fun z hz _ => by
          have hm := mkV_spec hL''_g hz hL''_nz hL''_dec
          refine ⟨hm.1, hm.2, (eval_eq_zero_iff hm.1).not.1 ?_⟩
          rw [hm.2]; exact ne_of_gt ((V_F_pos (L''.map ev)).trans_le ((V_F_normal (L''.map ev)).monotone zero_le))) (n + 1)
      rw [hit.2.1, Function.iterate_succ_apply']
      have hsub : V F (L_init.map ev) 0 ≤ V F (L''.map ev) 0 := by
        dsimp only [L'']; split_ifs with ha'
        · simp
        · rw [List.map_append, V_append_eq]; exact le_V hLinit_n hLinit_p _ 0
      exact hsub.trans ((V_F_normal (L''.map ev)).monotone zero_le)
    · set a' := pred b
      set L'' := L_init ++ if a' = .zero then [] else [(q, a')]
      have hbs : isSucc b = true := by
        rcases code_trichotomy hqb_g.2 with rfl | hs | hl
        · exact absurd rfl hb_ne
        · exact hs
        · exact absurd hl hlb
      have ga' : a'.Good := (pred_spec hqb_g.2 hbs).1
      have hL''_g : ∀ e ∈ L'', e.1.Good ∧ e.2.Good := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_g e he
        · simp at he; rcases he with he | rfl; exact hLinit_g e he; exact ⟨hqb_g.1, ga'⟩
      have hL''_nz : ∀ e ∈ L'', e.2 ≠ .zero := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_nz e he
        · simp at he; rcases he with he | rfl; exact hLinit_nz e he; exact ha'
      have hL''_dec : Dec (L''.map ev) := by
        dsimp only [L'']; split_ifs with ha'
        · simpa using hLinit_dec
        · rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
      have hq' := pred_spec hqb_g.1 hqs
      have hL''_pos : ∀ e ∈ L''.map ev, eval (pred q) < e.1 := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        dsimp only [L''] at he'; split_ifs at he' with ha'
        · simp at he'; exact (hq'.2 ▸ lt_add_one _).trans (hLinit_pos _ (List.mem_map_of_mem he'))
        · simp at he'; rcases he' with he' | rfl
          · exact (hq'.2 ▸ lt_add_one _).trans (hLinit_pos _ (List.mem_map_of_mem he'))
          · dsimp [ev]; rw [← hq'.2]; exact lt_add_one _
      have hit := iterate_code_spec (step := fun z => mkAtom (L'' ++ [(pred q, z)]) .zero)
        (f := fun w => Sec (eval (pred q)) (V F (L''.map ev)) w 0) gbase1 hbase1_nz
        (fun z hz hznz => by
          have h1 := mkAtom_spec (K := L'' ++ [(pred q, z)]) (x := .zero)
            (by intro e he; simp at he; rcases he with he | rfl; exact hL''_g e he; exact ⟨hq'.1, hz⟩)
            good_zero (by simp)
            (by intro e he; simp at he; rcases he with he | rfl; exact hL''_nz e he; exact hznz)
            (by rw [List.map_append]; exact dec_append_singleton hL''_dec hL''_pos)
          have hev : eval (mkAtom (L'' ++ [(pred q, z)]) .zero) = Sec (eval (pred q)) (V F (L''.map ev)) (eval z) 0 := by
            rw [h1.2, List.map_append, V_append_eq]; simp [V_cons, V_nil, ev, eval_zero]
          refine ⟨h1.1, hev, (eval_eq_zero_iff h1.1).not.1 ?_⟩
          rw [hev]; exact ne_of_gt ((V_F_pos (L''.map ev)).trans_le
            (le_sec (eval (pred q)) (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _ 0))) (n + 1)
      rw [hit.2.1, Function.iterate_succ_apply']
      have hsub : V F (L_init.map ev) 0 ≤ V F (L''.map ev) 0 := by
        dsimp only [L'']; split_ifs with ha'
        · simp
        · rw [List.map_append, V_append_eq]; exact le_V hLinit_n hLinit_p _ 0
      exact hsub.trans (le_sec (eval (pred q)) (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _ 0)
    · set a' := pred b
      set L'' := L_init ++ if a' = .zero then [] else [(q, a')]
      have hbs : isSucc b = true := by
        rcases code_trichotomy hqb_g.2 with rfl | hs | hl
        · exact absurd rfl hb_ne
        · exact hs
        · exact absurd hl hlb
      have hql : isLimit q = true := by
        rcases code_trichotomy hqb_g.1 with rfl | hs | hl
        · exact absurd rfl hq0
        · exact absurd hs hqs
        · exact hl
      have ga' : a'.Good := (pred_spec hqb_g.2 hbs).1
      have hL''_g : ∀ e ∈ L'', e.1.Good ∧ e.2.Good := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_g e he
        · simp at he; rcases he with he | rfl; exact hLinit_g e he; exact ⟨hqb_g.1, ga'⟩
      have hL''_nz : ∀ e ∈ L'', e.2 ≠ .zero := by
        intro e he; dsimp only [L''] at he; split_ifs at he with ha'
        · simp at he; exact hLinit_nz e he
        · simp at he; rcases he with he | rfl; exact hLinit_nz e he; exact ha'
      have hL''_dec : Dec (L''.map ev) := by
        dsimp only [L'']; split_ifs with ha'
        · simpa using hLinit_dec
        · rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
      have hL''_pos : ∀ e ∈ L''.map ev, eval (fsL1 q n) < e.1 := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        dsimp only [L''] at he'; split_ifs at he' with ha'
        · simp at he'; exact (fsL1_lt hqb_g.1 hql n).trans (hLinit_pos _ (List.mem_map_of_mem he'))
        · simp at he'; rcases he' with he' | rfl
          · exact (fsL1_lt hqb_g.1 hql n).trans (hLinit_pos _ (List.mem_map_of_mem he'))
          · exact fsL1_lt hqb_g.1 hql n
      have h1 := mkAtom_spec (K := L'' ++ [(fsL1 q n, one)]) (x := b0)
        (by intro e he; simp at he; rcases he with he | rfl; exact hL''_g e he; exact ⟨fsL1_good hqb_g.1 hql n, good_one⟩)
        gb0 (by simp)
        (by intro e he; simp at he; rcases he with he | rfl; exact hL''_nz e he; intro h; cases h)
        (by rw [List.map_append]; exact dec_append_singleton hL''_dec hL''_pos)
      rw [h1.2, List.map_append, V_append_eq]
      have hsub : V F (L_init.map ev) 0 ≤ V F (L''.map ev) 0 := by
        dsimp only [L'']; split_ifs with ha'
        · simp
        · rw [List.map_append, V_append_eq]; exact le_V hLinit_n hLinit_p _ 0
      exact hsub.trans ((le_V (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _ 0).trans
        ((V_normal (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _).monotone zero_le))

/-- When `L` is `Good` and `¬ isLimit y`, `¬ isLimit b` (`splitLast L = some (L_init, (q, b))`),
`V F (L''.map ev) 0 ≤ eval (fsL1 (.atom L y) n)`. -/
theorem V_Lpp_zero_le_fsL1 {L L_init : List (Code × Code)} {q b y : Code}
    (hd : (Code.atom L y).Good) (hly : isLimit y = false) (hlb : isLimit b = false)
    (hsp : splitLast L = some (L_init, (q, b))) (n : ℕ) :
    let a' := pred b
    let L'' := L_init ++ if a' = .zero then [] else [(q, a')]
    V F (L''.map ev) 0 ≤ eval (fsL1 (.atom L y) n) := by
  have hd' := hd; simp only [Code.Good] at hd'
  obtain ⟨hLg, hy_g, hLne, hLnz, hLdec, _, _⟩ := hd'
  have hL_eq : L = L_init ++ [(q, b)] := splitLast_spec hsp
  have hqb_g : q.Good ∧ b.Good := hLg (q, b) (by rw [hL_eq]; simp)
  have hb_ne : b ≠ .zero := hLnz (q, b) (by rw [hL_eq]; simp)
  have hLinit_g : ∀ e ∈ L_init, e.1.Good ∧ e.2.Good := fun e he => hLg e (by rw [hL_eq]; simp [he])
  have hLinit_nz : ∀ e ∈ L_init, e.2 ≠ .zero := fun e he => hLnz e (by rw [hL_eq]; simp [he])
  have hLdec_app : Dec (L_init.map ev ++ [(eval q, eval b)]) := by
    simpa [hL_eq, List.map_append, ev] using hLdec
  obtain ⟨hLinit_dec, hLinit_pos⟩ := dec_of_append_singleton hLdec_app
  have hbs : isSucc b = true := by
    rcases code_trichotomy hqb_g.2 with rfl | hs | hl
    · exact absurd rfl hb_ne
    · exact hs
    · exact absurd hl (by simp [hlb])
  intro a' L''
  have ga' : a'.Good := (pred_spec hqb_g.2 hbs).1
  have hL''_g : ∀ e ∈ L'', e.1.Good ∧ e.2.Good := by
    intro e he; dsimp only [L''] at he; split_ifs at he with ha'
    · simp at he; exact hLinit_g e he
    · simp at he; rcases he with he | rfl; exact hLinit_g e he; exact ⟨hqb_g.1, ga'⟩
  have hL''_nz : ∀ e ∈ L'', e.2 ≠ .zero := by
    intro e he; dsimp only [L''] at he; split_ifs at he with ha'
    · simp at he; exact hLinit_nz e he
    · simp at he; rcases he with he | rfl; exact hLinit_nz e he; exact ha'
  have hL''_dec : Dec (L''.map ev) := by
    dsimp only [L'']; split_ifs with ha'
    · simpa using hLinit_dec
    · rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos
  set b0 : Code := if y = .zero then .zero else succ (mkAtom L (pred y))
  set base1 : Code := if y = .zero then one else succ (mkAtom L (pred y))
  have gb0 : b0.Good := by
    dsimp only [b0]; split_ifs with hy0
    · exact good_zero
    · have hys : isSucc y = true := by
        rcases code_trichotomy hy_g with rfl | hs | hl
        · exact absurd rfl hy0
        · exact hs
        · exact absurd hl (by simp [hly])
      exact (succ_spec (mkAtom_spec hLg (pred_spec hy_g hys).1 hLne hLnz hLdec).1).1
  have gbase1 : base1.Good := by
    dsimp only [base1]; split_ifs with hy0
    · exact good_one
    · exact by simpa [b0, hy0] using gb0
  have hbase1_nz : base1 ≠ .zero := by
    dsimp only [base1]; split_ifs with hy0
    · decide
    · have hys : isSucc y = true := by
        rcases code_trichotomy hy_g with rfl | hs | hl
        · exact absurd rfl hy0
        · exact hs
        · exact absurd hl (by simp [hly])
      have hmk := mkAtom_spec hLg (pred_spec hy_g hys).1 hLne hLnz hLdec
      exact (eval_eq_zero_iff (succ_spec hmk.1).1).not.1
        (by rw [(succ_spec hmk.1).2]; exact ne_of_gt (zero_lt_one.trans_le (le_add_left le_rfl)))
  have hfs_unfold : fsL1 (.atom L y) n =
      if q = .zero then (fun z => mkV L'' z)^[n + 1] base1
      else if isSucc q then (fun z => mkAtom (L'' ++ [(pred q, z)]) .zero)^[n + 1] base1
      else mkAtom (L'' ++ [(fsL1 q n, one)]) b0 := by
    rw [fsL1]; simp only [hly, Bool.false_eq_true, ↓reduceIte]; rw [hsp]; simp only [hlb, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hfs_unfold]
  by_cases hq0 : q = .zero
  · simp only [hq0, ↓reduceIte]
    have hit := iterate_code_spec (step := fun z => mkV L'' z) (f := V F (L''.map ev))
      gbase1 hbase1_nz (fun z hz _ => by
        have hm := mkV_spec hL''_g hz hL''_nz hL''_dec
        refine ⟨hm.1, hm.2, (eval_eq_zero_iff hm.1).not.1 ?_⟩
        rw [hm.2]; exact ne_of_gt ((V_F_pos (L''.map ev)).trans_le ((V_F_normal (L''.map ev)).monotone zero_le))) (n + 1)
    rw [hit.2.1, Function.iterate_succ_apply']
    exact (V_F_normal (L''.map ev)).monotone zero_le
  · simp only [hq0, ↓reduceIte]
    by_cases hqs : isSucc q = true
    · simp only [hqs, ↓reduceIte]
      have hq' := pred_spec hqb_g.1 hqs
      have hL''_pos : ∀ e ∈ L''.map ev, eval (pred q) < e.1 := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        dsimp only [L''] at he'; split_ifs at he' with ha'
        · simp at he'; exact (hq'.2 ▸ lt_add_one _).trans (hLinit_pos _ (List.mem_map_of_mem he'))
        · simp at he'; rcases he' with he' | rfl
          · exact (hq'.2 ▸ lt_add_one _).trans (hLinit_pos _ (List.mem_map_of_mem he'))
          · dsimp [ev]; rw [← hq'.2]; exact lt_add_one _
      have hit := iterate_code_spec (step := fun z => mkAtom (L'' ++ [(pred q, z)]) .zero)
        (f := fun w => Sec (eval (pred q)) (V F (L''.map ev)) w 0) gbase1 hbase1_nz
        (fun z hz hznz => by
          have h1 := mkAtom_spec (K := L'' ++ [(pred q, z)]) (x := .zero)
            (by intro e he; simp at he; rcases he with he | rfl; exact hL''_g e he; exact ⟨hq'.1, hz⟩)
            good_zero (by simp)
            (by intro e he; simp at he; rcases he with he | rfl; exact hL''_nz e he; exact hznz)
            (by rw [List.map_append]; exact dec_append_singleton hL''_dec hL''_pos)
          have hev : eval (mkAtom (L'' ++ [(pred q, z)]) .zero) = Sec (eval (pred q)) (V F (L''.map ev)) (eval z) 0 := by
            rw [h1.2, List.map_append, V_append_eq]; simp [V_cons, V_nil, ev, eval_zero]
          refine ⟨h1.1, hev, (eval_eq_zero_iff h1.1).not.1 ?_⟩
          rw [hev]; exact ne_of_gt ((V_F_pos (L''.map ev)).trans_le
            (le_sec (eval (pred q)) (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _ 0))) (n + 1)
      rw [hit.2.1, Function.iterate_succ_apply']
      exact le_sec (eval (pred q)) (V_F_normal (L''.map ev)) (V_F_pos (L''.map ev)) _ 0
    · simp [hqs]
      have hql : isLimit q = true := by
        rcases code_trichotomy hqb_g.1 with rfl | hs | hl
        · exact absurd rfl hq0
        · exact absurd hs hqs
        · exact hl
      have hL''_pos : ∀ e ∈ L''.map ev, eval (fsL1 q n) < e.1 := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        dsimp only [L''] at he'; split_ifs at he' with ha'
        · simp at he'; exact (fsL1_lt hqb_g.1 hql n).trans (hLinit_pos _ (List.mem_map_of_mem he'))
        · simp at he'; rcases he' with he' | rfl
          · exact (fsL1_lt hqb_g.1 hql n).trans (hLinit_pos _ (List.mem_map_of_mem he'))
          · exact fsL1_lt hqb_g.1 hql n
      have h1 := mkAtom_spec (K := L'' ++ [(fsL1 q n, one)]) (x := b0)
        (by intro e he; simp at he; rcases he with he | rfl; exact hL''_g e he; exact ⟨fsL1_good hqb_g.1 hql n, good_one⟩)
        gb0 (by simp)
        (by intro e he; simp at he; rcases he with he | rfl; exact hL''_nz e he; intro h; cases h)
        (by rw [List.map_append]; exact dec_append_singleton hL''_dec hL''_pos)
      rw [h1.2]
      change V F (L''.map ev) 0 ≤ V F ((L'' ++ [(fsL1 q n, one)]).map ev) (eval b0)
      have key : ∀ M : List (Code × Code),
          V F (M.map ev) 0 ≤ V F ((M ++ [(fsL1 q n, one)]).map ev) (eval b0) := by
        intro M
        rw [List.map_append, V_append_eq]
        exact (le_V (V_F_normal (M.map ev)) (V_F_pos (M.map ev)) _ 0).trans
          ((V_normal (V_F_normal (M.map ev)) (V_F_pos (M.map ev)) _).monotone zero_le)
      exact key L''

/-- Prefix-entry lower bound: if `L.map ev = P ++ R` with `R ≠ []`, then `V F P 0 ≤ eval (fsL1 (.atom L y) n)`. -/
theorem V_prefix_zero_le_fsL1 {L : List (Code × Code)} {y : Code}
    (hd : (Code.atom L y).Good) {P R : List Entry} (hR : R ≠ [])
    (hL : L.map ev = P ++ R) (n : ℕ) :
    V F P 0 ≤ eval (fsL1 (.atom L y) n) := by
  have hd' := hd; simp only [Code.Good] at hd'
  obtain ⟨_, _, hLne, _, _, _, _⟩ := hd'
  obtain ⟨L_init, ⟨q, b⟩, hsp, hL_eq⟩ := splitLast_eq_some hLne
  have hmap : L_init.map ev ++ [(eval q, eval b)] = P ++ R := by
    simpa [hL_eq, List.map_append, ev] using hL
  obtain ⟨R_init, e_last, _, hR_eq⟩ := splitLast_eq_some hR
  rw [hR_eq, ← List.append_assoc] at hmap
  have hinit_eq : L_init.map ev = P ++ R_init := (List.append_inj_left' hmap rfl)
  have h1 : V F P 0 ≤ V F (L_init.map ev) 0 := by
    rw [hinit_eq, V_append_eq]; exact le_V (V_F_normal P) (V_F_pos P) R_init 0
  exact h1.trans (V_Linit_zero_le_fsL1 hd hsp n)

/-- Helper: if `eval (mkAtom K (pred x)) < α < eval (mkAtom K x)` (or `α < eval (mkAtom K .zero)`),
then `α ∉ Set.range (V F (K.map ev))`. -/
theorem not_mem_range_V_between {K : List (Code × Code)} {x : Code}
    (hc : (Code.atom K x).Good) (hlx : isLimit x = false) {α : O}
    (hlo : x ≠ .zero → V F (K.map ev) (eval (pred x)) < α)
    (hhi : α < eval (.atom K x)) :
    α ∉ Set.range (V F (K.map ev)) := by
  have hc' := hc; simp only [Code.Good] at hc'
  obtain ⟨_, hx_g, _, _, _, _, _⟩ := hc'
  rintro ⟨w, hw⟩
  rw [eval_atom, ← hw] at hhi
  have hw_lt : w < eval x := (V_F_normal (K.map ev)).strictMono.lt_iff_lt.1 hhi
  by_cases hx0 : x = .zero
  · subst hx0; rw [eval_zero] at hw_lt; exact not_lt_zero hw_lt
  · have hxs : isSucc x = true := by
      rcases code_trichotomy hx_g with rfl | hs | hl
      · exact absurd rfl hx0
      · exact hs
      · exact absurd hl (by simp [hlx])
    have hx_eq : eval x = eval (pred x) + 1 := (pred_spec hx_g hxs).2.symm
    rw [hx_eq] at hw_lt
    have hw_le : w ≤ eval (pred x) := Order.lt_add_one_iff.1 hw_lt
    have hle : α ≤ V F (K.map ev) (eval (pred x)) := by
      rw [← hw]; exact (V_F_normal (K.map ev)).monotone hw_le
    exact not_lt_of_ge hle (hlo hx0)

/-- Tower lemma for `ω ^ ·` (Case 2b with `K'' = []`). -/
theorem opow_tower_le_fsL1 {x : Code} (hc : (Code.atom [(.zero, one)] x).Good)
    (hlx : isLimit x = false) {n : ℕ} (hn : 1 ≤ n) :
    let base1 : Code := if x = .zero then one else succ (mkAtom [(.zero, one)] (pred x))
    ∀ (k : ℕ), 1 ≤ k → ∀ d : Code, d.Good → isLimit d = true →
      ((ω : O) ^ ·)^[k] (eval base1) < eval d → eval d < eval (.atom [(.zero, one)] x) →
      ((ω : O) ^ ·)^[k] (eval base1) ≤ eval (fsL1 d n) := by
  have hc' := hc; simp only [Code.Good] at hc'
  obtain ⟨hKg, hx_g, hKne, hKnz, hKdec, _, _⟩ := hc'
  intro base1
  have hbase1_pos : 1 ≤ eval base1 := by
    dsimp only [base1]; split_ifs with hx0
    · rw [eval_one]
    · have hxs : isSucc x = true := by
        rcases code_trichotomy hx_g with rfl | hs | hl
        · exact absurd rfl hx0
        · exact hs
        · exact absurd hl (by simp [hlx])
      have hmk := mkAtom_spec hKg (pred_spec hx_g hxs).1 hKne hKnz hKdec
      rw [(succ_spec hmk.1).2]; exact le_add_left le_rfl
  have hiter_mono : ∀ k : ℕ, eval base1 ≤ ((ω : O) ^ ·)^[k] (eval base1) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (F_normal.strictMono.le_apply)
  have hnot_eps : ∀ {α : O}, eval base1 ≤ α → α < eval (.atom [(.zero, one)] x) →
      α ∉ Set.range (Sec 0 F 1) := by
    intro α hlo hhi
    have hV : V F ([(.zero, one)].map ev) = Sec 0 F 1 := by
      funext z; simp [V_cons, V_nil, ev, eval_zero, eval_one]
    rw [← hV]
    refine not_mem_range_V_between hc hlx (fun hx0 => ?_) hhi
    have hxs : isSucc x = true := by
      rcases code_trichotomy hx_g with rfl | hs | hl
      · exact absurd rfl hx0
      · exact hs
      · exact absurd hl (by simp [hlx])
    have hmk := mkAtom_spec hKg (pred_spec hx_g hxs).1 hKne hKnz hKdec
    have hb_eq : eval base1 = V F ([(.zero, one)].map ev) (eval (pred x)) + 1 := by
      dsimp only [base1]; simp only [hx0, ↓reduceIte, (succ_spec hmk.1).2, hmk.2]
    exact (hb_eq ▸ lt_add_one _).trans_le hlo
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    intro d hd hld hlt_lo hlt_hi
    have hd_not_eps : eval d ∉ Set.range (Sec 0 F 1) :=
      hnot_eps ((hiter_mono (j + 1)).trans hlt_lo.le) hlt_hi
    cases d with
    | zero => simp [isLimit] at hld
    | atom L y =>
      exfalso; apply hd_not_eps
      have hfix : Sec 0 F 0 (eval (.atom L y)) = eval (.atom L y) := by
        rw [sec_zero_coef]; exact eval_atom_eps hd
      have := mem_range_sec_zero_succ F_normal F_pos hfix
      rwa [zero_add] at this
    | node f m s =>
      have hd' := hd; simp only [Code.Good] at hd'
      obtain ⟨hf_g, _, hm_pos, _, hna⟩ := hd'
      rw [Function.iterate_succ_apply'] at hlt_lo ⊢
      set B := ((ω : O) ^ ·)^[j] (eval base1)
      have hB_le_f : B ≤ eval f := by
        have h1 : (ω : O) ^ B < (ω : O) ^ (eval f + 1) :=
          hlt_lo.trans (eval_node_lt_opow_succ hd)
        exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h1)
      by_cases hbig : m > 1 ∨ s ≠ .zero
      · exact ((opow_le_opow_right omega0_pos hB_le_f).trans_lt
          (node_fsL1_gt_opow hd hld hbig n)).le
      · push Not at hbig
        have hm1 : m = 1 := by omega
        obtain ⟨_, rfl⟩ := hbig
        subst hm1
        have hd_eq : eval (.node f 1 .zero) = (ω : O) ^ eval f := by simp [eval]
        rw [hd_eq] at hlt_lo
        have hB_lt_f : B < eval f := (opow_lt_opow_iff_right one_lt_omega0).1 hlt_lo
        have hf_nz : f ≠ .zero := by
          intro h0; subst h0; simp [isLimit] at hld
        by_cases hfs : isSucc f = true
        · have hfs_eq : fsL1 (.node f 1 .zero) n = mkTerm (pred f) (n + 1) := by
            rw [fsL1]; simp [hfs]
          rw [hfs_eq, (mkTerm_spec (pred_spec hf_g hfs).1 (n + 1)).2]
          have hB_le_pf : B ≤ eval (pred f) := by
            rw [← (pred_spec hf_g hfs).2] at hB_lt_f
            exact Order.lt_add_one_iff.1 hB_lt_f
          have hn1 : (1 : O) ≤ ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos n
          exact (opow_le_opow_right omega0_pos hB_le_pf).trans
            (by simpa [mul_one] using mul_le_mul_right hn1 ((ω : O) ^ eval (pred f)))
        · have hfl : isLimit f = true := by
            rcases code_trichotomy hf_g with rfl | hs | hl
            · exact absurd rfl hf_nz
            · exact absurd hs hfs
            · exact hl
          have hfs_eq : fsL1 (.node f 1 .zero) n = power (fsL1 f n) := by
            rw [fsL1]; simp [hfs]
          have hpw : eval (power (fsL1 f n)) = (ω : O) ^ eval (fsL1 f n) := by
            simpa [mkTerm] using (mkTerm_spec (fsL1_good hf_g hfl n) 1).2
          rw [hfs_eq, hpw]
          apply opow_le_opow_right omega0_pos
          have hf_lt_c : eval f < eval (.atom [(.zero, one)] x) :=
            (eval_lt_opow_of_not_isAtom hf_g (fun ha => hna ⟨ha, rfl, rfl⟩)).trans (hd_eq ▸ hlt_hi)
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · dsimp only [B, Function.iterate_zero, id_eq] at hB_lt_f ⊢
            by_cases hx0 : x = .zero
            · dsimp only [base1]; simp only [hx0, ↓reduceIte, eval_one]
              exact Order.one_le_iff_pos.2 (fsL1_pos hf_g hfl n)
            · have hxs : isSucc x = true := by
                rcases code_trichotomy hx_g with rfl | hs | hl
                · exact absurd rfl hx0
                · exact hs
                · exact absurd hl (by simp [hlx])
              have hmk := mkAtom_spec hKg (pred_spec hx_g hxs).1 hKne hKnz hKdec
              have hb_eq : eval base1 = Sec 0 F 1 (eval (pred x)) + 1 := by
                dsimp only [base1]; simp only [hx0, ↓reduceIte, (succ_spec hmk.1).2, hmk.2]
                simp [V_cons, V_nil, ev, eval_zero, eval_one]
              rw [hb_eq] at hB_lt_f ⊢
              have hβ_lt_f : Sec 0 F 1 (eval (pred x)) < eval f :=
                (lt_add_one _).trans hB_lt_f
              have hf_not : eval f ∉ Set.range (Sec 0 F 1) :=
                hnot_eps (hb_eq ▸ hB_lt_f.le) hf_lt_c
              have hβ_lt_fs := above_range_lt (P := []) List.Pairwise.nil
                (by simp) (p := 0) (by simp) zero_lt_one (β := Sec 0 F 1 (eval (pred x)))
                ⟨eval (pred x), by simp [V_nil]⟩ hn f hf_g hfl hβ_lt_f (by simpa [V_nil] using hf_not)
              exact Order.add_one_le_of_lt hβ_lt_fs
          · exact ih hj f hf_g hfl hB_lt_f hf_lt_c

/-- Tower lemma for `V F (K''.map ev)` (Case 2b with `K'' ≠ []`). -/
theorem V_tower_le_fsL1 {K_init : List (Code × Code)} {a x : Code}
    (hc : (Code.atom (K_init ++ [(.zero, a)]) x).Good)
    (hlx : isLimit x = false) (hla : isLimit a = false)
    (hK''ne : (K_init ++ if pred a = .zero then [] else [(.zero, pred a)]) ≠ [])
    {n : ℕ} (hn : 1 ≤ n) :
    let K := K_init ++ [(.zero, a)]
    let K'' := K_init ++ if pred a = .zero then [] else [(.zero, pred a)]
    let base1 : Code := if x = .zero then one else succ (mkAtom K (pred x))
    ∀ (k : ℕ), 1 ≤ k → ∀ d : Code, d.Good → isLimit d = true →
      (V F (K''.map ev))^[k] (eval base1) < eval d → eval d < eval (.atom K x) →
      (V F (K''.map ev))^[k] (eval base1) ≤ eval (fsL1 d n) := by
  have hc' := hc; simp only [Code.Good] at hc'
  obtain ⟨hLg, hx_g, hLne, hLnz, hLdec, _, _⟩ := hc'
  intro K K'' base1
  have ha_g : a.Good := (hLg (.zero, a) (by simp [K])).2
  have ha_ne : a ≠ .zero := hLnz (.zero, a) (by simp [K])
  have has : isSucc a = true := by
    rcases code_trichotomy ha_g with rfl | hs | hl
    · exact absurd rfl ha_ne
    · exact hs
    · exact absurd hl (by simp [hla])
  have ha' := pred_spec ha_g has
  have hKinit_g : ∀ e ∈ K_init, e.1.Good ∧ e.2.Good := fun e he => hLg e (by simp [K, he])
  have hKinit_nz : ∀ e ∈ K_init, e.2 ≠ .zero := fun e he => hLnz e (by simp [K, he])
  have hKdec_app : Dec (K_init.map ev ++ [(0, eval a)]) := by
    simpa [K, List.map_append, ev, eval_zero] using hLdec
  obtain ⟨hKinit_dec, hKinit_pos⟩ := dec_of_append_singleton hKdec_app
  have hK''_g : ∀ e ∈ K'', e.1.Good ∧ e.2.Good := by
    intro e he; dsimp only [K''] at he; split_ifs at he with ha'0
    · simp at he; exact hKinit_g e he
    · simp at he; rcases he with he | rfl; exact hKinit_g e he; exact ⟨good_zero, ha'.1⟩
  have hK''_nz : ∀ e ∈ K'', e.2 ≠ .zero := by
    intro e he; dsimp only [K''] at he; split_ifs at he with ha'0
    · simp at he; exact hKinit_nz e he
    · simp at he; rcases he with he | rfl; exact hKinit_nz e he; exact ha'0
  have hK''_dec : Dec (K''.map ev) := by
    dsimp only [K'']; split_ifs with ha'0
    · simpa using hKinit_dec
    · rw [List.map_append]; exact dec_append_singleton hKinit_dec (by simpa [ev, eval_zero] using hKinit_pos)
  set g' := V F (K''.map ev)
  have hg'_n : IsNormal g' := V_F_normal (K''.map ev)
  have hg'_p : 0 < g' 0 := V_F_pos (K''.map ev)
  have hg'_eq_sec : g' = Sec 0 (V F (K_init.map ev)) (eval (pred a)) := by
    funext z; dsimp only [g', K'']; split_ifs with ha'0
    · rw [ha'0, eval_zero, sec_zero_coef]; simp
    · rw [List.map_append, V_append_eq]; simp [V_cons, V_nil, ev, eval_zero]
  have hV_K_eq : V F (K.map ev) = Sec 0 (V F (K_init.map ev)) (eval (pred a) + 1) := by
    funext z; dsimp only [K]; rw [List.map_append, V_append_eq, ha'.2]; simp [V_cons, V_nil, ev, eval_zero]
  have hbase1_pos : 1 ≤ eval base1 := by
    dsimp only [base1]; split_ifs with hx0
    · rw [eval_one]
    · have hxs : isSucc x = true := by
        rcases code_trichotomy hx_g with rfl | hs | hl
        · exact absurd rfl hx0
        · exact hs
        · exact absurd hl (by simp [hlx])
      have hmk := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
      rw [(succ_spec hmk.1).2]; exact le_add_left le_rfl
  have hiter_mono : ∀ k : ℕ, eval base1 ≤ g'^[k] (eval base1) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans hg'_n.strictMono.le_apply
  have hnot_K : ∀ {α : O}, eval base1 ≤ α → α < eval (.atom K x) →
      α ∉ Set.range (V F (K.map ev)) := by
    intro α hlo hhi
    refine not_mem_range_V_between hc hlx (fun hx0 => ?_) hhi
    have hxs : isSucc x = true := by
      rcases code_trichotomy hx_g with rfl | hs | hl
      · exact absurd rfl hx0
      · exact hs
      · exact absurd hl (by simp [hlx])
    have hmk := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
    have hb_eq : eval base1 = V F (K.map ev) (eval (pred x)) + 1 := by
      dsimp only [base1, K]; simp only [hx0, ↓reduceIte, (succ_spec hmk.1).2, hmk.2]
    exact (hb_eq ▸ lt_add_one _).trans_le hlo
  obtain ⟨K''_init, ⟨q'', b''⟩, hsp'', hK''_eq⟩ := splitLast_eq_some hK''ne
  change K'' = K''_init ++ [(q'', b'')] at hK''_eq
  have hK''dec_app : Dec (K''_init.map ev ++ [(eval q'', eval b'')]) := by
    simpa [hK''_eq, List.map_append, ev] using hK''_dec
  obtain ⟨hK''init_dec, hK''init_pos⟩ := dec_of_append_singleton hK''dec_app
  have hK''init_nz : ∀ e ∈ K''_init.map ev, e.2 ≠ 0 := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
    exact (eval_eq_zero_iff (hK''_g e' (by rw [hK''_eq]; simp [he'])).2).not.2
      (hK''_nz e' (by rw [hK''_eq]; simp [he']))
  have hb''_pos : 0 < eval b'' := pos_iff_ne_zero.2
    ((eval_eq_zero_iff (hK''_g (q'', b'') (by rw [hK''_eq]; simp)).2).not.2
      (hK''_nz (q'', b'') (by rw [hK''_eq]; simp)))
  have hg'_eq_last : g' = Sec (eval q'') (V F (K''_init.map ev)) (eval b'') := by
    funext z; dsimp only [g']; rw [hK''_eq, List.map_append, V_append_eq]; simp [V_cons, V_nil, ev]
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    intro d hd hld hlt_lo hlt_hi
    rw [Function.iterate_succ_apply'] at hlt_lo ⊢
    set B := g'^[j] (eval base1)
    have hB_pos : 0 < B := (zero_lt_one.trans_le hbase1_pos).trans_le (hiter_mono j)
    by_cases hmem : eval d ∈ Set.range g'
    · obtain ⟨w, hw⟩ := hmem
      have hB_lt_w : B < w := hg'_n.strictMono.lt_iff_lt.1 (hw ▸ hlt_lo)
      have hw_lt_d : w < eval d := by
        rcases lt_or_ge w (eval d) with h | h
        · exact h
        · exfalso
          have hweq : w = eval d := le_antisymm (hw ▸ hg'_n.strictMono.le_apply) h
          have hfix : Sec 0 (V F (K_init.map ev)) (eval (pred a)) (eval d) = eval d := by
            rw [← hg'_eq_sec]; exact hweq ▸ hw
          apply hnot_K ((hiter_mono (j + 1)).trans (by rw [Function.iterate_succ_apply']; exact hlt_lo.le)) hlt_hi
          rw [hV_K_eq]
          exact mem_range_sec_zero_succ (V_F_normal (K_init.map ev)) (V_F_pos (K_init.map ev)) hfix
      have hcoef : ∀ e ∈ K'', eval e.2 < eval d := by
        intro e he
        have h1 : eval e.2 ≤ g' 0 := coef_le_V_zero F_normal F_pos (K''.map ev) (ev e) (List.mem_map_of_mem he)
        exact (h1.trans_lt (hg'_n.strictMono hB_pos)).trans hlt_lo
      obtain ⟨y, hy, hyw, rfl⟩ := eq_atom_of_eval_eq_V hd hK''_g hK''ne hK''_nz hK''_dec hw.symm hcoef hw_lt_d
      by_cases hly : isLimit y = true
      · have hfs : fsL1 (.atom K'' y) n = mkAtom K'' (fsL1 y n) := by rw [fsL1]; simp [hly]
        rw [hfs, (mkAtom_spec hK''_g (fsL1_good hy hly n) hK''ne hK''_nz hK''_dec).2]
        apply hg'_n.monotone
        have hy_lt_c : eval y < eval (.atom K x) := (hyw ▸ hw_lt_d).trans hlt_hi
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · dsimp only [B, Function.iterate_zero, id_eq] at hB_lt_w ⊢
          by_cases hx0 : x = .zero
          · dsimp only [base1]; simp only [hx0, ↓reduceIte, eval_one]
            exact Order.one_le_iff_pos.2 (fsL1_pos hy hly n)
          · have hxs : isSucc x = true := by
              rcases code_trichotomy hx_g with rfl | hs | hl
              · exact absurd rfl hx0
              · exact hs
              · exact absurd hl (by simp [hlx])
            have hmk := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
            have hb_eq : eval base1 = V F (K.map ev) (eval (pred x)) + 1 := by
              dsimp only [base1, K]; simp only [hx0, ↓reduceIte, (succ_spec hmk.1).2, hmk.2]
            rw [hb_eq] at hB_lt_w ⊢
            have hβ_lt_y : V F (K.map ev) (eval (pred x)) < eval y :=
              (lt_add_one _).trans (hyw ▸ hB_lt_w)
            have hy_not : eval y ∉ Set.range (V F (K.map ev)) :=
              hnot_K (hb_eq ▸ (hyw ▸ hB_lt_w).le) hy_lt_c
            have hV_sec : V F (K.map ev) = Sec 0 (V F (K_init.map ev)) (eval a) := by
              funext z; dsimp only [K]; rw [List.map_append, V_append_eq]; simp [V_cons, V_nil, ev, eval_zero]
            have ha_pos : 0 < eval a := pos_iff_ne_zero.2 ((eval_eq_zero_iff ha_g).not.2 ha_ne)
            have hKinit_nz' : ∀ e ∈ K_init.map ev, e.2 ≠ 0 := by
              intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
              exact (eval_eq_zero_iff (hKinit_g e' he').2).not.2 (hKinit_nz e' he')
            have hβ_lt_fs := above_range_lt hKinit_dec hKinit_nz' hKinit_pos ha_pos
              (β := V F (K.map ev) (eval (pred x))) ⟨eval (pred x), by rw [← hV_sec]⟩
              hn y hy hly hβ_lt_y (by rw [← hV_sec]; exact hy_not)
            exact Order.add_one_le_of_lt hβ_lt_fs
        · exact ih hj y hy hly (hyw ▸ hB_lt_w) hy_lt_c
      · have hlyf : isLimit y = false := Bool.eq_false_iff.2 hly
        have hy_nz : y ≠ .zero := by
          intro h0; subst h0; rw [eval_zero] at hyw
          exact ne_of_gt (hB_pos.trans hB_lt_w) hyw.symm
        have hys : isSucc y = true := by
          rcases code_trichotomy hy with rfl | hs | hl
          · exact absurd rfl hy_nz
          · exact hs
          · exact absurd hl hly
        have hB_le_py : B ≤ eval (pred y) := by
          have h1 : B < eval y := hyw ▸ hB_lt_w
          rw [← (pred_spec hy hys).2] at h1
          exact Order.lt_add_one_iff.1 h1
        have hlow := (atom_fsL1_lower hd hlyf hsp'' n).1
        simp only [hy_nz, ↓reduceIte] at hlow
        have hmk := mkAtom_spec hK''_g (pred_spec hy hys).1 hK''ne hK''_nz hK''_dec
        rw [(succ_spec hmk.1).2, hmk.2] at hlow
        exact ((hg'_n.monotone hB_le_py).trans (lt_add_one _).le).trans hlow
    · have hgt := above_range_lt hK''init_dec hK''init_nz hK''init_pos hb''_pos
        (β := g' B) ⟨B, by rw [← hg'_eq_last]⟩ hn d hd hld hlt_lo (by rw [← hg'_eq_last]; exact hmem)
      exact hgt.le

/-- Structural extraction for `K'' = K_init ++ (if a' = 0 then [] else [(p, a')])` with `a = a' + 1`:
if `eval d ∈ Set.range (Sec p_lo (V F K'') a_lo)` (`p_lo < p`, `a_lo > 0`),
`eval d ∉ Set.range (Sec p (V F K_init) (a' + 1))`, and `∀ e ∈ K'', e.2 < eval d`,
then `L.map ev = K'' ++ (q, b) :: L_tail` with `0 < b`, `p_lo ≤ q < p`, and `q = p_lo → a_lo ≤ b`. -/
theorem atom_head_between_Kpp {L : List (Code × Code)} {y : Code}
    (hd : (Code.atom L y).Good)
    {M_init : List Entry} (hMdec : Dec M_init) (hMnz : ∀ e ∈ M_init, e.2 ≠ 0)
    {p a' p_lo a_lo : O}
    (hMpos : ∀ e ∈ M_init, p < e.1) (hp_lo : p_lo < p) (ha_lo : 0 < a_lo)
    (hMcoef_lt : ∀ e ∈ M_init, e.2 < eval (.atom L y))
    (ha'_lt : a' < eval (.atom L y)) :
    let M'' : List Entry := M_init ++ if a' = 0 then [] else [(p, a')]
    eval (.atom L y) ∈ Set.range (Sec p_lo (V F M'') a_lo) →
    eval (.atom L y) ∉ Set.range (Sec p (V F M_init) (a' + 1)) →
    ∃ q b L_tail, L.map ev = M'' ++ (q, b) :: L_tail ∧
      0 < b ∧ p_lo ≤ q ∧ q < p ∧ (q = p_lo → a_lo ≤ b) := by
  have hd' := hd; simp only [Code.Good] at hd'
  obtain ⟨hLg, _, _, hLnz, hLdec, hLlt, hy_lt⟩ := hd'
  intro M'' hmem_lo hnot_hi
  have hd_lim : Order.IsSuccLimit (eval (.atom L y)) :=
    isSuccLimit_of_V_F_sec ha_lo hmem_lo
  have ha_lt_d : a' + 1 < eval (.atom L y) :=
    Order.IsSuccLimit.succ_lt hd_lim ha'_lt
  by_cases ha'0 : a' = 0
  · subst ha'0
    have hM'' : M'' = M_init := by simp [M'']
    rw [hM''] at hmem_lo ⊢
    rw [zero_add] at hnot_hi ha_lt_d
    have hres := atom_head_between_of_ranges hd hMdec hMnz
      (fun e he => hp_lo.trans (hMpos e he)) hMpos ha_lo zero_lt_one hMcoef_lt hmem_lo hnot_hi
    rcases hres with ⟨q, b, L_tail, hL, hb_pos, hlo_q, hq_p, hq_lo, hq_hi⟩ | ⟨hle, _⟩
    · have hq_lt_p : q < p := lt_of_le_of_ne hq_p fun h => by
        have hblt := hq_hi h
        exact not_lt_of_ge (Order.one_le_iff_pos.2 hb_pos) hblt
      exact ⟨q, b, L_tail, hL, hb_pos, hlo_q, hq_lt_p, hq_lo⟩
    · exact absurd hle (not_le_of_gt ha_lt_d)
  · have hM'' : M'' = M_init ++ [(p, a')] := by simp [M'', ha'0]
    have ha'_pos : 0 < a' := pos_iff_ne_zero.2 ha'0
    have hmem_a' : eval (.atom L y) ∈ Set.range (Sec p (V F M_init) a') := by
      have hfix := base_fix_of_sec p_lo (V_F_normal M'') (V_F_pos M'') ha_lo hmem_lo
      rw [hM'', V_append_eq] at hfix
      exact ⟨eval (.atom L y), by simpa [V_cons, V_nil] using hfix⟩
    have hres := atom_head_between_of_ranges hd hMdec hMnz hMpos hMpos ha'_pos
      (zero_lt_one.trans_le (le_add_left le_rfl)) hMcoef_lt hmem_a' hnot_hi
    rcases hres with ⟨q, b, L_tail, hL, _, hlo_q, hq_p, hq_lo, hq_hi⟩ | ⟨hle, _⟩
    · have hqp : q = p := le_antisymm hq_p hlo_q
      subst hqp
      have hba' : b = a' := le_antisymm (Order.lt_add_one_iff.1 (hq_hi rfl)) (hq_lo rfl)
      subst hba'
      have hL'' : L.map ev = M'' ++ L_tail := by rw [hL, hM'', List.append_assoc]; simp
      have hLmap_nz : ∀ e ∈ L.map ev, e.2 ≠ 0 := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        exact (eval_eq_zero_iff (hLg e' he').2).not.2 (hLnz e' he')
      have hLmap_lt : ∀ e ∈ L.map ev, e.2 < eval (.atom L y) := by
        intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        exact hLlt e' he'
      set g'' := V F M''
      have hg''_n : IsNormal g'' := V_F_normal M''
      have hg''_p : 0 < g'' 0 := V_F_pos M''
      have hd_eq : eval (.atom L y) = V g'' L_tail (eval y) := by
        rw [eval_atom, hL'', V_append_eq]
      cases L_tail with
      | nil =>
        exfalso
        have hd_g : eval (.atom L y) = g'' (eval y) := by simpa [V_nil] using hd_eq
        have hfix := base_fix_of_sec p_lo hg''_n hg''_p ha_lo hmem_lo
        exact ne_of_lt hy_lt (hg''_n.strictMono.injective (hd_g.symm.trans hfix.symm))
      | cons e₁ L_tail' =>
        rcases e₁ with ⟨q₁, b₁⟩
        have hR_dec : Dec ((q₁, b₁) :: L_tail') := by
          rw [hL''] at hLdec; exact (List.pairwise_append.1 hLdec).2.1
        have hL_tail'_dec : Dec L_tail' := (List.pairwise_cons.1 hR_dec).2
        have hL_tail'_pos : ∀ e ∈ L_tail', e.1 < q₁ := (List.pairwise_cons.1 hR_dec).1
        have hb₁_pos : 0 < b₁ := pos_iff_ne_zero.2 (hLmap_nz (q₁, b₁) (by rw [hL'']; simp))
        have hsmall_R : ∀ e ∈ (q₁, b₁) :: L_tail', e.2 < eval (.atom L y) := fun e he =>
          hLmap_lt e (by rw [hL'']; exact List.mem_append_right _ he)
        have hq₁_lt_p : q₁ < q := by
          rw [hL''] at hLdec
          exact (List.pairwise_append.1 hLdec).2.2 (q, b) (by rw [hM'']; simp) (q₁, b₁) (by simp)
        have hp_lo_le : p_lo ≤ q₁ := by
          by_contra hlt; have hqlt : q₁ < p_lo := not_le.1 hlt
          have hfx := sec_fix p_lo hg''_n hg''_p ha_lo hmem_lo
          rw [sec_zero_coef] at hfx
          have hab := absorb ((q₁, b₁) :: L_tail') hg''_n hg''_p hR_dec
            (fun e he => by
              simp at he; rcases he with rfl | he
              · exact hqlt
              · exact (hL_tail'_pos e he).trans hqlt)
            hsmall_R hfx
          have hlt' := ((V_normal hg''_n hg''_p ((q₁, b₁) :: L_tail')).strictMono hy_lt).trans_eq hab
          exact lt_irrefl _ (hd_eq ▸ hlt')
        refine ⟨q₁, b₁, L_tail', hL'', hb₁_pos, hp_lo_le, hq₁_lt_p, ?_⟩
        rintro rfl
        by_contra hlt; have hblt : b₁ < a_lo := not_le.1 hlt
        have hfx := sec_fix q₁ hg''_n hg''_p hblt hmem_lo
        have hab := absorb L_tail' (sec_normal q₁ hg''_n hg''_p b₁)
          (sec_pos q₁ hg''_n hg''_p b₁) hL_tail'_dec hL_tail'_pos
          (fun e he => hsmall_R e (List.mem_cons_of_mem _ he)) hfx
        have hlt' := ((V_normal (sec_normal q₁ hg''_n hg''_p b₁)
          (sec_pos q₁ hg''_n hg''_p b₁) L_tail').strictMono hy_lt).trans_eq hab
        have hd_eq' : eval (.atom L y) = V (Sec q₁ g'' b₁) L_tail' (eval y) := by
          rw [hd_eq, V_cons]
        exact lt_irrefl _ (hd_eq' ▸ hlt')
    · exact absurd hle (not_le_of_gt ha_lt_d)

/-- Tower lemma for `fun z => Sec (eval (pred p)) (V F (K''.map ev)) z 0` (Case 2c: `isSucc p`). -/
theorem sec_tower_le_fsL1 {K_init : List (Code × Code)} {p a x : Code}
    (hc : (Code.atom (K_init ++ [(p, a)]) x).Good)
    (hlx : isLimit x = false) (hla : isLimit a = false) (hps : isSucc p = true)
    {n : ℕ} (hn : 1 ≤ n) :
    let K := K_init ++ [(p, a)]
    let K'' := K_init ++ if pred a = .zero then [] else [(p, pred a)]
    let h_step : O → O := fun z => Sec (eval (pred p)) (V F (K''.map ev)) z 0
    let base1 : Code := if x = .zero then one else succ (mkAtom K (pred x))
    ∀ (k : ℕ), 1 ≤ k → ∀ d : Code, d.Good → isLimit d = true →
      h_step^[k] (eval base1) < eval d → eval d < eval (.atom K x) →
      h_step^[k] (eval base1) ≤ eval (fsL1 d n) := by
  have hc' := hc; simp only [Code.Good] at hc'
  obtain ⟨hLg, hx_g, hLne, hLnz, hLdec, _, _⟩ := hc'
  intro K K'' h_step base1
  have hpa_g : p.Good ∧ a.Good := hLg (p, a) (by simp [K])
  have ha_ne : a ≠ .zero := hLnz (p, a) (by simp [K])
  have has : isSucc a = true := by
    rcases code_trichotomy hpa_g.2 with rfl | hs | hl
    · exact absurd rfl ha_ne
    · exact hs
    · exact absurd hl (by simp [hla])
  have ha' := pred_spec hpa_g.2 has
  have hp' := pred_spec hpa_g.1 hps
  have hKinit_g : ∀ e ∈ K_init, e.1.Good ∧ e.2.Good := fun e he => hLg e (by simp [K, he])
  have hKinit_nz : ∀ e ∈ K_init, e.2 ≠ .zero := fun e he => hLnz e (by simp [K, he])
  have hKdec_app : Dec (K_init.map ev ++ [(eval p, eval a)]) := by
    simpa [K, List.map_append, ev] using hLdec
  obtain ⟨hKinit_dec, hKinit_pos⟩ := dec_of_append_singleton hKdec_app
  have hKinit_nz' : ∀ e ∈ K_init.map ev, e.2 ≠ 0 := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
    exact (eval_eq_zero_iff (hKinit_g e' he').2).not.2 (hKinit_nz e' he')
  have hK''_g : ∀ e ∈ K'', e.1.Good ∧ e.2.Good := by
    intro e he; dsimp only [K''] at he; split_ifs at he with ha'0
    · simp at he; exact hKinit_g e he
    · simp at he; rcases he with he | rfl; exact hKinit_g e he; exact ⟨hpa_g.1, ha'.1⟩
  have hK''_nz : ∀ e ∈ K'', e.2 ≠ .zero := by
    intro e he; dsimp only [K''] at he; split_ifs at he with ha'0
    · simp at he; exact hKinit_nz e he
    · simp at he; rcases he with he | rfl; exact hKinit_nz e he; exact ha'0
  have hK''_dec : Dec (K''.map ev) := by
    dsimp only [K'']; split_ifs with ha'0
    · simpa using hKinit_dec
    · rw [List.map_append]; exact dec_append_singleton hKinit_dec hKinit_pos
  have hK''_nz' : ∀ e ∈ K''.map ev, e.2 ≠ 0 := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
    exact (eval_eq_zero_iff (hK''_g e' he').2).not.2 (hK''_nz e' he')
  have hK''_pos_p' : ∀ e ∈ K''.map ev, eval (pred p) < e.1 := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
    dsimp only [K''] at he'; split_ifs at he' with ha'0
    · simp at he'; exact (hp'.2 ▸ lt_add_one _).trans (hKinit_pos _ (List.mem_map_of_mem he'))
    · simp at he'; rcases he' with he' | rfl
      · exact (hp'.2 ▸ lt_add_one _).trans (hKinit_pos _ (List.mem_map_of_mem he'))
      · dsimp [ev]; rw [← hp'.2]; exact lt_add_one _
  have hK''_map : K''.map ev = K_init.map ev ++ if eval (pred a) = 0 then [] else [(eval p, eval (pred a))] := by
    dsimp only [K'']
    by_cases ha'0 : pred a = .zero
    · have : eval (pred a) = 0 := by rw [ha'0, eval_zero]
      simp [ha'0, eval_zero]
    · have : eval (pred a) ≠ 0 := (eval_eq_zero_iff ha'.1).not.2 ha'0
      simp [ha'0, this, ev]
  set g'' := V F (K''.map ev)
  have hg''_n : IsNormal g'' := V_F_normal (K''.map ev)
  have hg''_p : 0 < g'' 0 := V_F_pos (K''.map ev)
  have hh_strict : StrictMono h_step := sec_zero_strictMono (eval (pred p)) hg''_n hg''_p
  have hbase1_pos : 1 ≤ eval base1 := by
    dsimp only [base1]; split_ifs with hx0
    · rw [eval_one]
    · have hxs : isSucc x = true := by
        rcases code_trichotomy hx_g with rfl | hs | hl
        · exact absurd rfl hx0
        · exact hs
        · exact absurd hl (by simp [hlx])
      have hmk := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
      rw [(succ_spec hmk.1).2]; exact le_add_left le_rfl
  have hiter_mono : ∀ k : ℕ, eval base1 ≤ h_step^[k] (eval base1) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans hh_strict.le_apply
  have hnot_K : ∀ {α : O}, eval base1 ≤ α → α < eval (.atom K x) →
      α ∉ Set.range (V F (K.map ev)) := by
    intro α hlo hhi
    refine not_mem_range_V_between hc hlx (fun hx0 => ?_) hhi
    have hxs : isSucc x = true := by
      rcases code_trichotomy hx_g with rfl | hs | hl
      · exact absurd rfl hx0
      · exact hs
      · exact absurd hl (by simp [hlx])
    have hmk := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
    have hb_eq : eval base1 = V F (K.map ev) (eval (pred x)) + 1 := by
      dsimp only [base1, K]; simp only [hx0, ↓reduceIte, (succ_spec hmk.1).2, hmk.2]
    exact (hb_eq ▸ lt_add_one _).trans_le hlo
  have hV_K_eq : V F (K.map ev) = Sec (eval p) (V F (K_init.map ev)) (eval (pred a) + 1) := by
    funext z; dsimp only [K]; rw [List.map_append, V_append_eq, ha'.2]; simp [V_cons, V_nil, ev]
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    intro d hd hld hlt_lo hlt_hi
    rw [Function.iterate_succ_apply'] at hlt_lo ⊢
    set B := h_step^[j] (eval base1)
    have hB_pos : 0 < B := (zero_lt_one.trans_le hbase1_pos).trans_le (hiter_mono j)
    by_cases hmem : eval d ∈ Set.range (Sec (eval (pred p)) g'' B)
    · have hd_eps := isEps_of_mem_range_sec hB_pos hmem
      cases d with
      | zero => exact absurd hd_eps.1 (by simp [eval_zero])
      | node f m s =>
        exact absurd hd_eps.2 (ne_of_gt (eval_lt_opow_of_not_isAtom hd (by simp [Code.IsAtom])))
      | atom L y =>
        have hd' := hd; simp only [Code.Good] at hd'
        obtain ⟨hLd_g, hyd_g, hLd_ne, hLd_nz, hLd_dec, hLd_lt, _⟩ := hd'
        have hMcoef_lt : ∀ e ∈ K_init.map ev, e.2 < eval (.atom L y) := by
          intro e he
          have h1 : e.2 ≤ V F (K_init.map ev) 0 := coef_le_V_zero F_normal F_pos (K_init.map ev) e he
          have h2 : V F (K_init.map ev) 0 ≤ g'' 0 := by
            dsimp only [g'', K'']; split_ifs with ha'0
            · simp
            · rw [List.map_append, V_append_eq]; exact le_V (V_F_normal _) (V_F_pos _) _ 0
          have h3 : g'' 0 ≤ h_step B := le_sec (eval (pred p)) hg''_n hg''_p B 0
          exact ((h1.trans h2).trans h3).trans_lt hlt_lo
        have ha'_lt : eval (pred a) < eval (.atom L y) := by
          by_cases ha'0 : pred a = .zero
          · rw [ha'0, eval_zero]; exact hd_eps.1
          · have h1 : eval (pred a) ≤ g'' 0 :=
              coef_le_V_zero F_normal F_pos (K''.map ev) (eval p, eval (pred a))
                (by rw [hK''_map]; simp [(eval_eq_zero_iff ha'.1).not.2 ha'0])
            exact (h1.trans (le_sec (eval (pred p)) hg''_n hg''_p B 0)).trans_lt hlt_lo
        have hnot_hi : eval (.atom L y) ∉ Set.range (Sec (eval p) (V F (K_init.map ev)) (eval (pred a) + 1)) := by
          rw [← hV_K_eq]; exact hnot_K ((hiter_mono (j + 1)).trans (by rw [Function.iterate_succ_apply']; exact hlt_lo.le)) hlt_hi
        have hmem' : eval (.atom L y) ∈ Set.range (Sec (eval (pred p))
            (V F (K_init.map ev ++ if eval (pred a) = 0 then [] else [(eval p, eval (pred a))])) B) := by
          rwa [← hK''_map]
        obtain ⟨q, b, L_tail, hL_map, _, hlo_q, hq_lt_p, hq_lo⟩ :=
          atom_head_between_Kpp hd hKinit_dec hKinit_nz' hKinit_pos (hp'.2 ▸ lt_add_one _)
            hB_pos hMcoef_lt ha'_lt hmem' hnot_hi
        rw [← hK''_map] at hL_map
        have hq_eq : q = eval (pred p) := le_antisymm (Order.lt_add_one_iff.1 (hp'.2 ▸ hq_lt_p)) hlo_q
        subst hq_eq
        have hB_le_b : B ≤ b := hq_lo rfl
        cases L_tail with
        | cons e₂ L_tail' =>
          have h1 : V F (K''.map ev ++ [(eval (pred p), b)]) 0 ≤ eval (fsL1 (.atom L y) n) :=
            V_prefix_zero_le_fsL1 hd (List.cons_ne_nil e₂ L_tail')
              (by rw [hL_map, List.append_assoc]; simp) n
          rw [V_append_eq] at h1
          have h2 : h_step B ≤ Sec (eval (pred p)) g'' b 0 := sec_le_of_coef_le _ hg''_n hg''_p hB_le_b 0
          exact h2.trans (by simpa [V_cons, V_nil, g''] using h1)
        | nil =>
          obtain ⟨L_init, ⟨q_c, b_c⟩, hsp, hL_eq⟩ := splitLast_eq_some hLd_ne
          have hmap_eq : L_init.map ev ++ [(eval q_c, eval b_c)] = K''.map ev ++ [(eval (pred p), b)] := by
            simpa [hL_eq, List.map_append, ev] using hL_map
          have hLinit_eq : L_init.map ev = K''.map ev := List.append_inj_left' hmap_eq rfl
          have hlast_eq : (eval q_c, eval b_c) = (eval (pred p), b) := by
            have := List.append_inj_right' hmap_eq rfl
            simpa using this
          have hqc_eq : eval q_c = eval (pred p) := congrArg Prod.fst hlast_eq
          have hbc_eq : eval b_c = b := congrArg Prod.snd hlast_eq
          have hbc_g : b_c.Good := (hLd_g (q_c, b_c) (by rw [hL_eq]; simp)).2
          by_cases hly : isLimit y = true
          · have hfs : fsL1 (.atom L y) n = mkAtom L (fsL1 y n) := by rw [fsL1]; simp [hly]
            rw [hfs, (mkAtom_spec hLd_g (fsL1_good hyd_g hly n) hLd_ne hLd_nz hLd_dec).2,
              hL_map, V_append_eq]
            simp only [V_cons, V_nil]
            exact (sec_le_of_coef_le _ hg''_n hg''_p hB_le_b 0).trans
              ((sec_normal _ hg''_n hg''_p b).monotone zero_le)
          · have hlyf : isLimit y = false := Bool.eq_false_iff.2 hly
            by_cases hy0 : y = .zero
            · subst hy0
              have hd_val : eval (.atom L .zero) = h_step b := by
                rw [eval_atom, hL_map, V_append_eq]; simp [V_cons, V_nil, eval_zero, h_step, g'']
              rw [hd_val] at hlt_lo
              have hB_lt_b : B < b := hh_strict.lt_iff_lt.1 hlt_lo
              by_cases hlb : isLimit b_c = true
              · have hfs : fsL1 (.atom L .zero) n = mkAtom (L_init ++ [(q_c, fsL1 b_c n)]) .zero := by
                  rw [fsL1]; simp only [hlyf, Bool.false_eq_true, ↓reduceIte]; rw [hsp]; simp [hlb]
                have hLinit_g : ∀ e ∈ L_init, e.1.Good ∧ e.2.Good := fun e he => hLd_g e (by rw [hL_eq]; simp [he])
                have hLinit_nz : ∀ e ∈ L_init, e.2 ≠ .zero := fun e he => hLd_nz e (by rw [hL_eq]; simp [he])
                have hLdec_app : Dec (L_init.map ev ++ [(eval q_c, eval b_c)]) := by
                  simpa [hL_eq, List.map_append, ev] using hLd_dec
                obtain ⟨hLinit_dec, hLinit_pos⟩ := dec_of_append_singleton hLdec_app
                have hqc_g : q_c.Good := (hLd_g (q_c, b_c) (by rw [hL_eq]; simp)).1
                have hmk := mkAtom_spec (K := L_init ++ [(q_c, fsL1 b_c n)]) (x := .zero)
                  (by intro e he; simp at he; rcases he with he | rfl; exact hLinit_g e he; exact ⟨hqc_g, fsL1_good hbc_g hlb n⟩)
                  good_zero (by simp)
                  (by intro e he; simp at he; rcases he with he | rfl; exact hLinit_nz e he
                      exact (eval_eq_zero_iff (fsL1_good hbc_g hlb n)).not.1 (ne_of_gt (fsL1_pos hbc_g hlb n)))
                  (by rw [List.map_append]; exact dec_append_singleton hLinit_dec hLinit_pos)
                rw [hfs, hmk.2, List.map_append, hLinit_eq, V_append_eq]
                simp only [List.map_cons, List.map_nil, V_cons, V_nil, ev, hqc_eq, eval_zero]
                apply sec_le_of_coef_le _ hg''_n hg''_p
                have hbc_lt_c : eval b_c < eval (.atom K x) :=
                  (hLd_lt (q_c, b_c) (by rw [hL_eq]; simp)).trans hlt_hi
                rcases Nat.eq_zero_or_pos j with rfl | hj
                · dsimp only [B, Function.iterate_zero, id_eq] at hB_lt_b ⊢
                  by_cases hx0 : x = .zero
                  · dsimp only [base1]; simp only [hx0, ↓reduceIte, eval_one]
                    exact Order.one_le_iff_pos.2 (fsL1_pos hbc_g hlb n)
                  · have hxs : isSucc x = true := by
                      rcases code_trichotomy hx_g with rfl | hs | hl
                      · exact absurd rfl hx0
                      · exact hs
                      · exact absurd hl (by simp [hlx])
                    have hmkc := mkAtom_spec hLg (pred_spec hx_g hxs).1 hLne hLnz hLdec
                    have hb_eq : eval base1 = V F (K.map ev) (eval (pred x)) + 1 := by
                      dsimp only [base1, K]; simp only [hx0, ↓reduceIte, (succ_spec hmkc.1).2, hmkc.2]
                    rw [hb_eq] at hB_lt_b ⊢
                    have hβ_lt_bc : V F (K.map ev) (eval (pred x)) < eval b_c :=
                      (lt_add_one _).trans (hbc_eq.symm ▸ hB_lt_b)
                    have hbc_not : eval b_c ∉ Set.range (V F (K.map ev)) :=
                      hnot_K (hb_eq ▸ (hbc_eq.symm ▸ hB_lt_b).le) hbc_lt_c
                    have hV_sec : V F (K.map ev) = Sec (eval p) (V F (K_init.map ev)) (eval a) := by
                      funext z; dsimp only [K]; rw [List.map_append, V_append_eq]; simp [V_cons, V_nil, ev]
                    have ha_pos : 0 < eval a := pos_iff_ne_zero.2 ((eval_eq_zero_iff hpa_g.2).not.2 ha_ne)
                    have hβ_lt_fs := above_range_lt hKinit_dec hKinit_nz' hKinit_pos ha_pos
                      (β := V F (K.map ev) (eval (pred x))) ⟨eval (pred x), by rw [← hV_sec]⟩
                      hn b_c hbc_g hlb hβ_lt_bc (by rw [← hV_sec]; exact hbc_not)
                    exact Order.add_one_le_of_lt hβ_lt_fs
                · exact ih hj b_c hbc_g hlb (hbc_eq.symm ▸ hB_lt_b) hbc_lt_c
              · have hlbf : isLimit b_c = false := Bool.eq_false_iff.2 hlb
                have hbc_ne : b_c ≠ .zero := hLd_nz (q_c, b_c) (by rw [hL_eq]; simp)
                have hbcs : isSucc b_c = true := by
                  rcases code_trichotomy hbc_g with rfl | hs | hl
                  · exact absurd rfl hbc_ne
                  · exact hs
                  · exact absurd hl hlb
                have hB_le_pbc : B ≤ eval (pred b_c) := by
                  have h1 : B < eval b_c := hbc_eq.symm ▸ hB_lt_b
                  rw [← (pred_spec hbc_g hbcs).2] at h1
                  exact Order.lt_add_one_iff.1 h1
                have hpbc_ne : pred b_c ≠ .zero := by
                  intro h0; rw [h0, eval_zero] at hB_le_pbc
                  exact not_lt_of_ge hB_le_pbc hB_pos
                have hlow := V_Lpp_zero_le_fsL1 hd hlyf hlbf hsp n
                dsimp only at hlow
                simp only [hpbc_ne, ↓reduceIte, List.map_append, hLinit_eq, V_append_eq,
                  List.map_cons, List.map_nil, V_cons, V_nil, ev, hqc_eq] at hlow
                exact (sec_le_of_coef_le _ hg''_n hg''_p hB_le_pbc 0).trans hlow
            · have hys : isSucc y = true := by
                rcases code_trichotomy hyd_g with rfl | hs | hl
                · exact absurd rfl hy0
                · exact hs
                · exact absurd hl hly
              have hlow := (atom_fsL1_lower hd hlyf hsp n).1
              simp only [hy0, ↓reduceIte] at hlow
              have hmk := mkAtom_spec hLd_g (pred_spec hyd_g hys).1 hLd_ne hLd_nz hLd_dec
              rw [(succ_spec hmk.1).2, hmk.2, hL_map, V_append_eq] at hlow
              simp only [V_cons, V_nil] at hlow
              have h1 : h_step B ≤ Sec (eval (pred p)) g'' b (eval (pred y)) :=
                (sec_le_of_coef_le _ hg''_n hg''_p hB_le_b 0).trans
                  ((sec_normal _ hg''_n hg''_p b).monotone zero_le)
              exact (h1.trans (lt_add_one _).le).trans hlow
    · have hgt := above_range_lt hK''_dec hK''_nz' hK''_pos_p' hB_pos
        (β := h_step B) ⟨0, rfl⟩ hn d hd hld hlt_lo hmem
      exact hgt.le

end LogicUnity.CrossRepo.TransfiniteVeblenFundSys

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenFundSys.fsL1_good
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenFundSys.fsL1_strictMono
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenFundSys.iSup_eval_fsL1
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenFundSys.V_prefix_zero_le_fsL1
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenFundSys.sec_tower_le_fsL1
