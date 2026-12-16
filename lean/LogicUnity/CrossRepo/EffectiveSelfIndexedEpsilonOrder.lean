import LogicUnity.CrossRepo.EffectiveZetaSigned
import R1Calculator.Correctness

/-!
# EffectiveSelfIndexedEpsilonOrder: Syntax-Only Strict Linear Order and Ordinal Arithmetic Algebra below `φ(2, 0)`

Closes the below-`φ(2, 0)` half of Component 10 (`I1-FRONTIER.md`, complementing
`TransfiniteVeblenCodeOrder` below `L(1)`): establishes the RCA₀-style syntax-only
strict linear order and syntactic ordinal-arithmetic algebra for
`EffectiveSelfIndexedEpsilon.Code` (the complete notation below `φ(2, 0)` used by
`EffectiveZetaSigned` and `UnitForestNormalization`), with **zero** transitive dependence
on `Ordinal`, `Cardinal`, `eval`, or `Code.Good`.

## Main results (all purely syntactic, zero `Ordinal`/`Cardinal`/`eval`/`Good`)

1. **Strict linear order on `Code` / `valid` codes:**
   * `less_irrefl`, `less_asymm`, `less_trans` (hold unconditionally for ALL `Code`, even
     without `valid`!).
   * `less_trichotomy`, `less_linear`, `instIsStrictTotalOrderValid` (on `{c : Code // valid c = true}`).
   * Syntactic `le` (`le a b := less a b || decide (a = b)`) and `cmp` (`Ordering`) laws:
     `cmp_self`, `cmp_swap`, `cmp_eq_lt_iff`, `cmp_eq_eq_iff`, `cmp_eq_gt_iff`, `cmp_trans_lt`.
2. **Subterm bounds and `power` / `makeNode` algebra:**
   * `head_lt_node`, `less_eps_self` (`valid i = true → less i (.eps i) = true`).
   * `less_power_power` (`less (power a) (power b) = less a b`, unconditionally on all `Code`!).
   * `power_valid`, `lt_power_iff` (`valid x = true → x ≠ .zero → (less x (power e) = true ↔ less x.head e = true)`).
   * `makeNode_head`, `makeNode_coeff`, `makeNode_tail`, `makeNode_ne_zero`, `makeNode_valid`.
3. **Syntactic ordinal addition (`plus`) algebra:**
   * `plus_zero_left`, `plus_zero_right`, `plus_valid`, `plus_head_eq`, `plus_ne_zero`.
   * `plus_lt_right_iff` (strict right monotonicity of syntactic ordinal addition).
   * `plus_le_left` (weak left monotonicity).
   * `plus_assoc` (exact syntactic associativity `plus (plus x y) z = plus x (plus y z)`).
   * `lt_iff_le_plus_one` (exact syntactic successor characterization `less i z = true ↔ le (plus i oneCode) z = true`).
4. **Syntactic `nextEpsilonIndex` leastness:**
   * `nextEpsilonIndex_valid`.
   * `less_eps_iff_nextEpsilonIndex` (`less a (.eps z) = true ↔ le (nextEpsilonIndex a) z = true`).
5. **Concrete `< ε₀` corroboration with `R1Calculator` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

/-- Syntactic representation of `1` (identical to `UnitForestNormalization.oneCode`). -/
def oneCode : Code := .node .zero 1 .zero

/-- Index of the least epsilon number strictly above a code (identical to `UnitForestNormalization.nextEpsilonIndex`). -/
def nextEpsilonIndex : Code → Code
  | .zero => .zero
  | .eps i => plus i oneCode
  | .node e _ _ => nextEpsilonIndex e

/-! ### 1. Purely syntactic strict linear order on `Code` -/

/-- Irreflexivity holds unconditionally on all `Code`. -/
theorem less_irrefl : ∀ a : Code, less a a = false
  | .zero => by simp [less]
  | .eps i => by simp [less, less_irrefl i]
  | .node e n r => by simp [less, less_irrefl e, less_irrefl r]

/-- Helper: nothing is strictly less than `.zero`. -/
theorem less_zero_right (a : Code) : less a .zero = false := by
  cases a <;> simp [less]

/-- Helper: `.zero` is strictly less than every nonzero code. -/
theorem zero_lt_of_ne_zero {a : Code} (ha : a ≠ .zero) : less .zero a = true := by
  cases a with
  | zero => exact (ha rfl).elim
  | eps _ => simp [less]
  | node _ _ _ => simp [less]

/-- Helper: `less a b = true` implies `b ≠ .zero`. -/
theorem ne_zero_of_less {a b : Code} (h : less a b = true) : b ≠ .zero := by
  intro hb; subst hb; rw [less_zero_right] at h; exact Bool.noConfusion h

/-- Asymmetry holds unconditionally on all `Code` (no `valid` hypothesis needed). -/
theorem less_asymm (a b : Code) (h : less a b = true) : less b a = false := by
  match a, b with
  | .zero, .zero => simp [less] at h
  | .zero, .eps _ => simp [less]
  | .zero, .node _ _ _ => simp [less]
  | .eps _, .zero => simp [less] at h
  | .node _ _ _, .zero => simp [less] at h
  | .eps i, .eps j =>
    simp only [less] at h ⊢
    exact less_asymm i j h
  | .node e n r, .eps i =>
    simp only [less] at h ⊢
    have h1 : less (.eps i) e = false := less_asymm e (.eps i) h
    have h2 : Code.eps i ≠ e := by
      intro heq; rw [← heq, less_irrefl] at h; exact Bool.noConfusion h
    simp [h1, h2]
  | .eps i, .node e n r =>
    simp only [less, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with hlt | ⟨heq, _⟩
    · exact less_asymm (.eps i) e hlt
    · rw [← heq, less_irrefl]
  | .node e n r, .node f m s =>
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [less, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases h with hef | ⟨rfl, hnm | ⟨rfl, hrs⟩⟩
    · refine ⟨less_asymm e f hef, Or.inl (fun hfe => ?_)⟩
      rw [hfe, less_irrefl] at hef; exact Bool.noConfusion hef
    · refine ⟨less_irrefl e, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · refine ⟨less_irrefl e, Or.inr ⟨by omega, Or.inr (less_asymm r s hrs)⟩⟩
termination_by sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

/-- Transitivity holds unconditionally on all `Code` (no `valid` hypothesis needed). -/
theorem less_trans (a b c : Code) (hab : less a b = true) (hbc : less b c = true) :
    less a c = true := by
  match a, b, c with
  | .zero, _, c => exact zero_lt_of_ne_zero (ne_zero_of_less hbc)
  | _, .zero, _ => rw [less_zero_right] at hab; exact Bool.noConfusion hab
  | _, _, .zero => rw [less_zero_right] at hbc; exact Bool.noConfusion hbc
  | .eps i, .eps j, .eps k =>
    simp only [less] at hab hbc ⊢
    exact less_trans i j k hab hbc
  | .eps i, .eps j, .node e n r =>
    simp only [less, Bool.or_eq_true, decide_eq_true_eq] at hbc ⊢
    rcases hbc with hlt | ⟨heq, _⟩
    · exact Or.inl (less_trans (.eps i) (.eps j) e hab hlt)
    · rw [← heq]; exact Or.inl hab
  | .eps i, .node e n r, .eps j =>
    simp only [less, Bool.or_eq_true, decide_eq_true_eq] at hab hbc
    rcases hab with hlt | ⟨heq, _⟩
    · exact less_trans (.eps i) e (.eps j) hlt hbc
    · rw [heq]; exact hbc
  | .node e n r, .eps i, .eps j =>
    simp only [less] at hab ⊢
    exact less_trans e (.eps i) (.eps j) hab hbc
  | .eps i, .node e n r, .node f m s =>
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hlt | ⟨heq, hnr⟩
    · rcases hbc with hef | ⟨rfl, _⟩
      · exact Or.inl (less_trans (.eps i) e f hlt hef)
      · exact Or.inl hlt
    · rcases hbc with hef | ⟨rfl, hnm | ⟨rfl, hrs⟩⟩
      · rw [heq]; exact Or.inl hef
      · refine Or.inr ⟨heq, Or.inl ?_⟩
        rcases hnr with h1 | ⟨rfl, _⟩ <;> omega
      · refine Or.inr ⟨heq, ?_⟩
        rcases hnr with h1 | ⟨rfl, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, ne_zero_of_less hrs⟩
  | .node e n r, .eps i, .node f m s =>
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
    rcases hbc with hlt | ⟨heq, _⟩
    · exact Or.inl (less_trans e (.eps i) f hab hlt)
    · rw [← heq]; exact Or.inl hab
  | .node e n r, .node f m s, .eps i =>
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hef | ⟨rfl, _⟩
    · exact less_trans e f (.eps i) hef hbc
    · exact hbc
  | .node e n r, .node f m s, .node g p t =>
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hef | ⟨rfl, hnm | ⟨rfl, hrs⟩⟩
    · rcases hbc with hfg | ⟨rfl, _⟩
      · exact Or.inl (less_trans e f g hef hfg)
      · exact Or.inl hef
    · rcases hbc with hfg | ⟨rfl, hmp | ⟨rfl, _⟩⟩
      · exact Or.inl hfg
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      · exact Or.inr ⟨rfl, Or.inl hnm⟩
    · rcases hbc with hfg | ⟨rfl, hmp | ⟨rfl, hst⟩⟩
      · exact Or.inl hfg
      · exact Or.inr ⟨rfl, Or.inl hmp⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, less_trans r s t hrs hst⟩⟩
termination_by sizeOf a + sizeOf b + sizeOf c
decreasing_by all_goals (simp_wf; omega)

/-- Unpack `valid (.node e n r) = true` into its syntactic components. -/
theorem valid_node_iff {e r : Code} {n : ℕ} :
    valid (.node e n r) = true ↔
      valid e = true ∧ valid r = true ∧ 0 < n ∧ less r (power e) = true ∧
        ¬(e.isAtom = true ∧ n = 1 ∧ r = .zero) := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨he, hr⟩, hn⟩, hlt⟩, hna⟩
    refine ⟨he, hr, hn, hlt, ?_⟩
    rintro ⟨ha, h1, hr0⟩
    rcases hna with hfa | hfn
    · rw [ha] at hfa; exact Bool.noConfusion hfa
    · exact hfn ⟨h1, hr0⟩
  · rintro ⟨he, hr, hn, hlt, hna⟩
    refine ⟨⟨⟨⟨he, hr⟩, hn⟩, hlt⟩, ?_⟩
    by_cases ha : e.isAtom = true
    · exact Or.inr (fun ⟨h1, hr0⟩ => hna ⟨ha, h1, hr0⟩)
    · exact Or.inl (Bool.eq_false_iff.mpr ha)

/-- Trichotomy on `valid` codes, proved purely by syntax. -/
theorem less_trichotomy (a b : Code) (ha : valid a = true) (hb : valid b = true) :
    less a b = true ∨ a = b ∨ less b a = true := by
  match a, b with
  | .zero, .zero => exact Or.inr (Or.inl rfl)
  | .zero, .eps _ => exact Or.inl (by simp [less])
  | .zero, .node _ _ _ => exact Or.inl (by simp [less])
  | .eps _, .zero => exact Or.inr (Or.inr (by simp [less]))
  | .node _ _ _, .zero => exact Or.inr (Or.inr (by simp [less]))
  | .eps i, .eps j =>
    rcases less_trichotomy i j ha hb with h | rfl | h
    · exact Or.inl (by simpa [less] using h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simpa [less] using h))
  | .eps i, .node e n r =>
    obtain ⟨he, _, hn, _, hna⟩ := valid_node_iff.mp hb
    rcases less_trichotomy (.eps i) e ha he with h | heq | h
    · exact Or.inl (by simp [less, h])
    · refine Or.inl ?_
      simp only [less, Bool.or_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨heq, ?_⟩
      by_cases h1 : n = 1
      · refine Or.inr ⟨h1.symm, ?_⟩
        intro hr0
        have hat : e.isAtom = true := by rw [← heq]; rfl
        exact hna ⟨hat, h1, hr0⟩
      · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by simpa [less] using h))
  | .node e n r, .eps i =>
    obtain ⟨he, _, hn, _, hna⟩ := valid_node_iff.mp ha
    rcases less_trichotomy e (.eps i) he hb with h | heq | h
    · exact Or.inl (by simpa [less] using h)
    · refine Or.inr (Or.inr ?_)
      simp only [less, Bool.or_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨heq.symm, ?_⟩
      by_cases h1 : n = 1
      · refine Or.inr ⟨h1.symm, ?_⟩
        intro hr0
        have hat : e.isAtom = true := by rw [heq]; rfl
        exact hna ⟨hat, h1, hr0⟩
      · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by simp [less, h]))
  | .node e n r, .node f m s =>
    obtain ⟨he, hr, _, _, _⟩ := valid_node_iff.mp ha
    obtain ⟨hf, hs, _, _, _⟩ := valid_node_iff.mp hb
    rcases less_trichotomy e f he hf with h | rfl | h
    · exact Or.inl (by simp [less, h])
    · by_cases hnm : n < m
      · exact Or.inl (by simp [less, hnm])
      · by_cases hmn : m < n
        · exact Or.inr (Or.inr (by simp [less, hmn]))
        · have hEq : n = m := by omega
          subst hEq
          rcases less_trichotomy r s hr hs with h | rfl | h
          · exact Or.inl (by simp [less, h])
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [less, h]))
    · exact Or.inr (Or.inr (by simp [less, h]))
termination_by sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

/-- Bundled syntax-only strict linear order on `valid` codes. -/
theorem less_linear :
    (∀ a, less a a = false) ∧
    (∀ a b, less a b = true → less b a = false) ∧
    (∀ a b, valid a = true → valid b = true → less a b = true ∨ a = b ∨ less b a = true) ∧
    (∀ a b c, less a b = true → less b c = true → less a c = true) :=
  ⟨less_irrefl, less_asymm, less_trichotomy, less_trans⟩

/-- `IsStrictTotalOrder` instance on `{c : Code // valid c = true}`, proved by syntax alone. -/
instance instIsStrictTotalOrderValid :
    IsStrictTotalOrder {c : Code // valid c = true} (fun a b => less a.1 b.1 = true) where
  irrefl a h := by rw [less_irrefl] at h; exact Bool.noConfusion h
  trans a b c hab hbc := less_trans a.1 b.1 c.1 hab hbc
  trichotomous a b h1 h2 := by
    rcases less_trichotomy a.1 b.1 a.2 b.2 with h | heq | h
    · exact (h1 h).elim
    · exact Subtype.ext heq
    · exact (h2 h).elim

/-! #### Syntactic `le` and `cmp` (`Ordering`) laws -/

/-- Syntactic `≤` on `Code`. -/
def le (a b : Code) : Bool := less a b || decide (a = b)

/-- Syntactic three-way comparator on `Code`. -/
def cmp (a b : Code) : Ordering :=
  if less a b then .lt else if a = b then .eq else .gt

theorem le_iff (a b : Code) : le a b = true ↔ less a b = true ∨ a = b := by
  simp [le]

theorem le_refl (a : Code) : le a a = true := by simp [le]

theorem le_trans {a b c : Code} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  rw [le_iff] at hab hbc ⊢
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (less_trans a b c h1 h2)
    · exact Or.inl h1
  · exact hbc

theorem le_antisymm {a b : Code} (hab : le a b = true) (hba : le b a = true) : a = b := by
  rw [le_iff] at hab hba
  rcases hab with h1 | h1
  · rcases hba with h2 | h2
    · rw [less_asymm a b h1] at h2; exact Bool.noConfusion h2
    · exact h2.symm
  · exact h1

theorem le_of_less {a b : Code} (h : less a b = true) : le a b = true :=
  (le_iff a b).mpr (Or.inl h)

theorem less_of_lt_of_le {a b c : Code} (hab : less a b = true) (hbc : le b c = true) :
    less a c = true := by
  rcases (le_iff b c).mp hbc with h | rfl
  · exact less_trans a b c hab h
  · exact hab

theorem less_of_le_of_lt {a b c : Code} (hab : le a b = true) (hbc : less b c = true) :
    less a c = true := by
  rcases (le_iff a b).mp hab with h | rfl
  · exact less_trans a b c h hbc
  · exact hbc

theorem not_less_iff_le {a b : Code} (ha : valid a = true) (hb : valid b = true) :
    less a b = false ↔ le b a = true := by
  rw [le_iff]
  constructor
  · intro hf
    rcases less_trichotomy a b ha hb with h | rfl | h
    · rw [h] at hf; exact Bool.noConfusion hf
    · exact Or.inr rfl
    · exact Or.inl h
  · rintro (h | h)
    · exact less_asymm b a h
    · rw [h]; exact less_irrefl a

theorem cmp_self (a : Code) : cmp a a = .eq := by
  simp [cmp, less_irrefl]

theorem cmp_eq_lt_iff (a b : Code) : cmp a b = .lt ↔ less a b = true := by
  unfold cmp
  cases h : less a b <;> simp

theorem cmp_eq_eq_iff (a b : Code) : cmp a b = .eq ↔ a = b := by
  unfold cmp
  by_cases h : a = b
  · subst h; simp [less_irrefl]
  · cases hl : less a b <;> simp [h]

theorem cmp_eq_gt_iff {a b : Code} (ha : valid a = true) (hb : valid b = true) :
    cmp a b = .gt ↔ less b a = true := by
  unfold cmp
  rcases less_trichotomy a b ha hb with h | rfl | h
  · simp [h, less_asymm a b h]
  · simp [less_irrefl]
  · have hne : a ≠ b := fun heq => by rw [heq, less_irrefl] at h; exact Bool.noConfusion h
    simp [h, less_asymm b a h, hne]

theorem cmp_swap {a b : Code} (ha : valid a = true) (hb : valid b = true) :
    (cmp a b).swap = cmp b a := by
  rcases less_trichotomy a b ha hb with h | rfl | h
  · rw [(cmp_eq_lt_iff a b).mpr h, (cmp_eq_gt_iff hb ha).mpr h]; rfl
  · rw [cmp_self]; rfl
  · rw [(cmp_eq_gt_iff ha hb).mpr h, (cmp_eq_lt_iff b a).mpr h]; rfl

theorem cmp_trans_lt {a b c : Code} (hab : cmp a b = .lt) (hbc : cmp b c = .lt) :
    cmp a c = .lt :=
  (cmp_eq_lt_iff a c).mpr (less_trans a b c ((cmp_eq_lt_iff a b).mp hab) ((cmp_eq_lt_iff b c).mp hbc))

/-! ### 2. Subterm bounds and `power` / `makeNode` syntactic algebra -/

/-- Every valid `.node e n r` strictly dominates its exponent `e`. -/
theorem head_lt_node {e r : Code} {n : ℕ} (h : valid (.node e n r) = true) :
    less e (.node e n r) = true := by
  obtain ⟨he, _, hn, _, hna⟩ := valid_node_iff.mp h
  cases e with
  | zero => simp [less]
  | eps i =>
    simp only [less, Bool.or_eq_true, decide_eq_true_eq]
    refine Or.inr ⟨trivial, ?_⟩
    by_cases h1 : n = 1
    · refine Or.inr ⟨h1.symm, fun hr0 => hna ⟨rfl, h1, hr0⟩⟩
    · exact Or.inl (by omega)
  | node e' n' r' =>
    have ih := head_lt_node he
    simp only [less, Bool.or_eq_true]
    exact Or.inl ih

/-- Every valid code `i` is strictly less than `.eps i`. -/
theorem less_eps_self {i : Code} (hi : valid i = true) : less i (.eps i) = true := by
  induction i with
  | zero => simp [less]
  | eps j ih => simpa [less] using ih hi
  | node e n r ihe _ =>
    obtain ⟨he, _, _, _, _⟩ := valid_node_iff.mp hi
    have h1 : less e (.eps e) = true := ihe he
    have h2 : less (.eps e) (.eps (.node e n r)) = true := by
      simpa [less] using head_lt_node hi
    simpa [less] using less_trans e (.eps e) (.eps (.node e n r)) h1 h2

/-- `power` strictly preserves and reflects `less` identically on ALL `Code`. -/
theorem less_power_power (a b : Code) : less (power a) (power b) = less a b := by
  cases a <;> cases b <;> simp [power, less]

/-- `power` is never `.zero`. -/
theorem power_ne_zero (t : Code) : power t ≠ .zero := by
  cases t <;> simp [power]

/-- `power` preserves syntactic validity. -/
theorem power_valid {t : Code} (ht : valid t = true) : valid (power t) = true := by
  cases t with
  | eps i => exact ht
  | zero => simp [power, valid, less, Code.isAtom]
  | node e n r =>
    dsimp [power]
    rw [valid_node_iff]
    exact ⟨ht, rfl, Nat.one_pos, zero_lt_of_ne_zero (power_ne_zero _), by simp [Code.isAtom]⟩

/-- For any nonzero valid `x`, `x < ω^e` iff `x.head < e`. -/
theorem lt_power_iff {x : Code} (hx : valid x = true) (hne : x ≠ .zero) (e : Code) :
    less x (power e) = true ↔ less x.head e = true := by
  cases x with
  | zero => exact (hne rfl).elim
  | eps i =>
    cases e <;> simp [power, Code.head, less]
  | node f m s =>
    obtain ⟨_, _, hm, _, _⟩ := valid_node_iff.mp hx
    cases e with
    | eps j => simp [power, Code.head, less]
    | zero =>
      simp only [power, Code.head, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨_, h1 | ⟨_, h2⟩⟩)
        · exact h
        · omega
        · rw [less_zero_right] at h2; exact Bool.noConfusion h2
      · exact Or.inl
    | node e' n' r' =>
      simp only [power, Code.head, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨_, h1 | ⟨_, h2⟩⟩)
        · exact h
        · omega
        · rw [less_zero_right] at h2; exact Bool.noConfusion h2
      · exact Or.inl

/-- `makeNode` projections hold unconditionally on ALL `e, n, r`. -/
theorem makeNode_head (e : Code) (n : ℕ) (r : Code) : (makeNode e n r).head = e := by
  unfold makeNode
  split
  · rename_i h
    cases e <;> simp [Code.isAtom, Code.head] at h ⊢
  · rfl

theorem makeNode_coeff (e : Code) (n : ℕ) (r : Code) : (makeNode e n r).coeff = n := by
  unfold makeNode
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, h1, _⟩
    cases e <;> simp [Code.isAtom, Code.coeff] at ha ⊢
    exact h1.symm
  · rfl

theorem makeNode_tail (e : Code) (n : ℕ) (r : Code) : (makeNode e n r).tail = r := by
  unfold makeNode
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, _, hr0⟩
    cases e <;> simp [Code.isAtom, Code.tail] at ha ⊢
    exact hr0.symm
  · rfl

theorem makeNode_ne_zero (e : Code) (n : ℕ) (r : Code) : makeNode e n r ≠ .zero := by
  unfold makeNode
  split
  · rename_i h
    cases e <;> simp [Code.isAtom] at h ⊢
  · simp

theorem makeNode_valid {e r : Code} {n : ℕ}
    (he : valid e = true) (hr : valid r = true) (hn : 0 < n) (hlt : less r (power e) = true) :
    valid (makeNode e n r) = true := by
  unfold makeNode
  split
  · exact he
  · rename_i hna
    rw [valid_node_iff]
    refine ⟨he, hr, hn, hlt, ?_⟩
    rintro ⟨ha, h1, hr0⟩
    exact hna (by simp [ha, h1, hr0])

/-- Every nonzero valid code equals `makeNode x.head x.coeff x.tail`. -/
theorem makeNode_eta {x : Code} (hx : valid x = true) (hne : x ≠ .zero) :
    makeNode x.head x.coeff x.tail = x := by
  cases x with
  | zero => exact (hne rfl).elim
  | eps i => simp [makeNode, Code.head, Code.coeff, Code.tail, Code.isAtom]
  | node e n r =>
    obtain ⟨_, _, _, _, hna⟩ := valid_node_iff.mp hx
    simp only [makeNode, Code.head, Code.coeff, Code.tail]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hna ⟨h.1, h.2.1, h.2.2⟩).elim
    · rfl

/-- Syntactic component properties of any nonzero valid code `x`. -/
theorem head_valid {x : Code} (hx : valid x = true) : valid x.head = true := by
  cases x with
  | zero => exact hx
  | eps i => exact hx
  | node e n r => exact (valid_node_iff.mp hx).1

theorem tail_valid {x : Code} (hx : valid x = true) : valid x.tail = true := by
  cases x with
  | zero => exact hx
  | eps i => rfl
  | node e n r => exact (valid_node_iff.mp hx).2.1

theorem coeff_pos {x : Code} (hx : valid x = true) : 0 < x.coeff := by
  cases x with
  | zero => exact Nat.one_pos
  | eps i => exact Nat.one_pos
  | node e n r => exact (valid_node_iff.mp hx).2.2.1

theorem tail_lt_power_head {x : Code} (hx : valid x = true) (hne : x ≠ .zero) :
    less x.tail (power x.head) = true := by
  cases x with
  | zero => exact (hne rfl).elim
  | eps i => simp [Code.tail, Code.head, power, less]
  | node e n r => exact (valid_node_iff.mp hx).2.2.2.1

/-- On nonzero valid codes, `less x y` is exact lexicographic order on `(head, coeff, tail)`. -/
theorem less_iff_head_coeff_tail {x y : Code}
    (hx : valid x = true) (hy : valid y = true) (hx0 : x ≠ .zero) (hy0 : y ≠ .zero) :
    less x y = true ↔
      less x.head y.head = true ∨
      (x.head = y.head ∧ (x.coeff < y.coeff ∨ (x.coeff = y.coeff ∧ less x.tail y.tail = true))) := by
  cases x with
  | zero => exact (hx0 rfl).elim
  | eps i =>
    cases y with
    | zero => exact (hy0 rfl).elim
    | eps j =>
      simp [less, Code.head, Code.coeff, Code.tail]
    | node f m s =>
      simp only [less, Code.head, Code.coeff, Code.tail, Bool.or_eq_true, decide_eq_true_eq]
      have h0s : less .zero s = true ↔ s ≠ .zero := by
        cases s <;> simp [less]
      simp [h0s]
  | node e n r =>
    have hn : 0 < n := (valid_node_iff.mp hx).2.2.1
    cases y with
    | zero => exact (hy0 rfl).elim
    | eps j =>
      simp only [less, Code.head, Code.coeff, Code.tail, less_zero_right]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, h1 | ⟨_, h2⟩⟩)
        · exact h
        · omega
        · exact Bool.noConfusion h2
    | node f m s =>
      simp [less, Code.head, Code.coeff, Code.tail]

/-- Equality of nonzero valid codes is determined by `(head, coeff, tail)`. -/
theorem eq_of_head_coeff_tail {x y : Code}
    (hx : valid x = true) (hy : valid y = true) (hx0 : x ≠ .zero) (hy0 : y ≠ .zero)
    (hh : x.head = y.head) (hc : x.coeff = y.coeff) (ht : x.tail = y.tail) : x = y := by
  rw [← makeNode_eta hx hx0, ← makeNode_eta hy hy0, hh, hc, ht]

/-! ### 3. Syntactic ordinal addition (`plus`) algebra -/

theorem plus_zero_left (y : Code) : plus .zero y = y := by
  rw [plus]; simp

theorem plus_zero_right (x : Code) : plus x .zero = x := by
  rw [plus]
  by_cases hx : x = .zero
  · subst hx; simp
  · simp [hx]

/-- Helper unfolding `plus x y` when `x ≠ .zero` and `y ≠ .zero`. -/
theorem plus_unfold {x y : Code} (hx0 : x ≠ .zero) (hy0 : y ≠ .zero) :
    plus x y =
      if less x.head y.head then y
      else if x.head = y.head then makeNode y.head (x.coeff + y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y) := by
  rw [plus]
  simp [hx0, hy0]

theorem plus_ne_zero {x y : Code} (h : x ≠ .zero ∨ y ≠ .zero) : plus x y ≠ .zero := by
  by_cases hx : x = .zero
  · subst hx
    rw [plus_zero_left]
    rcases h with h0 | hy
    · exact (h0 rfl).elim
    · exact hy
  · by_cases hy : y = .zero
    · subst hy; rw [plus_zero_right]; exact hx
    · rw [plus_unfold hx hy]
      split
      · exact hy
      · split
        · exact makeNode_ne_zero _ _ _
        · exact makeNode_ne_zero _ _ _

/-- The head of `plus x y` for nonzero `x, y` is the larger of `x.head` and `y.head`. -/
theorem plus_head_eq {x y : Code} (hx0 : x ≠ .zero) (hy0 : y ≠ .zero) :
    (plus x y).head = if less x.head y.head then y.head else x.head := by
  rw [plus_unfold hx0 hy0]
  split
  · rfl
  · split
    · rename_i _ heq
      rw [makeNode_head, heq]
    · rw [makeNode_head]

/-- Syntactic validity is closed under `plus`. -/
theorem plus_valid (x y : Code) (hx : valid x = true) (hy : valid y = true) :
    valid (plus x y) = true := by
  by_cases hx0 : x = .zero
  · subst hx0; rw [plus_zero_left]; exact hy
  · by_cases hy0 : y = .zero
    · subst hy0; rw [plus_zero_right]; exact hx
    · rw [plus_unfold hx0 hy0]
      split
      · exact hy
      · split
        · exact makeNode_valid (head_valid hy) (tail_valid hy)
            (Nat.add_pos_left (coeff_pos hx) _) (tail_lt_power_head hy hy0)
        · rename_i hnotlt hneq
          have hyx : less y.head x.head = true := by
            rcases less_trichotomy x.head y.head (head_valid hx) (head_valid hy) with h | h | h
            · exact (hnotlt h).elim
            · exact (hneq h).elim
            · exact h
          have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
          have htv : valid (plus x.tail y) = true := plus_valid x.tail y (tail_valid hx) hy
          have hlt : less (plus x.tail y) (power x.head) = true := by
            have hne : plus x.tail y ≠ .zero := plus_ne_zero (Or.inr hy0)
            rw [lt_power_iff htv hne]
            by_cases hxt : x.tail = .zero
            · rw [hxt, plus_zero_left]; exact hyx
            · rw [plus_head_eq hxt hy0]
              split
              · exact hyx
              · exact (lt_power_iff (tail_valid hx) hxt x.head).mp (tail_lt_power_head hx hx0)
          exact makeNode_valid (head_valid hx) htv (coeff_pos hx) hlt
termination_by x.weight
decreasing_by exact hwt

/-- Strict right monotonicity of syntactic ordinal addition: `x + y < x + z ↔ y < z`. -/
theorem plus_lt_right (x y z : Code) (hx : valid x = true) (hy : valid y = true) (hz : valid z = true)
    (hyz : less y z = true) : less (plus x y) (plus x z) = true := by
  by_cases hx0 : x = .zero
  · subst hx0; simpa [plus_zero_left] using hyz
  · have hz0 : z ≠ .zero := ne_zero_of_less hyz
    by_cases hy0 : y = .zero
    · subst hy0
      rw [plus_zero_right, plus_unfold hx0 hz0]
      split
      · rename_i hlt
        rw [less_iff_head_coeff_tail hx hz hx0 hz0]
        exact Or.inl hlt
      · split
        · rename_i _ heq
          have hv : valid (makeNode z.head (x.coeff + z.coeff) z.tail) = true :=
            makeNode_valid (head_valid hz) (tail_valid hz)
              (Nat.add_pos_left (coeff_pos hx) z.coeff) (tail_lt_power_head hz hz0)
          rw [less_iff_head_coeff_tail hx hv hx0 (makeNode_ne_zero _ _ _),
            makeNode_head, makeNode_coeff, heq]
          exact Or.inr ⟨rfl, Or.inl (Nat.lt_add_of_pos_right (coeff_pos hz))⟩
        · rename_i hnotlt hneq
          have hv : valid (plus x z) = true := plus_valid x z hx hz
          have hpx : plus x z = makeNode x.head x.coeff (plus x.tail z) := by
            rw [plus_unfold hx0 hz0]; simp [hnotlt, hneq]
          rw [← hpx]
          rw [less_iff_head_coeff_tail hx hv hx0 (plus_ne_zero (Or.inl hx0)),
            hpx, makeNode_head, makeNode_coeff, makeNode_tail]
          have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
          have hrec := plus_lt_right x.tail .zero z (tail_valid hx) rfl hz hyz
          rw [plus_zero_right] at hrec
          exact Or.inr ⟨rfl, Or.inr ⟨rfl, hrec⟩⟩
    · -- Both y ≠ .zero and z ≠ .zero
      have hcmp := (less_iff_head_coeff_tail hy hz hy0 hz0).mp hyz
      have hxyv := plus_valid x y hx hy
      have hxzv := plus_valid x z hx hz
      rw [plus_unfold hx0 hy0, plus_unfold hx0 hz0]
      rcases hcmp with hyzh | ⟨hyzh, hyzc⟩
      · -- y.head < z.head
        by_cases hxy : less x.head y.head = true
        · have hxz : less x.head z.head = true := less_trans _ _ _ hxy hyzh
          simp only [hxy, hxz, ↓reduceIte]
          exact hyz
        · have hxyf : less x.head y.head = false := Bool.eq_false_iff.mpr hxy
          simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
          by_cases hxz : less x.head z.head = true
          · simp only [hxz, ↓reduceIte]
            split
            · rename_i hxyeq
              rw [less_iff_head_coeff_tail (makeNode_valid (head_valid hy) (tail_valid hy) (Nat.add_pos_left (coeff_pos hx) y.coeff) (tail_lt_power_head hy hy0)) hz (makeNode_ne_zero _ _ _) hz0, makeNode_head]
              exact Or.inl hyzh
            · have hv : valid (makeNode x.head x.coeff (plus x.tail y)) = true := by
                have h := plus_valid x y hx hy
                rw [plus_unfold hx0 hy0, hxyf] at h
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                split at h <;> first | exact h | contradiction
              rw [less_iff_head_coeff_tail hv hz (makeNode_ne_zero _ _ _) hz0, makeNode_head]
              exact Or.inl hxz
          · have hxzf : less x.head z.head = false := Bool.eq_false_iff.mpr hxz
            simp only [hxzf, Bool.false_eq_true, ↓reduceIte]
            have hneq_xy : x.head ≠ y.head := by
              intro heq; rw [heq] at hxz; exact hxz hyzh
            simp only [hneq_xy, ↓reduceIte]
            split
            · rename_i hxzeq
              have hv1 : valid (makeNode x.head x.coeff (plus x.tail y)) = true := by
                have h := plus_valid x y hx hy
                rw [plus_unfold hx0 hy0, hxyf] at h; simp [hneq_xy] at h; exact h
              have hv2 : valid (makeNode z.head (x.coeff + z.coeff) z.tail) = true :=
                makeNode_valid (head_valid hz) (tail_valid hz)
                  (Nat.add_pos_left (coeff_pos hx) _) (tail_lt_power_head hz hz0)
              rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff, hxzeq]
              exact Or.inr ⟨rfl, Or.inl (Nat.lt_add_of_pos_right (coeff_pos hz))⟩
            · rename_i hneq_xz
              have hv1 : valid (makeNode x.head x.coeff (plus x.tail y)) = true := by
                have h := plus_valid x y hx hy
                rw [plus_unfold hx0 hy0, hxyf] at h; simp [hneq_xy] at h; exact h
              have hv2 : valid (makeNode x.head x.coeff (plus x.tail z)) = true := by
                have h := plus_valid x z hx hz
                rw [plus_unfold hx0 hz0, hxzf] at h; simp [hneq_xz] at h; exact h
              rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff, makeNode_tail, makeNode_tail]
              have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
              exact Or.inr ⟨rfl, Or.inr ⟨rfl, plus_lt_right x.tail y z (tail_valid hx) hy hz hyz⟩⟩
      · -- y.head = z.head
        rw [← hyzh]
        by_cases hxy : less x.head y.head = true
        · simp only [hxy, ↓reduceIte]; exact hyz
        · have hxyf : less x.head y.head = false := Bool.eq_false_iff.mpr hxy
          simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
          by_cases hxyeq : x.head = y.head
          · simp only [hxyeq, ↓reduceIte]
            have hv1 : valid (makeNode y.head (x.coeff + y.coeff) y.tail) = true :=
              makeNode_valid (head_valid hy) (tail_valid hy)
                (Nat.add_pos_left (coeff_pos hx) _) (tail_lt_power_head hy hy0)
            have hv2 : valid (makeNode y.head (x.coeff + z.coeff) z.tail) = true :=
              makeNode_valid (head_valid hy) (tail_valid hz)
                (Nat.add_pos_left (coeff_pos hx) _) (hyzh ▸ tail_lt_power_head hz hz0)
            rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
              makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff, makeNode_tail, makeNode_tail]
            rcases hyzc with hltc | ⟨heqc, hltt⟩
            · exact Or.inr ⟨rfl, Or.inl (Nat.add_lt_add_left hltc _)⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨by rw [heqc], hltt⟩⟩
          · simp only [hxyeq, ↓reduceIte]
            have hv1 : valid (makeNode x.head x.coeff (plus x.tail y)) = true := by
              have h := plus_valid x y hx hy
              rw [plus_unfold hx0 hy0, hxyf] at h; simp [hxyeq] at h; exact h
            have hv2 : valid (makeNode x.head x.coeff (plus x.tail z)) = true := by
              have h := plus_valid x z hx hz
              rw [plus_unfold hx0 hz0, ← hyzh, hxyf] at h; simp [hxyeq] at h; exact h
            rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
              makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff, makeNode_tail, makeNode_tail]
            have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
            exact Or.inr ⟨rfl, Or.inr ⟨rfl, plus_lt_right x.tail y z (tail_valid hx) hy hz hyz⟩⟩
termination_by x.weight
decreasing_by all_goals exact hwt

/-- Exact equivalence for right monotonicity of `plus`. -/
theorem plus_lt_right_iff {x y z : Code}
    (hx : valid x = true) (hy : valid y = true) (hz : valid z = true) :
    less (plus x y) (plus x z) = true ↔ less y z = true := by
  constructor
  · intro h
    rcases less_trichotomy y z hy hz with hlt | rfl | hgt
    · exact hlt
    · rw [less_irrefl] at h; exact Bool.noConfusion h
    · have hrev := plus_lt_right x z y hx hz hy hgt
      rw [less_asymm _ _ h] at hrev; exact Bool.noConfusion hrev
  · exact plus_lt_right x y z hx hy hz

/-- Weak left monotonicity of syntactic ordinal addition: `x ≤ y → x + z ≤ y + z`. -/
theorem plus_le_left (x y z : Code) (hx : valid x = true) (hy : valid y = true) (hz : valid z = true)
    (hxy : le x y = true) : le (plus x z) (plus y z) = true := by
  rcases (le_iff x y).mp hxy with hlt | rfl
  · by_cases hz0 : z = .zero
    · subst hz0; simp [plus_zero_right, le_of_less hlt]
    · by_cases hx0 : x = .zero
      · subst hx0
        rw [plus_zero_left]
        have hy0 : y ≠ .zero := ne_zero_of_less hlt
        have hv := plus_valid y z hy hz
        rw [plus_unfold hy0 hz0]
        split
        · exact le_refl z
        · split
          · rename_i _ heq
            have hv' : valid (makeNode z.head (y.coeff + z.coeff) z.tail) = true :=
              makeNode_valid (head_valid hz) (tail_valid hz)
                (Nat.add_pos_left (coeff_pos hy) _) (tail_lt_power_head hz hz0)
            refine le_of_less ?_
            rw [less_iff_head_coeff_tail hz hv' hz0 (makeNode_ne_zero _ _ _),
              makeNode_head, makeNode_coeff]
            exact Or.inr ⟨rfl, Or.inl (Nat.lt_add_of_pos_left (coeff_pos hy))⟩
          · rename_i hnotlt hneq
            have hzy : less z.head y.head = true := by
              rcases less_trichotomy y.head z.head (head_valid hy) (head_valid hz) with h | h | h
              · exact (hnotlt h).elim
              · exact (hneq h).elim
              · exact h
            have hv' : valid (makeNode y.head y.coeff (plus y.tail z)) = true := by
              rw [plus_unfold hy0 hz0] at hv; simp [hnotlt, hneq] at hv; exact hv
            refine le_of_less ?_
            rw [less_iff_head_coeff_tail hz hv' hz0 (makeNode_ne_zero _ _ _), makeNode_head]
            exact Or.inl hzy
      · have hy0 : y ≠ .zero := ne_zero_of_less hlt
        have hcmp := (less_iff_head_coeff_tail hx hy hx0 hy0).mp hlt
        have hxzv := plus_valid x z hx hz
        have hyzv := plus_valid y z hy hz
        rw [plus_unfold hx0 hz0, plus_unfold hy0 hz0]
        rcases hcmp with hxyh | ⟨hxyh, hxyc⟩
        · -- x.head < y.head
          by_cases hxz : less x.head z.head = true
          · simp only [hxz, ↓reduceIte]
            by_cases hyz : less y.head z.head = true
            · simp only [hyz, ↓reduceIte]; exact le_refl z
            · have hyzf : less y.head z.head = false := Bool.eq_false_iff.mpr hyz
              simp only [hyzf, Bool.false_eq_true, ↓reduceIte]
              split
              · have hv2 : valid (makeNode z.head (y.coeff + z.coeff) z.tail) = true :=
                  makeNode_valid (head_valid hz) (tail_valid hz)
                    (Nat.add_pos_left (coeff_pos hy) z.coeff) (tail_lt_power_head hz hz0)
                refine le_of_less ?_
                rw [less_iff_head_coeff_tail hz hv2 hz0 (makeNode_ne_zero _ _ _),
                  makeNode_head, makeNode_coeff]
                exact Or.inr ⟨rfl, Or.inl (Nat.lt_add_of_pos_left (coeff_pos hy))⟩
              · rename_i hneq
                have hzy : less z.head y.head = true := by
                  rcases less_trichotomy y.head z.head (head_valid hy) (head_valid hz) with h | h | h
                  · exact (hyz h).elim
                  · exact (hneq h).elim
                  · exact h
                have hv2 : valid (makeNode y.head y.coeff (plus y.tail z)) = true := by
                  rw [plus_unfold hy0 hz0, hyzf] at hyzv; simp [hneq] at hyzv; exact hyzv
                refine le_of_less ?_
                rw [less_iff_head_coeff_tail hz hv2 hz0 (makeNode_ne_zero _ _ _), makeNode_head]
                exact Or.inl hzy
          · have hxzf : less x.head z.head = false := Bool.eq_false_iff.mpr hxz
            have hzy_lt : less z.head y.head = true := by
              rcases less_trichotomy x.head z.head (head_valid hx) (head_valid hz) with h | h | h
              · exact (hxz h).elim
              · rw [← h]; exact hxyh
              · exact less_trans _ _ _ h hxyh
            have hyzf : less y.head z.head = false := less_asymm _ _ hzy_lt
            have hneq_yz : y.head ≠ z.head := fun heq => by
              rw [heq, less_irrefl] at hzy_lt; exact Bool.noConfusion hzy_lt
            simp only [hxzf, hyzf, hneq_yz, Bool.false_eq_true, ↓reduceIte]
            have hv2 : valid (makeNode y.head y.coeff (plus y.tail z)) = true := by
              rw [plus_unfold hy0 hz0, hyzf] at hyzv; simp [hneq_yz] at hyzv; exact hyzv
            split
            · rename_i hxzeq
              have hv1 : valid (makeNode z.head (x.coeff + z.coeff) z.tail) = true :=
                makeNode_valid (head_valid hz) (tail_valid hz)
                  (Nat.add_pos_left (coeff_pos hx) z.coeff) (tail_lt_power_head hz hz0)
              refine le_of_less ?_
              rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                makeNode_head, makeNode_head]
              exact Or.inl hzy_lt
            · rename_i hneq_xz
              have hv1 : valid (makeNode x.head x.coeff (plus x.tail z)) = true := by
                rw [plus_unfold hx0 hz0, hxzf] at hxzv; simp [hneq_xz] at hxzv; exact hxzv
              refine le_of_less ?_
              rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                makeNode_head, makeNode_head]
              exact Or.inl hxyh
        · -- x.head = y.head
          rw [hxyh]
          by_cases hyz : less y.head z.head = true
          · simp only [hyz, ↓reduceIte]; exact le_refl z
          · have hyzf : less y.head z.head = false := Bool.eq_false_iff.mpr hyz
            simp only [hyzf, Bool.false_eq_true, ↓reduceIte]
            by_cases hyzeq : y.head = z.head
            · simp only [hyzeq, ↓reduceIte]
              have hv1 : valid (makeNode z.head (x.coeff + z.coeff) z.tail) = true :=
                makeNode_valid (head_valid hz) (tail_valid hz)
                  (Nat.add_pos_left (coeff_pos hx) z.coeff) (tail_lt_power_head hz hz0)
              have hv2 : valid (makeNode z.head (y.coeff + z.coeff) z.tail) = true :=
                makeNode_valid (head_valid hz) (tail_valid hz)
                  (Nat.add_pos_left (coeff_pos hy) z.coeff) (tail_lt_power_head hz hz0)
              rcases hxyc with hltc | ⟨heqc, _⟩
              · refine le_of_less ?_
                rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                  makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff]
                exact Or.inr ⟨rfl, Or.inl (Nat.add_lt_add_right hltc _)⟩
              · rw [heqc]; exact le_refl _
            · simp only [hyzeq, ↓reduceIte]
              have hv1 : valid (makeNode y.head x.coeff (plus x.tail z)) = true := by
                rw [plus_unfold hx0 hz0, hxyh, hyzf] at hxzv; simp [hyzeq] at hxzv; exact hxzv
              have hv2 : valid (makeNode y.head y.coeff (plus y.tail z)) = true := by
                rw [plus_unfold hy0 hz0, hyzf] at hyzv; simp [hyzeq] at hyzv; exact hyzv
              rcases hxyc with hltc | ⟨heqc, hltt⟩
              · refine le_of_less ?_
                rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                  makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff]
                exact Or.inr ⟨rfl, Or.inl hltc⟩
              · have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
                have hrec := plus_le_left x.tail y.tail z (tail_valid hx) (tail_valid hy) hz (le_of_less hltt)
                rcases (le_iff _ _).mp hrec with hlt' | heq'
                · refine le_of_less ?_
                  rw [less_iff_head_coeff_tail hv1 hv2 (makeNode_ne_zero _ _ _) (makeNode_ne_zero _ _ _),
                    makeNode_head, makeNode_head, makeNode_coeff, makeNode_coeff,
                    makeNode_tail, makeNode_tail, heqc]
                  exact Or.inr ⟨rfl, Or.inr ⟨rfl, hlt'⟩⟩
                · rw [heqc, heq']; exact le_refl _
  · exact le_refl _
termination_by x.weight
decreasing_by exact hwt

/-- Exact syntactic associativity of ordinal addition on valid codes. -/
theorem plus_assoc (x y z : Code) (hx : valid x = true) (hy : valid y = true) (hz : valid z = true) :
    plus (plus x y) z = plus x (plus y z) := by
  by_cases hx0 : x = .zero
  · subst hx0; simp [plus_zero_left]
  · by_cases hy0 : y = .zero
    · subst hy0; simp [plus_zero_left, plus_zero_right]
    · by_cases hz0 : z = .zero
      · subst hz0; simp [plus_zero_right]
      · have hyz0 : plus y z ≠ .zero := plus_ne_zero (Or.inl hy0)
        have hxy0 : plus x y ≠ .zero := plus_ne_zero (Or.inl hx0)
        -- Split on comparison between x.head and y.head, and between y.head and z.head
        rcases less_trichotomy x.head y.head (head_valid hx) (head_valid hy) with hxy | hxy | hyx
        · -- x.head < y.head
          have hpxy : plus x y = y := by rw [plus_unfold hx0 hy0]; simp [hxy]
          rw [hpxy]
          have hpyzh : (plus y z).head = if less y.head z.head then z.head else y.head :=
            plus_head_eq hy0 hz0
          have hx_yz : less x.head (plus y z).head = true := by
            rw [hpyzh]
            split
            · rename_i hyz; exact less_trans _ _ _ hxy hyz
            · exact hxy
          rw [plus_unfold hx0 hyz0]; simp [hx_yz]
        · -- x.head = y.head
          have hpxy : plus x y = makeNode y.head (x.coeff + y.coeff) y.tail := by
            rw [plus_unfold hx0 hy0, hxy, less_irrefl]; simp
          rcases less_trichotomy y.head z.head (head_valid hy) (head_valid hz) with hyz | hyz | hzy
          · -- y.head < z.head
            have hpyz : plus y z = z := by rw [plus_unfold hy0 hz0]; simp [hyz]
            rw [hpxy, hpyz, plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head,
              plus_unfold hx0 hz0, hxy]
            simp [hyz]
          · -- y.head = z.head
            have hpyz : plus y z = makeNode z.head (y.coeff + z.coeff) z.tail := by
              rw [plus_unfold hy0 hz0, hyz, less_irrefl]; simp
            rw [hpxy, hpyz,
              plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head, makeNode_coeff,
              plus_unfold hx0 (makeNode_ne_zero _ _ _), makeNode_head, makeNode_coeff, makeNode_tail,
              hxy, hyz, less_irrefl]
            simp [Nat.add_assoc, makeNode_tail]
          · -- z.head < y.head
            have hyzf : less y.head z.head = false := less_asymm _ _ hzy
            have hneq_yz : y.head ≠ z.head := fun h => by
              rw [h, less_irrefl] at hzy; exact Bool.noConfusion hzy
            have hpyz : plus y z = makeNode y.head y.coeff (plus y.tail z) := by
              rw [plus_unfold hy0 hz0, hyzf]; simp [hneq_yz]
            rw [hpxy, hpyz,
              plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head, makeNode_coeff, makeNode_tail,
              plus_unfold hx0 (makeNode_ne_zero _ _ _), makeNode_head, makeNode_coeff, makeNode_tail,
              hxy, hyzf, less_irrefl]
            simp [hneq_yz]
        · -- y.head < x.head
          have hxyf : less x.head y.head = false := less_asymm _ _ hyx
          have hneq_xy : x.head ≠ y.head := fun h => by
            rw [h, less_irrefl] at hyx; exact Bool.noConfusion hyx
          have hpxy : plus x y = makeNode x.head x.coeff (plus x.tail y) := by
            rw [plus_unfold hx0 hy0, hxyf]; simp [hneq_xy]
          rcases less_trichotomy x.head z.head (head_valid hx) (head_valid hz) with hxz | hxz | hzx
          · -- x.head < z.head (so y.head < z.head too)
            have hyz : less y.head z.head = true := less_trans _ _ _ hyx hxz
            have hpyz : plus y z = z := by rw [plus_unfold hy0 hz0]; simp [hyz]
            rw [hpxy, hpyz, plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head,
              plus_unfold hx0 hz0]
            simp [hxz]
          · -- x.head = z.head (so y.head < z.head)
            have hyz : less y.head z.head = true := by rw [← hxz]; exact hyx
            have hpyz : plus y z = z := by rw [plus_unfold hy0 hz0]; simp [hyz]
            rw [hpxy, hpyz, plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head, makeNode_coeff,
              plus_unfold hx0 hz0, hxz, less_irrefl]
            simp
          · -- z.head < x.head
            have hxzf : less x.head z.head = false := less_asymm _ _ hzx
            have hneq_xz : x.head ≠ z.head := fun h => by
              rw [h, less_irrefl] at hzx; exact Bool.noConfusion hzx
            have hpyzh_lt : less (plus y z).head x.head = true := by
              rw [plus_head_eq hy0 hz0]
              split
              · exact hzx
              · exact hyx
            have hx_yzf : less x.head (plus y z).head = false := less_asymm _ _ hpyzh_lt
            have hneq_xyz : x.head ≠ (plus y z).head := fun h => by
              rw [h, less_irrefl] at hpyzh_lt; exact Bool.noConfusion hpyzh_lt
            rw [hpxy,
              plus_unfold (makeNode_ne_zero _ _ _) hz0, makeNode_head, makeNode_coeff, makeNode_tail,
              plus_unfold hx0 hyz0, hxzf, hx_yzf]
            simp only [hneq_xz, hneq_xyz, Bool.false_eq_true, ↓reduceIte]
            have hwt : x.tail.weight < x.weight := tail_weight_lt hx0
            rw [plus_assoc x.tail y z (tail_valid hx) hy hz]
termination_by x.weight
decreasing_by exact hwt

/-! ### 4. Syntactic successor (`plus · oneCode`) and `nextEpsilonIndex` leastness -/

theorem oneCode_valid : valid oneCode = true := by
  simp [oneCode, valid, power, less, Code.isAtom]

theorem le_oneCode_of_ne_zero {z : Code} (hz : valid z = true) (hz0 : z ≠ .zero) :
    le oneCode z = true := by
  cases z with
  | zero => exact (hz0 rfl).elim
  | eps i =>
    refine le_of_less ?_
    simp [oneCode, less]
  | node f m s =>
    obtain ⟨_, _, hm, _, _⟩ := valid_node_iff.mp hz
    cases f with
    | zero =>
      have hs0 : s = .zero := by
        have hlt := (valid_node_iff.mp hz).2.2.2.1
        cases s with
        | zero => rfl
        | eps j => simp [power, less] at hlt
        | node e' n' r' =>
          have hn' : 0 < n' := (valid_node_iff.mp (valid_node_iff.mp hz).2.1).2.2.1
          simp only [power, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            less_zero_right] at hlt
          rcases hlt with h | ⟨_, h1 | ⟨_, h2⟩⟩
          · exact Bool.noConfusion h
          · omega
          · exact Bool.noConfusion h2
      subst hs0
      by_cases h1 : m = 1
      · subst h1; exact le_refl _
      · refine le_of_less ?_
        simp only [oneCode, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨trivial, Or.inl (by omega)⟩
    | eps _ =>
      refine le_of_less ?_
      simp [oneCode, less]
    | node _ _ _ =>
      refine le_of_less ?_
      simp [oneCode, less]

/-- Exact syntactic successor characterization: `i < z ↔ i + 1 ≤ z`. -/
theorem lt_iff_le_plus_one (i z : Code) (hi : valid i = true) (hz : valid z = true) :
    less i z = true ↔ le (plus i oneCode) z = true := by
  constructor
  · intro hiz
    have hz0 : z ≠ .zero := ne_zero_of_less hiz
    match i with
    | .zero =>
      rw [plus_zero_left]
      exact le_oneCode_of_ne_zero hz hz0
    | .eps j =>
      have h1 : plus (.eps j) oneCode = .node (.eps j) 1 oneCode := by
        rw [plus_unfold (by simp) (by simp [oneCode])]
        simp [Code.head, Code.coeff, Code.tail, oneCode, less, makeNode, plus_zero_left]
      rw [h1]
      cases z with
      | zero => exact (hz0 rfl).elim
      | eps k =>
        refine le_of_less ?_
        simp [less] at hiz ⊢
        exact hiz
      | node f m s =>
        simp only [less, Bool.or_eq_true, decide_eq_true_eq] at hiz
        rcases hiz with hlt | ⟨heq, h1m | ⟨hm1, hs0⟩⟩
        · refine le_of_less ?_; simp [less, hlt]
        · refine le_of_less ?_
          simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨heq, Or.inl h1m⟩
        · subst hm1
          have hle := le_oneCode_of_ne_zero (valid_node_iff.mp hz).2.1 hs0
          rcases (le_iff _ _).mp hle with hlt | hEq
          · refine le_of_less ?_
            simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨heq, Or.inr ⟨trivial, hlt⟩⟩
          · rw [heq, hEq]; exact le_refl _
    | .node e n r =>
      obtain ⟨he, hr, hn, hrlt, hna⟩ := valid_node_iff.mp hi
      cases e with
      | zero =>
        have hr0 : r = .zero := by
          cases r with
          | zero => rfl
          | eps _ => simp [power, less] at hrlt
          | node e' n' r' =>
            have hn' := (valid_node_iff.mp hr).2.2.1
            simp only [power, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              less_zero_right] at hrlt
            rcases hrlt with h | ⟨_, h1 | ⟨_, h2⟩⟩
            · exact Bool.noConfusion h
            · omega
            · exact Bool.noConfusion h2
        subst hr0
        have hp : plus (.node .zero n .zero) oneCode = .node .zero (n + 1) .zero := by
          rw [plus_unfold (by simp) (by simp [oneCode])]
          simp [Code.head, Code.coeff, Code.tail, oneCode, less, makeNode, Code.isAtom]
        rw [hp]
        cases z with
        | zero => exact (hz0 rfl).elim
        | eps k => refine le_of_less ?_; simp [less]
        | node f m s =>
          cases f with
          | zero =>
            have hs0 : s = .zero := by
              have hslt := (valid_node_iff.mp hz).2.2.2.1
              cases s with
              | zero => rfl
              | eps _ => simp [power, less] at hslt
              | node e' n' r' =>
                have hn' := (valid_node_iff.mp (valid_node_iff.mp hz).2.1).2.2.1
                simp only [power, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                  less_zero_right] at hslt
                rcases hslt with h | ⟨_, h1 | ⟨_, h2⟩⟩
                · exact Bool.noConfusion h
                · omega
                · exact Bool.noConfusion h2
            subst hs0
            simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              less_irrefl] at hiz
            rcases hiz with h | ⟨_, hnm | ⟨_, h⟩⟩
            · exact Bool.noConfusion h
            · by_cases hEq : n + 1 = m
              · rw [hEq]; exact le_refl _
              · refine le_of_less ?_
                simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                exact Or.inr ⟨trivial, Or.inl (by omega)⟩
            · exact Bool.noConfusion h
          | eps _ => refine le_of_less ?_; simp [less]
          | node _ _ _ => refine le_of_less ?_; simp [less]
      | eps j =>
        have hne_p : plus r oneCode ≠ .zero :=
          plus_ne_zero (Or.inr (show oneCode ≠ .zero by simp [oneCode]))
        have hp : plus (.node (.eps j) n r) oneCode = .node (.eps j) n (plus r oneCode) := by
          rw [plus_unfold (by simp) (by simp [oneCode])]
          simp only [Code.head, Code.coeff, Code.tail, oneCode, less, makeNode, Code.isAtom]
          simp [show plus r (.node .zero 1 .zero) ≠ .zero from hne_p]
        rw [hp]
        cases z with
        | zero => exact (hz0 rfl).elim
        | eps k =>
          refine le_of_less ?_
          simp only [less] at hiz ⊢
          exact hiz
        | node f m s =>
          simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hiz
          rcases hiz with hef | ⟨rfl, hnm | ⟨rfl, hrs⟩⟩
          · refine le_of_less ?_; simp [less, hef]
          · refine le_of_less ?_
            simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨trivial, Or.inl hnm⟩
          · have hrec := (lt_iff_le_plus_one r s hr (valid_node_iff.mp hz).2.1).mp hrs
            rcases (le_iff _ _).mp hrec with hlt | hEq
            · refine le_of_less ?_
              simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact Or.inr ⟨trivial, Or.inr ⟨trivial, hlt⟩⟩
            · rw [hEq]; exact le_refl _
      | node e' n' r' =>
        have hp : plus (.node (.node e' n' r') n r) oneCode =
            .node (.node e' n' r') n (plus r oneCode) := by
          rw [plus_unfold (by simp) (by simp [oneCode])]
          simp [Code.head, Code.coeff, Code.tail, oneCode, less, makeNode, Code.isAtom]
        rw [hp]
        cases z with
        | zero => exact (hz0 rfl).elim
        | eps k =>
          refine le_of_less ?_
          simp only [less] at hiz ⊢
          exact hiz
        | node f m s =>
          simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hiz
          rcases hiz with hef | ⟨rfl, hnm | ⟨rfl, hrs⟩⟩
          · refine le_of_less ?_; simp [less, hef]
          · refine le_of_less ?_
            simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨trivial, Or.inl hnm⟩
          · have hrec := (lt_iff_le_plus_one r s hr (valid_node_iff.mp hz).2.1).mp hrs
            rcases (le_iff _ _).mp hrec with hlt | hEq
            · refine le_of_less ?_
              simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact Or.inr ⟨trivial, Or.inr ⟨trivial, hlt⟩⟩
            · rw [hEq]; exact le_refl _
  · intro hle
    have hstep : less i (plus i oneCode) = true := by
      have h := plus_lt_right i .zero oneCode hi rfl oneCode_valid (by simp [oneCode, less])
      simpa [plus_zero_right] using h
    exact less_of_lt_of_le hstep hle
termination_by sizeOf i
decreasing_by all_goals (simp_wf; try omega)

/-- `nextEpsilonIndex` preserves syntactic validity. -/
theorem nextEpsilonIndex_valid (a : Code) (ha : valid a = true) :
    valid (nextEpsilonIndex a) = true := by
  induction a with
  | zero => rfl
  | eps i _ => exact plus_valid i oneCode ha oneCode_valid
  | node e n r ihe _ => exact ihe (valid_node_iff.mp ha).1

/-- Exact syntactic leastness of `nextEpsilonIndex`: `a < ε_z ↔ nextEpsilonIndex a ≤ z`. -/
theorem less_eps_iff_nextEpsilonIndex (a z : Code) (ha : valid a = true) (hz : valid z = true) :
    less a (.eps z) = true ↔ le (nextEpsilonIndex a) z = true := by
  induction a with
  | zero =>
    simp [nextEpsilonIndex, less, le]
    cases z <;> simp [less]
  | eps i _ =>
    simp only [nextEpsilonIndex, less]
    exact lt_iff_le_plus_one i z ha hz
  | node e n r ihe _ =>
    simp only [nextEpsilonIndex, less]
    exact ihe (valid_node_iff.mp ha).1

/-! ### 5. Concrete `< ε₀` corroboration with `R1Calculator` (`by decide`) -/

section ConcreteChecks

open R1Calculator

private def cZero : Code := .zero
private def cOne : Code := oneCode
private def cOmega : Code := power cOne
private def cOmegaPlusOne : Code := plus cOmega cOne
private def cOmegaSq : Code := power (plus cOne cOne)
private def cOmegaPowOmega : Code := power cOmega
private def cEps0 : Code := .eps .zero
private def cEps1 : Code := .eps cOne
private def cEpsEps0 : Code := .eps cEps0

/-- Concrete valid-chain checks spanning `0 < 1 < ω < ω+1 < ω² < ω^ω < ε₀ < ε₁ < ε_(ε₀)`. -/
theorem concrete_chain_valid_and_ordered :
    valid cZero = true ∧ valid cOne = true ∧ valid cOmega = true ∧
    valid cOmegaPlusOne = true ∧ valid cOmegaSq = true ∧ valid cOmegaPowOmega = true ∧
    valid cEps0 = true ∧ valid cEps1 = true ∧ valid cEpsEps0 = true ∧
    less cZero cOne = true ∧ less cOne cOmega = true ∧ less cOmega cOmegaPlusOne = true ∧
    less cOmegaPlusOne cOmegaSq = true ∧ less cOmegaSq cOmegaPowOmega = true ∧
    less cOmegaPowOmega cEps0 = true ∧ less cEps0 cEps1 = true ∧
    less cEps1 cEpsEps0 = true ∧
    nextEpsilonIndex cOmegaPowOmega = .zero ∧
    nextEpsilonIndex cEps0 = cOne := by
  have h2 : plus cOne cOne = .node .zero 2 .zero := by
    rw [plus_unfold (by simp [cOne, oneCode]) (by simp [cOne, oneCode])]
    simp [cOne, oneCode, Code.head, Code.coeff, Code.tail, less, makeNode, Code.isAtom]
  have hw1 : cOmegaPlusOne = .node cOne 1 cOne := by
    change plus (power cOne) cOne = _
    rw [plus_unfold (by simp [power, cOne, oneCode]) (by simp [cOne, oneCode])]
    simp [cOne, oneCode, power, Code.head, Code.coeff, Code.tail, less, makeNode, Code.isAtom,
      plus_zero_left]
  have hsq : cOmegaSq = .node (.node .zero 2 .zero) 1 .zero := by
    change power (plus cOne cOne) = _
    rw [h2]; rfl
  have he1 : nextEpsilonIndex cEps0 = cOne := by
    simp [cEps0, nextEpsilonIndex, plus_zero_left, cOne]
  rw [he1]
  simp only [cZero, cOne, cOmega, hw1, hsq, cOmegaPowOmega, cEps0, cEps1, cEpsEps0,
    oneCode, power, valid, less, Code.isAtom, nextEpsilonIndex]
  decide

private def nZero : ONote := .zero
private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaPlusOne : ONote := .oadd nOne 1 nOne
private def nOmegaSq : ONote := .oadd nTwo 1 .zero
private def nOmegaSqSucc : ONote := .oadd nTwo 1 nOne
private def nOmegaPowOmega : ONote := .oadd nOmega 1 .zero
private def nOmegaPowOmegaSucc : ONote := .oadd nOmega 1 nOne

/-- Concrete `< ε₀` `R1Calculator` corroboration (`endpoint` and `intervalCheck`). -/
theorem r1calc_below_eps0_checks :
    endpoint nZero = nZero ∧ intervalCheck ⟨nZero, by decide⟩ ⟨nOne, by decide⟩ = false ∧
    endpoint nOne = nOne ∧ intervalCheck ⟨nOne, by decide⟩ ⟨nTwo, by decide⟩ = false ∧
    endpoint nOmega = nOmegaPlusOne ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlusOne, by decide⟩ = true ∧
    endpoint nOmegaPlusOne = nOmegaPlusOne ∧
    endpoint nOmegaSq = .oadd nTwo 1 nTwo ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqSucc, by decide⟩ = true ∧
    endpoint nOmegaPowOmega = .oadd nOmega 1 nOmegaPlusOne ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaSucc, by decide⟩ = true := by
  decide

end ConcreteChecks

#print axioms less_irrefl
#print axioms less_asymm
#print axioms less_trans
#print axioms less_trichotomy
#print axioms less_linear
#print axioms instIsStrictTotalOrderValid
#print axioms cmp_swap
#print axioms cmp_trans_lt
#print axioms head_lt_node
#print axioms less_eps_self
#print axioms less_power_power
#print axioms power_valid
#print axioms lt_power_iff
#print axioms makeNode_valid
#print axioms plus_valid
#print axioms plus_lt_right_iff
#print axioms plus_le_left
#print axioms plus_assoc
#print axioms lt_iff_le_plus_one
#print axioms nextEpsilonIndex_valid
#print axioms less_eps_iff_nextEpsilonIndex
#print axioms concrete_chain_valid_and_ordered
#print axioms r1calc_below_eps0_checks

end LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
