import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import R1Calculator.Correctness

/-!
# PA-USE: Unconditional Computable Gentzen Cut-Elimination & Strict `ε₀`-Descent

Closes `ROADMAP.md` queue item **PA-USE** (Component 10) unconditionally in Lean 4:
1. Defines Hessenberg natural sum `natAdd` on `EffectiveSelfIndexedEpsilon.Code` with
   zero `Ordinal`/`Cardinal`/`eval` imports, proving validity, `< ε₀` closure,
   commutativity, strict monotonicity, and additive principality of `power e` (`ω^e`).
2. Formalizes Tait-style one-sided Peano Arithmetic `Deriv Γ` with de Bruijn indices
   (all universally valid quantifier-free arithmetic/equality sequents `ax`, propositional
   rules, quantifiers `exR`/`allR`, closed-instance induction `ind`, and `cut`), with
   admissible ordinal- and rank-preserving weakening `weak` and substitution `substD`.
3. Assigns `o d` (using `natAdd`) and `paOrd d := iterPower (cutRank d) (o d) < ε₀`,
   and constructs a **total, computable** one-rank cut/induction reducer `elimOneRank`
   and `step : Deriv [] → Deriv []` with **unconditional strict descent**
   `less (paOrd (step d)) (paOrd d) = true` under the actual syntactic comparator
   `EffectiveSelfIndexedEpsilon.less` (with zero neutral steps).
4. Resolves Dot's nonprincipal cut-commutation example (`2026-12-17-dot-pa-cut-commutation.md`)
   under both `elimOneRank` and `natAdd + power` commutation, and checks `< ε₀` landmarks
   against `R1Calculator` by `decide`.
-/

namespace LogicUnity.CrossRepo.PaUseUnconditionalDescent

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

/-! ### 1. The `ε₀` Subgrammar and Natural Sum `natAdd` on `EffectiveSelfIndexedEpsilon.Code` -/

/-- Membership in the `ε₀` subgrammar using the actual comparator `less`. -/
def belowEps0 (c : Code) : Bool := less c (.eps .zero)

/-- Code for `ω = ω^1`. -/
def omegaCode : Code := power oneCode

/-- `iterPower k a` applies `power` (`ω ^ ·`) `k` times to `a`. -/
def iterPower : ℕ → Code → Code
  | 0, a => a
  | k + 1, a => iterPower k (power a)

theorem belowEps0_iff_nextEpsilonIndex_zero {c : Code} (hc : valid c = true) :
    belowEps0 c = true ↔ nextEpsilonIndex c = .zero := by
  have h := less_eps_iff_nextEpsilonIndex c .zero hc (by simp [valid])
  simpa [belowEps0, le, less_zero_right] using h

theorem belowEps0_zero : belowEps0 .zero = true := by
  simp [belowEps0, less]

theorem belowEps0_oneCode : belowEps0 oneCode = true := by
  simp [belowEps0, oneCode, less]

theorem belowEps0_of_less {a b : Code} (hab : less a b = true) (hb : belowEps0 b = true) :
    belowEps0 a = true :=
  less_trans a b (.eps .zero) hab hb

theorem belowEps0_power {a : Code} (ha : valid a = true) (hb : belowEps0 a = true) :
    belowEps0 (power a) = true := by
  rw [belowEps0_iff_nextEpsilonIndex_zero (power_valid ha)]
  rw [belowEps0_iff_nextEpsilonIndex_zero ha] at hb
  unfold power
  cases a with
  | zero => simp [nextEpsilonIndex]
  | eps i =>
    simp [nextEpsilonIndex] at hb
    exact (plus_ne_zero (Or.inr (by decide)) hb).elim
  | node e n r =>
    simp [nextEpsilonIndex] at hb ⊢
    exact hb

theorem omegaCode_valid : valid omegaCode = true :=
  power_valid oneCode_valid

theorem omegaCode_belowEps0 : belowEps0 omegaCode = true :=
  belowEps0_power oneCode_valid belowEps0_oneCode

theorem omegaCode_ne_zero : omegaCode ≠ .zero :=
  power_ne_zero oneCode

theorem oneCode_ne_zero : oneCode ≠ .zero := by decide

theorem iterPower_valid : ∀ (k : ℕ) {a : Code}, valid a = true → valid (iterPower k a) = true
  | 0, _, ha => ha
  | k + 1, _, ha => iterPower_valid k (power_valid ha)

theorem iterPower_belowEps0 :
    ∀ (k : ℕ) {a : Code}, valid a = true → belowEps0 a = true → belowEps0 (iterPower k a) = true
  | 0, _, _, hb => hb
  | k + 1, _, ha, hb => iterPower_belowEps0 k (power_valid ha) (belowEps0_power ha hb)

theorem iterPower_lt_of_lt : ∀ (k : ℕ) {a b : Code},
    less a b = true → less (iterPower k a) (iterPower k b) = true
  | 0, _, _, h => h
  | k + 1, a, b, h => iterPower_lt_of_lt k (by rwa [less_power_power])

theorem iterPower_le_of_le (k : ℕ) {a b : Code} (h : le a b = true) :
    le (iterPower k a) (iterPower k b) = true := by
  rcases (le_iff a b).mp h with hlt | rfl
  · exact le_of_less (iterPower_lt_of_lt k hlt)
  · exact le_refl _

theorem lt_power_self {x : Code} (hx : valid x = true) (hbe : belowEps0 x = true) :
    less x (power x) = true := by
  cases x with
  | zero => simp [power, less]
  | eps i =>
    simp [belowEps0, less, less_zero_right] at hbe
  | node e n r =>
    rw [lt_power_iff hx (by simp)]
    exact head_lt_node hx

theorem oneCode_lt_power {x : Code} (hx : x ≠ .zero) :
    less oneCode (power x) = true := by
  rw [lt_power_iff oneCode_valid oneCode_ne_zero]
  exact zero_lt_of_ne_zero hx

theorem omegaCode_lt_power {x : Code} (hx : less oneCode x = true) :
    less omegaCode (power x) = true := by
  rw [omegaCode, less_power_power]
  exact hx

/-- Number of top-level Cantor-normal-form terms, used for `natAdd` termination. -/
def cnfLen : Code → ℕ
  | .zero => 0
  | .eps _ => 1
  | .node _ _ r => 1 + cnfLen r

theorem cnfLen_tail_lt {x : Code} (hx : x ≠ .zero) : cnfLen x.tail < cnfLen x := by
  cases x with
  | zero => exact (hx rfl).elim
  | eps i => simp [Code.tail, cnfLen]
  | node e n r => simp [Code.tail, cnfLen]

/-- Hessenberg natural sum on `EffectiveSelfIndexedEpsilon.Code`. -/
def natAdd (x y : Code) : Code :=
  if x = .zero then y
  else if y = .zero then x
  else if less x.head y.head then
    makeNode y.head y.coeff (natAdd x y.tail)
  else if less y.head x.head then
    makeNode x.head x.coeff (natAdd x.tail y)
  else
    makeNode x.head (x.coeff + y.coeff) (natAdd x.tail y.tail)
termination_by cnfLen x + cnfLen y
decreasing_by
  · have := cnfLen_tail_lt (x := y) ‹_›; omega
  · have := cnfLen_tail_lt (x := x) ‹_›; omega
  · have h1 := cnfLen_tail_lt (x := x) ‹_›; have h2 := cnfLen_tail_lt (x := y) ‹_›; omega

theorem natAdd_zero_left (y : Code) : natAdd .zero y = y := by
  rw [natAdd]; simp

theorem natAdd_zero_right (x : Code) : natAdd x .zero = x := by
  rw [natAdd]; by_cases hx : x = .zero <;> simp [hx]

theorem natAdd_ne_zero {x y : Code} (h : x ≠ .zero ∨ y ≠ .zero) : natAdd x y ≠ .zero := by
  rw [natAdd]
  by_cases hx : x = .zero
  · subst hx; simp [h.resolve_left (not_not.mpr rfl)]
  · by_cases hy : y = .zero
    · subst hy; simp [hx]
    · simp only [hx, hy, ↓reduceIte]
      split
      · exact makeNode_ne_zero _ _ _
      · split
        · exact makeNode_ne_zero _ _ _
        · exact makeNode_ne_zero _ _ _

/-- Joint validity and `< power e` preservation for `natAdd`. -/
theorem natAdd_valid_and_lt_power :
    ∀ n x y, cnfLen x + cnfLen y ≤ n →
    valid x = true → valid y = true →
    valid (natAdd x y) = true ∧
    (∀ e, less x (power e) = true → less y (power e) = true →
      less (natAdd x y) (power e) = true) := by
  intro n
  induction n with
  | zero =>
    intro x y hlen hx hy
    have hx0 : x = .zero := by cases x <;> simp [cnfLen] at hlen ⊢
    have hy0 : y = .zero := by cases y <;> simp [cnfLen] at hlen ⊢
    subst hx0; subst hy0
    exact ⟨by simp [natAdd_zero_left, valid], fun _ h _ => by simpa [natAdd_zero_left] using h⟩
  | succ n ih =>
    intro x y hlen hx hy
    by_cases hx0 : x = .zero
    · subst hx0
      exact ⟨by simpa [natAdd_zero_left] using hy,
        fun _ _ h => by simpa [natAdd_zero_left] using h⟩
    · by_cases hy0 : y = .zero
      · subst hy0
        exact ⟨by simpa [natAdd_zero_right] using hx,
          fun _ h _ => by simpa [natAdd_zero_right] using h⟩
      · have hxt := tail_valid hx
        have hyt := tail_valid hy
        have hxh := head_valid hx
        have hyh := head_valid hy
        have hxc := coeff_pos hx
        have hyc := coeff_pos hy
        have hxt_lt := tail_lt_power_head hx hx0
        have hyt_lt := tail_lt_power_head hy hy0
        rw [natAdd]
        simp only [hx0, hy0, ↓reduceIte]
        by_cases hlt1 : less x.head y.head = true
        · simp only [hlt1, ↓reduceIte]
          have hlen' : cnfLen x + cnfLen y.tail ≤ n := by
            have := cnfLen_tail_lt hy0; omega
          obtain ⟨hv, hpow⟩ := ih x y.tail hlen' hx hyt
          have hx_lt_py : less x (power y.head) = true := (lt_power_iff hx hx0 _).mpr hlt1
          have hr_lt : less (natAdd x y.tail) (power y.head) = true :=
            hpow y.head hx_lt_py hyt_lt
          have hmv := makeNode_valid hyh hv hyc hr_lt
          refine ⟨hmv, fun e hxe hye => ?_⟩
          rw [lt_power_iff hmv (makeNode_ne_zero _ _ _), makeNode_head]
          exact (lt_power_iff hy hy0 e).mp hye
        · simp only [hlt1, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt2 : less y.head x.head = true
          · simp only [hlt2, ↓reduceIte]
            have hlen' : cnfLen x.tail + cnfLen y ≤ n := by
              have := cnfLen_tail_lt hx0; omega
            obtain ⟨hv, hpow⟩ := ih x.tail y hlen' hxt hy
            have hy_lt_px : less y (power x.head) = true := (lt_power_iff hy hy0 _).mpr hlt2
            have hr_lt : less (natAdd x.tail y) (power x.head) = true :=
              hpow x.head hxt_lt hy_lt_px
            have hmv := makeNode_valid hxh hv hxc hr_lt
            refine ⟨hmv, fun e hxe hye => ?_⟩
            rw [lt_power_iff hmv (makeNode_ne_zero _ _ _), makeNode_head]
            exact (lt_power_iff hx hx0 e).mp hxe
          · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
            have heq : x.head = y.head := by
              rcases less_trichotomy x.head y.head hxh hyh with h | h | h
              · exact (hlt1 h).elim
              · exact h
              · exact (hlt2 h).elim
            have hlen' : cnfLen x.tail + cnfLen y.tail ≤ n := by
              have h1 := cnfLen_tail_lt hx0; have h2 := cnfLen_tail_lt hy0; omega
            obtain ⟨hv, hpow⟩ := ih x.tail y.tail hlen' hxt hyt
            have hr_lt : less (natAdd x.tail y.tail) (power x.head) = true :=
              hpow x.head hxt_lt (heq ▸ hyt_lt)
            have hmv := makeNode_valid hxh hv (Nat.add_pos_left hxc y.coeff) hr_lt
            refine ⟨hmv, fun e hxe hye => ?_⟩
            rw [lt_power_iff hmv (makeNode_ne_zero _ _ _), makeNode_head]
            exact (lt_power_iff hx hx0 e).mp hxe

theorem natAdd_valid {x y : Code} (hx : valid x = true) (hy : valid y = true) :
    valid (natAdd x y) = true :=
  (natAdd_valid_and_lt_power (cnfLen x + cnfLen y) x y le_rfl hx hy).1

theorem natAdd_lt_power {x y e : Code} (hx : valid x = true) (hy : valid y = true)
    (hxe : less x (power e) = true) (hye : less y (power e) = true) :
    less (natAdd x y) (power e) = true :=
  (natAdd_valid_and_lt_power (cnfLen x + cnfLen y) x y le_rfl hx hy).2 e hxe hye

theorem natAdd_belowEps0 {x y : Code} (hx : valid x = true) (hy : valid y = true)
    (hbx : belowEps0 x = true) (hby : belowEps0 y = true) :
    belowEps0 (natAdd x y) = true := by
  have heps : power (.eps .zero) = .eps .zero := rfl
  unfold belowEps0 at hbx hby ⊢
  rw [← heps] at hbx hby ⊢
  exact natAdd_lt_power hx hy hbx hby

theorem natAdd_comm_aux :
    ∀ n x y, cnfLen x + cnfLen y ≤ n →
    valid x = true → valid y = true → natAdd x y = natAdd y x := by
  intro n
  induction n with
  | zero =>
    intro x y hlen _ _
    have hx0 : x = .zero := by cases x <;> simp [cnfLen] at hlen ⊢
    have hy0 : y = .zero := by cases y <;> simp [cnfLen] at hlen ⊢
    subst hx0; subst hy0; rfl
  | succ n ih =>
    intro x y hlen hx hy
    by_cases hx0 : x = .zero
    · subst hx0; rw [natAdd_zero_left, natAdd_zero_right]
    · by_cases hy0 : y = .zero
      · subst hy0; rw [natAdd_zero_right, natAdd_zero_left]
      · conv_lhs => rw [natAdd]
        conv_rhs => rw [natAdd]
        simp only [hx0, hy0, ↓reduceIte]
        by_cases hlt1 : less x.head y.head = true
        · have hlt2 : less y.head x.head = false := less_asymm _ _ hlt1
          simp only [hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
          have hlen' : cnfLen x + cnfLen y.tail ≤ n := by
            have := cnfLen_tail_lt hy0; omega
          rw [ih x y.tail hlen' hx (tail_valid hy)]
        · by_cases hlt2 : less y.head x.head = true
          · simp only [hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
            have hlen' : cnfLen x.tail + cnfLen y ≤ n := by
              have := cnfLen_tail_lt hx0; omega
            rw [ih x.tail y hlen' (tail_valid hx) hy]
          · simp only [hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
            have heq : x.head = y.head := by
              rcases less_trichotomy x.head y.head (head_valid hx) (head_valid hy) with h | h | h
              · exact (hlt1 h).elim
              · exact h
              · exact (hlt2 h).elim
            have hlen' : cnfLen x.tail + cnfLen y.tail ≤ n := by
              have h1 := cnfLen_tail_lt hx0; have h2 := cnfLen_tail_lt hy0; omega
            rw [heq, Nat.add_comm, ih x.tail y.tail hlen' (tail_valid hx) (tail_valid hy)]

theorem natAdd_comm {x y : Code} (hx : valid x = true) (hy : valid y = true) :
    natAdd x y = natAdd y x :=
  natAdd_comm_aux (cnfLen x + cnfLen y) x y le_rfl hx hy

theorem lt_natAdd_right_aux :
    ∀ n x y, cnfLen x + cnfLen y ≤ n →
    valid x = true → valid y = true → y ≠ .zero →
    less x (natAdd x y) = true := by
  intro n
  induction n with
  | zero =>
    intro x y hlen _ _ hy0
    cases y <;> simp [cnfLen] at hlen hy0
  | succ n ih =>
    intro x y hlen hx hy hy0
    by_cases hx0 : x = .zero
    · subst hx0; rw [natAdd_zero_left]; exact zero_lt_of_ne_zero hy0
    · have hvn := natAdd_valid hx hy
      have hne := natAdd_ne_zero (x := x) (y := y) (Or.inl hx0)
      rw [less_iff_head_coeff_tail hx hvn hx0 hne]
      rw [natAdd]
      simp only [hx0, hy0, ↓reduceIte]
      by_cases hlt1 : less x.head y.head = true
      · simp only [hlt1, ↓reduceIte, makeNode_head]
        exact Or.inl trivial
      · simp only [hlt1, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt2 : less y.head x.head = true
        · simp only [hlt2, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
          refine Or.inr ⟨trivial, Or.inr ⟨trivial, ?_⟩⟩
          have hlen' : cnfLen x.tail + cnfLen y ≤ n := by
            have := cnfLen_tail_lt hx0; omega
          exact ih x.tail y hlen' (tail_valid hx) hy hy0
        · simp only [hlt2, Bool.false_eq_true, ↓reduceIte, makeNode_head, makeNode_coeff]
          refine Or.inr ⟨trivial, Or.inl ?_⟩
          have := coeff_pos hy; omega

theorem lt_natAdd_right {x y : Code} (hx : valid x = true) (hy : valid y = true) (hy0 : y ≠ .zero) :
    less x (natAdd x y) = true :=
  lt_natAdd_right_aux (cnfLen x + cnfLen y) x y le_rfl hx hy hy0

theorem lt_natAdd_left {x y : Code} (hx : valid x = true) (hy : valid y = true) (hx0 : x ≠ .zero) :
    less y (natAdd x y) = true := by
  rw [natAdd_comm hx hy]
  exact lt_natAdd_right hy hx hx0

theorem natAdd_lt_right_aux :
    ∀ n x y z, cnfLen x + cnfLen y + cnfLen z ≤ n →
    valid x = true → valid y = true → valid z = true →
    less y z = true → less (natAdd x y) (natAdd x z) = true := by
  intro n
  induction n with
  | zero =>
    intro x y z hlen _ _ _ hyz
    have hz0 : z = .zero := by cases z <;> simp [cnfLen] at hlen ⊢
    subst hz0; simp [less_zero_right] at hyz
  | succ n ih =>
    intro x y z hlen hx hy hz hyz
    by_cases hx0 : x = .zero
    · subst hx0; simpa [natAdd_zero_left] using hyz
    · by_cases hy0 : y = .zero
      · subst hy0
        rw [natAdd_zero_right]
        exact lt_natAdd_right hx hz (ne_zero_of_less hyz)
      · have hz0 : z ≠ .zero := ne_zero_of_less hyz
        have hxyv := natAdd_valid hx hy
        have hxzv := natAdd_valid hx hz
        have hxyne := natAdd_ne_zero (x := x) (y := y) (Or.inl hx0)
        have hxzne := natAdd_ne_zero (x := x) (y := z) (Or.inl hx0)
        have hcmp := (less_iff_head_coeff_tail hy hz hy0 hz0).mp hyz
        have hxy_def : natAdd x y =
            if less x.head y.head then makeNode y.head y.coeff (natAdd x y.tail)
            else if less y.head x.head then makeNode x.head x.coeff (natAdd x.tail y)
            else makeNode x.head (x.coeff + y.coeff) (natAdd x.tail y.tail) := by
          rw [natAdd]; simp only [hx0, hy0, ↓reduceIte]
        have hxz_def : natAdd x z =
            if less x.head z.head then makeNode z.head z.coeff (natAdd x z.tail)
            else if less z.head x.head then makeNode x.head x.coeff (natAdd x.tail z)
            else makeNode x.head (x.coeff + z.coeff) (natAdd x.tail z.tail) := by
          rw [natAdd]; simp only [hx0, hz0, ↓reduceIte]
        rw [less_iff_head_coeff_tail hxyv hxzv hxyne hxzne, hxy_def, hxz_def]
        by_cases hxy : less x.head y.head = true
        · have hxz : less x.head z.head = true := by
            rcases hcmp with h | ⟨heq, _⟩
            · exact less_trans _ _ _ hxy h
            · rwa [← heq]
          simp only [hxy, hxz, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
          rcases hcmp with h | ⟨heq, hrest⟩
          · exact Or.inl h
          · refine Or.inr ⟨heq, ?_⟩
            rcases hrest with hlt | ⟨hceq, htlt⟩
            · exact Or.inl hlt
            · refine Or.inr ⟨hceq, ?_⟩
              have hlen' : cnfLen x + cnfLen y.tail + cnfLen z.tail ≤ n := by
                have h1 := cnfLen_tail_lt hy0; have h2 := cnfLen_tail_lt hz0; omega
              exact ih x y.tail z.tail hlen' hx (tail_valid hy) (tail_valid hz) htlt
        · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
          by_cases hyx : less y.head x.head = true
          · simp only [hyx, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
            by_cases hxz : less x.head z.head = true
            · simp only [hxz, ↓reduceIte, makeNode_head]
              exact Or.inl trivial
            · simp only [hxz, Bool.false_eq_true, ↓reduceIte]
              by_cases hzx : less z.head x.head = true
              · simp only [hzx, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
                refine Or.inr ⟨trivial, Or.inr ⟨trivial, ?_⟩⟩
                have hlen' : cnfLen x.tail + cnfLen y + cnfLen z ≤ n := by
                  have := cnfLen_tail_lt hx0; omega
                exact ih x.tail y z hlen' (tail_valid hx) hy hz hyz
              · simp only [hzx, Bool.false_eq_true, ↓reduceIte, makeNode_head, makeNode_coeff]
                refine Or.inr ⟨trivial, Or.inl ?_⟩
                have := coeff_pos hz; omega
          · have hxyeq : x.head = y.head := by
              rcases less_trichotomy x.head y.head (head_valid hx) (head_valid hy) with h | h | h
              · exact (hxy h).elim
              · exact h
              · exact (hyx h).elim
            simp only [hyx, Bool.false_eq_true, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
            rcases hcmp with h | ⟨heq, hrest⟩
            · have hxz : less x.head z.head = true := hxyeq ▸ h
              simp only [hxz, ↓reduceIte, makeNode_head]
              exact Or.inl trivial
            · have hxzeq : x.head = z.head := hxyeq.trans heq
              have hxz : less x.head z.head = false := by rw [hxzeq]; exact less_irrefl _
              have hzx : less z.head x.head = false := by rw [hxzeq]; exact less_irrefl _
              simp only [hxz, hzx, Bool.false_eq_true, ↓reduceIte, makeNode_head, makeNode_coeff, makeNode_tail]
              refine Or.inr ⟨trivial, ?_⟩
              rcases hrest with hlt | ⟨hceq, htlt⟩
              · exact Or.inl (Nat.add_lt_add_left hlt _)
              · refine Or.inr ⟨by rw [hceq], ?_⟩
                have hlen' : cnfLen x.tail + cnfLen y.tail + cnfLen z.tail ≤ n := by
                  have h1 := cnfLen_tail_lt hx0; have h2 := cnfLen_tail_lt hy0
                  have h3 := cnfLen_tail_lt hz0; omega
                exact ih x.tail y.tail z.tail hlen' (tail_valid hx) (tail_valid hy) (tail_valid hz) htlt

theorem natAdd_lt_right {x y z : Code} (hx : valid x = true) (hy : valid y = true)
    (hz : valid z = true) (hyz : less y z = true) :
    less (natAdd x y) (natAdd x z) = true :=
  natAdd_lt_right_aux (cnfLen x + cnfLen y + cnfLen z) x y z le_rfl hx hy hz hyz

theorem natAdd_lt_left {x y z : Code} (hx : valid x = true) (hy : valid y = true)
    (hz : valid z = true) (hxy : less x y = true) :
    less (natAdd x z) (natAdd y z) = true := by
  rw [natAdd_comm hx hz, natAdd_comm hy hz]
  exact natAdd_lt_right hz hx hy hxy

theorem natAdd_le_right {x y z : Code} (hx : valid x = true) (hy : valid y = true)
    (hz : valid z = true) (hyz : le y z = true) :
    le (natAdd x y) (natAdd x z) = true := by
  rcases (le_iff y z).mp hyz with h | rfl
  · exact le_of_less (natAdd_lt_right hx hy hz h)
  · exact le_refl _

theorem natAdd_le_left {x y z : Code} (hx : valid x = true) (hy : valid y = true)
    (hz : valid z = true) (hxy : le x y = true) :
    le (natAdd x z) (natAdd y z) = true := by
  rw [natAdd_comm hx hz, natAdd_comm hy hz]
  exact natAdd_le_right hz hx hy hxy

theorem natAdd_le_both {a b c d : Code}
    (ha : valid a = true) (hb : valid b = true) (hc : valid c = true) (hd : valid d = true)
    (hac : le a c = true) (hbd : le b d = true) :
    le (natAdd a b) (natAdd c d) = true :=
  le_trans (natAdd_le_left ha hc hb hac) (natAdd_le_right hc hb hd hbd)

/-! ### 2. Tait-Style De Bruijn Peano Arithmetic Sequent Calculus -/

/-- First-order arithmetic terms with de Bruijn variables. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  deriving DecidableEq, Repr

/-- Standard numeral `S^n 0`. -/
def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Term evaluation under an environment `env : ℕ → ℕ`. -/
def evalT (env : ℕ → ℕ) : Term → ℕ
  | .var i => env i
  | .zero => 0
  | .succ t => evalT env t + 1
  | .add t₁ t₂ => evalT env t₁ + evalT env t₂
  | .mul t₁ t₂ => evalT env t₁ * evalT env t₂

/-- Parallel de Bruijn substitution on terms. -/
def substT (σ : ℕ → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (substT σ t)
  | .add t₁ t₂ => .add (substT σ t₁) (substT σ t₂)
  | .mul t₁ t₂ => .mul (substT σ t₁) (substT σ t₂)

def shiftSub : ℕ → Term := fun i => .var (i + 1)

def liftSub (σ : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | i + 1 => substT shiftSub (σ i)

def sub0 (t : Term) : ℕ → Term
  | 0 => t
  | i + 1 => .var i

def succ0Sub : ℕ → Term
  | 0 => .succ (.var 0)
  | i + 1 => .var (i + 1)

def swap01Sub : ℕ → Term
  | 0 => .var 1
  | 1 => .var 0
  | i + 2 => .var (i + 2)

theorem substT_ext {σ τ : ℕ → Term} (h : ∀ i, σ i = τ i) : ∀ t, substT σ t = substT τ t
  | .var i => h i
  | .zero => rfl
  | .succ t => congrArg Term.succ (substT_ext h t)
  | .add t₁ t₂ => congrArg₂ Term.add (substT_ext h t₁) (substT_ext h t₂)
  | .mul t₁ t₂ => congrArg₂ Term.mul (substT_ext h t₁) (substT_ext h t₂)

theorem substT_id : ∀ t : Term, substT Term.var t = t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (substT_id t)
  | .add t₁ t₂ => congrArg₂ Term.add (substT_id t₁) (substT_id t₂)
  | .mul t₁ t₂ => congrArg₂ Term.mul (substT_id t₁) (substT_id t₂)

theorem substT_comp (σ τ : ℕ → Term) :
    ∀ t : Term, substT σ (substT τ t) = substT (fun i => substT σ (τ i)) t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (substT_comp σ τ t)
  | .add t₁ t₂ => congrArg₂ Term.add (substT_comp σ τ t₁) (substT_comp σ τ t₂)
  | .mul t₁ t₂ => congrArg₂ Term.mul (substT_comp σ τ t₁) (substT_comp σ τ t₂)

theorem substT_numeral (σ : ℕ → Term) : ∀ n : ℕ, substT σ (numeral n) = numeral n
  | 0 => rfl
  | n + 1 => congrArg Term.succ (substT_numeral σ n)

theorem evalT_substT (env : ℕ → ℕ) (σ : ℕ → Term) :
    ∀ t : Term, evalT env (substT σ t) = evalT (fun i => evalT env (σ i)) t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg (· + 1) (evalT_substT env σ t)
  | .add t₁ t₂ => congrArg₂ (· + ·) (evalT_substT env σ t₁) (evalT_substT env σ t₂)
  | .mul t₁ t₂ => congrArg₂ (· * ·) (evalT_substT env σ t₁) (evalT_substT env σ t₂)

/-- First-order arithmetic formulas in negation normal form (de Bruijn bound variables). -/
inductive Form : Type
  | eq : Term → Term → Form
  | neq : Term → Term → Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | all : Form → Form
  | ex : Form → Form
  deriving DecidableEq, Repr

/-- Syntactic negation (involution on NNF formulas). -/
def neg : Form → Form
  | .eq t₁ t₂ => .neq t₁ t₂
  | .neq t₁ t₂ => .eq t₁ t₂
  | .and A B => .or (neg A) (neg B)
  | .or A B => .and (neg A) (neg B)
  | .all A => .ex (neg A)
  | .ex A => .all (neg A)

theorem neg_neg : ∀ A : Form, neg (neg A) = A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => congrArg₂ Form.and (neg_neg A) (neg_neg B)
  | .or A B => congrArg₂ Form.or (neg_neg A) (neg_neg B)
  | .all A => congrArg Form.all (neg_neg A)
  | .ex A => congrArg Form.ex (neg_neg A)

/-- Formula logical complexity rank (`0` on literals). -/
def rank : Form → ℕ
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .and A B => max (rank A) (rank B) + 1
  | .or A B => max (rank A) (rank B) + 1
  | .all A => rank A + 1
  | .ex A => rank A + 1

theorem rank_neg : ∀ A : Form, rank (neg A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .or A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .all A => by simp [neg, rank, rank_neg A]
  | .ex A => by simp [neg, rank, rank_neg A]

/-- Parallel de Bruijn substitution on formulas. -/
def substF (σ : ℕ → Term) : Form → Form
  | .eq t₁ t₂ => .eq (substT σ t₁) (substT σ t₂)
  | .neq t₁ t₂ => .neq (substT σ t₁) (substT σ t₂)
  | .and A B => .and (substF σ A) (substF σ B)
  | .or A B => .or (substF σ A) (substF σ B)
  | .all A => .all (substF (liftSub σ) A)
  | .ex A => .ex (substF (liftSub σ) A)

abbrev liftF (A : Form) : Form := substF shiftSub A
abbrev subst0 (t : Term) (A : Form) : Form := substF (sub0 t) A
abbrev liftSeq (Γ : List Form) : List Form := Γ.map liftF

theorem liftSub_ext {σ τ : ℕ → Term} (h : ∀ i, σ i = τ i) : ∀ i, liftSub σ i = liftSub τ i
  | 0 => rfl
  | i + 1 => congrArg (substT shiftSub) (h i)

theorem substF_ext {σ τ : ℕ → Term} (h : ∀ i, σ i = τ i) : ∀ A, substF σ A = substF τ A
  | .eq t₁ t₂ => congrArg₂ Form.eq (substT_ext h t₁) (substT_ext h t₂)
  | .neq t₁ t₂ => congrArg₂ Form.neq (substT_ext h t₁) (substT_ext h t₂)
  | .and A B => congrArg₂ Form.and (substF_ext h A) (substF_ext h B)
  | .or A B => congrArg₂ Form.or (substF_ext h A) (substF_ext h B)
  | .all A => congrArg Form.all (substF_ext (liftSub_ext h) A)
  | .ex A => congrArg Form.ex (substF_ext (liftSub_ext h) A)

theorem liftSub_id : ∀ i, liftSub Term.var i = Term.var i
  | 0 => rfl
  | _ + 1 => rfl

theorem substF_id : ∀ A : Form, substF Term.var A = A
  | .eq t₁ t₂ => congrArg₂ Form.eq (substT_id t₁) (substT_id t₂)
  | .neq t₁ t₂ => congrArg₂ Form.neq (substT_id t₁) (substT_id t₂)
  | .and A B => congrArg₂ Form.and (substF_id A) (substF_id B)
  | .or A B => congrArg₂ Form.or (substF_id A) (substF_id B)
  | .all A => congrArg Form.all ((substF_ext liftSub_id A).trans (substF_id A))
  | .ex A => congrArg Form.ex ((substF_ext liftSub_id A).trans (substF_id A))

theorem liftSub_comp (σ τ : ℕ → Term) :
    ∀ i, substT (liftSub σ) (liftSub τ i) = liftSub (fun j => substT σ (τ j)) i
  | 0 => rfl
  | i + 1 => by
    simp only [liftSub, substT_comp]
    apply substT_ext
    intro j
    rfl

theorem substF_comp (σ τ : ℕ → Term) :
    ∀ A : Form, substF σ (substF τ A) = substF (fun i => substT σ (τ i)) A
  | .eq t₁ t₂ => congrArg₂ Form.eq (substT_comp σ τ t₁) (substT_comp σ τ t₂)
  | .neq t₁ t₂ => congrArg₂ Form.neq (substT_comp σ τ t₁) (substT_comp σ τ t₂)
  | .and A B => congrArg₂ Form.and (substF_comp σ τ A) (substF_comp σ τ B)
  | .or A B => congrArg₂ Form.or (substF_comp σ τ A) (substF_comp σ τ B)
  | .all A => congrArg Form.all ((substF_comp (liftSub σ) (liftSub τ) A).trans
      (substF_ext (liftSub_comp σ τ) A))
  | .ex A => congrArg Form.ex ((substF_comp (liftSub σ) (liftSub τ) A).trans
      (substF_ext (liftSub_comp σ τ) A))

theorem rank_substF (σ : ℕ → Term) : ∀ A : Form, rank (substF σ A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [substF, rank, rank_substF σ A, rank_substF σ B]
  | .or A B => by simp [substF, rank, rank_substF σ A, rank_substF σ B]
  | .all A => by simp [substF, rank, rank_substF (liftSub σ) A]
  | .ex A => by simp [substF, rank, rank_substF (liftSub σ) A]

theorem substF_neg (σ : ℕ → Term) : ∀ A : Form, substF σ (neg A) = neg (substF σ A)
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [substF, neg, substF_neg σ A, substF_neg σ B]
  | .or A B => by simp [substF, neg, substF_neg σ A, substF_neg σ B]
  | .all A => by simp [substF, neg, substF_neg (liftSub σ) A]
  | .ex A => by simp [substF, neg, substF_neg (liftSub σ) A]

theorem substF_lift_comm (σ : ℕ → Term) (A : Form) :
    substF (liftSub σ) (liftF A) = liftF (substF σ A) := by
  simp only [liftF, substF_comp]
  apply substF_ext
  intro i; rfl

theorem substF_sub0_comm (σ : ℕ → Term) (t : Term) (A : Form) :
    substF σ (subst0 t A) = subst0 (substT σ t) (substF (liftSub σ) A) := by
  simp only [subst0, substF_comp]
  apply substF_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [sub0, liftSub, substT_comp]
    exact (substT_id (σ i)).symm

theorem substF_succ0_comm (σ : ℕ → Term) (A : Form) :
    substF (liftSub σ) (substF succ0Sub A) = substF succ0Sub (substF (liftSub σ) A) := by
  simp only [substF_comp]
  apply substF_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [succ0Sub, liftSub, substT, substT_comp]
    apply substT_ext
    intro j; rfl

theorem subst0_numeral_succ0 (k : ℕ) (D : Form) :
    subst0 (numeral k) (substF succ0Sub D) = subst0 (numeral (k + 1)) D := by
  simp only [subst0, substF_comp]
  apply substF_ext
  intro i
  cases i with
  | zero => rfl
  | succ i => rfl

theorem subst0_lift_cancel (t : Term) (A : Form) :
    subst0 t (liftF A) = A := by
  simp only [subst0, liftF, substF_comp]
  exact (substF_ext (fun _ => rfl) A).trans (substF_id A)

theorem substF_swap01_lift_lift (A : Form) :
    substF swap01Sub (liftF (liftF A)) = liftF (liftF A) := by
  simp only [liftF, substF_comp]
  apply substF_ext
  intro i; rfl

theorem substF_swap01_lift_eq (A : Form) :
    substF swap01Sub (substF (liftSub shiftSub) A) = liftF A := by
  simp only [liftF, substF_comp]
  apply substF_ext
  intro i
  cases i <;> rfl

theorem substF_swap01_liftF_eq (A : Form) :
    substF swap01Sub (liftF A) = substF (liftSub shiftSub) A := by
  simp only [liftF, substF_comp]
  apply substF_ext
  intro i
  cases i <;> rfl

/-- Truth of an atomic literal under an environment `env : ℕ → ℕ` (`False` on compound formulas). -/
def holdsLit (env : ℕ → ℕ) : Form → Prop
  | .eq t₁ t₂ => evalT env t₁ = evalT env t₂
  | .neq t₁ t₂ => evalT env t₁ ≠ evalT env t₂
  | _ => False

theorem holdsLit_substF (env : ℕ → ℕ) (σ : ℕ → Term) :
    ∀ A : Form, holdsLit env (substF σ A) ↔ holdsLit (fun i => evalT env (σ i)) A
  | .eq t₁ t₂ => by simp [holdsLit, substF, evalT_substT]
  | .neq t₁ t₂ => by simp [holdsLit, substF, evalT_substT]
  | .and _ _ => Iff.rfl
  | .or _ _ => Iff.rfl
  | .all _ => Iff.rfl
  | .ex _ => Iff.rfl

theorem holdsLit_of_rank_zero_not_neg {env : ℕ → ℕ} {A : Form} (hr : rank A = 0)
    (h : holdsLit env A) : ¬ holdsLit env (neg A) := by
  cases A with
  | eq t₁ t₂ => simp [holdsLit, neg] at h ⊢; exact h
  | neq t₁ t₂ => simp [holdsLit, neg] at h ⊢; exact h
  | and _ _ => simp [rank] at hr
  | or _ _ => simp [rank] at hr
  | all _ => simp [rank] at hr
  | ex _ => simp [rank] at hr

theorem holdsLit_rank_zero_em (env : ℕ → ℕ) {A : Form} (hr : rank A = 0) :
    holdsLit env A ∨ holdsLit env (neg A) := by
  cases A with
  | eq t₁ t₂ => simp [holdsLit, neg]; exact eq_or_ne _ _
  | neq t₁ t₂ => simp [holdsLit, neg]; exact (eq_or_ne _ _).symm
  | and _ _ => simp [rank] at hr
  | or _ _ => simp [rank] at hr
  | all _ => simp [rank] at hr
  | ex _ => simp [rank] at hr

/-- Tait-style one-sided sequent calculus for Peano Arithmetic.
    - `ax` admits every universally valid atomic sequent (including all Robinson `Q`
      axioms, equality congruence, true closed literals, and atomic `L, ¬L`).
    - `ind D n` is closed-instance induction on `D` at `numeral n`. -/
inductive Deriv : List Form → Type
  | ax {Γ : List Form} (h : ∀ env : ℕ → ℕ, ∃ A ∈ Γ, holdsLit env A) : Deriv Γ
  | andR {Γ : List Form} {A B : Form} (h : .and A B ∈ Γ)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (B :: Γ)) : Deriv Γ
  | orR1 {Γ : List Form} {A B : Form} (h : .or A B ∈ Γ)
      (d : Deriv (A :: Γ)) : Deriv Γ
  | orR2 {Γ : List Form} {A B : Form} (h : .or A B ∈ Γ)
      (d : Deriv (B :: Γ)) : Deriv Γ
  | exR {Γ : List Form} {A : Form} (h : .ex A ∈ Γ) (t : Term)
      (d : Deriv (subst0 t A :: Γ)) : Deriv Γ
  | allR {Γ : List Form} {A : Form} (h : .all A ∈ Γ)
      (d : Deriv (A :: liftSeq Γ)) : Deriv Γ
  | ind {Γ : List Form} (D : Form) (n : ℕ) (h : subst0 (numeral n) D ∈ Γ)
      (d₀ : Deriv (subst0 (numeral 0) D :: Γ))
      (d₁ : Deriv (substF succ0Sub D :: neg D :: liftSeq Γ)) : Deriv Γ
  | cut {Γ : List Form} (A : Form)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ)) : Deriv Γ

/-- Maximum cut/induction complexity bound (`rank + 1`) occurring in `d`. -/
def cutRank : ∀ {Γ : List Form}, Deriv Γ → ℕ
  | _, .ax _ => 0
  | _, .andR _ d₁ d₂ => max (cutRank d₁) (cutRank d₂)
  | _, .orR1 _ d => cutRank d
  | _, .orR2 _ d => cutRank d
  | _, .exR _ _ d => cutRank d
  | _, .allR _ d => cutRank d
  | _, .ind D _ _ d₀ d₁ => max (max (cutRank d₀) (cutRank d₁)) (rank D + 1)
  | _, .cut A d₁ d₂ => max (max (cutRank d₁) (cutRank d₂)) (rank A + 1)

/-- Natural-sum ordinal height `o d` in `EffectiveSelfIndexedEpsilon.Code` below `ε₀`. -/
def o : ∀ {Γ : List Form}, Deriv Γ → Code
  | _, .ax _ => oneCode
  | _, .andR _ d₁ d₂ => natAdd (natAdd (o d₁) (o d₂)) oneCode
  | _, .orR1 _ d => natAdd (o d) oneCode
  | _, .orR2 _ d => natAdd (o d) oneCode
  | _, .exR _ _ d => natAdd (o d) oneCode
  | _, .allR _ d => natAdd (o d) oneCode
  | _, .ind _ _ _ d₀ d₁ => natAdd (natAdd (o d₀) (o d₁)) omegaCode
  | _, .cut _ d₁ d₂ => natAdd (natAdd (o d₁) (o d₂)) oneCode

/-- Gentzen ordinal `paOrd d = ω_{cutRank d}(o d)` strictly below `ε₀`. -/
def paOrd {Γ : List Form} (d : Deriv Γ) : Code :=
  iterPower (cutRank d) (o d)

theorem o_valid : ∀ {Γ : List Form} (d : Deriv Γ), valid (o d) = true
  | _, .ax _ => oneCode_valid
  | _, .andR _ d₁ d₂ => natAdd_valid (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
  | _, .orR1 _ d => natAdd_valid (o_valid d) oneCode_valid
  | _, .orR2 _ d => natAdd_valid (o_valid d) oneCode_valid
  | _, .exR _ _ d => natAdd_valid (o_valid d) oneCode_valid
  | _, .allR _ d => natAdd_valid (o_valid d) oneCode_valid
  | _, .ind _ _ _ d₀ d₁ => natAdd_valid (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
  | _, .cut _ d₁ d₂ => natAdd_valid (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid

theorem o_belowEps0 : ∀ {Γ : List Form} (d : Deriv Γ), belowEps0 (o d) = true
  | _, .ax _ => belowEps0_oneCode
  | _, .andR _ d₁ d₂ =>
    natAdd_belowEps0 (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_belowEps0 (o_valid d₁) (o_valid d₂) (o_belowEps0 d₁) (o_belowEps0 d₂))
      belowEps0_oneCode
  | _, .orR1 _ d => natAdd_belowEps0 (o_valid d) oneCode_valid (o_belowEps0 d) belowEps0_oneCode
  | _, .orR2 _ d => natAdd_belowEps0 (o_valid d) oneCode_valid (o_belowEps0 d) belowEps0_oneCode
  | _, .exR _ _ d => natAdd_belowEps0 (o_valid d) oneCode_valid (o_belowEps0 d) belowEps0_oneCode
  | _, .allR _ d => natAdd_belowEps0 (o_valid d) oneCode_valid (o_belowEps0 d) belowEps0_oneCode
  | _, .ind _ _ _ d₀ d₁ =>
    natAdd_belowEps0 (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
      (natAdd_belowEps0 (o_valid d₀) (o_valid d₁) (o_belowEps0 d₀) (o_belowEps0 d₁))
      omegaCode_belowEps0
  | _, .cut _ d₁ d₂ =>
    natAdd_belowEps0 (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_belowEps0 (o_valid d₁) (o_valid d₂) (o_belowEps0 d₁) (o_belowEps0 d₂))
      belowEps0_oneCode

theorem o_ne_zero : ∀ {Γ : List Form} (d : Deriv Γ), o d ≠ .zero
  | _, .ax _ => oneCode_ne_zero
  | _, .andR _ _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)
  | _, .orR1 _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)
  | _, .orR2 _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)
  | _, .exR _ _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)
  | _, .allR _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)
  | _, .ind _ _ _ _ _ => natAdd_ne_zero (Or.inr omegaCode_ne_zero)
  | _, .cut _ _ _ => natAdd_ne_zero (Or.inr oneCode_ne_zero)

theorem paOrd_valid {Γ : List Form} (d : Deriv Γ) : valid (paOrd d) = true :=
  iterPower_valid _ (o_valid d)

theorem paOrd_belowEps0 {Γ : List Form} (d : Deriv Γ) : belowEps0 (paOrd d) = true :=
  iterPower_belowEps0 _ (o_valid d) (o_belowEps0 d)

theorem no_zero_rank_proof_of_bot : ∀ d : Deriv [], 0 < cutRank d
  | .ax h => by obtain ⟨_, hm, _⟩ := h (fun _ => 0); cases hm
  | .andR h _ _ => by cases h
  | .orR1 h _ => by cases h
  | .orR2 h _ => by cases h
  | .exR h _ _ => by cases h
  | .allR h _ => by cases h
  | .ind _ _ h _ _ => by cases h
  | .cut A d₁ d₂ => by simp [cutRank]

/-- Admissible weakening / contraction / exchange. -/
def weak : ∀ {Γ Δ : List Form}, (∀ A ∈ Γ, A ∈ Δ) → Deriv Γ → Deriv Δ
  | _, _, hsub, .ax h => .ax (fun env => let ⟨A, hm, ht⟩ := h env; ⟨A, hsub A hm, ht⟩)
  | _, _, hsub, .andR h d₁ d₂ =>
    .andR (hsub _ h)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d₁)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d₂)
  | _, _, hsub, .orR1 h d =>
    .orR1 (hsub _ h)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d)
  | _, _, hsub, .orR2 h d =>
    .orR2 (hsub _ h)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d)
  | _, _, hsub, .exR h t d =>
    .exR (hsub _ h) t
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d)
  | _, _, hsub, .allR h d =>
    .allR (hsub _ h)
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self
        · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, hsub Y hY, rfl⟩)) d)
  | _, _, hsub, .ind D n h d₀ d₁ =>
    .ind D n (hsub _ h)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d₀)
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, hsub Y hY, rfl⟩))) d₁)
  | _, _, hsub, .cut A d₁ d₂ =>
    .cut A
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d₁)
      (weak (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub X hX)) d₂)

theorem o_weak : ∀ {Γ Δ : List Form} (hsub : ∀ A ∈ Γ, A ∈ Δ) (d : Deriv Γ),
    o (weak hsub d) = o d
  | _, _, _, .ax _ => rfl
  | _, _, _, .andR _ d₁ d₂ => by simp [weak, o, o_weak _ d₁, o_weak _ d₂]
  | _, _, _, .orR1 _ d => by simp [weak, o, o_weak _ d]
  | _, _, _, .orR2 _ d => by simp [weak, o, o_weak _ d]
  | _, _, _, .exR _ _ d => by simp [weak, o, o_weak _ d]
  | _, _, _, .allR _ d => by simp [weak, o, o_weak _ d]
  | _, _, _, .ind _ _ _ d₀ d₁ => by simp [weak, o, o_weak _ d₀, o_weak _ d₁]
  | _, _, _, .cut _ d₁ d₂ => by simp [weak, o, o_weak _ d₁, o_weak _ d₂]

theorem cutRank_weak : ∀ {Γ Δ : List Form} (hsub : ∀ A ∈ Γ, A ∈ Δ) (d : Deriv Γ),
    cutRank (weak hsub d) = cutRank d
  | _, _, _, .ax _ => rfl
  | _, _, _, .andR _ d₁ d₂ => by simp [weak, cutRank, cutRank_weak _ d₁, cutRank_weak _ d₂]
  | _, _, _, .orR1 _ d => by simp [weak, cutRank, cutRank_weak _ d]
  | _, _, _, .orR2 _ d => by simp [weak, cutRank, cutRank_weak _ d]
  | _, _, _, .exR _ _ d => by simp [weak, cutRank, cutRank_weak _ d]
  | _, _, _, .allR _ d => by simp [weak, cutRank, cutRank_weak _ d]
  | _, _, _, .ind _ _ _ d₀ d₁ => by simp [weak, cutRank, cutRank_weak _ d₀, cutRank_weak _ d₁]
  | _, _, _, .cut _ d₁ d₂ => by simp [weak, cutRank, cutRank_weak _ d₁, cutRank_weak _ d₂]

/-- Admissible parallel de Bruijn substitution on derivations. -/
def substD (σ : ℕ → Term) : ∀ {Γ : List Form}, Deriv Γ → Deriv (Γ.map (substF σ))
  | _, .ax h => .ax (fun env =>
      let ⟨A, hm, ht⟩ := h (fun i => evalT env (σ i))
      ⟨substF σ A, List.mem_map.mpr ⟨A, hm, rfl⟩, (holdsLit_substF env σ A).mpr ht⟩)
  | _, .andR h d₁ d₂ =>
    .andR (List.mem_map.mpr ⟨_, h, rfl⟩) (substD σ d₁) (substD σ d₂)
  | _, .orR1 h d =>
    .orR1 (List.mem_map.mpr ⟨_, h, rfl⟩) (substD σ d)
  | _, .orR2 h d =>
    .orR2 (List.mem_map.mpr ⟨_, h, rfl⟩) (substD σ d)
  | _, .exR h t d =>
    .exR (List.mem_map.mpr ⟨_, h, rfl⟩) (substT σ t)
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [substF_sub0_comm]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hX) (substD σ d))
  | _, .allR h d =>
    .allR (List.mem_map.mpr ⟨_, h, rfl⟩)
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self
        · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
          rw [substF_lift_comm]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨substF σ Z, List.mem_map.mpr ⟨Z, hZ, rfl⟩, rfl⟩))
        (substD (liftSub σ) d))
  | Γ, .ind D n h d₀ d₁ =>
    have hmem : subst0 (numeral n) (substF (liftSub σ) D) ∈ Γ.map (substF σ) := by
      have h1 : substF σ (subst0 (numeral n) D) ∈ Γ.map (substF σ) :=
        List.mem_map.mpr ⟨subst0 (numeral n) D, h, rfl⟩
      rwa [substF_sub0_comm, substT_numeral] at h1
    .ind (substF (liftSub σ) D) n hmem
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [substF_sub0_comm, substT_numeral]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hX) (substD σ d₀))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [substF_succ0_comm]; exact List.mem_cons_self
        · rcases List.mem_cons.mp hX with rfl | hX
          · rw [substF_neg]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
            rw [substF_lift_comm]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨substF σ Z, List.mem_map.mpr ⟨Z, hZ, rfl⟩, rfl⟩)))
        (substD (liftSub σ) d₁))
  | _, .cut A d₁ d₂ =>
    .cut (substF σ A) (substD σ d₁)
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [substF_neg]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hX) (substD σ d₂))

theorem o_substD : ∀ {Γ : List Form} (σ : ℕ → Term) (d : Deriv Γ),
    o (substD σ d) = o d
  | _, _, .ax _ => rfl
  | _, σ, .andR _ d₁ d₂ => by
    simp only [substD, o]
    exact congrArg (fun x => natAdd x oneCode) (congrArg₂ natAdd (o_substD σ d₁) (o_substD σ d₂))
  | _, σ, .orR1 _ d => by
    simp only [substD, o]; exact congrArg (fun x => natAdd x oneCode) (o_substD σ d)
  | _, σ, .orR2 _ d => by
    simp only [substD, o]; exact congrArg (fun x => natAdd x oneCode) (o_substD σ d)
  | _, σ, .exR _ _ d => by
    simp only [substD, o, o_weak]; exact congrArg (fun x => natAdd x oneCode) (o_substD σ d)
  | _, σ, .allR _ d => by
    simp only [substD, o, o_weak]; exact congrArg (fun x => natAdd x oneCode) (o_substD (liftSub σ) d)
  | _, σ, .ind _ _ _ d₀ d₁ => by
    simp only [substD, o, o_weak]
    exact congrArg (fun x => natAdd x omegaCode) (congrArg₂ natAdd (o_substD σ d₀) (o_substD (liftSub σ) d₁))
  | _, σ, .cut _ d₁ d₂ => by
    simp only [substD, o, o_weak]
    exact congrArg (fun x => natAdd x oneCode) (congrArg₂ natAdd (o_substD σ d₁) (o_substD σ d₂))

theorem cutRank_substD : ∀ {Γ : List Form} (σ : ℕ → Term) (d : Deriv Γ),
    cutRank (substD σ d) = cutRank d
  | _, _, .ax _ => rfl
  | _, σ, .andR _ d₁ d₂ => by
    simp only [substD, cutRank]; exact congrArg₂ max (cutRank_substD σ d₁) (cutRank_substD σ d₂)
  | _, σ, .orR1 _ d => by simp only [substD, cutRank]; exact cutRank_substD σ d
  | _, σ, .orR2 _ d => by simp only [substD, cutRank]; exact cutRank_substD σ d
  | _, σ, .exR _ _ d => by simp only [substD, cutRank, cutRank_weak]; exact cutRank_substD σ d
  | _, σ, .allR _ d => by
    simp only [substD, cutRank, cutRank_weak]; exact cutRank_substD (liftSub σ) d
  | _, σ, .ind _ _ _ d₀ d₁ => by
    simp only [substD, cutRank, cutRank_weak, rank_substF]
    exact congrArg (fun x => max x _) (congrArg₂ max (cutRank_substD σ d₀) (cutRank_substD (liftSub σ) d₁))
  | _, σ, .cut _ d₁ d₂ => by
    simp only [substD, cutRank, cutRank_weak, rank_substF]
    exact congrArg (fun x => max x _) (congrArg₂ max (cutRank_substD σ d₁) (cutRank_substD σ d₂))

/-! ## Section 3: Inversion Lemmas and Cut Reduction -/

/-- Remove all occurrences of formula `P` from sequent `Γ`. -/
def rem (P : Form) (Γ : List Form) : List Form :=
  Γ.filter (fun X => decide (X ≠ P))

theorem mem_rem {P X : Form} {Γ : List Form} :
    X ∈ rem P Γ ↔ X ∈ Γ ∧ X ≠ P := by
  simp [rem]

theorem liftF_inj {X Y : Form} (h : liftF X = liftF Y) : X = Y := by
  rw [← subst0_lift_cancel (.var 0) X, ← subst0_lift_cancel (.var 0) Y, h]

theorem holdsLit_neg_contradiction (env : ℕ → ℕ) (A : Form)
    (h1 : holdsLit env A) (h2 : holdsLit env (neg A)) : False := by
  cases A <;> simp [holdsLit, neg] at h1 h2
  · exact h2 h1
  · exact h1 h2

theorem oneCode_le_of_ne_zero {x : Code} (hx : valid x = true) (hx0 : x ≠ .zero) :
    le oneCode x = true := by
  rw [le_iff oneCode x]
  by_cases heq : oneCode = x
  · exact Or.inr heq
  · refine Or.inl ?_
    rw [less_iff_head_coeff_tail oneCode_valid hx (by decide) hx0]
    have hxh : x.head = .zero ∨ less .zero x.head = true := by
      by_cases h0 : x.head = .zero
      · exact Or.inl h0
      · exact Or.inr (zero_lt_of_ne_zero h0)
    rcases hxh with h0 | hpos
    · refine Or.inr ⟨by rw [h0]; rfl, ?_⟩
      have hc : 0 < x.coeff := coeff_pos hx
      by_cases hc1 : 1 < x.coeff
      · exact Or.inl (by simpa [oneCode, Code.coeff] using hc1)
      · have hceq : x.coeff = 1 := by omega
        have hxt_lt : less x.tail (power x.head) = true := tail_lt_power_head hx hx0
        rw [h0] at hxt_lt
        have hxt0 : x.tail = .zero := by
          cases ht : x.tail with
          | zero => rfl
          | eps i =>
            have h1 : power .zero = oneCode := rfl
            rw [h1, ht] at hxt_lt
            have := less_iff_head_coeff_tail (by rw [← ht]; exact tail_valid hx) oneCode_valid
              (by simp) (by decide) |>.mp hxt_lt
            simp [Code.head, oneCode, less_zero_right] at this
          | node e n r =>
            have h1 : power .zero = oneCode := rfl
            rw [h1, ht] at hxt_lt
            have := less_iff_head_coeff_tail (by rw [← ht]; exact tail_valid hx) oneCode_valid
              (by simp) (by decide) |>.mp hxt_lt
            have htv : valid (.node e n r) = true := ht ▸ tail_valid hx
            have hnc : 0 < n := by simpa [Code.coeff] using coeff_pos htv
            simp [Code.head, Code.coeff, Code.tail, oneCode, less_zero_right] at this
            omega
        exfalso; apply heq
        cases x with
        | zero => exact (hx0 rfl).elim
        | eps i => simp [Code.head] at h0
        | node e n r =>
          simp [Code.head] at h0
          simp [Code.coeff] at hceq
          simp [Code.tail] at hxt0
          subst h0; subst hceq; subst hxt0; rfl
    · exact Or.inl (by simpa [oneCode, Code.head] using hpos)

theorem oneCode_lt_power_of_o_lt {Γ : List Form} {d : Deriv Γ} {γ : Code}
    (_hγ : valid γ = true) (h : less (o d) (power γ) = true) :
    less oneCode (power γ) = true :=
  less_of_le_of_lt (oneCode_le_of_ne_zero (o_valid d) (o_ne_zero d)) h

/-- Left conjunction inversion: removes `A ∧ B` and adds `A`, preserving `cutRank` and `o`. -/
def invertAndL (A B : Form) :
    ∀ {Γ : List Form} (d : Deriv Γ), cutRank d ≤ rank (.and A B) →
    Deriv (A :: rem (.and A B) Γ)
  | Γ, .ax h, _ =>
    .ax (fun env =>
      let ⟨X, hX, ht⟩ := h env
      ⟨X, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX, fun heq => by subst heq; simp [holdsLit] at ht⟩), ht⟩)
  | Γ, .andR (A := A') (B := B') h d₁ d₂, hr =>
    if heq : A' = A ∧ B' = B then
      have hr₁ : cutRank d₁ ≤ rank (.and A B) := by
        simp only [cutRank] at hr; omega
      weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self
        · obtain ⟨hX', hne⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · rw [heq.1]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne⟩))
        (invertAndL A B d₁ hr₁)
    else
      have hne : Form.and A' B' ≠ Form.and A B := fun h' => by
        injection h' with h1 h2; exact heq ⟨h1, h2⟩
      have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
      have hr₂ : cutRank d₂ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
      .andR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (invertAndL A B d₁ hr₁))
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (invertAndL A B d₂ hr₂))
  | Γ, .orR1 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .orR1 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₁ hr₁))
  | Γ, .orR2 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .orR2 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₁ hr₁))
  | Γ, .exR h t d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .exR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩)) t
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₁ hr₁))
  | Γ, .allR h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr
    .allR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A, List.mem_cons_self, rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ .and A B := fun hYeq => by
              subst hYeq; exact hne' rfl
            exact List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨Y, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (invertAndL (liftF A) (liftF B) d₁ hr₁))
  | Γ, .ind D n h d₀ d₁, hr =>
    have hne : subst0 (numeral n) D ≠ .and A B := fun heq => by
      have h1 : rank (subst0 (numeral n) D) = rank (.and A B) := congrArg rank heq
      simp only [subst0, rank_substF] at h1
      simp only [cutRank] at hr; omega
    have hr₀ : cutRank d₀ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    have hr₁ : cutRank d₁ ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega
    .ind D n (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₀ hr₀))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A, List.mem_cons_self, rfl⟩))
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hX'' with rfl | hX'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'''
              have hYne : Y ≠ .and A B := fun hYeq => by subst hYeq; exact hne' rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Y, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)))
        (invertAndL (liftF A) (liftF B) d₁ hr₁))
  | Γ, .cut C d₁ d₂, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    have hr₂ : cutRank d₂ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    .cut C
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₁ hr₁))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndL A B d₂ hr₂))

theorem cutRank_invertAndL : ∀ (A B : Form) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.and A B)),
    cutRank (invertAndL A B d hr) ≤ cutRank d
  | _, _, _, .ax _, _ => le_rfl
  | A, B, _, .andR (A := A') (B := B') _ d₁ d₂, hr => by
    unfold invertAndL
    split
    · rw [cutRank_weak]
      have h1 := cutRank_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
      simp only [cutRank]; omega
    · simp only [cutRank, cutRank_weak]
      have h1 := cutRank_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
      have h2 := cutRank_invertAndL A B d₂ (by simp only [cutRank] at hr; omega)
      omega
  | A, B, _, .orR1 _ d₁, hr => by
    simpa [invertAndL, cutRank, cutRank_weak] using cutRank_invertAndL A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .orR2 _ d₁, hr => by
    simpa [invertAndL, cutRank, cutRank_weak] using cutRank_invertAndL A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .exR _ _ d₁, hr => by
    simpa [invertAndL, cutRank, cutRank_weak] using cutRank_invertAndL A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .allR _ d₁, hr => by
    simpa [invertAndL, cutRank, cutRank_weak] using
      cutRank_invertAndL (liftF A) (liftF B) d₁ (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr)
  | A, B, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAndL, cutRank, cutRank_weak]
    have h0 := cutRank_invertAndL A B d₀ (by simp only [cutRank] at hr; omega)
    have h1 := cutRank_invertAndL (liftF A) (liftF B) d₁
      (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega)
    omega
  | A, B, _, .cut _ d₁ d₂, hr => by
    simp only [invertAndL, cutRank, cutRank_weak]
    have h1 := cutRank_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
    have h2 := cutRank_invertAndL A B d₂ (by simp only [cutRank] at hr; omega)
    omega

theorem o_invertAndL : ∀ (A B : Form) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.and A B)),
    le (o (invertAndL A B d hr)) (o d) = true
  | _, _, _, .ax _, _ => EffectiveSelfIndexedEpsilonOrder.le_refl oneCode
  | A, B, _, .andR (A := A') (B := B') _ d₁ d₂, hr => by
    unfold invertAndL
    split
    · rw [o_weak]
      have h1 := o_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
      have h2 : less (o d₁) (natAdd (natAdd (o d₁) (o d₂)) oneCode) = true :=
        less_trans _ _ _ (lt_natAdd_right (o_valid d₁) (o_valid d₂) (o_ne_zero d₂))
          (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
      exact le_of_less (less_of_le_of_lt h1 h2)
    · simp only [o, o_weak]
      have h1 := o_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
      have h2 := o_invertAndL A B d₂ (by simp only [cutRank] at hr; omega)
      exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
        (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
        (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)
  | A, B, _, .orR1 _ d₁, hr => by
    simp only [invertAndL, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndL A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .orR2 _ d₁, hr => by
    simp only [invertAndL, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndL A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .exR _ _ d₁, hr => by
    simp only [invertAndL, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndL A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .allR _ d₁, hr => by
    simp only [invertAndL, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndL (liftF A) (liftF B) d₁
        (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr))
  | A, B, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAndL, o, o_weak]
    have h0 := o_invertAndL A B d₀ (by simp only [cutRank] at hr; omega)
    have h1 := o_invertAndL (liftF A) (liftF B) d₁
      (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₀) (o_valid d₁) h0 h1)
  | A, B, _, .cut _ d₁ d₂, hr => by
    simp only [invertAndL, o, o_weak]
    have h1 := o_invertAndL A B d₁ (by simp only [cutRank] at hr; omega)
    have h2 := o_invertAndL A B d₂ (by simp only [cutRank] at hr; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)

/-- Right conjunction inversion: removes `A ∧ B` and adds `B`, preserving `cutRank` and `o`. -/
def invertAndR (A B : Form) :
    ∀ {Γ : List Form} (d : Deriv Γ), cutRank d ≤ rank (.and A B) →
    Deriv (B :: rem (.and A B) Γ)
  | Γ, .ax h, _ =>
    .ax (fun env =>
      let ⟨X, hX, ht⟩ := h env
      ⟨X, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX, fun heq => by subst heq; simp [holdsLit] at ht⟩), ht⟩)
  | Γ, .andR (A := A') (B := B') h d₁ d₂, hr =>
    if heq : A' = A ∧ B' = B then
      have hr₂ : cutRank d₂ ≤ rank (.and A B) := by
        simp only [cutRank] at hr; omega
      weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self
        · obtain ⟨hX', hne⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · rw [heq.2]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne⟩))
        (invertAndR A B d₂ hr₂)
    else
      have hne : Form.and A' B' ≠ Form.and A B := fun h' => by
        injection h' with h1 h2; exact heq ⟨h1, h2⟩
      have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
      have hr₂ : cutRank d₂ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
      .andR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (invertAndR A B d₁ hr₁))
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (invertAndR A B d₂ hr₂))
  | Γ, .orR1 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .orR1 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₁ hr₁))
  | Γ, .orR2 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .orR2 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₁ hr₁))
  | Γ, .exR h t d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simpa [cutRank] using hr
    .exR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩)) t
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₁ hr₁))
  | Γ, .allR h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr
    .allR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, List.mem_cons_self, rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ .and A B := fun hYeq => by
              subst hYeq; exact hne' rfl
            exact List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨Y, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (invertAndR (liftF A) (liftF B) d₁ hr₁))
  | Γ, .ind D n h d₀ d₁, hr =>
    have hne : subst0 (numeral n) D ≠ .and A B := fun heq => by
      have h1 : rank (subst0 (numeral n) D) = rank (.and A B) := congrArg rank heq
      simp only [subst0, rank_substF] at h1
      simp only [cutRank] at hr; omega
    have hr₀ : cutRank d₀ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    have hr₁ : cutRank d₁ ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega
    .ind D n (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₀ hr₀))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, List.mem_cons_self, rfl⟩))
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hX'' with rfl | hX'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'''
              have hYne : Y ≠ .and A B := fun hYeq => by subst hYeq; exact hne' rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Y, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)))
        (invertAndR (liftF A) (liftF B) d₁ hr₁))
  | Γ, .cut C d₁ d₂, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    have hr₂ : cutRank d₂ ≤ rank (.and A B) := by simp only [cutRank] at hr; omega
    .cut C
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₁ hr₁))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAndR A B d₂ hr₂))

theorem cutRank_invertAndR : ∀ (A B : Form) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.and A B)),
    cutRank (invertAndR A B d hr) ≤ cutRank d
  | _, _, _, .ax _, _ => le_rfl
  | A, B, _, .andR (A := A') (B := B') _ d₁ d₂, hr => by
    unfold invertAndR
    split
    · rw [cutRank_weak]
      have h2 := cutRank_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
      simp only [cutRank]; omega
    · simp only [cutRank, cutRank_weak]
      have h1 := cutRank_invertAndR A B d₁ (by simp only [cutRank] at hr; omega)
      have h2 := cutRank_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
      omega
  | A, B, _, .orR1 _ d₁, hr => by
    simpa [invertAndR, cutRank, cutRank_weak] using cutRank_invertAndR A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .orR2 _ d₁, hr => by
    simpa [invertAndR, cutRank, cutRank_weak] using cutRank_invertAndR A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .exR _ _ d₁, hr => by
    simpa [invertAndR, cutRank, cutRank_weak] using cutRank_invertAndR A B d₁ (by simpa [cutRank] using hr)
  | A, B, _, .allR _ d₁, hr => by
    simpa [invertAndR, cutRank, cutRank_weak] using
      cutRank_invertAndR (liftF A) (liftF B) d₁ (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr)
  | A, B, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAndR, cutRank, cutRank_weak]
    have h0 := cutRank_invertAndR A B d₀ (by simp only [cutRank] at hr; omega)
    have h1 := cutRank_invertAndR (liftF A) (liftF B) d₁
      (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega)
    omega
  | A, B, _, .cut _ d₁ d₂, hr => by
    simp only [invertAndR, cutRank, cutRank_weak]
    have h1 := cutRank_invertAndR A B d₁ (by simp only [cutRank] at hr; omega)
    have h2 := cutRank_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
    omega

theorem o_invertAndR : ∀ (A B : Form) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.and A B)),
    le (o (invertAndR A B d hr)) (o d) = true
  | _, _, _, .ax _, _ => EffectiveSelfIndexedEpsilonOrder.le_refl oneCode
  | A, B, _, .andR (A := A') (B := B') _ d₁ d₂, hr => by
    unfold invertAndR
    split
    · rw [o_weak]
      have h1 := o_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
      have h2 : less (o d₂) (natAdd (natAdd (o d₁) (o d₂)) oneCode) = true :=
        less_trans _ _ _ (lt_natAdd_left (o_valid d₁) (o_valid d₂) (o_ne_zero d₁))
          (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
      exact le_of_less (less_of_le_of_lt h1 h2)
    · simp only [o, o_weak]
      have h1 := o_invertAndR A B d₁ (by simp only [cutRank] at hr; omega)
      have h2 := o_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
      exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
        (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
        (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)
  | A, B, _, .orR1 _ d₁, hr => by
    simp only [invertAndR, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndR A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .orR2 _ d₁, hr => by
    simp only [invertAndR, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndR A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .exR _ _ d₁, hr => by
    simp only [invertAndR, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndR A B d₁ (by simpa [cutRank] using hr))
  | A, B, _, .allR _ d₁, hr => by
    simp only [invertAndR, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAndR (liftF A) (liftF B) d₁
        (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; exact hr))
  | A, B, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAndR, o, o_weak]
    have h0 := o_invertAndR A B d₀ (by simp only [cutRank] at hr; omega)
    have h1 := o_invertAndR (liftF A) (liftF B) d₁
      (by simp only [cutRank, rank, liftF, rank_substF] at hr ⊢; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₀) (o_valid d₁) h0 h1)
  | A, B, _, .cut _ d₁ d₂, hr => by
    simp only [invertAndR, o, o_weak]
    have h1 := o_invertAndR A B d₁ (by simp only [cutRank] at hr; omega)
    have h2 := o_invertAndR A B d₂ (by simp only [cutRank] at hr; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)

/-- Universal quantifier inversion: removes `∀ A` and adds `A[t/0]`, preserving `cutRank` and `o`. -/
def invertAll (A : Form) (t : Term) :
    ∀ {Γ : List Form} (d : Deriv Γ), cutRank d ≤ rank (.all A) →
    Deriv (subst0 t A :: rem (.all A) Γ)
  | Γ, .ax h, _ =>
    .ax (fun env =>
      let ⟨X, hX, ht⟩ := h env
      ⟨X, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX, fun heq => by subst heq; simp [holdsLit] at ht⟩), ht⟩)
  | Γ, .andR h d₁ d₂, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all A) := by simp only [cutRank] at hr; omega
    have hr₂ : cutRank d₂ ≤ rank (.all A) := by simp only [cutRank] at hr; omega
    .andR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₁ hr₁))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₂ hr₂))
  | Γ, .orR1 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all A) := by simpa [cutRank] using hr
    .orR1 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₁ hr₁))
  | Γ, .orR2 h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all A) := by simpa [cutRank] using hr
    .orR2 (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₁ hr₁))
  | Γ, .exR h u d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all A) := by simpa [cutRank] using hr
    .exR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, by simp⟩)) u
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₁ hr₁))
  | Γ, .allR (A := C) h d₁, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      simp only [cutRank, rank, rank_substF] at hr ⊢; exact hr
    if heq : C = A then
      weak (fun X hX => by
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
        rcases List.mem_cons.mp hY with rfl | hY
        · rw [← substF_sub0_comm]; change subst0 t (liftF (subst0 t A)) ∈ _
          rw [subst0_lift_cancel]; exact List.mem_cons_self
        · obtain ⟨hY', hne'⟩ := mem_rem.mp hY
          rcases List.mem_cons.mp hY' with rfl | hY''
          · rw [heq]; exact List.mem_cons_self
          · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY''
            have hZne : Z ≠ .all A := fun hZeq => by
              subst hZeq; exact hne' rfl
            change subst0 t (liftF Z) ∈ _
            rw [subst0_lift_cancel]
            exact List.mem_cons_of_mem _ (mem_rem.mpr ⟨hZ, hZne⟩))
        (substD (sub0 t) (invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁ hr₁))
    else
      have hne : Form.all C ≠ Form.all A := fun h' => by injection h' with h1; exact heq h1
      .allR (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · rw [← substF_sub0_comm]
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨subst0 t A, List.mem_cons_self, rfl⟩)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hX''
              have hZne : Z ≠ .all A := fun hZeq => by subst hZeq; exact hne' rfl
              exact List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Z, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hZ, hZne⟩), rfl⟩))
          (invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁ hr₁))
  | Γ, .ind D n h d₀ d₁, hr =>
    have hne : subst0 (numeral n) D ≠ .all A := fun heq => by
      have h1 : rank (subst0 (numeral n) D) = rank (.all A) := congrArg rank heq
      simp only [subst0, rank_substF] at h1
      simp only [cutRank] at hr; omega
    have hr₀ : cutRank d₀ ≤ rank (.all A) := by simp only [cutRank] at hr; omega
    have hr₁ : cutRank d₁ ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      simp only [cutRank, rank, rank_substF] at hr ⊢; omega
    .ind D n (List.mem_cons_of_mem _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₀ hr₀))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [← substF_sub0_comm]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨subst0 t A, List.mem_cons_self, rfl⟩))
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hX'' with rfl | hX'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hX'''
              have hZne : Z ≠ .all A := fun hZeq => by subst hZeq; exact hne' rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Z, List.mem_cons_of_mem _ (mem_rem.mpr ⟨hZ, hZne⟩), rfl⟩)))
        (invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁ hr₁))
  | Γ, .cut C d₁ d₂, hr =>
    have hr₁ : cutRank d₁ ≤ rank (.all A) := by simp only [cutRank] at hr; omega
    have hr₂ : cutRank d₂ ≤ rank (.all A) := by simp only [cutRank] at hr; omega
    .cut C
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₁ hr₁))
      (weak (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (invertAll A t d₂ hr₂))

theorem cutRank_invertAll : ∀ (A : Form) (t : Term) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.all A)),
    cutRank (invertAll A t d hr) ≤ cutRank d
  | _, _, _, .ax _, _ => le_rfl
  | A, t, _, .andR _ d₁ d₂, hr => by
    simp only [invertAll, cutRank, cutRank_weak]
    have h1 := cutRank_invertAll A t d₁ (by simp only [cutRank] at hr; omega)
    have h2 := cutRank_invertAll A t d₂ (by simp only [cutRank] at hr; omega)
    omega
  | A, t, _, .orR1 _ d₁, hr => by
    simpa [invertAll, cutRank, cutRank_weak] using cutRank_invertAll A t d₁ (by simpa [cutRank] using hr)
  | A, t, _, .orR2 _ d₁, hr => by
    simpa [invertAll, cutRank, cutRank_weak] using cutRank_invertAll A t d₁ (by simpa [cutRank] using hr)
  | A, t, _, .exR _ _ d₁, hr => by
    simpa [invertAll, cutRank, cutRank_weak] using cutRank_invertAll A t d₁ (by simpa [cutRank] using hr)
  | A, t, _, .allR (A := C) _ d₁, hr => by
    unfold invertAll
    dsimp only
    split
    · rw [cutRank_weak, cutRank_substD]
      exact cutRank_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
        (by simp only [cutRank, rank, rank_substF] at hr ⊢; exact hr)
    · simp only [cutRank, cutRank_weak]
      exact cutRank_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
        (by simp only [cutRank, rank, rank_substF] at hr ⊢; exact hr)
  | A, t, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAll, cutRank, cutRank_weak]
    have h0 := cutRank_invertAll A t d₀ (by simp only [cutRank] at hr; omega)
    have h1 := cutRank_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
      (by simp only [cutRank, rank, rank_substF] at hr ⊢; omega)
    omega
  | A, t, _, .cut _ d₁ d₂, hr => by
    simp only [invertAll, cutRank, cutRank_weak]
    have h1 := cutRank_invertAll A t d₁ (by simp only [cutRank] at hr; omega)
    have h2 := cutRank_invertAll A t d₂ (by simp only [cutRank] at hr; omega)
    omega

theorem o_invertAll : ∀ (A : Form) (t : Term) {Γ : List Form} (d : Deriv Γ)
    (hr : cutRank d ≤ rank (.all A)),
    le (o (invertAll A t d hr)) (o d) = true
  | _, _, _, .ax _, _ => EffectiveSelfIndexedEpsilonOrder.le_refl oneCode
  | A, t, _, .andR _ d₁ d₂, hr => by
    simp only [invertAll, o, o_weak]
    have h1 := o_invertAll A t d₁ (by simp only [cutRank] at hr; omega)
    have h2 := o_invertAll A t d₂ (by simp only [cutRank] at hr; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)
  | A, t, _, .orR1 _ d₁, hr => by
    simp only [invertAll, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAll A t d₁ (by simpa [cutRank] using hr))
  | A, t, _, .orR2 _ d₁, hr => by
    simp only [invertAll, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAll A t d₁ (by simpa [cutRank] using hr))
  | A, t, _, .exR _ _ d₁, hr => by
    simp only [invertAll, o, o_weak]
    exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
      (o_invertAll A t d₁ (by simpa [cutRank] using hr))
  | A, t, _, .allR (A := C) _ d₁, hr => by
    unfold invertAll
    dsimp only
    split
    · rw [o_weak, o_substD]
      have h1 := o_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
        (by simp only [cutRank, rank, rank_substF] at hr ⊢; exact hr)
      have h2 : less (o d₁) (natAdd (o d₁) oneCode) = true :=
        lt_natAdd_right (o_valid d₁) oneCode_valid (by decide)
      exact le_of_less (less_of_le_of_lt h1 h2)
    · simp only [o, o_weak]
      exact natAdd_le_left (o_valid _) (o_valid d₁) oneCode_valid
        (o_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
          (by simp only [cutRank, rank, rank_substF] at hr ⊢; exact hr))
  | A, t, _, .ind _ _ _ d₀ d₁, hr => by
    simp only [invertAll, o, o_weak]
    have h0 := o_invertAll A t d₀ (by simp only [cutRank] at hr; omega)
    have h1 := o_invertAll (substF (liftSub shiftSub) A) (substT shiftSub t) d₁
      (by simp only [cutRank, rank, rank_substF] at hr ⊢; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₀) (o_valid d₁) h0 h1)
  | A, t, _, .cut _ d₁ d₂, hr => by
    simp only [invertAll, o, o_weak]
    have h1 := o_invertAll A t d₁ (by simp only [cutRank] at hr; omega)
    have h2 := o_invertAll A t d₂ (by simp only [cutRank] at hr; omega)
    exact natAdd_le_left (natAdd_valid (o_valid _) (o_valid _))
      (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid
      (natAdd_le_both (o_valid _) (o_valid _) (o_valid d₁) (o_valid d₂) h1 h2)

/-- Helper for atomic cut reduction when the left derivation is an axiom. -/
def redAtomR (A : Form) (hA : rank A = 0) :
    ∀ {Γ₁ Γ₂ : List Form}
      (_h₁ : ∀ env, ∃ X ∈ Γ₁, holdsLit env X)
      (d₂ : Deriv Γ₂), cutRank d₂ = 0 →
      Deriv (rem A Γ₁ ++ rem (neg A) Γ₂)
  | Γ₁, Γ₂, h₁, .ax h₂, _ =>
    .ax (fun env =>
      let ⟨X₁, hX₁, ht₁⟩ := h₁ env
      let ⟨X₂, hX₂, ht₂⟩ := h₂ env
      if hne₁ : X₁ = A then
        if hne₂ : X₂ = neg A then
          (holdsLit_neg_contradiction env A (hne₁ ▸ ht₁) (hne₂ ▸ ht₂)).elim
        else
          ⟨X₂, List.mem_append_right _ (mem_rem.mpr ⟨hX₂, hne₂⟩), ht₂⟩
      else
        ⟨X₁, List.mem_append_left _ (mem_rem.mpr ⟨hX₁, hne₁⟩), ht₁⟩)
  | Γ₁, Γ₂, h₁, .andR (A := B) (B := C) h d₂a d₂b, hc =>
    have hne : Form.and B C ≠ neg A := fun heq => by
      have h1 := congrArg rank heq; rw [rank_neg, hA] at h1; simp [rank] at h1
    have hca : cutRank d₂a = 0 := by simp only [cutRank] at hc; omega
    have hcb : cutRank d₂b = 0 := by simp only [cutRank] at hc; omega
    .andR (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redAtomR A hA h₁ d₂a hca))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redAtomR A hA h₁ d₂b hcb))
  | Γ₁, Γ₂, h₁, .orR1 (A := B) (B := C) h d₂a, hc =>
    have hne : Form.or B C ≠ neg A := fun heq => by
      have h1 := congrArg rank heq; rw [rank_neg, hA] at h1; simp [rank] at h1
    have hca : cutRank d₂a = 0 := by simpa [cutRank] using hc
    .orR1 (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redAtomR A hA h₁ d₂a hca))
  | Γ₁, Γ₂, h₁, .orR2 (A := B) (B := C) h d₂a, hc =>
    have hne : Form.or B C ≠ neg A := fun heq => by
      have h1 := congrArg rank heq; rw [rank_neg, hA] at h1; simp [rank] at h1
    have hca : cutRank d₂a = 0 := by simpa [cutRank] using hc
    .orR2 (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redAtomR A hA h₁ d₂a hca))
  | Γ₁, Γ₂, h₁, .exR (A := B) h t d₂a, hc =>
    have hne : Form.ex B ≠ neg A := fun heq => by
      have h1 := congrArg rank heq; rw [rank_neg, hA] at h1; simp [rank] at h1
    have hca : cutRank d₂a = 0 := by simpa [cutRank] using hc
    .exR (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩)) t
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redAtomR A hA h₁ d₂a hca))
  | Γ₁, Γ₂, h₁, .allR (A := B) h d₂a, hc =>
    have hne : Form.all B ≠ neg A := fun heq => by
      have h1 := congrArg rank heq; rw [rank_neg, hA] at h1; simp [rank] at h1
    have hca : cutRank d₂a = 0 := by simpa [cutRank] using hc
    have hA' : rank (liftF A) = 0 := by simpa [liftF, rank_substF] using hA
    have h₁' : ∀ env, ∃ X ∈ liftSeq Γ₁, holdsLit env X := fun env =>
      let ⟨X, hX, ht⟩ := h₁ (fun i => env (i + 1))
      ⟨liftF X, List.mem_map.mpr ⟨X, hX, rfl⟩,
        (holdsLit_substF env shiftSub X).mpr (by simpa [shiftSub, evalT] using ht)⟩
    .allR (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ A := fun hYeq => by subst hYeq; exact hne' rfl
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ neg A := fun hYeq => by
              subst hYeq; exact hne' (by simp [liftF, substF_neg])
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (redAtomR (liftF A) hA' h₁' d₂a hca))
  | _, _, _, .ind _ _ _ _ _, hc => by simp only [cutRank] at hc; omega
  | _, _, _, .cut _ _ _, hc => by simp only [cutRank] at hc; omega

theorem cutRank_redAtomR : ∀ (A : Form) (hA : rank A = 0) {Γ₁ Γ₂ : List Form}
    (h₁ : ∀ env, ∃ X ∈ Γ₁, holdsLit env X) (d₂ : Deriv Γ₂) (hc₂ : cutRank d₂ = 0),
    cutRank (redAtomR A hA h₁ d₂ hc₂) = 0
  | _, _, _, _, _, .ax _, _ => rfl
  | A, hA, _, _, h₁, .andR _ d₂a d₂b, hc => by
    simp only [redAtomR, cutRank, cutRank_weak]
    rw [cutRank_redAtomR A hA h₁ d₂a (by simp only [cutRank] at hc; omega),
        cutRank_redAtomR A hA h₁ d₂b (by simp only [cutRank] at hc; omega)]
    rfl
  | A, hA, _, _, h₁, .orR1 _ d₂a, hc => by
    simpa [redAtomR, cutRank, cutRank_weak] using cutRank_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)
  | A, hA, _, _, h₁, .orR2 _ d₂a, hc => by
    simpa [redAtomR, cutRank, cutRank_weak] using cutRank_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)
  | A, hA, _, _, h₁, .exR _ _ d₂a, hc => by
    simpa [redAtomR, cutRank, cutRank_weak] using cutRank_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)
  | A, hA, _, _, h₁, .allR _ d₂a, hc => by
    simpa [redAtomR, cutRank, cutRank_weak] using cutRank_redAtomR (liftF A) _ _ d₂a (by simpa [cutRank] using hc)
  | _, _, _, _, _, .ind _ _ _ _ _, hc => by simp only [cutRank] at hc; omega
  | _, _, _, _, _, .cut _ _ _, hc => by simp only [cutRank] at hc; omega

theorem o_redAtomR : ∀ (A : Form) (hA : rank A = 0) {Γ₁ Γ₂ : List Form}
    (h₁ : ∀ env, ∃ X ∈ Γ₁, holdsLit env X) (d₂ : Deriv Γ₂) (hc₂ : cutRank d₂ = 0),
    o (redAtomR A hA h₁ d₂ hc₂) = o d₂
  | _, _, _, _, _, .ax _, _ => rfl
  | A, hA, _, _, h₁, .andR _ d₂a d₂b, hc => by
    simp only [redAtomR, o, o_weak]
    rw [o_redAtomR A hA h₁ d₂a (by simp only [cutRank] at hc; omega),
        o_redAtomR A hA h₁ d₂b (by simp only [cutRank] at hc; omega)]
  | A, hA, _, _, h₁, .orR1 _ d₂a, hc => by
    simp only [redAtomR, o, o_weak]; rw [o_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)]
  | A, hA, _, _, h₁, .orR2 _ d₂a, hc => by
    simp only [redAtomR, o, o_weak]; rw [o_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)]
  | A, hA, _, _, h₁, .exR _ _ d₂a, hc => by
    simp only [redAtomR, o, o_weak]; rw [o_redAtomR A hA h₁ d₂a (by simpa [cutRank] using hc)]
  | A, hA, _, _, h₁, .allR _ d₂a, hc => by
    simp only [redAtomR, o, o_weak]; rw [o_redAtomR (liftF A) _ _ d₂a (by simpa [cutRank] using hc)]
  | _, _, _, _, _, .ind _ _ _ _ _, hc => by simp only [cutRank] at hc; omega
  | _, _, _, _, _, .cut _ _ _, hc => by simp only [cutRank] at hc; omega

/-- Rank-0 (atomic) cut reduction between two cut-free derivations. -/
def redAtom (A : Form) (hA : rank A = 0) :
    ∀ {Γ₁ Γ₂ : List Form} (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂),
      cutRank d₁ = 0 → cutRank d₂ = 0 →
      Deriv (rem A Γ₁ ++ rem (neg A) Γ₂)
  | _, _, .ax h₁, d₂, _, hc₂ => redAtomR A hA h₁ d₂ hc₂
  | _, _, .andR (A := B) (B := C) h d₁a d₁b, d₂, hc₁, hc₂ =>
    have hne : Form.and B C ≠ A := fun heq => by
      have h1 := congrArg rank heq; rw [hA] at h1; simp [rank] at h1
    have hca : cutRank d₁a = 0 := by simp only [cutRank] at hc₁; omega
    have hcb : cutRank d₁b = 0 := by simp only [cutRank] at hc₁; omega
    .andR (List.mem_append_left _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_rem.mpr ⟨hX'', hne'⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hX))
        (redAtom A hA d₁a d₂ hca hc₂))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_rem.mpr ⟨hX'', hne'⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hX))
        (redAtom A hA d₁b d₂ hcb hc₂))
  | _, _, .orR1 (A := B) (B := C) h d₁a, d₂, hc₁, hc₂ =>
    have hne : Form.or B C ≠ A := fun heq => by
      have h1 := congrArg rank heq; rw [hA] at h1; simp [rank] at h1
    have hca : cutRank d₁a = 0 := by simpa [cutRank] using hc₁
    .orR1 (List.mem_append_left _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_rem.mpr ⟨hX'', hne'⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hX))
        (redAtom A hA d₁a d₂ hca hc₂))
  | _, _, .orR2 (A := B) (B := C) h d₁a, d₂, hc₁, hc₂ =>
    have hne : Form.or B C ≠ A := fun heq => by
      have h1 := congrArg rank heq; rw [hA] at h1; simp [rank] at h1
    have hca : cutRank d₁a = 0 := by simpa [cutRank] using hc₁
    .orR2 (List.mem_append_left _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_rem.mpr ⟨hX'', hne'⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hX))
        (redAtom A hA d₁a d₂ hca hc₂))
  | _, _, .exR (A := B) h t d₁a, d₂, hc₁, hc₂ =>
    have hne : Form.ex B ≠ A := fun heq => by
      have h1 := congrArg rank heq; rw [hA] at h1; simp [rank] at h1
    have hca : cutRank d₁a = 0 := by simpa [cutRank] using hc₁
    .exR (List.mem_append_left _ (mem_rem.mpr ⟨h, hne⟩)) t
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_rem.mpr ⟨hX'', hne'⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hX))
        (redAtom A hA d₁a d₂ hca hc₂))
  | _, _, .allR (A := B) h d₁a, d₂, hc₁, hc₂ =>
    have hne : Form.all B ≠ A := fun heq => by
      have h1 := congrArg rank heq; rw [hA] at h1; simp [rank] at h1
    have hca : cutRank d₁a = 0 := by simpa [cutRank] using hc₁
    have hA' : rank (liftF A) = 0 := by simpa [liftF, rank_substF] using hA
    have hc₂' : cutRank (substD shiftSub d₂) = 0 := by rw [cutRank_substD]; exact hc₂
    .allR (List.mem_append_left _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ A := fun hYeq => by subst hYeq; exact hne' rfl
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ neg A := fun hYeq => by
            subst hYeq; exact hne' (by simp [liftF, substF_neg])
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (redAtom (liftF A) hA' d₁a (substD shiftSub d₂) hca hc₂'))
  | _, _, .ind _ _ _ _ _, _, hc₁, _ => by simp only [cutRank] at hc₁; omega
  | _, _, .cut _ _ _, _, hc₁, _ => by simp only [cutRank] at hc₁; omega

theorem cutRank_redAtom : ∀ (A : Form) (hA : rank A = 0) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂) (hc₁ : cutRank d₁ = 0) (hc₂ : cutRank d₂ = 0),
    cutRank (redAtom A hA d₁ d₂ hc₁ hc₂) = 0
  | A, hA, _, _, .ax h₁, d₂, _, hc₂ => cutRank_redAtomR A hA h₁ d₂ hc₂
  | A, hA, _, _, .andR _ d₁a d₁b, d₂, hc₁, hc₂ => by
    simp only [redAtom, cutRank, cutRank_weak]
    rw [cutRank_redAtom A hA d₁a d₂ (by simp only [cutRank] at hc₁; omega) hc₂,
        cutRank_redAtom A hA d₁b d₂ (by simp only [cutRank] at hc₁; omega) hc₂]
    rfl
  | A, hA, _, _, .orR1 _ d₁a, d₂, hc₁, hc₂ => by
    simpa [redAtom, cutRank, cutRank_weak] using
      cutRank_redAtom A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂
  | A, hA, _, _, .orR2 _ d₁a, d₂, hc₁, hc₂ => by
    simpa [redAtom, cutRank, cutRank_weak] using
      cutRank_redAtom A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂
  | A, hA, _, _, .exR _ _ d₁a, d₂, hc₁, hc₂ => by
    simpa [redAtom, cutRank, cutRank_weak] using
      cutRank_redAtom A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂
  | A, hA, _, _, .allR _ d₁a, d₂, hc₁, hc₂ => by
    simpa [redAtom, cutRank, cutRank_weak] using
      cutRank_redAtom (liftF A) _ d₁a (substD shiftSub d₂) (by simpa [cutRank] using hc₁) _
  | _, _, _, _, .ind _ _ _ _ _, _, hc₁, _ => by simp only [cutRank] at hc₁; omega
  | _, _, _, _, .cut _ _ _, _, hc₁, _ => by simp only [cutRank] at hc₁; omega

theorem o_redAtom_lt_power : ∀ (A : Form) (hA : rank A = 0) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂) (hc₁ : cutRank d₁ = 0) (hc₂ : cutRank d₂ = 0)
    {γ : Code}, valid γ = true →
    less (o d₁) (power γ) = true → less (o d₂) (power γ) = true →
    less (o (redAtom A hA d₁ d₂ hc₁ hc₂)) (power γ) = true
  | A, hA, _, _, .ax h₁, d₂, _, hc₂, _, _, _, ho₂ => by
    simpa [redAtom, o_redAtomR] using ho₂
  | A, hA, _, _, .andR _ d₁a d₁b, d₂, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redAtom, o, o_weak]
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt : less (o d₁a) (power γ) = true :=
      less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₁a) (o_valid d₁b) (o_ne_zero d₁b))
        (lt_natAdd_right (natAdd_valid (o_valid d₁a) (o_valid d₁b)) oneCode_valid (by decide))) ho₁
    have hb_lt : less (o d₁b) (power γ) = true :=
      less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₁a) (o_valid d₁b) (o_ne_zero d₁a))
        (lt_natAdd_right (natAdd_valid (o_valid d₁a) (o_valid d₁b)) oneCode_valid (by decide))) ho₁
    have hra := o_redAtom_lt_power A hA d₁a d₂ (by simp only [cutRank] at hc₁; omega) hc₂ hγ ha_lt ho₂
    have hrb := o_redAtom_lt_power A hA d₁b d₂ (by simp only [cutRank] at hc₁; omega) hc₂ hγ hb_lt ho₂
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _) hra hrb) h1γ
  | A, hA, _, _, .orR1 _ d₁a, d₂, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redAtom, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₁a) oneCode_valid (by decide)) ho₁
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redAtom_lt_power A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂ hγ ha_lt ho₂)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, hA, _, _, .orR2 _ d₁a, d₂, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redAtom, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₁a) oneCode_valid (by decide)) ho₁
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redAtom_lt_power A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂ hγ ha_lt ho₂)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, hA, _, _, .exR _ _ d₁a, d₂, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redAtom, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₁a) oneCode_valid (by decide)) ho₁
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redAtom_lt_power A hA d₁a d₂ (by simpa [cutRank] using hc₁) hc₂ hγ ha_lt ho₂)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, hA, _, _, .allR _ d₁a, d₂, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redAtom, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₁a) oneCode_valid (by decide)) ho₁
    have ho₂' : less (o (substD shiftSub d₂)) (power γ) = true := by rw [o_substD]; exact ho₂
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redAtom_lt_power (liftF A) _ d₁a (substD shiftSub d₂) (by simpa [cutRank] using hc₁) _ hγ ha_lt ho₂')
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | _, _, _, _, .ind _ _ _ _ _, _, hc₁, _, _, _, _, _ => by simp only [cutRank] at hc₁; omega
  | _, _, _, _, .cut _ _ _, _, hc₁, _, _, _, _, _ => by simp only [cutRank] at hc₁; omega

/-- Cut reduction for a conjunction `A ∧ B` (with `neg (A ∧ B) = ¬A ∨ ¬B`),
    by structural recursion on the right derivation `d₂`. -/
def redCutAnd (A B : Form) :
    ∀ {Γ₁ Γ₂ : List Form} (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂),
      cutRank d₁ ≤ rank (.and A B) → cutRank d₂ ≤ rank (.and A B) →
      Deriv (rem (.and A B) Γ₁ ++ rem (.or (neg A) (neg B)) Γ₂)
  | Γ₁, Γ₂, _, .ax h₂, _, _ =>
    .ax (fun env =>
      let ⟨X, hX, ht⟩ := h₂ env
      ⟨X, List.mem_append_right _ (mem_rem.mpr ⟨hX, fun heq => by subst heq; simp [holdsLit] at ht⟩), ht⟩)
  | Γ₁, Γ₂, d₁, .andR h d₂a d₂b, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.and A B) := by simp only [cutRank] at hc₂; omega
    have hcb : cutRank d₂b ≤ rank (.and A B) := by simp only [cutRank] at hc₂; omega
    .andR (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₂a hc₁ hca))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₂b hc₁ hcb))
  | Γ₁, Γ₂, d₁, .orR1 (A := A') (B := B') h d₂a, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.and A B) := by simpa [cutRank] using hc₂
    if heq : A' = neg A ∧ B' = neg B then
      .cut A
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)) (invertAndL A B d₁ hc₁))
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · rw [heq.1]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAnd A B d₁ d₂a hc₁ hca))
    else
      have hne : Form.or A' B' ≠ Form.or (neg A) (neg B) := fun h' => by
        injection h' with h1 h2; exact heq ⟨h1, h2⟩
      .orR1 (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAnd A B d₁ d₂a hc₁ hca))
  | Γ₁, Γ₂, d₁, .orR2 (A := A') (B := B') h d₂b, hc₁, hc₂ =>
    have hcb : cutRank d₂b ≤ rank (.and A B) := by simpa [cutRank] using hc₂
    if heq : A' = neg A ∧ B' = neg B then
      .cut B
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)) (invertAndR A B d₁ hc₁))
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · rw [heq.2]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAnd A B d₁ d₂b hc₁ hcb))
    else
      have hne : Form.or A' B' ≠ Form.or (neg A) (neg B) := fun h' => by
        injection h' with h1 h2; exact heq ⟨h1, h2⟩
      .orR2 (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAnd A B d₁ d₂b hc₁ hcb))
  | Γ₁, Γ₂, d₁, .exR h t d₂a, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.and A B) := by simpa [cutRank] using hc₂
    .exR (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩)) t
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₂a hc₁ hca))
  | Γ₁, Γ₂, d₁, .allR h d₂a, hc₁, hc₂ =>
    have hc₁' : cutRank (substD shiftSub d₁) ≤ rank (.and (liftF A) (liftF B)) := by
      rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁
    have hca : cutRank d₂a ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; exact hc₂
    .allR (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ .and A B := fun hYeq => by subst hYeq; exact hne' rfl
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ .or (neg A) (neg B) := fun hYeq => by
              subst hYeq; exact hne' (by simp [liftF, substF, substF_neg])
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (redCutAnd (liftF A) (liftF B) (substD shiftSub d₁) d₂a hc₁' hca))
  | Γ₁, Γ₂, d₁, .ind D n h d₀ d₂s, hc₁, hc₂ =>
    have hne : subst0 (numeral n) D ≠ .or (neg A) (neg B) := fun heq => by
      have h1 := congrArg rank heq
      simp only [subst0, rank_substF, rank, rank_neg] at h1
      simp only [cutRank, rank] at hc₂; omega
    have hc₀ : cutRank d₀ ≤ rank (.and A B) := by simp only [cutRank] at hc₂; omega
    have hc₁' : cutRank (substD shiftSub d₁) ≤ rank (.and (liftF A) (liftF B)) := by
      rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁
    have hcs : cutRank d₂s ≤ rank (.and (liftF A) (liftF B)) := by
      simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; omega
    .ind D n (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₀ hc₁ hc₀))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ .and A B := fun hYeq => by subst hYeq; exact hne' rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hX'' with rfl | hX'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'''
              have hYne : Y ≠ .or (neg A) (neg B) := fun hYeq => by
                subst hYeq; exact hne' (by simp [liftF, substF, substF_neg])
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)))
        (redCutAnd (liftF A) (liftF B) (substD shiftSub d₁) d₂s hc₁' hcs))
  | Γ₁, Γ₂, d₁, .cut C d₂a d₂b, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.and A B) := by simp only [cutRank] at hc₂; omega
    have hcb : cutRank d₂b ≤ rank (.and A B) := by simp only [cutRank] at hc₂; omega
    .cut C
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₂a hc₁ hca))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAnd A B d₁ d₂b hc₁ hcb))

theorem cutRank_redCutAnd : ∀ (A B : Form) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂)
    (hc₁ : cutRank d₁ ≤ rank (.and A B)) (hc₂ : cutRank d₂ ≤ rank (.and A B)),
    cutRank (redCutAnd A B d₁ d₂ hc₁ hc₂) ≤ rank (.and A B)
  | _, _, _, _, _, .ax _, _, _ => Nat.zero_le _
  | A, B, _, _, d₁, .andR _ d₂a d₂b, hc₁, hc₂ => by
    simp only [redCutAnd, cutRank, cutRank_weak]
    have ha := cutRank_redCutAnd A B d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega)
    have hb := cutRank_redCutAnd A B d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega)
    omega
  | A, B, _, _, d₁, .orR1 _ d₂a, hc₁, hc₂ => by
    unfold redCutAnd; dsimp only; split
    · simp only [cutRank, cutRank_weak]
      have h1 := cutRank_invertAndL A B d₁ hc₁
      have h2 := cutRank_redCutAnd A B d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
      simp only [rank] at hc₁ h1 h2 ⊢; omega
    · simpa [cutRank, cutRank_weak] using
        cutRank_redCutAnd A B d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
  | A, B, _, _, d₁, .orR2 _ d₂b, hc₁, hc₂ => by
    unfold redCutAnd; dsimp only; split
    · simp only [cutRank, cutRank_weak]
      have h1 := cutRank_invertAndR A B d₁ hc₁
      have h2 := cutRank_redCutAnd A B d₁ d₂b hc₁ (by simpa [cutRank] using hc₂)
      simp only [rank] at hc₁ h1 h2 ⊢; omega
    · simpa [cutRank, cutRank_weak] using
        cutRank_redCutAnd A B d₁ d₂b hc₁ (by simpa [cutRank] using hc₂)
  | A, B, _, _, d₁, .exR _ _ d₂a, hc₁, hc₂ => by
    simpa [redCutAnd, cutRank, cutRank_weak] using
      cutRank_redCutAnd A B d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
  | A, B, _, _, d₁, .allR _ d₂a, hc₁, hc₂ => by
    simp only [redCutAnd, cutRank, cutRank_weak]
    have h := cutRank_redCutAnd (liftF A) (liftF B) (substD shiftSub d₁) d₂a
      (by rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁)
      (by simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; exact hc₂)
    simpa [rank, liftF, rank_substF] using h
  | A, B, _, _, d₁, .ind D _ _ d₀ d₂s, hc₁, hc₂ => by
    simp only [redCutAnd, cutRank, cutRank_weak]
    have h0 := cutRank_redCutAnd A B d₁ d₀ hc₁ (by simp only [cutRank] at hc₂; omega)
    have h1 := cutRank_redCutAnd (liftF A) (liftF B) (substD shiftSub d₁) d₂s
      (by rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁)
      (by simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; omega)
    have hreq : rank (.and (liftF A) (liftF B)) = rank (.and A B) := by
      simp [rank, liftF, rank_substF]
    simp only [cutRank] at hc₂; omega
  | A, B, _, _, d₁, .cut C d₂a d₂b, hc₁, hc₂ => by
    simp only [redCutAnd, cutRank, cutRank_weak]
    have ha := cutRank_redCutAnd A B d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega)
    have hb := cutRank_redCutAnd A B d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega)
    simp only [cutRank] at hc₂; omega

theorem o_redCutAnd_lt_power : ∀ (A B : Form) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂)
    (hc₁ : cutRank d₁ ≤ rank (.and A B)) (hc₂ : cutRank d₂ ≤ rank (.and A B))
    {γ : Code}, valid γ = true →
    less (o d₁) (power γ) = true → less (o d₂) (power γ) = true →
    less (o (redCutAnd A B d₁ d₂ hc₁ hc₂)) (power γ) = true
  | _, _, _, _, _, .ax _, _, _, _, _, _, ho₂ => by simpa [redCutAnd, o] using ho₂
  | A, B, _, _, d₁, .andR _ d₂a d₂b, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAnd, o, o_weak]
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂b))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    have hb_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂a))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAnd_lt_power A B d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ ha_lt)
        (o_redCutAnd_lt_power A B d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ hb_lt)) h1γ
  | A, B, _, _, d₁, .orR1 _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    have hr₂ := o_redCutAnd_lt_power A B d₁ d₂a hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ ha_lt
    unfold redCutAnd; dsimp only; split
    · simp only [o, o_weak]
      have hL := less_of_le_of_lt (o_invertAndL A B d₁ hc₁) ho₁
      exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
        (natAdd_lt_power (o_valid _) (o_valid _) hL hr₂) h1γ
    · simp only [o, o_weak]
      exact natAdd_lt_power (o_valid _) oneCode_valid hr₂ h1γ
  | A, B, _, _, d₁, .orR2 _ d₂b, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have hb_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂b) oneCode_valid (by decide)) ho₂
    have hr₂ := o_redCutAnd_lt_power A B d₁ d₂b hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ hb_lt
    unfold redCutAnd; dsimp only; split
    · simp only [o, o_weak]
      have hR := less_of_le_of_lt (o_invertAndR A B d₁ hc₁) ho₁
      exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
        (natAdd_lt_power (o_valid _) (o_valid _) hR hr₂) h1γ
    · simp only [o, o_weak]
      exact natAdd_lt_power (o_valid _) oneCode_valid hr₂ h1γ
  | A, B, _, _, d₁, .exR _ _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAnd, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redCutAnd_lt_power A B d₁ d₂a hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ ha_lt)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, B, _, _, d₁, .allR _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAnd, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    have ho₁' : less (o (substD shiftSub d₁)) (power γ) = true := by rw [o_substD]; exact ho₁
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redCutAnd_lt_power (liftF A) (liftF B) (substD shiftSub d₁) d₂a
        (by rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁)
        (by simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; exact hc₂) hγ ho₁' ha_lt)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, B, _, _, d₁, .ind _ _ _ d₀ d₂s, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAnd, o, o_weak]
    have h0_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₀) (o_valid d₂s) (o_ne_zero d₂s))
      (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid (by decide))) ho₂
    have hs_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₀) (o_valid d₂s) (o_ne_zero d₀))
      (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid (by decide))) ho₂
    have hw_lt : less omegaCode (power γ) = true :=
      less_trans _ _ _ (lt_natAdd_left (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid
        (natAdd_ne_zero (Or.inl (o_ne_zero d₀)))) ho₂
    have ho₁' : less (o (substD shiftSub d₁)) (power γ) = true := by rw [o_substD]; exact ho₁
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) omegaCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAnd_lt_power A B d₁ d₀ hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ h0_lt)
        (o_redCutAnd_lt_power (liftF A) (liftF B) (substD shiftSub d₁) d₂s
          (by rw [cutRank_substD]; simp only [rank, liftF, rank_substF] at hc₁ ⊢; exact hc₁)
          (by simp only [cutRank, rank, liftF, rank_substF] at hc₂ ⊢; omega) hγ ho₁' hs_lt)) hw_lt
  | A, B, _, _, d₁, .cut _ d₂a d₂b, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAnd, o, o_weak]
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂b))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    have hb_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂a))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAnd_lt_power A B d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ ha_lt)
        (o_redCutAnd_lt_power A B d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ hb_lt)) h1γ

/-- Cut reduction for a universal formula `∀ A` (with `neg (∀ A) = ∃ ¬A`),
    by structural recursion on the right derivation `d₂`. -/
def redCutAll (A : Form) :
    ∀ {Γ₁ Γ₂ : List Form} (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂),
      cutRank d₁ ≤ rank (.all A) → cutRank d₂ ≤ rank (.all A) →
      Deriv (rem (.all A) Γ₁ ++ rem (.ex (neg A)) Γ₂)
  | Γ₁, Γ₂, _, .ax h₂, _, _ =>
    .ax (fun env =>
      let ⟨X, hX, ht⟩ := h₂ env
      ⟨X, List.mem_append_right _ (mem_rem.mpr ⟨hX, fun heq => by subst heq; simp [holdsLit] at ht⟩), ht⟩)
  | Γ₁, Γ₂, d₁, .andR h d₂a d₂b, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.all A) := by simp only [cutRank] at hc₂; omega
    have hcb : cutRank d₂b ≤ rank (.all A) := by simp only [cutRank] at hc₂; omega
    .andR (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂a hc₁ hca))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂b hc₁ hcb))
  | Γ₁, Γ₂, d₁, .orR1 h d₂a, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.all A) := by simpa [cutRank] using hc₂
    .orR1 (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂a hc₁ hca))
  | Γ₁, Γ₂, d₁, .orR2 h d₂a, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.all A) := by simpa [cutRank] using hc₂
    .orR2 (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂a hc₁ hca))
  | Γ₁, Γ₂, d₁, .exR (A := B) h t d₂a, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.all A) := by simpa [cutRank] using hc₂
    if heq : B = neg A then
      .cut (subst0 t A)
        (weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)) (invertAll A t d₁ hc₁))
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · simp only [heq, subst0, substF_neg]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAll A d₁ d₂a hc₁ hca))
    else
      have hne : Form.ex B ≠ Form.ex (neg A) := fun h' => by injection h' with h1; exact heq h1
      .exR (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩)) t
        (weak (fun X hX => by
          rcases List.mem_append.mp hX with hX | hX
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
          · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
            rcases List.mem_cons.mp hX' with rfl | hX''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
          (redCutAll A d₁ d₂a hc₁ hca))
  | Γ₁, Γ₂, d₁, .allR h d₂a, hc₁, hc₂ =>
    have hc₁' : cutRank (substD shiftSub d₁) ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁
    have hca : cutRank d₂a ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      simp only [cutRank, rank, rank_substF] at hc₂ ⊢; exact hc₂
    .allR (List.mem_append_right _ (mem_rem.mpr ⟨h, by simp⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ .all A := fun hYeq => by subst hYeq; exact hne' rfl
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX''
            have hYne : Y ≠ .ex (neg A) := fun hYeq => by
              subst hYeq; exact hne' (by simp [liftF, substF, substF_neg])
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        (redCutAll (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂a hc₁' hca))
  | Γ₁, Γ₂, d₁, .ind D n h d₀ d₂s, hc₁, hc₂ =>
    have hne : subst0 (numeral n) D ≠ .ex (neg A) := fun heq => by
      have h1 := congrArg rank heq
      simp only [subst0, rank_substF, rank, rank_neg] at h1
      simp only [cutRank, rank] at hc₂; omega
    have hc₀ : cutRank d₀ ≤ rank (.all A) := by simp only [cutRank] at hc₂; omega
    have hc₁' : cutRank (substD shiftSub d₁) ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁
    have hcs : cutRank d₂s ≤ rank (.all (substF (liftSub shiftSub) A)) := by
      simp only [cutRank, rank, rank_substF] at hc₂ ⊢; omega
    .ind D n (List.mem_append_right _ (mem_rem.mpr ⟨h, hne⟩))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₀ hc₁ hc₀))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          have hYne : Y ≠ .all A := fun hYeq => by subst hYeq; exact hne' rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨Y, List.mem_append_left _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩))
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hX'' with rfl | hX'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'''
              have hYne : Y ≠ .ex (neg A) := fun hYeq => by
                subst hYeq; exact hne' (by simp [liftF, substF, substF_neg])
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨Y, List.mem_append_right _ (mem_rem.mpr ⟨hY, hYne⟩), rfl⟩)))
        (redCutAll (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂s hc₁' hcs))
  | Γ₁, Γ₂, d₁, .cut C d₂a d₂b, hc₁, hc₂ =>
    have hca : cutRank d₂a ≤ rank (.all A) := by simp only [cutRank] at hc₂; omega
    have hcb : cutRank d₂b ≤ rank (.all A) := by simp only [cutRank] at hc₂; omega
    .cut C
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂a hc₁ hca))
      (weak (fun X hX => by
        rcases List.mem_append.mp hX with hX | hX
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hX)
        · obtain ⟨hX', hne'⟩ := mem_rem.mp hX
          rcases List.mem_cons.mp hX' with rfl | hX''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_rem.mpr ⟨hX'', hne'⟩)))
        (redCutAll A d₁ d₂b hc₁ hcb))

theorem cutRank_redCutAll : ∀ (A : Form) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂)
    (hc₁ : cutRank d₁ ≤ rank (.all A)) (hc₂ : cutRank d₂ ≤ rank (.all A)),
    cutRank (redCutAll A d₁ d₂ hc₁ hc₂) ≤ rank (.all A)
  | _, _, _, _, .ax _, _, _ => Nat.zero_le _
  | A, _, _, d₁, .andR _ d₂a d₂b, hc₁, hc₂ => by
    simp only [redCutAll, cutRank, cutRank_weak]
    have ha := cutRank_redCutAll A d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega)
    have hb := cutRank_redCutAll A d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega)
    omega
  | A, _, _, d₁, .orR1 _ d₂a, hc₁, hc₂ => by
    simpa [redCutAll, cutRank, cutRank_weak] using
      cutRank_redCutAll A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
  | A, _, _, d₁, .orR2 _ d₂a, hc₁, hc₂ => by
    simpa [redCutAll, cutRank, cutRank_weak] using
      cutRank_redCutAll A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
  | A, _, _, d₁, .exR _ t d₂a, hc₁, hc₂ => by
    unfold redCutAll; dsimp only; split
    · simp only [cutRank, cutRank_weak, subst0, rank_substF]
      have h1 := cutRank_invertAll A t d₁ hc₁
      have h2 := cutRank_redCutAll A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
      simp only [rank] at hc₁ h1 h2 ⊢; omega
    · simpa [cutRank, cutRank_weak] using
        cutRank_redCutAll A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂)
  | A, _, _, d₁, .allR _ d₂a, hc₁, hc₂ => by
    simp only [redCutAll, cutRank, cutRank_weak]
    have h := cutRank_redCutAll (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂a
      (by rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁)
      (by simp only [cutRank, rank, rank_substF] at hc₂ ⊢; exact hc₂)
    simpa [rank, rank_substF] using h
  | A, _, _, d₁, .ind D _ _ d₀ d₂s, hc₁, hc₂ => by
    simp only [redCutAll, cutRank, cutRank_weak]
    have h0 := cutRank_redCutAll A d₁ d₀ hc₁ (by simp only [cutRank] at hc₂; omega)
    have h1 := cutRank_redCutAll (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂s
      (by rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁)
      (by simp only [cutRank, rank, rank_substF] at hc₂ ⊢; omega)
    simp only [rank, rank_substF] at h1
    have h1' : cutRank (redCutAll (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂s _ _) ≤ rank (.all A) := h1
    simp only [cutRank] at hc₂; omega
  | A, _, _, d₁, .cut C d₂a d₂b, hc₁, hc₂ => by
    simp only [redCutAll, cutRank, cutRank_weak]
    have ha := cutRank_redCutAll A d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega)
    have hb := cutRank_redCutAll A d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega)
    simp only [cutRank] at hc₂; omega

theorem o_redCutAll_lt_power : ∀ (A : Form) {Γ₁ Γ₂ : List Form}
    (d₁ : Deriv Γ₁) (d₂ : Deriv Γ₂)
    (hc₁ : cutRank d₁ ≤ rank (.all A)) (hc₂ : cutRank d₂ ≤ rank (.all A))
    {γ : Code}, valid γ = true →
    less (o d₁) (power γ) = true → less (o d₂) (power γ) = true →
    less (o (redCutAll A d₁ d₂ hc₁ hc₂)) (power γ) = true
  | _, _, _, _, .ax _, _, _, _, _, _, ho₂ => by simpa [redCutAll, o] using ho₂
  | A, _, _, d₁, .andR _ d₂a d₂b, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂b))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    have hb_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂a))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAll_lt_power A d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ ha_lt)
        (o_redCutAll_lt_power A d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ hb_lt)) h1γ
  | A, _, _, d₁, .orR1 _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redCutAll_lt_power A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ ha_lt)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, _, _, d₁, .orR2 _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redCutAll_lt_power A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ ha_lt)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, _, _, d₁, .exR _ t d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    have hr₂ := o_redCutAll_lt_power A d₁ d₂a hc₁ (by simpa [cutRank] using hc₂) hγ ho₁ ha_lt
    unfold redCutAll; dsimp only; split
    · simp only [o, o_weak]
      have hI := less_of_le_of_lt (o_invertAll A t d₁ hc₁) ho₁
      exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
        (natAdd_lt_power (o_valid _) (o_valid _) hI hr₂) h1γ
    · simp only [o, o_weak]
      exact natAdd_lt_power (o_valid _) oneCode_valid hr₂ h1γ
  | A, _, _, d₁, .allR _ d₂a, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have ha_lt := less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) oneCode_valid (by decide)) ho₂
    have ho₁' : less (o (substD shiftSub d₁)) (power γ) = true := by rw [o_substD]; exact ho₁
    exact natAdd_lt_power (o_valid _) oneCode_valid
      (o_redCutAll_lt_power (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂a
        (by rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁)
        (by simp only [cutRank, rank, rank_substF] at hc₂ ⊢; exact hc₂) hγ ho₁' ha_lt)
      (oneCode_lt_power_of_o_lt hγ ho₁)
  | A, _, _, d₁, .ind _ _ _ d₀ d₂s, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have h0_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₀) (o_valid d₂s) (o_ne_zero d₂s))
      (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid (by decide))) ho₂
    have hs_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₀) (o_valid d₂s) (o_ne_zero d₀))
      (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid (by decide))) ho₂
    have hw_lt : less omegaCode (power γ) = true :=
      less_trans _ _ _ (lt_natAdd_left (natAdd_valid (o_valid d₀) (o_valid d₂s)) omegaCode_valid
        (natAdd_ne_zero (Or.inl (o_ne_zero d₀)))) ho₂
    have ho₁' : less (o (substD shiftSub d₁)) (power γ) = true := by rw [o_substD]; exact ho₁
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) omegaCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAll_lt_power A d₁ d₀ hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ h0_lt)
        (o_redCutAll_lt_power (substF (liftSub shiftSub) A) (substD shiftSub d₁) d₂s
          (by rw [cutRank_substD]; simp only [rank, rank_substF] at hc₁ ⊢; exact hc₁)
          (by simp only [cutRank, rank, rank_substF] at hc₂ ⊢; omega) hγ ho₁' hs_lt)) hw_lt
  | A, _, _, d₁, .cut _ d₂a d₂b, hc₁, hc₂, γ, hγ, ho₁, ho₂ => by
    simp only [redCutAll, o, o_weak]
    have h1γ := oneCode_lt_power_of_o_lt hγ ho₁
    have ha_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_right (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂b))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    have hb_lt := less_trans _ _ _ (less_trans _ _ _ (lt_natAdd_left (o_valid d₂a) (o_valid d₂b) (o_ne_zero d₂a))
      (lt_natAdd_right (natAdd_valid (o_valid d₂a) (o_valid d₂b)) oneCode_valid (by decide))) ho₂
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _)
        (o_redCutAll_lt_power A d₁ d₂a hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ ha_lt)
        (o_redCutAll_lt_power A d₁ d₂b hc₁ (by simp only [cutRank] at hc₂; omega) hγ ho₁ hb_lt)) h1γ

/-- Unified single-cut reduction for any formula `A` of rank `r`, reducing a cut on `A`
    between derivations of `cutRank ≤ rank A` into a derivation of `cutRank ≤ rank A`. -/
def redCut (A : Form) {Γ : List Form}
    (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ))
    (hc₁ : cutRank d₁ ≤ rank A) (hc₂ : cutRank d₂ ≤ rank A) : Deriv Γ :=
  match A, d₁, d₂, hc₁, hc₂ with
  | .eq t₁ t₂, d₁, d₂, hc₁, hc₂ =>
    have hc₁' : cutRank d₁ = 0 := by simp [rank] at hc₁; omega
    have hc₂' : cutRank d₂ = 0 := by simp [rank] at hc₂; omega
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX'')
      (redAtom (.eq t₁ t₂) rfl d₁ d₂ hc₁' hc₂')
  | .neq t₁ t₂, d₁, d₂, hc₁, hc₂ =>
    have hc₁' : cutRank d₁ = 0 := by simp [rank] at hc₁; omega
    have hc₂' : cutRank d₂ = 0 := by simp [rank] at hc₂; omega
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX'')
      (redAtom (.neq t₁ t₂) rfl d₁ d₂ hc₁' hc₂')
  | .and B C, d₁, d₂, hc₁, hc₂ =>
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX'')
      (redCutAnd B C d₁ d₂ hc₁ hc₂)
  | .or B C, d₁, d₂, hc₁, hc₂ =>
    have hc₁' : cutRank d₁ ≤ rank (.and (neg B) (neg C)) := by
      simp only [rank, rank_neg] at hc₁ ⊢; exact hc₁
    have hc₂' : cutRank d₂ ≤ rank (.and (neg B) (neg C)) := by
      simp only [rank, rank_neg] at hc₂ ⊢; exact hc₂
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''
        · exact (hne (by simp [neg_neg])).elim
        · exact hX'')
      (redCutAnd (neg B) (neg C) d₂ d₁ hc₂' hc₁')
  | .all B, d₁, d₂, hc₁, hc₂ =>
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX'')
      (redCutAll B d₁ d₂ hc₁ hc₂)
  | .ex B, d₁, d₂, hc₁, hc₂ =>
    have hc₁' : cutRank d₁ ≤ rank (.all (neg B)) := by
      simp only [rank, rank_neg] at hc₁ ⊢; exact hc₁
    have hc₂' : cutRank d₂ ≤ rank (.all (neg B)) := by
      simp only [rank, rank_neg] at hc₂ ⊢; exact hc₂
    weak (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''; exact (hne rfl).elim; exact hX''
      · obtain ⟨hX', hne⟩ := mem_rem.mp hX
        rcases List.mem_cons.mp hX' with rfl | hX''
        · exact (hne (by simp [neg_neg])).elim
        · exact hX'')
      (redCutAll (neg B) d₂ d₁ hc₂' hc₁')

theorem cutRank_redCut (A : Form) {Γ : List Form}
    (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ))
    (hc₁ : cutRank d₁ ≤ rank A) (hc₂ : cutRank d₂ ≤ rank A) :
    cutRank (redCut A d₁ d₂ hc₁ hc₂) ≤ rank A := by
  cases A with
  | eq t₁ t₂ => simp [redCut, cutRank_weak, cutRank_redAtom]
  | neq t₁ t₂ => simp [redCut, cutRank_weak, cutRank_redAtom]
  | and B C => simpa [redCut, cutRank_weak] using cutRank_redCutAnd B C d₁ d₂ hc₁ hc₂
  | or B C =>
    simp only [redCut, cutRank_weak]
    have h := cutRank_redCutAnd (neg B) (neg C) d₂ d₁
      (by simp only [rank, rank_neg] at hc₂ ⊢; exact hc₂)
      (by simp only [rank, rank_neg] at hc₁ ⊢; exact hc₁)
    simpa [rank, rank_neg] using h
  | all B => simpa [redCut, cutRank_weak] using cutRank_redCutAll B d₁ d₂ hc₁ hc₂
  | ex B =>
    simp only [redCut, cutRank_weak]
    have h := cutRank_redCutAll (neg B) d₂ d₁
      (by simp only [rank, rank_neg] at hc₂ ⊢; exact hc₂)
      (by simp only [rank, rank_neg] at hc₁ ⊢; exact hc₁)
    simpa [rank, rank_neg] using h

theorem o_redCut_lt_power (A : Form) {Γ : List Form}
    (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ))
    (hc₁ : cutRank d₁ ≤ rank A) (hc₂ : cutRank d₂ ≤ rank A)
    {γ : Code} (hγ : valid γ = true)
    (ho₁ : less (o d₁) (power γ) = true) (ho₂ : less (o d₂) (power γ) = true) :
    less (o (redCut A d₁ d₂ hc₁ hc₂)) (power γ) = true := by
  cases A with
  | eq t₁ t₂ =>
    simpa [redCut, o_weak] using o_redAtom_lt_power (.eq t₁ t₂) rfl d₁ d₂ _ _ hγ ho₁ ho₂
  | neq t₁ t₂ =>
    simpa [redCut, o_weak] using o_redAtom_lt_power (.neq t₁ t₂) rfl d₁ d₂ _ _ hγ ho₁ ho₂
  | and B C =>
    simpa [redCut, o_weak] using o_redCutAnd_lt_power B C d₁ d₂ hc₁ hc₂ hγ ho₁ ho₂
  | or B C =>
    simpa [redCut, o_weak] using o_redCutAnd_lt_power (neg B) (neg C) d₂ d₁ _ _ hγ ho₂ ho₁
  | all B =>
    simpa [redCut, o_weak] using o_redCutAll_lt_power B d₁ d₂ hc₁ hc₂ hγ ho₁ ho₂
  | ex B =>
    simpa [redCut, o_weak] using o_redCutAll_lt_power (neg B) d₂ d₁ _ _ hγ ho₂ ho₁

/-! ## Section 4: Total Cut-Rank Elimination (`elimOneRank`) and Unconditional `< ε₀` Descent -/

/-- Unfold an induction on `D` of rank `r` at numeral `k` using `redCut` at rank `r`,
    bundling its `cutRank ≤ r` invariant. -/
def unfoldIndAux (r : ℕ) (D : Form) (hD : rank D = r) {Γ : List Form}
    (d₀ : Deriv (subst0 (numeral 0) D :: Γ))
    (d₁ : Deriv (substF succ0Sub D :: neg D :: liftSeq Γ))
    (hc₀ : cutRank d₀ ≤ r) (hc₁ : cutRank d₁ ≤ r) :
    ∀ k : ℕ, { d' : Deriv (subst0 (numeral k) D :: Γ) // cutRank d' ≤ r }
  | 0 => ⟨d₀, hc₀⟩
  | k + 1 =>
    let dk := unfoldIndAux r D hD d₀ d₁ hc₀ hc₁ k
    let step_k := substD (sub0 (numeral k)) d₁
    have hrank : rank (subst0 (numeral k) D) = r := by simpa [subst0, rank_substF] using hD
    have hdk : cutRank dk.1 ≤ rank (subst0 (numeral k) D) := by rw [hrank]; exact dk.2
    have hstep : cutRank step_k ≤ rank (subst0 (numeral k) D) := by
      rw [hrank, cutRank_substD]; exact hc₁
    let dL := weak (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX)) dk.1
    let dR := weak (fun X hX => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp hY with rfl | hY
      · change subst0 (numeral k) (substF succ0Sub D) ∈ _
        rw [subst0_numeral_succ0]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hY with rfl | hY
        · simp only [substF_neg]; exact List.mem_cons_self
        · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hY
          change subst0 (numeral k) (liftF Z) ∈ _
          rw [subst0_lift_cancel]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ)) step_k
    have hdL : cutRank dL ≤ rank (subst0 (numeral k) D) := by rw [cutRank_weak]; exact hdk
    have hdR : cutRank dR ≤ rank (subst0 (numeral k) D) := by rw [cutRank_weak]; exact hstep
    ⟨redCut (subst0 (numeral k) D) dL dR hdL hdR, by
      have h := cutRank_redCut (subst0 (numeral k) D) dL dR hdL hdR
      simpa [subst0, rank_substF, hD] using h⟩

/-- Unfold an induction on `D` of rank `r` at numeral `k` using `redCut` at rank `r`. -/
def unfoldInd (r : ℕ) (D : Form) (hD : rank D = r) {Γ : List Form}
    (d₀ : Deriv (subst0 (numeral 0) D :: Γ))
    (d₁ : Deriv (substF succ0Sub D :: neg D :: liftSeq Γ))
    (hc₀ : cutRank d₀ ≤ r) (hc₁ : cutRank d₁ ≤ r) (k : ℕ) :
    Deriv (subst0 (numeral k) D :: Γ) :=
  (unfoldIndAux r D hD d₀ d₁ hc₀ hc₁ k).1

/-- `unfoldInd` preserves `cutRank ≤ r`. -/
theorem cutRank_unfoldInd (r : ℕ) (D : Form) (hD : rank D = r) {Γ : List Form}
    (d₀ : Deriv (subst0 (numeral 0) D :: Γ))
    (d₁ : Deriv (substF succ0Sub D :: neg D :: liftSeq Γ))
    (hc₀ : cutRank d₀ ≤ r) (hc₁ : cutRank d₁ ≤ r) (k : ℕ) :
    cutRank (unfoldInd r D hD d₀ d₁ hc₀ hc₁ k) ≤ r :=
  (unfoldIndAux r D hD d₀ d₁ hc₀ hc₁ k).2

/-- `unfoldInd` stays strictly below `power γ` whenever both premises do. -/
theorem o_unfoldInd_lt_power (r : ℕ) (D : Form) (hD : rank D = r) {Γ : List Form}
    (d₀ : Deriv (subst0 (numeral 0) D :: Γ))
    (d₁ : Deriv (substF succ0Sub D :: neg D :: liftSeq Γ))
    (hc₀ : cutRank d₀ ≤ r) (hc₁ : cutRank d₁ ≤ r)
    {γ : Code} (hγ : valid γ = true)
    (ho₀ : less (o d₀) (power γ) = true) (ho₁ : less (o d₁) (power γ) = true) :
    ∀ k : ℕ, less (o (unfoldInd r D hD d₀ d₁ hc₀ hc₁ k)) (power γ) = true
  | 0 => ho₀
  | k + 1 => by
    simp only [unfoldInd, unfoldIndAux]
    apply o_redCut_lt_power _ _ _ _ _ hγ
    · rw [o_weak]; exact o_unfoldInd_lt_power r D hD d₀ d₁ hc₀ hc₁ hγ ho₀ ho₁ k
    · rw [o_weak, o_substD]; exact ho₁

/-- Total, computable one-rank cut-and-induction elimination with bundled `cutRank ≤ r`. -/
def elimOneRankAux (r : ℕ) :
    ∀ {Γ : List Form} (d : Deriv Γ), cutRank d ≤ r + 1 → { d' : Deriv Γ // cutRank d' ≤ r }
  | _, .ax h, _ => ⟨.ax h, Nat.zero_le _⟩
  | _, .andR h d₁ d₂, hr =>
    let r₁ := elimOneRankAux r d₁ (by simp only [cutRank] at hr; omega)
    let r₂ := elimOneRankAux r d₂ (by simp only [cutRank] at hr; omega)
    ⟨.andR h r₁.1 r₂.1, by simp only [cutRank]; have := r₁.2; have := r₂.2; omega⟩
  | _, .orR1 h d₁, hr =>
    let r₁ := elimOneRankAux r d₁ (by simpa [cutRank] using hr)
    ⟨.orR1 h r₁.1, r₁.2⟩
  | _, .orR2 h d₁, hr =>
    let r₁ := elimOneRankAux r d₁ (by simpa [cutRank] using hr)
    ⟨.orR2 h r₁.1, r₁.2⟩
  | _, .exR h t d₁, hr =>
    let r₁ := elimOneRankAux r d₁ (by simpa [cutRank] using hr)
    ⟨.exR h t r₁.1, r₁.2⟩
  | _, .allR h d₁, hr =>
    let r₁ := elimOneRankAux r d₁ (by simpa [cutRank] using hr)
    ⟨.allR h r₁.1, r₁.2⟩
  | _, .ind D n h d₀ d₁, hr =>
    if hlt : rank D < r then
      let r₀ := elimOneRankAux r d₀ (by simp only [cutRank] at hr; omega)
      let r₁ := elimOneRankAux r d₁ (by simp only [cutRank] at hr; omega)
      ⟨.ind D n h r₀.1 r₁.1, by simp only [cutRank]; have := r₀.2; have := r₁.2; omega⟩
    else
      let r₀ := elimOneRankAux r d₀ (by simp only [cutRank] at hr; omega)
      let r₁ := elimOneRankAux r d₁ (by simp only [cutRank] at hr; omega)
      have hD : rank D = r := by simp only [cutRank] at hr; omega
      ⟨weak (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact h
          · exact hX) (unfoldInd r D hD r₀.1 r₁.1 r₀.2 r₁.2 n),
        by rw [cutRank_weak]; exact cutRank_unfoldInd r D hD r₀.1 r₁.1 r₀.2 r₁.2 n⟩
  | _, .cut A d₁ d₂, hr =>
    if hlt : rank A < r then
      let r₁ := elimOneRankAux r d₁ (by simp only [cutRank] at hr; omega)
      let r₂ := elimOneRankAux r d₂ (by simp only [cutRank] at hr; omega)
      ⟨.cut A r₁.1 r₂.1, by simp only [cutRank]; have := r₁.2; have := r₂.2; omega⟩
    else
      let r₁ := elimOneRankAux r d₁ (by simp only [cutRank] at hr; omega)
      let r₂ := elimOneRankAux r d₂ (by simp only [cutRank] at hr; omega)
      have hA : rank A = r := by simp only [cutRank] at hr; omega
      have hc₁ : cutRank r₁.1 ≤ rank A := by rw [hA]; exact r₁.2
      have hc₂ : cutRank r₂.1 ≤ rank A := by rw [hA]; exact r₂.2
      ⟨redCut A r₁.1 r₂.1 hc₁ hc₂, by
        have h := cutRank_redCut A r₁.1 r₂.1 hc₁ hc₂; omega⟩
termination_by _ d _ => sizeOf d

/-- Total, computable one-rank cut-and-induction elimination:
    lowers any derivation of `cutRank d ≤ r + 1` to `cutRank ≤ r` with `o < ω^(o d)`. -/
def elimOneRank (r : ℕ) {Γ : List Form} (d : Deriv Γ) (hr : cutRank d ≤ r + 1) : Deriv Γ :=
  (elimOneRankAux r d hr).1

/-- `elimOneRank r` lowers `cutRank` to at most `r`. -/
theorem cutRank_elimOneRank (r : ℕ) {Γ : List Form} (d : Deriv Γ) (hr : cutRank d ≤ r + 1) :
    cutRank (elimOneRank r d hr) ≤ r :=
  (elimOneRankAux r d hr).2

/-- `elimOneRank r` satisfies the exact exponential bound `o (elimOneRank r d) < ω^(o d)`
    in `EffectiveSelfIndexedEpsilon.less`. -/
theorem o_elimOneRank_lt_power (r : ℕ) :
    ∀ {Γ : List Form} (d : Deriv Γ) (hr : cutRank d ≤ r + 1),
    less (o (elimOneRank r d hr)) (power (o d)) = true
  | _, .ax _, _ => by
    simp only [elimOneRank, elimOneRankAux, o]
    exact lt_power_self oneCode_valid (by simp [belowEps0, oneCode, less])
  | _, .andR _ d₁ d₂, hr => by
    simp only [elimOneRank, elimOneRankAux, o]
    have hd1 : less (o d₁) (natAdd (natAdd (o d₁) (o d₂)) oneCode) = true :=
      less_trans _ _ _ (lt_natAdd_right (o_valid d₁) (o_valid d₂) (o_ne_zero d₂))
        (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
    have hd2 : less (o d₂) (natAdd (natAdd (o d₁) (o d₂)) oneCode) = true :=
      less_trans _ _ _ (lt_natAdd_left (o_valid d₁) (o_valid d₂) (o_ne_zero d₁))
        (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd1)
    have h2 := less_trans _ _ _ (o_elimOneRank_lt_power r d₂ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd2)
    have h1p : less oneCode (power (natAdd (natAdd (o d₁) (o d₂)) oneCode)) = true :=
      oneCode_lt_power (natAdd_ne_zero (Or.inr oneCode_ne_zero))
    exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
      (natAdd_lt_power (o_valid _) (o_valid _) h1 h2) h1p
  | _, .orR1 _ d₁, hr => by
    simp only [elimOneRank, elimOneRankAux, o]
    have hd1 := lt_natAdd_right (o_valid d₁) oneCode_valid oneCode_ne_zero
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simpa [cutRank] using hr))
      ((less_power_power _ _).trans hd1)
    have h1p : less oneCode (power (natAdd (o d₁) oneCode)) = true :=
      oneCode_lt_power (natAdd_ne_zero (Or.inr oneCode_ne_zero))
    exact natAdd_lt_power (o_valid _) oneCode_valid h1 h1p
  | _, .orR2 _ d₁, hr => by
    simp only [elimOneRank, elimOneRankAux, o]
    have hd1 := lt_natAdd_right (o_valid d₁) oneCode_valid oneCode_ne_zero
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simpa [cutRank] using hr))
      ((less_power_power _ _).trans hd1)
    have h1p : less oneCode (power (natAdd (o d₁) oneCode)) = true :=
      oneCode_lt_power (natAdd_ne_zero (Or.inr oneCode_ne_zero))
    exact natAdd_lt_power (o_valid _) oneCode_valid h1 h1p
  | _, .exR _ _ d₁, hr => by
    simp only [elimOneRank, elimOneRankAux, o]
    have hd1 := lt_natAdd_right (o_valid d₁) oneCode_valid oneCode_ne_zero
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simpa [cutRank] using hr))
      ((less_power_power _ _).trans hd1)
    have h1p : less oneCode (power (natAdd (o d₁) oneCode)) = true :=
      oneCode_lt_power (natAdd_ne_zero (Or.inr oneCode_ne_zero))
    exact natAdd_lt_power (o_valid _) oneCode_valid h1 h1p
  | _, .allR _ d₁, hr => by
    simp only [elimOneRank, elimOneRankAux, o]
    have hd1 := lt_natAdd_right (o_valid d₁) oneCode_valid oneCode_ne_zero
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simpa [cutRank] using hr))
      ((less_power_power _ _).trans hd1)
    have h1p : less oneCode (power (natAdd (o d₁) oneCode)) = true :=
      oneCode_lt_power (natAdd_ne_zero (Or.inr oneCode_ne_zero))
    exact natAdd_lt_power (o_valid _) oneCode_valid h1 h1p
  | _, .ind D n h d₀ d₁, hr => by
    have hγv := o_valid (.ind D n h d₀ d₁)
    have hγb := o_belowEps0 (.ind D n h d₀ d₁)
    have hd0 : less (o d₀) (o (.ind D n h d₀ d₁)) = true :=
      less_trans _ _ _ (lt_natAdd_right (o_valid d₀) (o_valid d₁) (o_ne_zero d₁))
        (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid (by decide))
    have hd1 : less (o d₁) (o (.ind D n h d₀ d₁)) = true :=
      less_trans _ _ _ (lt_natAdd_left (o_valid d₀) (o_valid d₁) (o_ne_zero d₀))
        (lt_natAdd_right (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid (by decide))
    have h0 := less_trans _ _ _ (o_elimOneRank_lt_power r d₀ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd0)
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd1)
    have hw : less omegaCode (power (o (.ind D n h d₀ d₁))) = true :=
      less_trans _ _ _
        (lt_natAdd_left (natAdd_valid (o_valid d₀) (o_valid d₁)) omegaCode_valid
          (natAdd_ne_zero (Or.inl (o_ne_zero d₀))))
        (lt_power_self hγv hγb)
    unfold elimOneRank elimOneRankAux; dsimp only; split
    · simp only [o]
      exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) omegaCode_valid
        (natAdd_lt_power (o_valid _) (o_valid _) h0 h1) hw
    · rw [o_weak]
      exact o_unfoldInd_lt_power r D _ _ _ _ _ hγv h0 h1 n
  | _, .cut A d₁ d₂, hr => by
    have hγv := o_valid (.cut A d₁ d₂)
    have hd1 : less (o d₁) (o (.cut A d₁ d₂)) = true :=
      less_trans _ _ _ (lt_natAdd_right (o_valid d₁) (o_valid d₂) (o_ne_zero d₂))
        (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
    have hd2 : less (o d₂) (o (.cut A d₁ d₂)) = true :=
      less_trans _ _ _ (lt_natAdd_left (o_valid d₁) (o_valid d₂) (o_ne_zero d₁))
        (lt_natAdd_right (natAdd_valid (o_valid d₁) (o_valid d₂)) oneCode_valid (by decide))
    have h1 := less_trans _ _ _ (o_elimOneRank_lt_power r d₁ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd1)
    have h2 := less_trans _ _ _ (o_elimOneRank_lt_power r d₂ (by simp only [cutRank] at hr; omega))
      ((less_power_power _ _).trans hd2)
    have h1p := oneCode_lt_power (o_ne_zero (.cut A d₁ d₂))
    unfold elimOneRank elimOneRankAux; dsimp only; split
    · simp only [o]
      exact natAdd_lt_power (natAdd_valid (o_valid _) (o_valid _)) oneCode_valid
        (natAdd_lt_power (o_valid _) (o_valid _) h1 h2) h1p
    · exact o_redCut_lt_power A _ _ _ _ hγv h1 h2

theorem iterPower_power (k : ℕ) (a : Code) :
    iterPower k (power a) = iterPower (k + 1) a := rfl

theorem iterPower_le_of_k_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a : Code}
    (ha : valid a = true) (hba : belowEps0 a = true) :
    le (iterPower k₁ a) (iterPower k₂ a) = true := by
  induction hk with
  | refl => exact EffectiveSelfIndexedEpsilonOrder.le_refl (iterPower k₁ a)
  | @step m _ ih =>
    have hstep : le (iterPower m a) (iterPower (m + 1) a) = true :=
      le_of_less (iterPower_lt_of_lt m (lt_power_self ha hba))
    exact EffectiveSelfIndexedEpsilonOrder.le_trans ih hstep

/-- Total, computable Gentzen reduction step on any closed derivation of the empty sequent `[]`. -/
def step (d : Deriv []) : Deriv [] :=
  have hpos : 0 < cutRank d := no_zero_rank_proof_of_bot d
  elimOneRank (cutRank d - 1) d (by omega)

/-- Unconditional strict descent of `paOrd` under `step`, measured directly by
    `EffectiveSelfIndexedEpsilon.less`. -/
theorem paOrd_step_lt (d : Deriv []) :
    less (paOrd (step d)) (paOrd d) = true := by
  have hpos : 0 < cutRank d := no_zero_rank_proof_of_bot d
  have hcr : cutRank (step d) ≤ cutRank d - 1 := cutRank_elimOneRank (cutRank d - 1) d (by omega)
  have ho : less (o (step d)) (power (o d)) = true := o_elimOneRank_lt_power (cutRank d - 1) d (by omega)
  have hle : le (iterPower (cutRank (step d)) (o (step d)))
      (iterPower (cutRank d - 1) (o (step d))) = true :=
    iterPower_le_of_k_le hcr (o_valid (step d)) (o_belowEps0 (step d))
  have hlt : less (iterPower (cutRank d - 1) (o (step d)))
      (iterPower (cutRank d - 1) (power (o d))) = true :=
    iterPower_lt_of_lt (cutRank d - 1) ho
  have heq : iterPower (cutRank d - 1) (power (o d)) = paOrd d := by
    rw [iterPower_power, show cutRank d - 1 + 1 = cutRank d by omega]; rfl
  rw [← heq]
  exact less_of_le_of_lt hle hlt

/-- Iterated reduction sequence of codes below `ε₀` starting from any `d : Deriv []`. -/
def descentSeq (d : Deriv []) (n : ℕ) : Code :=
  paOrd (step^[n] d)

theorem descentSeq_valid (d : Deriv []) (n : ℕ) :
    valid (descentSeq d n) = true :=
  paOrd_valid (step^[n] d)

theorem descentSeq_belowEps0 (d : Deriv []) (n : ℕ) :
    belowEps0 (descentSeq d n) = true :=
  paOrd_belowEps0 (step^[n] d)

theorem descentSeq_strict (d : Deriv []) (n : ℕ) :
    less (descentSeq d (n + 1)) (descentSeq d n) = true := by
  simp only [descentSeq, Function.iterate_succ_apply']
  exact paOrd_step_lt (step^[n] d)

/-- Unconditional Gentzen consistency theorem for this sequent calculus:
    well-foundedness of `EffectiveSelfIndexedEpsilon.less` on valid codes below `ε₀`
    rules out any derivation `d : Deriv []`. -/
theorem pa_consistent_of_eps0_wf
    (hwf : WellFounded (fun a b : {c : Code // valid c = true ∧ belowEps0 c = true} =>
      less a.1 b.1 = true)) :
    IsEmpty (Deriv []) := by
  refine ⟨fun d => ?_⟩
  let f : ℕ → {c : Code // valid c = true ∧ belowEps0 c = true} :=
    fun n => ⟨descentSeq d n, descentSeq_valid d n, descentSeq_belowEps0 d n⟩
  have hdesc : ∀ n, less (f (n + 1)).1 (f n).1 = true := fun n => descentSeq_strict d n
  have hacc : ∀ x, Acc (fun a b : {c : Code // valid c = true ∧ belowEps0 c = true} =>
      less a.1 b.1 = true) x → ∀ n, f n = x → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro n hn
      exact ih (f (n + 1)) (hn ▸ hdesc n) (n + 1) rfl
  exact hacc (f 0) (hwf.apply (f 0)) 0 rfl


/-! ### 5. Concrete Verification: Dot's Commutation Example, `R1Calculator` Checks, and Axiom Audit -/

section ConcreteVerification

private def dotP : Form := .eq .zero .zero
private def dotB : Form := .eq .zero (.succ .zero)
private def dotCtx : List Form := [.or dotP dotB]

private def dotD1 : Deriv (dotP :: dotCtx) :=
  .orR1 (A := dotP) (B := dotB) (by simp [dotCtx])
    (.ax (fun _ => ⟨dotP, by simp, rfl⟩))

private def dotD2 : Deriv (neg dotP :: dotCtx) :=
  .orR1 (A := dotP) (B := dotB) (by simp [dotCtx])
    (.ax (fun _ => ⟨dotP, by simp, rfl⟩))

/-- Dot's atomic-cut-over-two-`orR1` derivation (`cutRank = 1`, `o = 5`, `paOrd = ω^5`). -/
def dotExample : Deriv dotCtx :=
  .cut dotP dotD1 dotD2

theorem dotExample_cutRank : cutRank dotExample = 1 := rfl

theorem dotExample_o : o dotExample = .node .zero 5 .zero := by
  simp only [dotExample, dotD1, dotD2, o]
  have h2 : natAdd oneCode oneCode = .node .zero 2 .zero := by
    rw [natAdd]; simp [oneCode, Code.head, Code.coeff, Code.tail, less, makeNode, natAdd_zero_left]
  have h4 : natAdd (.node .zero 2 .zero) (.node .zero 2 .zero) = .node .zero 4 .zero := by
    rw [natAdd]; simp [Code.head, Code.coeff, Code.tail, less, makeNode, natAdd_zero_left]
  have h5 : natAdd (.node .zero 4 .zero) oneCode = .node .zero 5 .zero := by
    rw [natAdd]; simp [oneCode, Code.head, Code.coeff, Code.tail, less, makeNode, natAdd_zero_left]
  rw [h2, h4, h5]

theorem dotExample_paOrd : paOrd dotExample = power (.node .zero 5 .zero) := by
  simp only [paOrd, dotExample_cutRank, dotExample_o, iterPower]

/-- Eliminating rank-0 cuts via `elimOneRank 0` yields a cut-free derivation with
    `paOrd < ω^5 = paOrd dotExample`. -/
def dotExampleReduced : Deriv dotCtx :=
  elimOneRank 0 dotExample (by decide)

theorem dotExampleReduced_cutRank : cutRank dotExampleReduced = 0 :=
  Nat.le_zero.mp (cutRank_elimOneRank 0 dotExample (by decide))

theorem dotExampleReduced_paOrd_lt :
    less (paOrd dotExampleReduced) (paOrd dotExample) = true := by
  have hcr : cutRank dotExampleReduced = 0 := dotExampleReduced_cutRank
  have ho : less (o dotExampleReduced) (power (o dotExample)) = true :=
    o_elimOneRank_lt_power 0 dotExample (by decide)
  simpa [paOrd, hcr, dotExample_cutRank, iterPower] using ho

-- `R1Calculator` checks (`by decide`) for the `< ε₀` landmarks appearing in the memo:
-- `1`, `ω`, `ω^5`, and `ω^(ω + 2)`.
theorem r1calc_endpoint_one :
    R1Calculator.endpoint 1 = 1 := by decide

theorem r1calc_endpoint_omega :
    R1Calculator.endpoint ONote.omega = ONote.omega + 1 := by decide

theorem r1calc_endpoint_omega5 :
    R1Calculator.endpoint (.oadd (ONote.ofNat 5) 1 0) =
      .oadd (ONote.ofNat 5) 1 (ONote.ofNat 5) := by decide

theorem r1calc_intervalCheck_omega5 :
    R1Calculator.intervalCheck
      (NONote.mk (.oadd (ONote.ofNat 5) 1 0))
      (R1Calculator.endpointNF (NONote.mk (.oadd (ONote.ofNat 5) 1 0))) = true := by decide

theorem r1calc_endpoint_omega_omega_plus_2 :
    R1Calculator.endpoint (.oadd (.oadd 1 1 (ONote.ofNat 2)) 1 0) =
      .oadd (.oadd 1 1 (ONote.ofNat 2)) 1 (.oadd 1 1 (ONote.ofNat 3)) := by decide

end ConcreteVerification

#print axioms cutRank_elimOneRank
#print axioms o_elimOneRank_lt_power
#print axioms paOrd_step_lt
#print axioms descentSeq_valid
#print axioms descentSeq_belowEps0
#print axioms descentSeq_strict
#print axioms pa_consistent_of_eps0_wf
#print axioms dotExampleReduced_paOrd_lt

end LogicUnity.CrossRepo.PaUseUnconditionalDescent
