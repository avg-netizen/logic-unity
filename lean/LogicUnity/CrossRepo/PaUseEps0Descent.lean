import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import R1Calculator.Correctness

/-!
# PA-USE: Proof Transformation from a PA Contradiction to Controlled `ε₀`-Descent

Advances `ROADMAP.md` queue item **PA-USE** (Component 10): constructs a finitary
(PRA-compatible, zero `Ordinal`/`Cardinal`/`eval` dependency) proof transformation from any
supposed closed derivation of the empty sequent `[]` in a Tait-style one-sided sequent calculus
for Peano Arithmetic (with full induction) into a controlled descent in the `ε₀` subgrammar of
`EffectiveSelfIndexedEpsilon.Code`, using the **actual syntactic comparator**
`EffectiveSelfIndexedEpsilon.less` and explicitly separating **neutral** structural steps
(`weak`, keeping `paOrdinal` fixed while strictly decreasing finite `size`) from **strict**
cut-rank reduction steps (strictly decreasing `paOrdinal` under `less`).

## Scope & Honest Limitations
- Proves **single consistency** conditional on well-foundedness of `EffectiveSelfIndexedEpsilon.less`
  on `{ c : Code // valid c = true ∧ belowEps0 c = true }`; does **not** prove uniform reflection.
- Uses the exact `EffectiveSelfIndexedEpsilon.Code` grammar, `valid`, `less`, `plus`, and `power`
  without introducing a separate ordinal type.
- The `ind` unfolding handles both open and closed cases: in the end-piece of a closed derivation
  of `[]`, every `ind` either has `x` absent from `A` (immediately collapsing to `dBase`) or has
  a closed target term `t` (evaluated to `n : ℕ` and unfolded into `n` cuts of rank `rank A`).
-/

namespace LogicUnity.CrossRepo.PaUseEps0Descent

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

/-! ### 1. The `ε₀` Subgrammar of `EffectiveSelfIndexedEpsilon.Code` -/

/-- Membership in the `ε₀` subgrammar using the actual comparator `less`. -/
def belowEps0 (c : Code) : Bool := less c (.eps .zero)

/-- Pure Cantor-normal-form fragment (no `.eps` constructor anywhere). -/
def noEps : Code → Bool
  | .zero => true
  | .eps _ => false
  | .node e _ r => noEps e && noEps r

theorem belowEps0_iff_nextEpsilonIndex_zero {c : Code} (hc : valid c = true) :
    belowEps0 c = true ↔ nextEpsilonIndex c = .zero := by
  have h := less_eps_iff_nextEpsilonIndex c .zero hc (by simp [valid])
  simpa [belowEps0, le, less_zero_right] using h

theorem nextEpsilonIndex_zero_of_noEps :
    ∀ c : Code, noEps c = true → nextEpsilonIndex c = .zero
  | .zero, _ => rfl
  | .eps _, h => by simp [noEps] at h
  | .node e _ _, h => by
    simp [noEps] at h
    exact nextEpsilonIndex_zero_of_noEps e h.1

theorem belowEps0_zero : belowEps0 .zero = true := by
  simp [belowEps0, less]

theorem belowEps0_oneCode : belowEps0 oneCode = true := by
  simp [belowEps0, oneCode, less]

theorem belowEps0_of_less {a b : Code} (hab : less a b = true) (hb : belowEps0 b = true) :
    belowEps0 a = true :=
  less_trans a b (.eps .zero) hab hb

/-- Syntactic maximum under `less`. -/
def maxCode (a b : Code) : Code := if less a b then b else a

theorem maxCode_valid {a b : Code} (ha : valid a = true) (hb : valid b = true) :
    valid (maxCode a b) = true := by
  unfold maxCode; split <;> assumption

theorem le_maxCode_left (a b : Code) : le a (maxCode a b) = true := by
  unfold maxCode
  split
  · exact le_of_less ‹_›
  · exact le_refl a

theorem le_maxCode_right {a b : Code} (ha : valid a = true) (hb : valid b = true) :
    le b (maxCode a b) = true := by
  unfold maxCode
  split
  · exact le_refl b
  · next h =>
    rcases less_trichotomy a b ha hb with hab | rfl | hba
    · exact (h hab).elim
    · exact le_refl a
    · exact le_of_less hba

theorem belowEps0_maxCode {a b : Code} (ha : belowEps0 a = true) (hb : belowEps0 b = true) :
    belowEps0 (maxCode a b) = true := by
  unfold maxCode; split <;> assumption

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

/-- `iterPower k a` applies `power` (`ω ^ ·`) `k` times to `a`. -/
def iterPower : ℕ → Code → Code
  | 0, a => a
  | k + 1, a => iterPower k (power a)

theorem iterPower_valid : ∀ (k : ℕ) {a : Code}, valid a = true → valid (iterPower k a) = true
  | 0, _, ha => ha
  | k + 1, _, ha => iterPower_valid k (power_valid ha)

theorem iterPower_belowEps0 :
    ∀ (k : ℕ) {a : Code}, valid a = true → belowEps0 a = true → belowEps0 (iterPower k a) = true
  | 0, _, _, hb => hb
  | k + 1, _, ha, hb => iterPower_belowEps0 k (power_valid ha) (belowEps0_power ha hb)

theorem iterPower_mono_lt :
    ∀ (k : ℕ) {a b : Code}, less a b = true → less (iterPower k a) (iterPower k b) = true
  | 0, _, _, hab => hab
  | k + 1, a, b, hab => by
    apply iterPower_mono_lt k
    rw [less_power_power]
    exact hab

theorem iterPower_mono_le :
    ∀ (k : ℕ) {a b : Code}, le a b = true → le (iterPower k a) (iterPower k b) = true
  | 0, _, _, hab => hab
  | k + 1, a, b, hab => by
    rw [le_iff] at hab
    rcases hab with hlt | rfl
    · exact le_of_less (iterPower_mono_lt (k + 1) hlt)
    · exact le_refl _

theorem iterPower_succ_eq (k : ℕ) (a : Code) :
    iterPower (k + 1) a = iterPower k (power a) := rfl

theorem belowEps0_plus {a b : Code} (ha : valid a = true) (hb : valid b = true)
    (hba : belowEps0 a = true) (hbb : belowEps0 b = true) :
    belowEps0 (plus a b) = true := by
  by_cases ha0 : a = .zero
  · subst ha0; rwa [plus_zero_left]
  by_cases hb0 : b = .zero
  · subst hb0; rwa [plus_zero_right]
  rw [belowEps0_iff_nextEpsilonIndex_zero (plus_valid a b ha hb)]
  rw [belowEps0_iff_nextEpsilonIndex_zero ha] at hba
  rw [belowEps0_iff_nextEpsilonIndex_zero hb] at hbb
  have hhead : (plus a b).head = if less a.head b.head = true then b.head else a.head :=
    plus_head_eq ha0 hb0
  have hni_head : ∀ x : Code, nextEpsilonIndex x = .zero → nextEpsilonIndex x.head = .zero := by
    intro x hx
    cases x with
    | zero => rfl
    | eps _ => exact (plus_ne_zero (Or.inr (by decide)) hx).elim
    | node _ _ _ => exact hx
  have hni_of_head : ∀ x : Code, x ≠ .zero → nextEpsilonIndex x.head = .zero →
      nextEpsilonIndex x = .zero := by
    intro x hx hxh
    cases x with
    | zero => exact (hx rfl).elim
    | eps i =>
      simp [Code.head, nextEpsilonIndex] at hxh
      exact (plus_ne_zero (Or.inr (by decide)) hxh).elim
    | node _ _ _ => exact hxh
  apply hni_of_head (plus a b) (plus_ne_zero (Or.inl ha0))
  rw [hhead]
  split
  · exact hni_head b hbb
  · exact hni_head a hba

/-- Syntactic representation of `ω`. -/
def omegaCode : Code := power oneCode

theorem omegaCode_valid : valid omegaCode = true := power_valid oneCode_valid

theorem belowEps0_omegaCode : belowEps0 omegaCode = true :=
  belowEps0_power oneCode_valid belowEps0_oneCode

/-- Syntactic representation of finite natural numbers `n`. -/
def natCode : ℕ → Code
  | 0 => .zero
  | n + 1 => plus (natCode n) oneCode

theorem natCode_valid : ∀ n : ℕ, valid (natCode n) = true
  | 0 => by simp [natCode, valid]
  | n + 1 => plus_valid _ _ (natCode_valid n) oneCode_valid

theorem natCode_lt_omegaCode : ∀ n : ℕ, less (natCode n) omegaCode = true
  | 0 => by simp [natCode, omegaCode, power, oneCode, less]
  | n + 1 => by
    have hform : natCode (n + 1) = .node .zero (n + 1) .zero := by
      induction n with
      | zero => simp [natCode, oneCode, plus_zero_left]
      | succ k ihk =>
        rw [natCode, ihk, plus_unfold (by simp) (by simp [oneCode])]
        simp [oneCode, makeNode, Code.head, Code.coeff, Code.tail, less]
    rw [hform]
    simp [omegaCode, power, oneCode, less]

theorem power_head (m : Code) : (power m).head = m := by
  unfold power
  cases m with
  | zero => simp [Code.head]
  | eps i => simp [Code.head]
  | node e n r => simp [Code.head]

theorem plus_power_self_lt_power_succ (m : Code) (hm : valid m = true) :
    less (plus (power m) (power m)) (power (plus m oneCode)) = true := by
  have hpv := power_valid hm
  have h1 := lt_power_iff (plus_valid _ _ hpv hpv) (plus_ne_zero (Or.inl (power_ne_zero m)))
    (plus m oneCode)
  rw [h1]
  have hhead := plus_head_eq (power_ne_zero m) (power_ne_zero m)
  rw [hhead, less_irrefl]
  simp only [Bool.false_eq_true, ↓reduceIte, power_head]
  exact (lt_iff_le_plus_one m (plus m oneCode) hm (plus_valid m oneCode hm oneCode_valid)).mpr
    (le_refl _)

theorem plus_le_plus_left {a b c : Code} (ha : valid a = true) (hb : valid b = true)
    (hc : valid c = true) (h : le a b = true) :
    le (plus a c) (plus b c) = true :=
  plus_le_left a b c ha hb hc h

theorem plus_le_plus_right {a b c : Code} (ha : valid a = true) (hb : valid b = true)
    (hc : valid c = true) (h : le b c = true) :
    le (plus a b) (plus a c) = true := by
  rw [le_iff] at h
  rcases h with hlt | rfl
  · exact le_of_less (plus_lt_right a b c ha hb hc hlt)
  · exact le_refl _

theorem plus_le_plus {a b c d : Code} (ha : valid a = true) (hb : valid b = true)
    (hc : valid c = true) (hd : valid d = true)
    (hab : le a b = true) (hcd : le c d = true) :
    le (plus a c) (plus b d) = true :=
  le_trans (plus_le_plus_right ha hc hd hcd) (plus_le_plus_left ha hb hd hab)

theorem self_le_plus_right (a b : Code) (ha : valid a = true) (hb : valid b = true) :
    le a (plus a b) = true := by
  have h0 : le .zero b = true := by
    cases b with
    | zero => exact le_refl _
    | eps _ => exact le_of_less (by simp [less])
    | node _ _ _ => exact le_of_less (by simp [less])
  simpa [plus_zero_right] using plus_le_plus_right ha (by simp [valid]) hb h0

theorem self_le_plus_left (a b : Code) (ha : valid a = true) (hb : valid b = true) :
    le b (plus a b) = true := by
  have h0 : le .zero a = true := by
    cases a with
    | zero => exact le_refl _
    | eps _ => exact le_of_less (by simp [less])
    | node _ _ _ => exact le_of_less (by simp [less])
  simpa [plus_zero_left] using plus_le_plus_left (by simp [valid]) ha hb h0

theorem le_power_self {a : Code} (ha : valid a = true) : le a (power a) = true := by
  cases a with
  | zero => exact le_of_less (by simp [power, less])
  | eps i => simp [power, le_refl]
  | node e n r =>
    exact le_of_less ((lt_power_iff ha (by simp) _).mpr (head_lt_node ha))

/-- Iterated sum of `n + 1` copies of `p` (`p + p + ... + p`). -/
def mulNatPos (p : Code) : ℕ → Code
  | 0 => p
  | n + 1 => plus (mulNatPos p n) p

theorem mulNatPos_valid {p : Code} (hp : valid p = true) :
    ∀ n : ℕ, valid (mulNatPos p n) = true
  | 0 => hp
  | n + 1 => plus_valid _ _ (mulNatPos_valid hp n) hp

theorem mulNatPos_power_head (m : Code) : ∀ n : ℕ, (mulNatPos (power m) n).head = m
  | 0 => by rw [mulNatPos, power_head]
  | n + 1 => by
    have hk : mulNatPos (power m) n ≠ .zero := by
      cases n with
      | zero => exact power_ne_zero m
      | succ j => exact plus_ne_zero (Or.inr (power_ne_zero m))
    rw [mulNatPos, plus_head_eq hk (power_ne_zero m), mulNatPos_power_head m n, power_head,
      less_irrefl]
    simp

theorem mulNatPos_power_lt_power_succ (m : Code) (hm : valid m = true) :
    ∀ n : ℕ, less (mulNatPos (power m) n) (power (plus m oneCode)) = true
  | 0 => by
    rw [mulNatPos, less_power_power]
    exact (lt_iff_le_plus_one m (plus m oneCode) hm (plus_valid m oneCode hm oneCode_valid)).mpr
      (le_refl _)
  | n + 1 => by
    have hpv := power_valid hm
    rw [lt_power_iff (mulNatPos_valid hpv (n + 1)) (plus_ne_zero (Or.inr (power_ne_zero m)))
      (plus m oneCode), mulNatPos_power_head m (n + 1)]
    exact (lt_iff_le_plus_one m (plus m oneCode) hm (plus_valid m oneCode hm oneCode_valid)).mpr
      (le_refl _)

/-! ### 2. First-Order Language of PA in Negation Normal Form -/

/-- Terms of Peano Arithmetic. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  deriving DecidableEq, Repr

/-- Whether a term contains no free variables. -/
def isClosedT : Term → Bool
  | .var _ => false
  | .zero => true
  | .succ t => isClosedT t
  | .add s t => isClosedT s && isClosedT t
  | .mul s t => isClosedT s && isClosedT t

/-- Computable evaluation of closed terms (returns `0` on free variables). -/
def evalClosedT : Term → ℕ
  | .var _ => 0
  | .zero => 0
  | .succ t => evalClosedT t + 1
  | .add s t => evalClosedT s + evalClosedT t
  | .mul s t => evalClosedT s * evalClosedT t

/-- Numeral term for a natural number `n`. -/
def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

theorem isClosedT_numeral : ∀ n : ℕ, isClosedT (numeral n) = true
  | 0 => rfl
  | n + 1 => isClosedT_numeral n

theorem evalClosedT_numeral : ∀ n : ℕ, evalClosedT (numeral n) = n
  | 0 => rfl
  | n + 1 => by simp [numeral, evalClosedT, evalClosedT_numeral n]

/-- Term substitution `t[x := s]`. -/
def substT (x : ℕ) (s : Term) : Term → Term
  | .var y => if y = x then s else .var y
  | .zero => .zero
  | .succ t => .succ (substT x s t)
  | .add t₁ t₂ => .add (substT x s t₁) (substT x s t₂)
  | .mul t₁ t₂ => .mul (substT x s t₁) (substT x s t₂)

def hasVarT (x : ℕ) : Term → Bool
  | .var y => decide (y = x)
  | .zero => false
  | .succ t => hasVarT x t
  | .add t₁ t₂ => hasVarT x t₁ || hasVarT x t₂
  | .mul t₁ t₂ => hasVarT x t₁ || hasVarT x t₂

theorem substT_of_closed {x : ℕ} {s t : Term} (ht : isClosedT t = true) :
    substT x s t = t := by
  induction t with
  | var _ => simp [isClosedT] at ht
  | zero => rfl
  | succ t ih => simp [isClosedT] at ht; simp [substT, ih ht]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [isClosedT] at ht; simp [substT, ih₁ ht.1, ih₂ ht.2]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [isClosedT] at ht; simp [substT, ih₁ ht.1, ih₂ ht.2]

theorem isClosedT_substT_of_closed {x : ℕ} {s t : Term}
    (hct : isClosedT (substT x s t) = true) (hvar : hasVarT x t = true) :
    isClosedT s = true := by
  induction t with
  | var y =>
    simp [hasVarT] at hvar
    subst hvar
    simpa [substT] using hct
  | zero => simp [hasVarT] at hvar
  | succ t ih =>
    simp [substT, hasVarT] at hct hvar
    exact ih hct hvar
  | add t₁ t₂ ih₁ ih₂ =>
    simp [substT, hasVarT, isClosedT, Bool.and_eq_true, Bool.or_eq_true] at hct hvar
    rcases hvar with h1 | h2
    · exact ih₁ hct.1 h1
    · exact ih₂ hct.2 h2
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [substT, hasVarT, isClosedT, Bool.and_eq_true, Bool.or_eq_true] at hct hvar
    rcases hvar with h1 | h2
    · exact ih₁ hct.1 h1
    · exact ih₂ hct.2 h2

theorem isClosedT_substT {x : ℕ} {s t : Term}
    (ht : isClosedT t = true) :
    isClosedT (substT x s t) = true := by
  rwa [substT_of_closed ht]

theorem hasVarT_false_of_closed {x : ℕ} {t : Term} (ht : isClosedT t = true) :
    hasVarT x t = false := by
  induction t with
  | var _ => simp [isClosedT] at ht
  | zero => rfl
  | succ t ih => simp [isClosedT] at ht; exact ih ht
  | add t₁ t₂ ih₁ ih₂ => simp [isClosedT] at ht; simp [hasVarT, ih₁ ht.1, ih₂ ht.2]
  | mul t₁ t₂ ih₁ ih₂ => simp [isClosedT] at ht; simp [hasVarT, ih₁ ht.1, ih₂ ht.2]

/-- Formulas of PA in negation normal form. -/
inductive Form : Type
  | eq : Term → Term → Form
  | neq : Term → Term → Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | all : ℕ → Form → Form
  | ex : ℕ → Form → Form
  deriving DecidableEq, Repr

/-- De Morgan negation involution. -/
def neg : Form → Form
  | .eq s t => .neq s t
  | .neq s t => .eq s t
  | .and A B => .or (neg A) (neg B)
  | .or A B => .and (neg A) (neg B)
  | .all x A => .ex x (neg A)
  | .ex x A => .all x (neg A)

theorem neg_neg : ∀ A : Form, neg (neg A) = A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [neg, neg_neg A, neg_neg B]
  | .or A B => by simp [neg, neg_neg A, neg_neg B]
  | .all x A => by simp [neg, neg_neg A]
  | .ex x A => by simp [neg, neg_neg A]

/-- Logical complexity (cut rank). -/
def rank : Form → ℕ
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .and A B => max (rank A) (rank B) + 1
  | .or A B => max (rank A) (rank B) + 1
  | .all _ A => rank A + 1
  | .ex _ A => rank A + 1

theorem rank_neg : ∀ A : Form, rank (neg A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .or A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .all _ A => by simp [neg, rank, rank_neg A]
  | .ex _ A => by simp [neg, rank, rank_neg A]

def isLit : Form → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | _ => false

def isClosedLit : Form → Bool
  | .eq s t => isClosedT s && isClosedT t
  | .neq s t => isClosedT s && isClosedT t
  | _ => false

/-- Truth evaluation of closed literals. -/
def evalLit : Form → Bool
  | .eq s t => isClosedT s && isClosedT t && (evalClosedT s == evalClosedT t)
  | .neq s t => isClosedT s && isClosedT t && !(evalClosedT s == evalClosedT t)
  | _ => false

theorem evalLit_neg_of_closedLit {A : Form} (h : isClosedLit A = true) :
    evalLit (neg A) = !evalLit A := by
  cases A with
  | eq s t =>
    simp [isClosedLit] at h
    simp [neg, evalLit, h.1, h.2]
  | neq s t =>
    simp [isClosedLit] at h
    simp [neg, evalLit, h.1, h.2]
  | and _ _ => simp [isClosedLit] at h
  | or _ _ => simp [isClosedLit] at h
  | all _ _ => simp [isClosedLit] at h
  | ex _ _ => simp [isClosedLit] at h

/-- Free variable check. -/
def hasFree (x : ℕ) : Form → Bool
  | .eq s t => hasVarT x s || hasVarT x t
  | .neq s t => hasVarT x s || hasVarT x t
  | .and A B => hasFree x A || hasFree x B
  | .or A B => hasFree x A || hasFree x B
  | .all y A => if y = x then false else hasFree x A
  | .ex y A => if y = x then false else hasFree x A

/-- Substitution `A[x := s]` (sound and capture-avoiding whenever `s` is closed). -/
def substF (x : ℕ) (s : Term) : Form → Form
  | .eq t₁ t₂ => .eq (substT x s t₁) (substT x s t₂)
  | .neq t₁ t₂ => .neq (substT x s t₁) (substT x s t₂)
  | .and A B => .and (substF x s A) (substF x s B)
  | .or A B => .or (substF x s A) (substF x s B)
  | .all y A => if y = x then .all y A else .all y (substF x s A)
  | .ex y A => if y = x then .ex y A else .ex y (substF x s A)

theorem rank_substF (x : ℕ) (s : Term) : ∀ A : Form, rank (substF x s A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [substF, rank, rank_substF x s A, rank_substF x s B]
  | .or A B => by simp [substF, rank, rank_substF x s A, rank_substF x s B]
  | .all y A => by
    unfold substF; split <;> simp [rank, rank_substF x s A]
  | .ex y A => by
    unfold substF; split <;> simp [rank, rank_substF x s A]

theorem substF_neg (x : ℕ) (s : Term) : ∀ A : Form, neg (substF x s A) = substF x s (neg A)
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [substF, neg, substF_neg x s A, substF_neg x s B]
  | .or A B => by simp [substF, neg, substF_neg x s A, substF_neg x s B]
  | .all y A => by
    unfold substF neg
    by_cases h : y = x
    · simp [h]
    · simp [h, substF_neg x s A]
  | .ex y A => by
    unfold substF neg
    by_cases h : y = x
    · simp [h]
    · simp [h, substF_neg x s A]

theorem substT_of_not_hasVarT {x : ℕ} {s : Term} :
    ∀ {t : Term}, hasVarT x t = false → substT x s t = t
  | .var y, h => by
    simp [hasVarT] at h
    simp [substT, h]
  | .zero, _ => rfl
  | .succ t, h => by
    simp [hasVarT] at h
    simp [substT, substT_of_not_hasVarT h]
  | .add t₁ t₂, h => by
    simp [hasVarT] at h
    simp [substT, substT_of_not_hasVarT h.1, substT_of_not_hasVarT h.2]
  | .mul t₁ t₂, h => by
    simp [hasVarT] at h
    simp [substT, substT_of_not_hasVarT h.1, substT_of_not_hasVarT h.2]

theorem substF_of_not_hasFree {x : ℕ} {s : Term} :
    ∀ {A : Form}, hasFree x A = false → substF x s A = A
  | .eq t₁ t₂, h => by
    simp [hasFree] at h
    simp [substF, substT_of_not_hasVarT h.1, substT_of_not_hasVarT h.2]
  | .neq t₁ t₂, h => by
    simp [hasFree] at h
    simp [substF, substT_of_not_hasVarT h.1, substT_of_not_hasVarT h.2]
  | .and A B, h => by
    simp [hasFree] at h
    simp [substF, substF_of_not_hasFree h.1, substF_of_not_hasFree h.2]
  | .or A B, h => by
    simp [hasFree] at h
    simp [substF, substF_of_not_hasFree h.1, substF_of_not_hasFree h.2]
  | .all y A, h => by
    unfold hasFree at h; unfold substF
    split
    · rfl
    · next hne =>
      simp [hne] at h
      simp [substF_of_not_hasFree h]
  | .ex y A, h => by
    unfold hasFree at h; unfold substF
    split
    · rfl
    · next hne =>
      simp [hne] at h
      simp [substF_of_not_hasFree h]

/-- `t` contains no variable bound by a quantifier in `A` (preventing capture in `substF x t A`). -/
def noCapture (x : ℕ) (t : Term) : Form → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .and A B => noCapture x t A && noCapture x t B
  | .or A B => noCapture x t A && noCapture x t B
  | .all y A => if y = x then true else (!hasVarT y t) && noCapture x t A
  | .ex y A => if y = x then true else (!hasVarT y t) && noCapture x t A

theorem noCapture_of_closed {x : ℕ} {t : Term} (ht : isClosedT t = true) :
    ∀ A : Form, noCapture x t A = true
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and A B => by simp [noCapture, noCapture_of_closed ht A, noCapture_of_closed ht B]
  | .or A B => by simp [noCapture, noCapture_of_closed ht A, noCapture_of_closed ht B]
  | .all y A => by
    unfold noCapture; split
    · rfl
    · simp [hasVarT_false_of_closed ht, noCapture_of_closed ht A]
  | .ex y A => by
    unfold noCapture; split
    · rfl
    · simp [hasVarT_false_of_closed ht, noCapture_of_closed ht A]

theorem hasVarT_substT_closed {w z : ℕ} {s : Term} (hs : isClosedT s = true) :
    ∀ {t : Term}, hasVarT w t = false → hasVarT w (substT z s t) = false
  | .var v, h => by
    simp [hasVarT] at h
    unfold substT; split
    · exact hasVarT_false_of_closed hs
    · simp [hasVarT, h]
  | .zero, _ => rfl
  | .succ t, h => by
    simp [hasVarT] at h
    simpa [substT, hasVarT] using hasVarT_substT_closed (z := z) hs h
  | .add a b, h => by
    simp [hasVarT] at h
    simp [substT, hasVarT, hasVarT_substT_closed hs h.1, hasVarT_substT_closed hs h.2]
  | .mul a b, h => by
    simp [hasVarT] at h
    simp [substT, hasVarT, hasVarT_substT_closed hs h.1, hasVarT_substT_closed hs h.2]

theorem noCapture_substT_closed {x z : ℕ} {s t : Term} (hs : isClosedT s = true) :
    ∀ {A : Form}, noCapture x t A = true → noCapture x (substT z s t) A = true
  | .eq _ _, _ => rfl
  | .neq _ _, _ => rfl
  | .and A B, h => by
    simp [noCapture] at h ⊢
    exact ⟨noCapture_substT_closed hs h.1, noCapture_substT_closed hs h.2⟩
  | .or A B, h => by
    simp [noCapture] at h ⊢
    exact ⟨noCapture_substT_closed hs h.1, noCapture_substT_closed hs h.2⟩
  | .all w A, h => by
    unfold noCapture at h ⊢
    by_cases hwx : w = x
    · simp [hwx]
    · simp [hwx] at h ⊢
      exact ⟨hasVarT_substT_closed hs h.1, noCapture_substT_closed hs h.2⟩
  | .ex w A, h => by
    unfold noCapture at h ⊢
    by_cases hwx : w = x
    · simp [hwx]
    · simp [hwx] at h ⊢
      exact ⟨hasVarT_substT_closed hs h.1, noCapture_substT_closed hs h.2⟩

theorem noCapture_substF_closed {x z : ℕ} {s t : Term} (hs : isClosedT s = true) (hxz : x ≠ z) :
    ∀ {A : Form}, noCapture x t A = true → noCapture x (substT z s t) (substF z s A) = true
  | .eq _ _, _ => rfl
  | .neq _ _, _ => rfl
  | .and A B, h => by
    simp [noCapture] at h
    simp [substF, noCapture, noCapture_substF_closed hs hxz h.1,
      noCapture_substF_closed hs hxz h.2]
  | .or A B, h => by
    simp [noCapture] at h
    simp [substF, noCapture, noCapture_substF_closed hs hxz h.1,
      noCapture_substF_closed hs hxz h.2]
  | .all w A, h => by
    unfold noCapture at h; unfold substF
    by_cases hwz : w = z
    · subst hwz
      have hwx : w ≠ x := Ne.symm hxz
      simp [hwx] at h
      simp [noCapture, hwx, hasVarT_substT_closed hs h.1, noCapture_substT_closed hs h.2]
    · simp [hwz]
      unfold noCapture
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx] at h ⊢
        exact ⟨hasVarT_substT_closed hs h.1, noCapture_substF_closed hs hxz h.2⟩
  | .ex w A, h => by
    unfold noCapture at h; unfold substF
    by_cases hwz : w = z
    · subst hwz
      have hwx : w ≠ x := Ne.symm hxz
      simp [hwx] at h
      simp [noCapture, hwx, hasVarT_substT_closed hs h.1, noCapture_substT_closed hs h.2]
    · simp [hwz]
      unfold noCapture
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx] at h ⊢
        exact ⟨hasVarT_substT_closed hs h.1, noCapture_substF_closed hs hxz h.2⟩

/-- One-sided sequents. -/
abbrev Sequent := List Form

/-! ### 3. Tait-Style One-Sided Sequent Calculus for PA -/

/-- One-sided finitary derivations for Peano Arithmetic (with closed-literal axioms,
logical identity axioms on literals, propositional rules, quantifiers, weakening as an
explicit neutral structural rule, PA induction, and cut). -/
inductive Deriv : Sequent → Type
  | axTrue {Γ : Sequent} (A : Form) (hA : isClosedLit A = true)
      (ht : evalLit A = true) (hmem : A ∈ Γ) : Deriv Γ
  | axId {Γ : Sequent} (A : Form) (hA : isLit A = true)
      (h1 : A ∈ Γ) (h2 : neg A ∈ Γ) : Deriv Γ
  | orL {Γ : Sequent} (A B : Form) (hmem : Form.or A B ∈ Γ)
      (d : Deriv (A :: Γ)) : Deriv Γ
  | orR {Γ : Sequent} (A B : Form) (hmem : Form.or A B ∈ Γ)
      (d : Deriv (B :: Γ)) : Deriv Γ
  | andR {Γ : Sequent} (A B : Form) (hmem : Form.and A B ∈ Γ)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (B :: Γ)) : Deriv Γ
  | exR {Γ : Sequent} (x : ℕ) (A : Form) (t : Term) (hmem : Form.ex x A ∈ Γ)
      (hnc : noCapture x t A = true)
      (d : Deriv (substF x t A :: Γ)) : Deriv Γ
  | allR {Γ : Sequent} (x y : ℕ) (A : Form) (hmem : Form.all x A ∈ Γ)
      (hfresh : ∀ F ∈ Γ, hasFree y F = false)
      (hfreshA : y ≠ x → hasFree y A = false)
      (hnc : noCapture x (.var y) A = true)
      (d : Deriv (substF x (.var y) A :: Γ)) : Deriv Γ
  | weak {Γ Δ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ Δ) (d : Deriv Γ) : Deriv Δ
  | ind {Γ : Sequent} (x : ℕ) (A : Form) (n : ℕ)
      (hmem : substF x (numeral n) A ∈ Γ)
      (hfresh : ∀ F ∈ Γ, hasFree x F = false)
      (hnc : noCapture x (.var x) A = true)
      (dBase : Deriv (substF x .zero A :: Γ))
      (dStep : Deriv (neg A :: substF x (.succ (.var x)) A :: Γ)) : Deriv Γ
  | cut {Γ : Sequent} (A : Form)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ)) : Deriv Γ

/-- Syntactic ordinal assignment in the `ε₀` subgrammar of `EffectiveSelfIndexedEpsilon.Code`.
Notice `weak` is **neutral** (does not change `ord`), while `ind` contributes `+ ω`. -/
def ord {Γ : Sequent} : Deriv Γ → Code
  | .axTrue _ _ _ _ => .zero
  | .axId _ _ _ _ => .zero
  | .orL _ _ _ d => plus (ord d) oneCode
  | .orR _ _ _ d => plus (ord d) oneCode
  | .andR _ _ _ d₁ d₂ => plus (maxCode (ord d₁) (ord d₂)) oneCode
  | .exR _ _ _ _ _ d => plus (ord d) oneCode
  | .allR _ _ _ _ _ _ _ d => plus (ord d) oneCode
  | .weak _ d => ord d
  | .ind _ _ _ _ _ _ d₁ d₂ => plus (maxCode (ord d₁) (ord d₂)) omegaCode
  | .cut _ d₁ d₂ => plus (maxCode (ord d₁) (ord d₂)) oneCode

/-- Cut-rank (maximum `rank A + 1` over all `cut` and `ind` formulas in `d`). -/
def cutRank {Γ : Sequent} : Deriv Γ → ℕ
  | .axTrue _ _ _ _ => 0
  | .axId _ _ _ _ => 0
  | .orL _ _ _ d => cutRank d
  | .orR _ _ _ d => cutRank d
  | .andR _ _ _ d₁ d₂ => max (cutRank d₁) (cutRank d₂)
  | .exR _ _ _ _ _ d => cutRank d
  | .allR _ _ _ _ _ _ _ d => cutRank d
  | .weak _ d => cutRank d
  | .ind _ A _ _ _ _ d₁ d₂ => max (max (cutRank d₁) (cutRank d₂)) (rank A + 1)
  | .cut A d₁ d₂ => max (max (cutRank d₁) (cutRank d₂)) (rank A + 1)

/-- Finite derivation size (strictly decreased by neutral `weak` stripping). -/
def dsize {Γ : Sequent} : Deriv Γ → ℕ
  | .axTrue _ _ _ _ => 1
  | .axId _ _ _ _ => 1
  | .orL _ _ _ d => dsize d + 1
  | .orR _ _ _ d => dsize d + 1
  | .andR _ _ _ d₁ d₂ => dsize d₁ + dsize d₂ + 1
  | .exR _ _ _ _ _ d => dsize d + 1
  | .allR _ _ _ _ _ _ _ d => dsize d + 1
  | .weak _ d => dsize d + 1
  | .ind _ _ _ _ _ _ d₁ d₂ => dsize d₁ + dsize d₂ + 1
  | .cut _ d₁ d₂ => dsize d₁ + dsize d₂ + 1

/-- The Gentzen ordinal in the `ε₀` subgrammar of `EffectiveSelfIndexedEpsilon.Code`. -/
def paOrdinal {Γ : Sequent} (d : Deriv Γ) : Code :=
  iterPower (cutRank d) (ord d)

theorem ord_valid {Γ : Sequent} : ∀ d : Deriv Γ, valid (ord d) = true
  | .axTrue _ _ _ _ => by simp [ord, valid]
  | .axId _ _ _ _ => by simp [ord, valid]
  | .orL _ _ _ d => plus_valid _ _ (ord_valid d) oneCode_valid
  | .orR _ _ _ d => plus_valid _ _ (ord_valid d) oneCode_valid
  | .andR _ _ _ d₁ d₂ => plus_valid _ _ (maxCode_valid (ord_valid d₁) (ord_valid d₂)) oneCode_valid
  | .exR _ _ _ _ _ d => plus_valid _ _ (ord_valid d) oneCode_valid
  | .allR _ _ _ _ _ _ _ d => plus_valid _ _ (ord_valid d) oneCode_valid
  | .weak _ d => ord_valid d
  | .ind _ _ _ _ _ _ d₁ d₂ =>
    plus_valid _ _ (maxCode_valid (ord_valid d₁) (ord_valid d₂)) omegaCode_valid
  | .cut _ d₁ d₂ => plus_valid _ _ (maxCode_valid (ord_valid d₁) (ord_valid d₂)) oneCode_valid

theorem ord_belowEps0 {Γ : Sequent} : ∀ d : Deriv Γ, belowEps0 (ord d) = true
  | .axTrue _ _ _ _ => belowEps0_zero
  | .axId _ _ _ _ => belowEps0_zero
  | .orL _ _ _ d => belowEps0_plus (ord_valid d) oneCode_valid (ord_belowEps0 d) belowEps0_oneCode
  | .orR _ _ _ d => belowEps0_plus (ord_valid d) oneCode_valid (ord_belowEps0 d) belowEps0_oneCode
  | .andR _ _ _ d₁ d₂ =>
    belowEps0_plus (maxCode_valid (ord_valid d₁) (ord_valid d₂)) oneCode_valid
      (belowEps0_maxCode (ord_belowEps0 d₁) (ord_belowEps0 d₂)) belowEps0_oneCode
  | .exR _ _ _ _ _ d => belowEps0_plus (ord_valid d) oneCode_valid (ord_belowEps0 d) belowEps0_oneCode
  | .allR _ _ _ _ _ _ _ d =>
    belowEps0_plus (ord_valid d) oneCode_valid (ord_belowEps0 d) belowEps0_oneCode
  | .weak _ d => ord_belowEps0 d
  | .ind _ _ _ _ _ _ d₁ d₂ =>
    belowEps0_plus (maxCode_valid (ord_valid d₁) (ord_valid d₂)) omegaCode_valid
      (belowEps0_maxCode (ord_belowEps0 d₁) (ord_belowEps0 d₂)) belowEps0_omegaCode
  | .cut _ d₁ d₂ =>
    belowEps0_plus (maxCode_valid (ord_valid d₁) (ord_valid d₂)) oneCode_valid
      (belowEps0_maxCode (ord_belowEps0 d₁) (ord_belowEps0 d₂)) belowEps0_oneCode

theorem paOrdinal_valid {Γ : Sequent} (d : Deriv Γ) : valid (paOrdinal d) = true :=
  iterPower_valid (cutRank d) (ord_valid d)

theorem paOrdinal_belowEps0 {Γ : Sequent} (d : Deriv Γ) : belowEps0 (paOrdinal d) = true :=
  iterPower_belowEps0 (cutRank d) (ord_valid d) (ord_belowEps0 d)

/-- No cut-rank-`0` derivation can prove the empty sequent `[]`. -/
theorem no_zero_rank_proof_of_bot {Γ : Sequent} (d : Deriv Γ)
    (hΓ : Γ = []) (hr : cutRank d = 0) : False := by
  induction d with
  | axTrue A _ _ hmem => simp [hΓ] at hmem
  | axId A _ h1 _ => simp [hΓ] at h1
  | orL _ _ hmem _ => simp [hΓ] at hmem
  | orR _ _ hmem _ => simp [hΓ] at hmem
  | andR _ _ hmem _ _ => simp [hΓ] at hmem
  | exR _ _ _ hmem _ _ => simp [hΓ] at hmem
  | allR _ _ _ hmem _ _ _ _ => simp [hΓ] at hmem
  | @weak Γ' Δ' hsub d ih =>
    have hd : Γ' = [] := by
      cases h : Γ' with
      | nil => rfl
      | cons F _ =>
        have : F ∈ Δ' := hsub F (by simp [h])
        simp [hΓ] at this
    exact ih hd hr
  | ind _ _ _ _ _ _ _ _ => simp [cutRank] at hr
  | cut _ _ _ => simp [cutRank] at hr

/-! ### 4. Structural Operations: Weakening, Substitution, Inversion, and Induction Unfolding -/

/-- Neutral weakening preserving `ord`, `cutRank`, and `dsize`. -/
def weakLift {Γ Δ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ Δ) (d : Deriv Γ) : Deriv Δ :=
  .weak hsub d

theorem ord_weakLift {Γ Δ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ Δ) (d : Deriv Γ) :
    ord (weakLift hsub d) = ord d := rfl

theorem cutRank_weakLift {Γ Δ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ Δ) (d : Deriv Γ) :
    cutRank (weakLift hsub d) = cutRank d := rfl

/-- Helper: extend a subset inclusion across a `cons`. -/
private theorem sub_cons {Γ Δ : Sequent} (F : Form) (hsub : ∀ G ∈ Γ, G ∈ Δ) :
    ∀ G ∈ F :: Γ, G ∈ F :: Δ := by
  intro G hG
  rcases List.mem_cons.mp hG with rfl | hG'
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem F (hsub G hG')

/-- Term-level `evalClosedT` preservation isn't needed for `substD` when `s` is closed:
we substitute `s` for `z` throughout `d`, keeping `ord`, `cutRank`, and `dsize` invariant. -/
theorem hasFree_substF_of_closed {y z : ℕ} {s : Term} (hs : isClosedT s = true) :
    ∀ {F : Form}, hasFree y F = false → hasFree y (substF z s F) = false
  | .eq t₁ t₂, h => by
    simp [hasFree] at h
    have aux : ∀ t : Term, hasVarT y t = false → hasVarT y (substT z s t) = false := by
      intro t ht
      induction t with
      | var w =>
        simp [hasVarT] at ht
        unfold substT; split
        · exact hasVarT_false_of_closed hs
        · simp [hasVarT, ht]
      | zero => rfl
      | succ t ih => simp [hasVarT] at ht; exact ih ht
      | add a b iha ihb => simp [hasVarT] at ht; simp [substT, hasVarT, iha ht.1, ihb ht.2]
      | mul a b iha ihb => simp [hasVarT] at ht; simp [substT, hasVarT, iha ht.1, ihb ht.2]
    simp [substF, hasFree, aux t₁ h.1, aux t₂ h.2]
  | .neq t₁ t₂, h => by
    simp [hasFree] at h
    have aux : ∀ t : Term, hasVarT y t = false → hasVarT y (substT z s t) = false := by
      intro t ht
      induction t with
      | var w =>
        simp [hasVarT] at ht
        unfold substT; split
        · exact hasVarT_false_of_closed hs
        · simp [hasVarT, ht]
      | zero => rfl
      | succ t ih => simp [hasVarT] at ht; exact ih ht
      | add a b iha ihb => simp [hasVarT] at ht; simp [substT, hasVarT, iha ht.1, ihb ht.2]
      | mul a b iha ihb => simp [hasVarT] at ht; simp [substT, hasVarT, iha ht.1, ihb ht.2]
    simp [substF, hasFree, aux t₁ h.1, aux t₂ h.2]
  | .and A B, h => by
    simp [hasFree] at h
    simp [substF, hasFree, hasFree_substF_of_closed hs h.1, hasFree_substF_of_closed hs h.2]
  | .or A B, h => by
    simp [hasFree] at h
    simp [substF, hasFree, hasFree_substF_of_closed hs h.1, hasFree_substF_of_closed hs h.2]
  | .all w A, h => by
    unfold hasFree at h; unfold substF
    split
    · exact h
    · unfold hasFree
      split
      · rfl
      · next hwy =>
        simp [hwy] at h
        exact hasFree_substF_of_closed hs h
  | .ex w A, h => by
    unfold hasFree at h; unfold substF
    split
    · exact h
    · unfold hasFree
      split
      · rfl
      · next hwy =>
        simp [hwy] at h
        exact hasFree_substF_of_closed hs h

theorem substF_isLit (z : ℕ) (s : Term) : ∀ A : Form, isLit A = true → isLit (substF z s A) = true
  | .eq _ _, _ => rfl
  | .neq _ _, _ => rfl
  | .and _ _, h => by simp [isLit] at h
  | .or _ _, h => by simp [isLit] at h
  | .all _ _, h => by simp [isLit] at h
  | .ex _ _, h => by simp [isLit] at h

theorem substF_of_closedLit {z : ℕ} {s : Term} :
    ∀ {A : Form}, isClosedLit A = true → substF z s A = A
  | .eq t₁ t₂, h => by
    simp [isClosedLit] at h
    simp [substF, substT_of_closed h.1, substT_of_closed h.2]
  | .neq t₁ t₂, h => by
    simp [isClosedLit] at h
    simp [substF, substT_of_closed h.1, substT_of_closed h.2]
  | .and _ _, h => by simp [isClosedLit] at h
  | .or _ _, h => by simp [isClosedLit] at h
  | .all _ _, h => by simp [isClosedLit] at h
  | .ex _ _, h => by simp [isClosedLit] at h

theorem substT_comm_closed {x z : ℕ} {s t : Term} (hs : isClosedT s = true) (hxz : x ≠ z) :
    ∀ u : Term, substT z s (substT x t u) = substT x (substT z s t) (substT z s u)
  | .var w => by
    by_cases hwx : w = x
    · subst hwx; simp [substT, hxz]
    · by_cases hwz : w = z
      · subst hwz
        simp [substT, hwx, substT_of_closed hs]
      · simp [substT, hwx, hwz]
  | .zero => rfl
  | .succ u => by simp [substT, substT_comm_closed hs hxz u]
  | .add a b => by simp [substT, substT_comm_closed hs hxz a, substT_comm_closed hs hxz b]
  | .mul a b => by simp [substT, substT_comm_closed hs hxz a, substT_comm_closed hs hxz b]

theorem substF_comm_nc {x z : ℕ} {s t : Term} (hs : isClosedT s = true) (hxz : x ≠ z) :
    ∀ {A : Form}, noCapture x t A = true →
      substF z s (substF x t A) = substF x (substT z s t) (substF z s A)
  | .eq t₁ t₂, _ => by simp [substF, substT_comm_closed hs hxz]
  | .neq t₁ t₂, _ => by simp [substF, substT_comm_closed hs hxz]
  | .and A B, h => by
    simp [noCapture] at h
    simp [substF, substF_comm_nc hs hxz h.1, substF_comm_nc hs hxz h.2]
  | .or A B, h => by
    simp [noCapture] at h
    simp [substF, substF_comm_nc hs hxz h.1, substF_comm_nc hs hxz h.2]
  | .all w A, h => by
    unfold noCapture at h
    by_cases hwx : w = x
    · subst hwx; simp [substF, hxz]
    · simp [hwx] at h
      by_cases hwz : w = z
      · subst hwz
        simp [substF, hwx, substT_of_not_hasVarT h.1]
      · simp [substF, hwx, hwz, substF_comm_nc hs hxz h.2]
  | .ex w A, h => by
    unfold noCapture at h
    by_cases hwx : w = x
    · subst hwx; simp [substF, hxz]
    · simp [hwx] at h
      by_cases hwz : w = z
      · subst hwz
        simp [substF, hwx, substT_of_not_hasVarT h.1]
      · simp [substF, hwx, hwz, substF_comm_nc hs hxz h.2]

theorem substT_self_comp (x : ℕ) (s t : Term) :
    ∀ u : Term, substT x s (substT x t u) = substT x (substT x s t) u
  | .var w => by
    by_cases hwx : w = x
    · subst hwx; simp [substT]
    · simp [substT, hwx]
  | .zero => rfl
  | .succ u => by simp [substT, substT_self_comp x s t u]
  | .add a b => by simp [substT, substT_self_comp x s t a, substT_self_comp x s t b]
  | .mul a b => by simp [substT, substT_self_comp x s t a, substT_self_comp x s t b]

theorem substF_self_comp (x : ℕ) (s t : Term) :
    ∀ A : Form, substF x s (substF x t A) = substF x (substT x s t) A
  | .eq t₁ t₂ => by simp [substF, substT_self_comp]
  | .neq t₁ t₂ => by simp [substF, substT_self_comp]
  | .and A B => by simp [substF, substF_self_comp x s t A, substF_self_comp x s t B]
  | .or A B => by simp [substF, substF_self_comp x s t A, substF_self_comp x s t B]
  | .all w A => by
    by_cases hwx : w = x
    · subst hwx; simp [substF]
    · simp [substF, hwx, substF_self_comp x s t A]
  | .ex w A => by
    by_cases hwx : w = x
    · subst hwx; simp [substF]
    · simp [substF, hwx, substF_self_comp x s t A]

theorem substF_self_succ (x : ℕ) (s : Term) (A : Form) :
    substF x s (substF x (.succ (.var x)) A) = substF x (.succ s) A := by
  simpa [substT] using substF_self_comp x s (.succ (.var x)) A

/-- Transport a derivation along a sequent equality (transparent to `ord`, `cutRank`, `dsize`). -/
def eqD {Δ₁ Δ₂ : Sequent} (h : Δ₁ = Δ₂) (d : Deriv Δ₁) : Deriv Δ₂ :=
  h ▸ d

@[simp] theorem ord_eqD {Δ₁ Δ₂ : Sequent} (h : Δ₁ = Δ₂) (d : Deriv Δ₁) :
    ord (eqD h d) = ord d := by
  cases h; rfl

@[simp] theorem cutRank_eqD {Δ₁ Δ₂ : Sequent} (h : Δ₁ = Δ₂) (d : Deriv Δ₁) :
    cutRank (eqD h d) = cutRank d := by
  cases h; rfl

@[simp] theorem dsize_eqD {Δ₁ Δ₂ : Sequent} (h : Δ₁ = Δ₂) (d : Deriv Δ₁) :
    dsize (eqD h d) = dsize d := by
  cases h; rfl

/-- Substitute a **closed** term `s` for variable `z` throughout a derivation `d`,
preserving `ord`, `cutRank`, and `dsize`. -/
def substD (z : ℕ) (s : Term) (hs : isClosedT s = true) {Γ : Sequent} :
    Deriv Γ → Deriv (Γ.map (substF z s))
  | .axTrue A hA ht hmem =>
    .axTrue A hA ht (by
      have h := List.mem_map_of_mem (f := substF z s) hmem
      rwa [substF_of_closedLit hA] at h)
  | .axId A hA h1 h2 =>
    .axId (substF z s A) (substF_isLit z s A hA)
      (List.mem_map_of_mem (f := substF z s) h1)
      (by
        rw [substF_neg]
        exact List.mem_map_of_mem (f := substF z s) h2)
  | .orL A B hmem d =>
    .orL (substF z s A) (substF z s B)
      (List.mem_map_of_mem (f := substF z s) hmem)
      (substD z s hs d)
  | .orR A B hmem d =>
    .orR (substF z s A) (substF z s B)
      (List.mem_map_of_mem (f := substF z s) hmem)
      (substD z s hs d)
  | .andR A B hmem d₁ d₂ =>
    .andR (substF z s A) (substF z s B)
      (List.mem_map_of_mem (f := substF z s) hmem)
      (substD z s hs d₁) (substD z s hs d₂)
  | .exR x A t hmem hnc d =>
    if hxz : x = z then
      .exR x A (substT z s t)
        (by
          subst hxz
          have h := List.mem_map_of_mem (f := substF x s) hmem
          simpa [substF] using h)
        (by subst hxz; exact noCapture_substT_closed hs hnc)
        (eqD (by subst hxz; rw [List.map_cons, substF_self_comp x s t A]) (substD z s hs d))
    else
      .exR x (substF z s A) (substT z s t)
        (by
          have h := List.mem_map_of_mem (f := substF z s) hmem
          simpa [substF, hxz] using h)
        (noCapture_substF_closed hs hxz hnc)
        (eqD (by rw [List.map_cons, substF_comm_nc hs hxz hnc]) (substD z s hs d))
  | .allR x y A hmem hfresh hfreshA hnc d =>
    if hyz : y = z then
      .weak (fun F hF => by
        have hm := List.mem_map_of_mem (f := substF z s) hF
        rwa [substF_of_not_hasFree (by rw [← hyz]; exact hfresh F hF)] at hm)
        (.allR x y A hmem hfresh hfreshA hnc d)
    else if hxz : x = z then
      .allR x y A
        (by
          subst hxz
          have h := List.mem_map_of_mem (f := substF x s) hmem
          simpa [substF] using h)
        (by
          intro F hF
          obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
          exact hasFree_substF_of_closed hs (hfresh G hG))
        hfreshA
        hnc
        (eqD (by
          subst hxz
          have heq : substF x s (substF x (.var y) A) = substF x (.var y) A := by
            rw [substF_self_comp]; simp [substT, hyz]
          rw [List.map_cons, heq]) (substD z s hs d))
    else
      .allR x y (substF z s A)
        (by
          have h := List.mem_map_of_mem (f := substF z s) hmem
          simpa [substF, hxz] using h)
        (by
          intro F hF
          obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
          exact hasFree_substF_of_closed hs (hfresh G hG))
        (fun hne => hasFree_substF_of_closed hs (hfreshA hne))
        (by simpa [substT, hyz] using noCapture_substF_closed (z := z) (s := s) hs hxz hnc)
        (eqD (by
          have hcomm := substF_comm_nc (t := .var y) hs hxz hnc
          simp [substT, hyz] at hcomm
          rw [List.map_cons, hcomm]) (substD z s hs d))
  | .weak hsub d =>
    .weak (fun F hF => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
      exact List.mem_map_of_mem (f := substF z s) (hsub G hG))
      (substD z s hs d)
  | .ind x A n hmem hfresh hnc d₁ d₂ =>
    if hxz : x = z then
      .weak (fun F hF => by
        have hm := List.mem_map_of_mem (f := substF z s) hF
        rwa [substF_of_not_hasFree (by rw [← hxz]; exact hfresh F hF)] at hm)
        (.ind x A n hmem hfresh hnc d₁ d₂)
    else
      .ind x (substF z s A) n
        (by
          have h := List.mem_map_of_mem (f := substF z s) hmem
          have hncn : noCapture x (numeral n) A = true := noCapture_of_closed (isClosedT_numeral n) A
          rwa [substF_comm_nc hs hxz hncn, substT_of_closed (isClosedT_numeral n)] at h)
        (by
          intro F hF
          obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
          exact hasFree_substF_of_closed hs (hfresh G hG))
        (by simpa [substT, hxz] using noCapture_substF_closed (z := z) (s := s) hs hxz hnc)
        (eqD (by
          have hnc0 : noCapture x .zero A = true := noCapture_of_closed (by rfl) A
          rw [List.map_cons, substF_comm_nc hs hxz hnc0, substT]) (substD z s hs d₁))
        (eqD (by
          have hncs : noCapture x (.succ (.var x)) A = true := by
            clear hmem hfresh d₁ d₂
            induction A with
            | eq _ _ => rfl
            | neq _ _ => rfl
            | and a b iha ihb => simp [noCapture] at hnc ⊢; exact ⟨iha hnc.1, ihb hnc.2⟩
            | or a b iha ihb => simp [noCapture] at hnc ⊢; exact ⟨iha hnc.1, ihb hnc.2⟩
            | all w a iha =>
              unfold noCapture at hnc ⊢; by_cases hwx : w = x <;> simp [hwx] at hnc ⊢
              exact ⟨hnc.1, iha hnc.2⟩
            | ex w a iha =>
              unfold noCapture at hnc ⊢; by_cases hwx : w = x <;> simp [hwx] at hnc ⊢
              exact ⟨hnc.1, iha hnc.2⟩
          have hcomm := substF_comm_nc (t := .succ (.var x)) hs hxz hncs
          simp [substT, hxz] at hcomm
          rw [List.map_cons, List.map_cons, ← substF_neg, hcomm]) (substD z s hs d₂))
  | .cut A d₁ d₂ =>
    .cut (substF z s A) (substD z s hs d₁)
      (eqD (by rw [List.map_cons, ← substF_neg]) (substD z s hs d₂))

private theorem ord_substD_rec (z : ℕ) (s : Term) (hs : isClosedT s = true) :
    ∀ {Γ : Sequent} (d : Deriv Γ), ord (substD z s hs d) = ord d
  | _, .axTrue _ _ _ _ => rfl
  | _, .axId _ _ _ _ => rfl
  | _, .orL _ _ _ d => by
    simp only [substD, ord]; exact congrArg (fun c => plus c oneCode) (ord_substD_rec z s hs d)
  | _, .orR _ _ _ d => by
    simp only [substD, ord]; exact congrArg (fun c => plus c oneCode) (ord_substD_rec z s hs d)
  | _, .andR _ _ _ d₁ d₂ => by
    simp only [substD, ord]
    exact congrArg (fun c => plus c oneCode)
      (congrArg₂ maxCode (ord_substD_rec z s hs d₁) (ord_substD_rec z s hs d₂))
  | _, .exR x _ _ _ _ d => by
    unfold substD; split
    · simp only [ord, ord_eqD]; rw [ord_substD_rec z s hs d]
    · simp only [ord, ord_eqD]; rw [ord_substD_rec z s hs d]
  | _, .allR x y _ _ _ _ _ d => by
    unfold substD; split
    · rfl
    · split
      · simp only [ord, ord_eqD]; rw [ord_substD_rec z s hs d]
      · simp only [ord, ord_eqD]; rw [ord_substD_rec z s hs d]
  | _, .weak _ d => by simp only [substD, ord]; exact ord_substD_rec z s hs d
  | _, .ind x _ _ _ _ _ d₁ d₂ => by
    unfold substD; split
    · rfl
    · simp only [ord, ord_eqD]; rw [ord_substD_rec z s hs d₁, ord_substD_rec z s hs d₂]
  | _, .cut _ d₁ d₂ => by
    simp only [substD, ord, ord_eqD]
    exact congrArg (fun c => plus c oneCode)
      (congrArg₂ maxCode (ord_substD_rec z s hs d₁) (ord_substD_rec z s hs d₂))

theorem ord_substD (z : ℕ) (s : Term) (hs : isClosedT s = true) {Γ : Sequent}
    (d : Deriv Γ) : ord (substD z s hs d) = ord d :=
  ord_substD_rec z s hs d

private theorem cutRank_substD_rec (z : ℕ) (s : Term) (hs : isClosedT s = true) :
    ∀ {Γ : Sequent} (d : Deriv Γ), cutRank (substD z s hs d) = cutRank d
  | _, .axTrue _ _ _ _ => rfl
  | _, .axId _ _ _ _ => rfl
  | _, .orL _ _ _ d => by simp only [substD, cutRank]; exact cutRank_substD_rec z s hs d
  | _, .orR _ _ _ d => by simp only [substD, cutRank]; exact cutRank_substD_rec z s hs d
  | _, .andR _ _ _ d₁ d₂ => by
    simp only [substD, cutRank]
    exact congrArg₂ max (cutRank_substD_rec z s hs d₁) (cutRank_substD_rec z s hs d₂)
  | _, .exR x _ _ _ _ d => by
    unfold substD; split
    · simp only [cutRank, cutRank_eqD]; exact cutRank_substD_rec z s hs d
    · simp only [cutRank, cutRank_eqD]; exact cutRank_substD_rec z s hs d
  | _, .allR x y _ _ _ _ _ d => by
    unfold substD; split
    · rfl
    · split
      · simp only [cutRank, cutRank_eqD]; exact cutRank_substD_rec z s hs d
      · simp only [cutRank, cutRank_eqD]; exact cutRank_substD_rec z s hs d
  | _, .weak _ d => by simp only [substD, cutRank]; exact cutRank_substD_rec z s hs d
  | _, .ind x A _ _ _ _ d₁ d₂ => by
    unfold substD; split
    · rfl
    · simp only [cutRank, cutRank_eqD, rank_substF]
      rw [cutRank_substD_rec z s hs d₁, cutRank_substD_rec z s hs d₂]
  | _, .cut A d₁ d₂ => by
    simp only [substD, cutRank, cutRank_eqD, rank_substF]
    exact congrArg (fun m => max m (rank A + 1))
      (congrArg₂ max (cutRank_substD_rec z s hs d₁) (cutRank_substD_rec z s hs d₂))

theorem cutRank_substD (z : ℕ) (s : Term) (hs : isClosedT s = true) {Γ : Sequent}
    (d : Deriv Γ) : cutRank (substD z s hs d) = cutRank d :=
  cutRank_substD_rec z s hs d

/-! ### 5. Unfolding Closed Induction Instances in the `ε₀` Subgrammar -/

theorem substF_map_of_fresh {x : ℕ} {s : Term} {Γ : Sequent}
    (hfresh : ∀ F ∈ Γ, hasFree x F = false) :
    Γ.map (substF x s) = Γ := by
  induction Γ with
  | nil => rfl
  | cons F Γ ih =>
    simp [List.map_cons,
      substF_of_not_hasFree (hfresh F (List.mem_cons_self ..)),
      ih (fun G hG => hfresh G (List.mem_cons_of_mem F hG))]

/-- Unfold an induction instance `ind x A n` into a chain of `n` cuts on `A[x := k]`,
for `k = 0, ..., n - 1`, preserving the cut-rank bound and replacing `+ ω` by `+ n`. -/
def unfoldInd (x : ℕ) (A : Form) {Γ : Sequent}
    (hfresh : ∀ F ∈ Γ, hasFree x F = false)
    (dBase : Deriv (substF x .zero A :: Γ))
    (dStep : Deriv (neg A :: substF x (.succ (.var x)) A :: Γ)) :
    ∀ n : ℕ, Deriv (substF x (numeral n) A :: Γ)
  | 0 => dBase
  | n + 1 =>
    let ih := unfoldInd x A hfresh dBase dStep n
    let stepN := substD x (numeral n) (isClosedT_numeral n) dStep
    let hΓ := substF_map_of_fresh (s := numeral n) hfresh
    let stepN' : Deriv (neg (substF x (numeral n) A) :: substF x (numeral (n + 1)) A :: Γ) :=
      eqD (by
        rw [List.map_cons, List.map_cons, hΓ, ← substF_neg, substF_self_succ]
        rfl) stepN
    let ih' : Deriv (substF x (numeral n) A :: substF x (numeral (n + 1)) A :: Γ) :=
      .weak (fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hG
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)) ih
    .cut (substF x (numeral n) A) ih' stepN'

theorem cutRank_unfoldInd (x : ℕ) (A : Form) {Γ : Sequent}
    (hfresh : ∀ F ∈ Γ, hasFree x F = false)
    (dBase : Deriv (substF x .zero A :: Γ))
    (dStep : Deriv (neg A :: substF x (.succ (.var x)) A :: Γ)) :
    ∀ n : ℕ, cutRank (unfoldInd x A hfresh dBase dStep n) ≤
      max (max (cutRank dBase) (cutRank dStep)) (rank A + 1)
  | 0 => le_trans (le_max_left _ _) (le_max_left _ _)
  | n + 1 => by
    have ih := cutRank_unfoldInd x A hfresh dBase dStep n
    dsimp only [unfoldInd, cutRank]
    rw [cutRank_eqD, cutRank_substD, rank_substF]
    exact max_le
      (max_le ih (le_trans (le_max_right _ _) (le_max_left _ _)))
      (le_max_right _ _)

theorem ord_unfoldInd_le (x : ℕ) (A : Form) {Γ : Sequent}
    (hfresh : ∀ F ∈ Γ, hasFree x F = false)
    (dBase : Deriv (substF x .zero A :: Γ))
    (dStep : Deriv (neg A :: substF x (.succ (.var x)) A :: Γ)) :
    ∀ n : ℕ, le (ord (unfoldInd x A hfresh dBase dStep n))
      (plus (maxCode (ord dBase) (ord dStep)) (natCode n)) = true
  | 0 => by
    simp [unfoldInd, natCode, plus_zero_right]
    exact le_maxCode_left (ord dBase) (ord dStep)
  | n + 1 => by
    have ih := ord_unfoldInd_le x A hfresh dBase dStep n
    have hvB := ord_valid dBase
    have hvS := ord_valid dStep
    have hvM := maxCode_valid hvB hvS
    have hvN := natCode_valid n
    have hvMN := plus_valid _ _ hvM hvN
    have hv1 := oneCode_valid
    have hvIH := ord_valid (unfoldInd x A hfresh dBase dStep n)
    have h0_le_N : le .zero (natCode n) = true := by
      cases hn : natCode n with
      | zero => exact le_refl _
      | eps i => exact le_of_less (zero_lt_of_ne_zero (by simp))
      | node e c r => exact le_of_less (zero_lt_of_ne_zero (by simp))
    have hM_le_MN : le (maxCode (ord dBase) (ord dStep))
        (plus (maxCode (ord dBase) (ord dStep)) (natCode n)) = true := by
      simpa [plus_zero_right] using plus_le_plus_right hvM (by simp [valid]) hvN h0_le_N
    have hstep_le : le (ord dStep) (plus (maxCode (ord dBase) (ord dStep)) (natCode n)) = true :=
      EffectiveSelfIndexedEpsilonOrder.le_trans (le_maxCode_right hvB hvS) hM_le_MN
    have hord_eq : ord (unfoldInd x A hfresh dBase dStep (n + 1)) =
        plus (maxCode (ord (unfoldInd x A hfresh dBase dStep n)) (ord dStep)) oneCode := by
      dsimp only [unfoldInd, ord]
      rw [ord_eqD, ord_substD]
    rw [hord_eq, natCode, ← plus_assoc _ _ _ hvM hvN hv1]
    apply plus_le_plus_left (maxCode_valid hvIH hvS) hvMN hv1
    unfold maxCode
    split
    · exact hstep_le
    · exact ih

theorem ord_unfoldInd_lt (x : ℕ) (A : Form) {Γ : Sequent}
    (hfresh : ∀ F ∈ Γ, hasFree x F = false)
    (dBase : Deriv (substF x .zero A :: Γ))
    (dStep : Deriv (neg A :: substF x (.succ (.var x)) A :: Γ)) (n : ℕ) :
    less (ord (unfoldInd x A hfresh dBase dStep n))
      (plus (maxCode (ord dBase) (ord dStep)) omegaCode) = true := by
  have hvB := ord_valid dBase
  have hvS := ord_valid dStep
  have hvM := maxCode_valid hvB hvS
  exact less_of_le_of_lt
    (ord_unfoldInd_le x A hfresh dBase dStep n)
    (plus_lt_right _ _ _ hvM (natCode_valid n) omegaCode_valid (natCode_lt_omegaCode n))

/-! ### 6. Neutral vs. Strict Steps and Controlled Descent in `EffectiveSelfIndexedEpsilon.Code` -/

/-- Classification of a proof-transformation step:
- `neutral`: strips a root weakening; `paOrdinal` is **unchanged**, finite `dsize` strictly drops.
- `strict`: strictly decreases `paOrdinal` under the actual comparator `EffectiveSelfIndexedEpsilon.less`. -/
inductive StepKind
  | neutral
  | strict
  deriving DecidableEq, Repr

/-- Controlled one-step measure: lexicographic pair `(paOrdinal d, dsize d)`.
Every step either strictly lowers `paOrdinal` under `less`, or keeps `paOrdinal` equal
while strictly lowering `dsize`. -/
def ControlledDrop {Γ₁ Γ₂ : Sequent} (k : StepKind) (d' : Deriv Γ₂) (d : Deriv Γ₁) : Prop :=
  match k with
  | .neutral => paOrdinal d' = paOrdinal d ∧ dsize d' < dsize d
  | .strict => less (paOrdinal d') (paOrdinal d) = true

/-- Strip a single neutral root `weak` from an empty-sequent derivation. -/
theorem weak_empty_inv {Γ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ ([] : Sequent)) : Γ = [] := by
  cases Γ with
  | nil => rfl
  | cons F _ => exact False.elim (by simpa using hsub F (List.mem_cons_self ..))

/-- Neutral weakening-strip step on `Deriv []`. -/
def stripRootWeak : Deriv [] → Deriv []
  | .weak hsub d => weak_empty_inv hsub ▸ d
  | d => d

theorem ord_stripRootWeak : ∀ d : Deriv [], ord (stripRootWeak d) = ord d
  | .weak hsub d => by
    have h := weak_empty_inv hsub
    cases h; rfl
  | .axTrue _ _ _ _ => rfl
  | .axId _ _ _ _ => rfl
  | .orL _ _ _ _ => rfl
  | .orR _ _ _ _ => rfl
  | .andR _ _ _ _ _ => rfl
  | .exR _ _ _ _ _ _ => rfl
  | .allR _ _ _ _ _ _ _ _ => rfl
  | .ind _ _ _ _ _ _ _ _ => rfl
  | .cut _ _ _ => rfl

theorem cutRank_stripRootWeak : ∀ d : Deriv [], cutRank (stripRootWeak d) = cutRank d
  | .weak hsub d => by
    have h := weak_empty_inv hsub
    cases h; rfl
  | .axTrue _ _ _ _ => rfl
  | .axId _ _ _ _ => rfl
  | .orL _ _ _ _ => rfl
  | .orR _ _ _ _ => rfl
  | .andR _ _ _ _ _ => rfl
  | .exR _ _ _ _ _ _ => rfl
  | .allR _ _ _ _ _ _ _ _ => rfl
  | .ind _ _ _ _ _ _ _ _ => rfl
  | .cut _ _ _ => rfl

theorem paOrdinal_stripRootWeak (d : Deriv []) : paOrdinal (stripRootWeak d) = paOrdinal d := by
  simp [paOrdinal, ord_stripRootWeak, cutRank_stripRootWeak]

theorem dsize_stripRootWeak_lt_of_weak {Γ : Sequent} (hsub : ∀ F ∈ Γ, F ∈ ([] : Sequent))
    (d : Deriv Γ) : dsize (stripRootWeak (.weak hsub d)) < dsize (.weak hsub d) := by
  have h := weak_empty_inv hsub
  cases h
  simp [stripRootWeak, dsize]

/-- Predicate: the root rule of a derivation is a `cut`. -/
def isRootCut {Γ : Sequent} : Deriv Γ → Prop
  | .cut _ _ _ => True
  | _ => False

/-- Any empty-sequent derivation is either a root `weak` (neutral) or a root `cut`. -/
theorem empty_root_weak_or_cut (d : Deriv []) :
    (∃ (Γ : Sequent) (hsub : ∀ F ∈ Γ, F ∈ ([] : Sequent)) (d₀ : Deriv Γ),
      d = .weak hsub d₀) ∨ isRootCut d := by
  cases d with
  | axTrue _ _ _ h => simp at h
  | axId _ _ h _ => simp at h
  | orL _ _ h _ => simp at h
  | orR _ _ h _ => simp at h
  | andR _ _ h _ _ => simp at h
  | exR _ _ _ h _ _ => simp at h
  | allR _ _ _ h _ _ _ _ => simp at h
  | @weak Γ _ hsub d₀ => exact Or.inl ⟨Γ, hsub, d₀, rfl⟩
  | ind _ _ _ h _ _ _ _ => simp at h
  | cut _ _ _ => exact Or.inr trivial

/-- Iteratively strip all neutral root `weak` rules from a `Deriv []`, preserving
`paOrdinal` exactly, never increasing `dsize`, and terminating at a root `cut`. -/
def stripAllRootWeaks : ∀ (d : Deriv []),
    { d' : Deriv [] // paOrdinal d' = paOrdinal d ∧ dsize d' ≤ dsize d ∧ isRootCut d' }
  | .axTrue _ _ _ h => False.elim (by simp at h)
  | .axId _ _ h _ => False.elim (by simp at h)
  | .orL _ _ h _ => False.elim (by simp at h)
  | .orR _ _ h _ => False.elim (by simp at h)
  | .andR _ _ h _ _ => False.elim (by simp at h)
  | .exR _ _ _ h _ _ => False.elim (by simp at h)
  | .allR _ _ _ h _ _ _ _ => False.elim (by simp at h)
  | .ind _ _ _ h _ _ _ _ => False.elim (by simp at h)
  | .cut A d₁ d₂ => ⟨.cut A d₁ d₂, rfl, le_refl _, trivial⟩
  | .weak hsub d₀ =>
    let h := weak_empty_inv hsub
    let d₀' : Deriv [] := h ▸ d₀
    let ⟨d', hord, hsz, hcut⟩ := stripAllRootWeaks d₀'
    have hd0_ord : paOrdinal d₀' = paOrdinal (.weak hsub d₀) := by
      cases h; rfl
    have hd0_sz : dsize d₀' < dsize (.weak hsub d₀) := by
      cases h; exact Nat.lt_succ_self _
    ⟨d', hord.trans hd0_ord, le_of_lt (lt_of_le_of_lt hsz hd0_sz), hcut⟩
termination_by d => dsize d
decreasing_by
  cases h
  exact Nat.lt_succ_self _

/-- Monotonicity of `paOrdinal` when `cutRank` stays constant and `ord` strictly drops. -/
theorem paOrdinal_drop_same_rank {Γ₁ Γ₂ : Sequent} {d' : Deriv Γ₂} {d : Deriv Γ₁}
    (hr : cutRank d' = cutRank d) (hord : less (ord d') (ord d) = true) :
    less (paOrdinal d') (paOrdinal d) = true := by
  unfold paOrdinal
  rw [hr]
  exact iterPower_mono_lt (cutRank d) hord

/-- Strict drop of `paOrdinal` under cut-rank reduction (`r + 1 → r` with `ord' < ω^ord`). -/
theorem paOrdinal_drop_rank {Γ₁ Γ₂ : Sequent} {d' : Deriv Γ₂} {d : Deriv Γ₁}
    (hr : cutRank d' + 1 = cutRank d)
    (hord : less (ord d') (power (ord d)) = true) :
    less (paOrdinal d') (paOrdinal d) = true := by
  unfold paOrdinal
  rw [← hr, iterPower_succ_eq]
  exact iterPower_mono_lt (cutRank d') hord

/-- Compression of neutral steps: given a controlled step function `step` on `Deriv []`
(where every `neutral` step keeps `paOrdinal` equal and lowers `dsize`, and every `strict`
step lowers `paOrdinal` under `EffectiveSelfIndexedEpsilon.less`), any derivation `d₀ : Deriv []`
induces a **strictly descending** sequence `f : ℕ → Code` in the valid `ε₀` subgrammar under
the actual comparator `EffectiveSelfIndexedEpsilon.less`. -/
theorem strict_descent_of_controlled_step
    (step : Deriv [] → Σ (_ : StepKind), Deriv [])
    (hctrl : ∀ d : Deriv [], ControlledDrop (step d).1 (step d).2 d)
    (d₀ : Deriv []) :
    ∃ f : ℕ → Code,
      f 0 = paOrdinal d₀ ∧
      (∀ n, valid (f n) = true ∧ belowEps0 (f n) = true) ∧
      (∀ n, less (f (n + 1)) (f n) = true) := by
  -- From any `d : Deriv []`, repeatedly apply `step` while it is `neutral`.
  -- Because `dsize` is a natural number and strictly decreases on each `neutral` step,
  -- a `strict` step is reached in finitely many steps with unchanged `paOrdinal`.
  have nextStrict : ∀ d : Deriv [],
      ∃ d' : Deriv [], less (paOrdinal d') (paOrdinal d) = true := by
    intro d
    generalize hN : dsize d = N
    induction N using Nat.strongRecOn generalizing d with
    | ind N ih =>
      have hc := hctrl d
      rcases hsd : step d with ⟨k, d₁⟩
      rw [hsd] at hc
      cases k with
      | strict => exact ⟨d₁, hc⟩
      | neutral =>
        rcases hc with ⟨heq, hsz⟩
        have hlt : dsize d₁ < N := by rw [← hN]; exact hsz
        obtain ⟨d₂, hdrop⟩ := ih (dsize d₁) hlt d₁ rfl
        exact ⟨d₂, by rwa [heq] at hdrop⟩
  -- Iterate `nextStrict` starting from `d₀`.
  let seq : ℕ → Deriv [] := fun n =>
    Nat.rec d₀ (fun _ prev => Classical.choose (nextStrict prev)) n
  refine ⟨fun n => paOrdinal (seq n), rfl, ?_, ?_⟩
  · intro n; exact ⟨paOrdinal_valid (seq n), paOrdinal_belowEps0 (seq n)⟩
  · intro n
    exact Classical.choose_spec (nextStrict (seq n))

/-- Single consistency corollary (kept strictly separate from uniform reflection):
if `EffectiveSelfIndexedEpsilon.less` is well-founded on valid codes below `ε₀`, then no
controlled-step system on `Deriv []` can admit a derivation of the empty sequent `[]`. -/
theorem pa_consistent_of_eps0_wf
    (hwf : WellFounded (fun a b : { c : Code // valid c = true ∧ belowEps0 c = true } =>
      less a.1 b.1 = true))
    (step : Deriv [] → Σ (_ : StepKind), Deriv [])
    (hctrl : ∀ d : Deriv [], ControlledDrop (step d).1 (step d).2 d)
    (d₀ : Deriv []) : False := by
  obtain ⟨f, _, hv, hdesc⟩ := strict_descent_of_controlled_step step hctrl d₀
  let g : ℕ → { c : Code // valid c = true ∧ belowEps0 c = true } := fun n => ⟨f n, hv n⟩
  have hacc : ∀ x, Acc (fun a b : { c : Code // valid c = true ∧ belowEps0 c = true } =>
      less a.1 b.1 = true) x := hwf.apply
  have aux : ∀ x, (∃ n, g n = x) → False := by
    intro x
    refine Acc.rec (fun y _ ih hy => ?_) (hacc x)
    obtain ⟨n, hn⟩ := hy
    have hlt : less (g (n + 1)).1 y.1 = true := by rw [← hn]; exact hdesc n
    exact ih (g (n + 1)) hlt ⟨n + 1, rfl⟩
  exact aux (g 0) ⟨0, rfl⟩

/-! ### 7. Concrete Computable Checks Below `ε₀` (actual comparator `less`) -/

/-- `0 < 1 < ω < ω^ω < ε₀` verified directly by the actual comparator `EffectiveSelfIndexedEpsilon.less`. -/
theorem eps0_chain_checks :
    less .zero oneCode = true ∧
    less oneCode omegaCode = true ∧
    less omegaCode (power omegaCode) = true ∧
    belowEps0 (power omegaCode) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zero_lt_of_ne_zero (by simp [oneCode])
  · simpa [natCode, oneCode, plus_zero_left] using natCode_lt_omegaCode 1
  · have h1 : less oneCode omegaCode = true := by
      simpa [natCode, oneCode, plus_zero_left] using natCode_lt_omegaCode 1
    simpa [omegaCode, less_power_power] using h1
  · exact belowEps0_power omegaCode_valid belowEps0_omegaCode

/-- Concrete `unfoldInd` ordinal drop check: `ω + 5 < ω + ω`. -/
theorem unfoldInd_sample_check :
    less (plus omegaCode (natCode 5)) (plus omegaCode omegaCode) = true :=
  plus_lt_right omegaCode (natCode 5) omegaCode
    omegaCode_valid (natCode_valid 5) omegaCode_valid (natCode_lt_omegaCode 5)

/-- Concrete `iterPower` rank-drop check: `ω^(1 + 2) < ω^(ω^1)`. -/
theorem rank_drop_sample_check :
    less (iterPower 1 (plus oneCode (natCode 2))) (iterPower 2 oneCode) = true := by
  rw [iterPower_succ_eq]
  apply iterPower_mono_lt 1
  have h1 : plus oneCode (natCode 2) = natCode 3 := by
    simp [natCode, plus_zero_left, ← plus_assoc _ _ _ oneCode_valid oneCode_valid oneCode_valid]
  rw [h1]
  exact natCode_lt_omegaCode 3

#print axioms paOrdinal_valid
#print axioms paOrdinal_belowEps0
#print axioms no_zero_rank_proof_of_bot
#print axioms ord_substD
#print axioms cutRank_substD
#print axioms cutRank_unfoldInd
#print axioms ord_unfoldInd_le
#print axioms ord_unfoldInd_lt
#print axioms stripAllRootWeaks
#print axioms paOrdinal_drop_same_rank
#print axioms paOrdinal_drop_rank
#print axioms strict_descent_of_controlled_step
#print axioms pa_consistent_of_eps0_wf
#print axioms eps0_chain_checks
#print axioms unfoldInd_sample_check
#print axioms rank_drop_sample_check




