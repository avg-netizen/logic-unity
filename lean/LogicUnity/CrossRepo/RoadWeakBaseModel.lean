import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic

/-!
# WEAK BASE: models of RCA₀, nonstandard ones included

The definitions follow S. G. Simpson, *Subsystems of Second Order Arithmetic*, sections I.2 (language, basic axioms) and I.7 (Σ⁰₁ induction, Δ⁰₁ comprehension, RCA₀).

* `Model`: a structure for the language of second-order arithmetic: numbers `N` with 0, 1, +, ·, <, and a family `sets` of subsets of `N`, the range of the set variables. `N` may be nonstandard.
* `TermFn`, `Sig0`: the functions given by numerical terms, and the predicates given by bounded (Σ⁰₀) formulas, with parameters for numbers and sets of the model. They are defined directly as the least
  classes with the clauses of the syntax, so no type of formulas is needed: each clause is one way to form a term or a formula.
* `Sig1`, `Pi1`: one unbounded number quantifier in front of a bounded formula.
* `RCA0`: the eight basic axioms, induction for Σ⁰₁, comprehension for Δ⁰₁, all with parameters.
* `standard`: ℕ with all sets is a model.

From the axioms: the numbers of a model form a commutative semiring with a discrete linear order (`instSemiring`, `instOrder`, `lt_iff`, `lt_succ`).
A theorem `∀ 𝔐, RCA0 𝔐 → φ` holds for each model; that this is the same as a derivation in RCA₀ is the completeness theorem, which is not used and not proved here.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase

/-- A structure for the language of second-order arithmetic. -/
structure Model where
  /-- The numbers. -/
  N : Type u
  [zero : Zero N]
  [one : One N]
  [add : Add N]
  [mul : Mul N]
  [lt : LT N]
  /-- The sets of numbers over which the set variables range. -/
  sets : Set (Set N)

attribute [instance] Model.zero Model.one Model.add Model.mul Model.lt

variable (𝔐 : Model.{u})

/-- The functions of `n` variables given by numerical terms with parameters. (0 and 1 are parameters.) -/
inductive TermFn {n : ℕ} : ((Fin n → 𝔐.N) → 𝔐.N) → Prop
  | var (i : Fin n) : TermFn fun v => v i
  | const (a : 𝔐.N) : TermFn fun _ => a
  | add {s t} : TermFn s → TermFn t → TermFn fun v => s v + t v
  | mul {s t} : TermFn s → TermFn t → TermFn fun v => s v * t v

/-- The predicates of `n` variables given by bounded formulas with parameters. In `ball` the new variable has number 0 and the bound does not contain it. -/
inductive Sig0 : {n : ℕ} → ((Fin n → 𝔐.N) → Prop) → Prop
  | eq {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Sig0 fun v => s v = t v
  | lt {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Sig0 fun v => s v < t v
  | mem {n} {t : (Fin n → 𝔐.N) → 𝔐.N} {X : Set 𝔐.N} : X ∈ 𝔐.sets → TermFn 𝔐 t → Sig0 fun v => t v ∈ X
  | not {n} {P : (Fin n → 𝔐.N) → Prop} : Sig0 P → Sig0 fun v => ¬ P v
  | and {n} {P Q : (Fin n → 𝔐.N) → Prop} : Sig0 P → Sig0 Q → Sig0 fun v => P v ∧ Q v
  | ball {n} {t : (Fin n → 𝔐.N) → 𝔐.N} {P : (Fin (n+1) → 𝔐.N) → Prop} : TermFn 𝔐 t → Sig0 P → Sig0 fun v => ∀ x, x < t v → P (Fin.cons x v)

/-- Σ⁰₁: `∃ x, θ` with θ bounded. -/
def Sig1 {n : ℕ} (P : (Fin n → 𝔐.N) → Prop) : Prop := ∃ θ : (Fin (n+1) → 𝔐.N) → Prop, Sig0 𝔐 θ ∧ ∀ v, P v ↔ ∃ x, θ (Fin.cons x v)
/-- Π⁰₁: `∀ x, θ` with θ bounded. -/
def Pi1 {n : ℕ} (P : (Fin n → 𝔐.N) → Prop) : Prop := ∃ θ : (Fin (n+1) → 𝔐.N) → Prop, Sig0 𝔐 θ ∧ ∀ v, P v ↔ ∀ x, θ (Fin.cons x v)

/-- **The axioms of RCA₀**, for a structure. -/
class RCA0 : Prop where
  succ_ne_zero : ∀ x : 𝔐.N, x + 1 ≠ 0
  succ_inj : ∀ x y : 𝔐.N, x + 1 = y + 1 → x = y
  add_zero : ∀ x : 𝔐.N, x + 0 = x
  add_succ : ∀ x y : 𝔐.N, x + (y + 1) = (x + y) + 1
  mul_zero : ∀ x : 𝔐.N, x * 0 = 0
  mul_succ : ∀ x y : 𝔐.N, x * (y + 1) = x * y + x
  not_lt_zero : ∀ x : 𝔐.N, ¬ x < 0
  lt_succ : ∀ x y : 𝔐.N, x < y + 1 ↔ x < y ∨ x = y
  /-- Induction for Σ⁰₁ formulas with parameters. -/
  induction : ∀ P : 𝔐.N → Prop, Sig1 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x
  /-- Comprehension for Δ⁰₁ formulas with parameters. -/
  comprehension : ∀ P : 𝔐.N → Prop, Sig1 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) → Pi1 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) → {x | P x} ∈ 𝔐.sets

/-- ℕ with all sets. -/
def standard : Model.{0} where
  N := ℕ
  sets := Set.univ

instance : RCA0 standard where
  succ_ne_zero := Nat.succ_ne_zero
  succ_inj _ _ := Nat.succ.inj
  add_zero := Nat.add_zero
  add_succ := Nat.add_succ
  mul_zero := Nat.mul_zero
  mul_succ := Nat.mul_succ
  not_lt_zero := Nat.not_lt_zero
  lt_succ _ _ := Nat.lt_succ_iff_lt_or_eq
  induction P _ z s x := Nat.rec (motive := P) z s x
  comprehension _ _ _ := Set.mem_univ _

variable {𝔐} {n : ℕ}

/-! ### The classes are closed under the other connectives and under substitution of terms -/

namespace TermFn
theorem subst {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, TermFn 𝔐 (σ i)) {t : (Fin n → 𝔐.N) → 𝔐.N} (k : TermFn 𝔐 t) : TermFn 𝔐 fun v => t fun i => σ i v := by
  induction k with
  | var i => exact h i
  | const a => exact .const a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
end TermFn

namespace Sig0
variable {P Q : (Fin n → 𝔐.N) → Prop}

theorem of_iff (h : Sig0 𝔐 P) (k : ∀ v, Q v ↔ P v) : Sig0 𝔐 Q := (funext fun v => propext (k v) : Q = P) ▸ h
theorem or (h : Sig0 𝔐 P) (k : Sig0 𝔐 Q) : Sig0 𝔐 fun v => P v ∨ Q v := (h.not.and k.not).not.of_iff fun _ => by tauto
theorem imp (h : Sig0 𝔐 P) (k : Sig0 𝔐 Q) : Sig0 𝔐 fun v => P v → Q v := (h.and k.not).not.of_iff fun _ => by tauto
/-- `ball` for a body written with the new variable as an argument. -/
theorem all {t : (Fin n → 𝔐.N) → 𝔐.N} {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : TermFn 𝔐 t) (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) :
    Sig0 𝔐 fun v => ∀ x, x < t v → R v x := (Sig0.ball h k).of_iff fun _ => Iff.rfl
theorem ex {t : (Fin n → 𝔐.N) → 𝔐.N} {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : TermFn 𝔐 t) (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) :
    Sig0 𝔐 fun v => ∃ x, x < t v ∧ R v x := (Sig0.all (R := fun v x => ¬ R v x) h k.not).not.of_iff fun _ => by push Not; rfl

theorem subst {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, TermFn 𝔐 (σ i)) (k : Sig0 𝔐 P) : Sig0 𝔐 fun v => P fun i => σ i v := by
  induction k generalizing m with
  | eq a b => exact .eq (a.subst h) (b.subst h)
  | lt a b => exact .lt (a.subst h) (b.subst h)
  | mem X a => exact .mem X (a.subst h)
  | not _ a => exact .not (a h)
  | and _ _ a b => exact .and (a h) (b h)
  | @ball n t P a _ b =>
    have := b (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
      (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h j).subst fun l => .var l.succ])
    exact (Sig0.ball (a.subst h) this).of_iff fun _ => Iff.rfl
end Sig0

/-- Proves that a predicate written with ∧, ∨, ¬, →, bounded quantifiers, =, < and ∈ is bounded. -/
macro "bounded" : tactic => `(tactic| repeat' first
  | assumption
  | exact TermFn.var _
  | exact TermFn.const _
  | apply TermFn.add
  | apply TermFn.mul
  | apply Sig0.eq
  | apply Sig0.lt
  | apply Sig0.and
  | apply Sig0.or
  | apply Sig0.all
  | apply Sig0.ex
  | apply Sig0.not
  | apply Sig0.imp
  | apply Sig0.mem)

/-- A Σ⁰₁ formula, with the quantified variable as an argument of the matrix. -/
theorem Sig1.mk {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig1 𝔐 fun v => ∃ x, R v x := ⟨_, h, fun _ => Iff.rfl⟩
theorem Pi1.mk {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Pi1 𝔐 fun v => ∀ x, R v x := ⟨_, h, fun _ => Iff.rfl⟩
theorem Sig1.of_iff {P Q : (Fin n → 𝔐.N) → Prop} (h : Sig1 𝔐 P) (k : ∀ v, Q v ↔ P v) : Sig1 𝔐 Q := (funext fun v => propext (k v) : Q = P) ▸ h
theorem Pi1.of_iff {P Q : (Fin n → 𝔐.N) → Prop} (h : Pi1 𝔐 P) (k : ∀ v, Q v ↔ P v) : Pi1 𝔐 Q := (funext fun v => propext (k v) : Q = P) ▸ h
theorem Sig0.sig1 {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : Sig1 𝔐 P := ⟨_, h.subst (σ := fun i (w : Fin (n+1) → 𝔐.N) => w i.succ) fun _ => .var _, fun _ => ⟨fun p => ⟨0, p⟩, fun ⟨_, p⟩ => p⟩⟩
theorem Sig0.pi1 {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : Pi1 𝔐 P := ⟨_, h.subst (σ := fun i (w : Fin (n+1) → 𝔐.N) => w i.succ) fun _ => .var _, fun _ => ⟨fun p _ => p, fun p => p 0⟩⟩

/-! ### Arithmetic in a model -/

namespace RCA0
variable [RCA0 𝔐]

/-- Induction for a bounded formula. -/
theorem ind0 {P : 𝔐.N → Prop} (z : P 0) (s : ∀ x, P x → P (x + 1)) (x : 𝔐.N) (h : Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) := by bounded) : P x := induction P h.sig1 z s x

theorem zero_add' (x : 𝔐.N) : 0 + x = x := ind0 (P := fun x => 0 + x = x) (add_zero _) (fun x h => by rw [add_succ, h]) x
theorem succ_add' (x y : 𝔐.N) : (x + 1) + y = (x + y) + 1 :=
  ind0 (P := fun y => (x + 1) + y = (x + y) + 1) (by rw [add_zero, add_zero]) (fun y h => by rw [add_succ, h, add_succ]) y
theorem add_comm' (x y : 𝔐.N) : x + y = y + x := ind0 (P := fun y => x + y = y + x) (by rw [add_zero, zero_add']) (fun y h => by rw [add_succ, h, succ_add']) y
theorem add_assoc' (x y z : 𝔐.N) : (x + y) + z = x + (y + z) :=
  ind0 (P := fun z => (x + y) + z = x + (y + z)) (by rw [add_zero, add_zero]) (fun z h => by rw [add_succ, h, add_succ, add_succ]) z
theorem zero_mul' (x : 𝔐.N) : 0 * x = 0 := ind0 (P := fun x => 0 * x = 0) (mul_zero _) (fun x h => by rw [mul_succ, h, add_zero]) x
theorem succ_mul' (x y : 𝔐.N) : (x + 1) * y = x * y + y :=
  ind0 (P := fun y => (x + 1) * y = x * y + y) (by rw [mul_zero, mul_zero, add_zero])
    (fun y h => by rw [mul_succ, h, mul_succ, add_succ (x * y + y) x, add_succ (x * y + x) y, add_assoc' _ y x, add_assoc' _ x y, add_comm' y x]) y
theorem mul_comm' (x y : 𝔐.N) : x * y = y * x := ind0 (P := fun y => x * y = y * x) (by rw [mul_zero, zero_mul']) (fun y h => by rw [mul_succ, h, succ_mul']) y
theorem mul_add' (x y z : 𝔐.N) : x * (y + z) = x * y + x * z :=
  ind0 (P := fun z => x * (y + z) = x * y + x * z) (by rw [add_zero, mul_zero, add_zero]) (fun z h => by rw [add_succ, mul_succ, h, mul_succ, add_assoc']) z
theorem mul_assoc' (x y z : 𝔐.N) : (x * y) * z = x * (y * z) :=
  ind0 (P := fun z => (x * y) * z = x * (y * z)) (by rw [mul_zero, mul_zero, mul_zero]) (fun z h => by rw [mul_succ, h, mul_succ, mul_add']) z
theorem mul_one' (x : 𝔐.N) : x * 1 = x := by have := mul_succ x 0; rwa [zero_add', mul_zero, zero_add'] at this

/-- The numbers of a model of RCA₀ form a commutative semiring. -/
instance instSemiring : CommSemiring 𝔐.N where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero
  add_comm := add_comm'
  left_distrib := mul_add'
  right_distrib x y z := by change (x + y) * z = x * z + y * z; rw [mul_comm', mul_add', mul_comm' z x, mul_comm' z y]
  zero_mul := zero_mul'
  mul_zero := mul_zero
  mul_assoc := mul_assoc'
  one_mul x := by change 1 * x = x; rw [mul_comm', mul_one']
  mul_one := mul_one'
  mul_comm := mul_comm'
  nsmul := nsmulRec
  npow := npowRec

theorem lt_add_succ (x d : 𝔐.N) : x < x + d + 1 :=
  ind0 (P := fun d => x < x + d + 1) (by rw [add_zero, lt_succ]; exact .inr rfl) (fun d h => by rw [add_succ, lt_succ]; exact .inl h) d

/-- `<` is the order of addition. -/
theorem lt_iff (x y : 𝔐.N) : x < y ↔ ∃ d, y = x + d + 1 := by
  refine ⟨fun h => ?_, by rintro ⟨d, rfl⟩; exact lt_add_succ x d⟩
  have key : ∃ d, x < y → y = x + d + 1 := by
    refine induction (fun y => ∃ d, x < y → y = x + d + 1) (Sig1.mk (R := fun v d => x < v 0 → v 0 = x + d + 1) (by bounded)) ⟨0, fun h => absurd h (not_lt_zero x)⟩ ?_ y
    rintro y ⟨d, k⟩
    by_cases l : x < y
    · exact ⟨d + 1, fun _ => by rw [add_succ, ← k l]⟩
    · refine ⟨0, fun h => ?_⟩
      rcases (lt_succ x y).mp h with h | rfl
      exacts [absurd h l, by rw [add_zero]]
  exact key.elim fun d k => ⟨d, k h⟩

theorem cancel (x y z : 𝔐.N) (h : x + y = x + z) : y = z := by
  have key : x + y = x + z → y = z := by
    refine ind0 (P := fun x => x + y = x + z → y = z) (fun h => by rwa [zero_add', zero_add'] at h) (fun x k h => k ?_) x
    rw [succ_add', succ_add'] at h; exact succ_inj _ _ h
  exact key h

theorem irrefl (x : 𝔐.N) : ¬ x < x := by
  rw [lt_iff]; rintro ⟨d, h⟩
  exact succ_ne_zero d (cancel x _ _ (by rw [add_succ, ← h, add_zero]))
theorem trans' {x y z : 𝔐.N} (h : x < y) (k : y < z) : x < z := by
  rw [lt_iff] at *; obtain ⟨d, rfl⟩ := h; obtain ⟨e, rfl⟩ := k
  exact ⟨d + 1 + e, by ring⟩
theorem zero_or_succ (x : 𝔐.N) : x = 0 ∨ ∃ y, x = y + 1 := by
  obtain ⟨y, h | h⟩ := induction (fun x => ∃ y, x = 0 ∨ x = y + 1) (Sig1.mk (R := fun v y => v 0 = 0 ∨ v 0 = y + 1) (by bounded)) ⟨0, .inl rfl⟩ (fun x _ => ⟨x, .inr rfl⟩) x
  exacts [.inl h, .inr ⟨y, h⟩]
theorem tri (x y : 𝔐.N) : x < y ∨ x = y ∨ y < x := by
  refine ind0 (P := fun y => x < y ∨ x = y ∨ y < x) ?_ (fun y h => ?_) y
  · rcases zero_or_succ x with h | ⟨z, rfl⟩
    exacts [.inr (.inl h), .inr (.inr ((lt_iff _ _).mpr ⟨z, by rw [zero_add']⟩))]
  · rcases h with h | h | h
    · exact .inl ((lt_succ _ _).mpr (.inl h))
    · exact .inl ((lt_succ _ _).mpr (.inr h))
    · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h
      rcases zero_or_succ d with rfl | ⟨e, rfl⟩
      · exact .inr (.inl (by rw [add_zero]))
      · exact .inr (.inr ((lt_iff _ _).mpr ⟨e, by ring⟩))

open Classical in
/-- The numbers of a model of RCA₀ are linearly ordered. -/
noncomputable instance instOrder : LinearOrder 𝔐.N where
  le x y := x < y ∨ x = y
  lt := (· < ·)
  le_refl _ := .inr rfl
  le_trans x y z := by rintro (h | rfl) (k | rfl); exacts [.inl (trans' h k), .inl h, .inl k, .inr rfl]
  lt_iff_le_not_ge x y := ⟨fun h => ⟨.inl h, by rintro (k | rfl); exacts [irrefl _ (trans' h k), irrefl _ h]⟩, by rintro ⟨h | rfl, k⟩; exacts [h, absurd (.inr rfl) k]⟩
  le_antisymm x y := by rintro (h | rfl) (k | h'); exacts [absurd (trans' h k) (irrefl _), h'.symm, rfl, rfl]
  le_total x y := by rcases tri x y with h | h | h; exacts [.inl (.inl h), .inl (.inr h), .inr (.inl h)]
  toDecidableLE _ _ := propDecidable _

theorem le_iff (x y : 𝔐.N) : x ≤ y ↔ ∃ d, y = x + d := by
  constructor
  · rintro (h | rfl)
    · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h; exact ⟨d + 1, by ring⟩
    · exact ⟨0, (add_zero _).symm⟩
  · rintro ⟨d, rfl⟩
    rcases zero_or_succ d with rfl | ⟨e, rfl⟩
    exacts [.inr (add_zero _).symm, .inl ((lt_iff _ _).mpr ⟨e, by ring⟩)]
theorem lt_succ_le (x y : 𝔐.N) : x < y + 1 ↔ x ≤ y := lt_succ x y
theorem succ_le (x y : 𝔐.N) : x + 1 ≤ y ↔ x < y := by rw [← lt_succ_le]; exact ⟨fun h => by obtain ⟨d, k⟩ := (lt_iff _ _).mp h; exact (lt_iff _ _).mpr ⟨d, succ_inj _ _ (by rw [k]; ring)⟩,
  fun h => by obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h; exact (lt_iff _ _).mpr ⟨d, by ring⟩⟩

instance : CanonicallyOrderedAdd 𝔐.N where
  exists_add_of_le h := (le_iff _ _).mp h
  le_self_add _ y := (le_iff _ _).mpr ⟨y, rfl⟩
  le_add_self _ y := (le_iff _ _).mpr ⟨y, add_comm _ _⟩

instance : IsOrderedCancelAddMonoid 𝔐.N where
  add_le_add_left x y h z := by obtain ⟨d, rfl⟩ := (le_iff _ _).mp h; exact (le_iff _ _).mpr ⟨d, by ring⟩
  le_of_add_le_add_left x y z h := by obtain ⟨d, k⟩ := (le_iff _ _).mp h; exact (le_iff _ _).mpr ⟨d, cancel x _ _ (by rw [k]; ring)⟩

theorem mul_le (a b c d : 𝔐.N) (h : a ≤ b) (k : c ≤ d) : a * c ≤ b * d := by
  obtain ⟨e, rfl⟩ := (le_iff _ _).mp h; obtain ⟨f, rfl⟩ := (le_iff _ _).mp k
  exact (le_iff _ _).mpr ⟨a * f + e * c + e * f, by ring⟩

end RCA0

theorem Sig0.le [RCA0 𝔐] {s t : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 s) (k : TermFn 𝔐 t) : Sig0 𝔐 fun v => s v ≤ t v := (Sig0.lt k h).not.of_iff fun _ => not_lt.symm

end LogicUnity.CrossRepo.WeakBase
