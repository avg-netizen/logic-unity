import LogicUnity.CrossRepo.RoadWeakBaseClosRec

/-!
# WEAK BASE: the language of second-order arithmetic, and RCA₀ as a set of sentences

* `Tm n`: numerical terms with n number variables: variables, 0, 1, +, ·.
* `Fml T n k`: formulas with n free number variables and k free set variables, over a type T of terms: =, <, ∈, ¬, ∧, ∀ over numbers, ∀ over sets. `Fml Tm` is the language of second-order arithmetic.
  The other connectives, ∃ and the bounded quantifiers are abbreviations. In `∀` the new variable is number 0, and the old number i is number i + 1.
  (The terms are a parameter only because `RoadWeakBaseSynExt` uses the same formulas once more with more terms.)
* `Sat`: truth in a structure. `Sentence`: no free variables. `𝔐 ⊨ φ`, `𝔐 ⊨* T`, `T ⊢* φ` ("true in every model of T").
* `Bdd`: the bounded formulas. `Arith`: no set quantifiers.
* **`RCA`**: the eight basic axioms, and for all bounded θ, ψ with any number of parameters the closures of the axioms of Σ⁰₁ induction and Δ⁰₁ comprehension.
* **`rca_iff`**: a structure is a model of the set `RCA` iff `RCA0` holds.

No derivations occur here; `⊢*` is defined by models. That it agrees with derivability is `prv_iff` in `RoadWeakBaseDrvCmp`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### Terms -/

/-- The extension of a valuation by a new variable number 0, and the empty valuation. -/
abbrev cns {α : Type*} {n : ℕ} (x : α) (v : Fin n → α) : Fin (n+1) → α := Fin.cons x v
abbrev nil {α : Type*} : Fin 0 → α := fun i => i.elim0
theorem nil_eq {α : Type*} (v : Fin 0 → α) : v = nil := funext fun i => i.elim0

/-- The numerical terms. -/
inductive Tm (n : ℕ) : Type
  | var (i : Fin n) | zero | one | add (s t : Tm n) | mul (s t : Tm n)

/-- What the quantifiers need from a type of terms: variables, and the shift that makes room for a new variable number 0. -/
class Trm (T : ℕ → Type) where
  var {n : ℕ} : Fin n → T n
  up {n : ℕ} : T n → T (n+1)
/-- Values of terms in a structure. -/
class Eval (T : ℕ → Type) [Trm T] (𝔐 : Model.{u}) where
  ev {n : ℕ} : T n → (Fin n → 𝔐.N) → 𝔐.N
  ev_var {n : ℕ} (i : Fin n) (v : Fin n → 𝔐.N) : ev (Trm.var i) v = v i
  ev_up {n : ℕ} (t : T n) (x : 𝔐.N) (v : Fin n → 𝔐.N) : ev (Trm.up t) (cns x v) = ev t v
export Trm (up)
export Eval (ev)

namespace Tm
/-- Substitution of terms for the variables. -/
def sub {n m : ℕ} (σ : Fin n → Tm m) : Tm n → Tm m
  | var i => σ i | zero => zero | one => one | add s t => add (s.sub σ) (t.sub σ) | mul s t => mul (s.sub σ) (t.sub σ)
def val {𝔐 : Model.{u}} {n : ℕ} (v : Fin n → 𝔐.N) : Tm n → 𝔐.N
  | var i => v i | zero => 0 | one => 1 | add s t => s.val v + t.val v | mul s t => s.val v * t.val v
theorem val_sub {𝔐 : Model.{u}} {n m : ℕ} (σ : Fin n → Tm m) (v : Fin m → 𝔐.N) (t : Tm n) : (t.sub σ).val v = t.val fun i => (σ i).val v := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add _ _ a b => simp only [sub, val, a, b]
  | mul _ _ a b => simp only [sub, val, a, b]
end Tm

instance : Trm Tm := ⟨.var, Tm.sub fun i => .var i.succ⟩
instance (𝔐 : Model.{u}) : Eval Tm 𝔐 := ⟨fun t v => t.val v, fun _ _ => rfl, fun t x v => by exact Tm.val_sub _ _ t⟩

/-- The variables by number: `v0` is the variable of the innermost quantifier. -/
def v0 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+1) := Trm.var 0
def v1 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+2) := up v0
def v2 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+3) := up v1
def v3 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+4) := up v2
def v4 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+5) := up v3
def v5 {T : ℕ → Type} [Trm T] {n : ℕ} : T (n+6) := up v4

/-- The set variables by number. -/
def X0 {k : ℕ} : Fin (k+1) := 0
def X1 {k : ℕ} : Fin (k+2) := Fin.succ X0
def X2 {k : ℕ} : Fin (k+3) := Fin.succ X1
def X3 {k : ℕ} : Fin (k+4) := Fin.succ X2
def X4 {k : ℕ} : Fin (k+5) := Fin.succ X3

/-! ### Formulas -/

/-- **The formulas**, with n free number variables and k free set variables. -/
inductive Fml (T : ℕ → Type) : ℕ → ℕ → Type
  | eq {n k : ℕ} (s t : T n) : Fml T n k
  | lt {n k : ℕ} (s t : T n) : Fml T n k
  | mem {n k : ℕ} (t : T n) (X : Fin k) : Fml T n k
  | not {n k : ℕ} (φ : Fml T n k) : Fml T n k
  | and {n k : ℕ} (φ ψ : Fml T n k) : Fml T n k
  | all {n k : ℕ} (φ : Fml T (n+1) k) : Fml T n k
  | allS {n k : ℕ} (φ : Fml T n (k+1)) : Fml T n k

namespace Fml
variable {T : ℕ → Type} {n k : ℕ}
def or (φ ψ : Fml T n k) : Fml T n k := not (and (not φ) (not ψ))
def imp (φ ψ : Fml T n k) : Fml T n k := not (and φ (not ψ))
def iff (φ ψ : Fml T n k) : Fml T n k := and (imp φ ψ) (imp ψ φ)
def ex (φ : Fml T (n+1) k) : Fml T n k := not (all (not φ))
def exS (φ : Fml T n (k+1)) : Fml T n k := not (allS (not φ))
/-- `∀ x < t, φ`; the bound does not contain x. -/
def ball [Trm T] (t : T n) (φ : Fml T (n+1) k) : Fml T n k := all (imp (lt v0 (up t)) φ)
def bex [Trm T] (t : T n) (φ : Fml T (n+1) k) : Fml T n k := ex (and (lt v0 (up t)) φ)
/-- The universal closure. -/
def clN : {n : ℕ} → Fml T n k → Fml T 0 k
  | 0, φ => φ
  | _+1, φ => clN (all φ)
def clS : {k : ℕ} → Fml T 0 k → Fml T 0 0
  | 0, φ => φ
  | _+1, φ => clS (allS φ)
def cl (φ : Fml T n k) : Fml T 0 0 := clS (clN φ)
end Fml

scoped infix:50 " ≐ " => Fml.eq
scoped infix:50 " ≺ " => Fml.lt
scoped infix:50 " ε " => Fml.mem
scoped prefix:max "∼" => Fml.not
scoped infixr:35 " ⋏ " => Fml.and
scoped infixr:30 " ⋎ " => Fml.or
scoped infixr:25 " ⟹ " => Fml.imp
scoped infix:20 " ⟺ " => Fml.iff

/-- **Truth in a structure.** The set variables range over the sets of the structure. -/
def Sat {T : ℕ → Type} [Trm T] {𝔐 : Model.{u}} [Eval T 𝔐] : {n k : ℕ} → Fml T n k → (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop
  | _, _, .eq s t, v, _ => ev s v = ev t v
  | _, _, .lt s t, v, _ => ev s v < ev t v
  | _, _, .mem t X, v, V => ev t v ∈ (V X).1
  | _, _, .not φ, v, V => ¬ Sat φ v V
  | _, _, .and φ ψ, v, V => Sat φ v V ∧ Sat ψ v V
  | _, _, .all φ, v, V => ∀ x, Sat φ (cns x v) V
  | _, _, .allS φ, v, V => ∀ X, Sat φ v (cns X V)

section
variable {T : ℕ → Type} [Trm T] {𝔐 : Model.{u}} [Eval T 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

@[simp] theorem ev_v0 (x : 𝔐.N) : ev (v0 : T (n+1)) (cns x v) = x := Eval.ev_var _ _
@[simp] theorem ev_up (t : T n) (x : 𝔐.N) : ev (up t) (cns x v) = ev t v := Eval.ev_up _ _ _
@[simp] theorem v1_eq : (v1 : T (n+2)) = up v0 := rfl
@[simp] theorem v2_eq : (v2 : T (n+3)) = up (up v0) := rfl
@[simp] theorem v3_eq : (v3 : T (n+4)) = up (up (up v0)) := rfl
@[simp] theorem v4_eq : (v4 : T (n+5)) = up (up (up (up v0))) := rfl
@[simp] theorem v5_eq : (v5 : T (n+6)) = up (up (up (up (up v0)))) := rfl
@[simp] theorem X0_val (X : 𝔐.sets) : cns X V X0 = X := rfl
@[simp] theorem X1_val (X Y : 𝔐.sets) : cns X (cns Y V) X1 = Y := rfl
@[simp] theorem X2_val (X Y Z : 𝔐.sets) : cns X (cns Y (cns Z V)) X2 = Z := rfl
@[simp] theorem X3_val (X Y Z W : 𝔐.sets) : cns X (cns Y (cns Z (cns W V))) X3 = W := rfl
@[simp] theorem X4_val (X Y Z W U : 𝔐.sets) : cns X (cns Y (cns Z (cns W (cns U V)))) X4 = U := rfl
@[simp] theorem sat_eq {s t : T n} : Sat (s ≐ t) v V ↔ ev s v = ev t v := Iff.rfl
@[simp] theorem sat_lt {s t : T n} : Sat (s ≺ t) v V ↔ ev s v < ev t v := Iff.rfl
@[simp] theorem sat_mem {t : T n} {X : Fin k} : Sat (t ε X) v V ↔ ev t v ∈ (V X).1 := Iff.rfl
@[simp] theorem sat_not {φ : Fml T n k} : Sat ∼φ v V ↔ ¬ Sat φ v V := Iff.rfl
@[simp] theorem sat_and {φ ψ : Fml T n k} : Sat (φ ⋏ ψ) v V ↔ Sat φ v V ∧ Sat ψ v V := Iff.rfl
@[simp] theorem sat_all {φ : Fml T (n+1) k} : Sat φ.all v V ↔ ∀ x, Sat φ (cns x v) V := Iff.rfl
@[simp] theorem sat_allS {φ : Fml T n (k+1)} : Sat φ.allS v V ↔ ∀ X, Sat φ v (cns X V) := Iff.rfl
@[simp] theorem sat_or {φ ψ : Fml T n k} : Sat (φ ⋎ ψ) v V ↔ Sat φ v V ∨ Sat ψ v V := by simp only [Fml.or, sat_not, sat_and]; tauto
@[simp] theorem sat_imp {φ ψ : Fml T n k} : Sat (φ ⟹ ψ) v V ↔ (Sat φ v V → Sat ψ v V) := by simp only [Fml.imp, sat_not, sat_and]; tauto
@[simp] theorem sat_iff {φ ψ : Fml T n k} : Sat (φ ⟺ ψ) v V ↔ (Sat φ v V ↔ Sat ψ v V) := by simp only [Fml.iff, sat_imp, sat_and]; tauto
@[simp] theorem sat_ex {φ : Fml T (n+1) k} : Sat φ.ex v V ↔ ∃ x, Sat φ (cns x v) V := by simp [Fml.ex]
@[simp] theorem sat_exS {φ : Fml T n (k+1)} : Sat φ.exS v V ↔ ∃ X, Sat φ v (cns X V) := by simp only [Fml.exS, sat_not, sat_allS, not_forall, not_not]
@[simp] theorem sat_ball {t : T n} {φ : Fml T (n+1) k} : Sat (φ.ball t) v V ↔ ∀ x, x < ev t v → Sat φ (cns x v) V := by simp [Fml.ball]
@[simp] theorem sat_bex {t : T n} {φ : Fml T (n+1) k} : Sat (φ.bex t) v V ↔ ∃ x, x < ev t v ∧ Sat φ (cns x v) V := by simp [Fml.bex]

theorem sat_clN : ∀ {n : ℕ} (φ : Fml T n k), Sat φ.clN nil V ↔ ∀ v : Fin n → 𝔐.N, Sat φ v V
  | 0, φ => ⟨fun h v => nil_eq v ▸ h, fun h => h _⟩
  | n+1, φ => (sat_clN φ.all).trans ⟨fun h v => by have := h (Fin.tail v) (v 0); rwa [cns, Fin.cons_self_tail] at this, fun h v x => h _⟩
theorem sat_clS : ∀ {k : ℕ} (φ : Fml T 0 k), Sat φ.clS (nil (α := 𝔐.N)) nil ↔ ∀ V : Fin k → 𝔐.sets, Sat φ nil V
  | 0, φ => ⟨fun h v => nil_eq v ▸ h, fun h => h _⟩
  | n+1, φ => (sat_clS φ.allS).trans ⟨fun h v => by have := h (Fin.tail v) (v 0); rwa [cns, Fin.cons_self_tail] at this, fun h v x => h _⟩
theorem sat_cl (φ : Fml T n k) : Sat φ.cl (nil (α := 𝔐.N)) nil ↔ ∀ (V : Fin k → 𝔐.sets) (v : Fin n → 𝔐.N), Sat φ v V := (sat_clS _).trans (forall_congr' fun _ => sat_clN φ)
end

/-! ### Substitution -/

/-- A substitution under a quantifier. -/
def lft {n m : ℕ} (σ : Fin n → Tm m) : Fin (n+1) → Tm (m+1) := Fin.cons v0 fun i => up (σ i)
def lftS {k l : ℕ} (τ : Fin k → Fin l) : Fin (k+1) → Fin (l+1) := Fin.cons 0 fun i => (τ i).succ
/-- Substitution of terms for the number variables and of set variables for the set variables. -/
def Fml.sub : {n k m l : ℕ} → (Fin n → Tm m) → (Fin k → Fin l) → Fml Tm n k → Fml Tm m l
  | _, _, _, _, σ, _, .eq s t => .eq (s.sub σ) (t.sub σ)
  | _, _, _, _, σ, _, .lt s t => .lt (s.sub σ) (t.sub σ)
  | _, _, _, _, σ, τ, .mem t X => .mem (t.sub σ) (τ X)
  | _, _, _, _, σ, τ, .not φ => .not (φ.sub σ τ)
  | _, _, _, _, σ, τ, .and φ ψ => .and (φ.sub σ τ) (ψ.sub σ τ)
  | _, _, _, _, σ, τ, .all φ => .all (φ.sub (lft σ) τ)
  | _, _, _, _, σ, τ, .allS φ => .allS (φ.sub σ (lftS τ))

variable {𝔐 : Model.{u}}

theorem sat_sub {n k : ℕ} (φ : Fml Tm n k) : ∀ {m l : ℕ} (σ : Fin n → Tm m) (τ : Fin k → Fin l) (v : Fin m → 𝔐.N) (V : Fin l → 𝔐.sets),
    Sat (φ.sub σ τ) v V ↔ Sat φ (fun i => (σ i).val v) fun i => V (τ i) := by
  induction φ with
  | eq s t => intro m l σ τ v V; exact iff_of_eq (congrArg₂ _ (s.val_sub σ v) (t.val_sub σ v))
  | lt s t => intro m l σ τ v V; exact iff_of_eq (congrArg₂ _ (s.val_sub σ v) (t.val_sub σ v))
  | mem t X => intro m l σ τ v V; exact iff_of_eq (congrArg (· ∈ (V (τ X)).1) (t.val_sub σ v))
  | not _ a => intro m l σ τ v V; exact not_congr (a ..)
  | and _ _ a b => intro m l σ τ v V; exact and_congr (a ..) (b ..)
  | all φ a =>
    intro m l σ τ v V; refine forall_congr' fun x => (a ..).trans (iff_of_eq ?_)
    congr 1; funext i; refine Fin.cases rfl (fun i => ?_) i; exact ev_up (T := Tm) (σ i) x
  | allS φ a =>
    intro m l σ τ v V; refine forall_congr' fun x => (a ..).trans (iff_of_eq ?_)
    congr 1; funext i; exact Fin.cases rfl (fun i => rfl) i

/-- φ(t), for the variable number 0. -/
def Fml.at {n k : ℕ} (φ : Fml Tm (n+1) k) (t : Tm n) : Fml Tm n k := φ.sub (Fin.cons t Tm.var) id
/-- φ(x + 1). -/
def Fml.next {n k : ℕ} (φ : Fml Tm (n+1) k) : Fml Tm (n+1) k := φ.sub (Fin.cons (.add v0 .one) fun i => .var i.succ) id
/-- Room for one more set variable number 0. -/
def Fml.upS {n k : ℕ} (φ : Fml Tm n k) : Fml Tm n (k+1) := φ.sub Tm.var Fin.succ

section
variable {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}
@[simp] theorem sat_at (φ : Fml Tm (n+1) k) (t : Tm n) : Sat (φ.at t) v V ↔ Sat φ (cns (ev t v) v) V := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem sat_next (φ : Fml Tm (n+1) k) (x : 𝔐.N) : Sat φ.next (cns x v) V ↔ Sat φ (cns (x + 1) v) V := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem sat_upS (φ : Fml Tm n k) (X : 𝔐.sets) : Sat φ.upS v (cns X V) ↔ Sat φ v V := sat_sub φ _ _ _ _
end

/-! ### Classes of formulas -/

/-- **The bounded formulas** (Σ⁰₀). -/
inductive Bdd : {n k : ℕ} → Fml Tm n k → Prop
  | eq {n k} (s t : Tm n) : Bdd (k := k) (s ≐ t)
  | lt {n k} (s t : Tm n) : Bdd (k := k) (s ≺ t)
  | mem {n k} (t : Tm n) (X : Fin k) : Bdd (t ε X)
  | not {n k} {φ : Fml Tm n k} : Bdd φ → Bdd ∼φ
  | and {n k} {φ ψ : Fml Tm n k} : Bdd φ → Bdd ψ → Bdd (φ ⋏ ψ)
  | ball {n k} (t : Tm n) {φ : Fml Tm (n+1) k} : Bdd φ → Bdd (φ.ball t)

/-- **The arithmetical formulas**: no set quantifiers. -/
inductive Arith : {n k : ℕ} → Fml Tm n k → Prop
  | eq {n k} (s t : Tm n) : Arith (k := k) (s ≐ t)
  | lt {n k} (s t : Tm n) : Arith (k := k) (s ≺ t)
  | mem {n k} (t : Tm n) (X : Fin k) : Arith (t ε X)
  | not {n k} {φ : Fml Tm n k} : Arith φ → Arith ∼φ
  | and {n k} {φ ψ : Fml Tm n k} : Arith φ → Arith ψ → Arith (φ ⋏ ψ)
  | all {n k} {φ : Fml Tm (n+1) k} : Arith φ → Arith φ.all

theorem Bdd.arith {n k : ℕ} {φ : Fml Tm n k} (h : Bdd φ) : Arith φ := by
  induction h with
  | eq s t => exact .eq s t
  | lt s t => exact .lt s t
  | mem t X => exact .mem t X
  | not _ a => exact .not a
  | and _ _ a b => exact .and a b
  | ball t _ a => exact .all (.not (.and (.lt _ _) (.not a)))

theorem termFn {n : ℕ} (t : Tm n) : TermFn 𝔐 fun v => ev t v := by
  induction t with
  | var i => exact .var i
  | zero => exact .const 0
  | one => exact .const 1
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

/-- A bounded formula gives a relation in `Sig0`. -/
theorem Bdd.sig0 {n k : ℕ} {φ : Fml Tm n k} (h : Bdd φ) : ∀ V : Fin k → 𝔐.sets, Sig0 𝔐 fun v => Sat φ v V := by
  induction h with
  | eq s t => exact fun V => .eq (termFn s) (termFn t)
  | lt s t => exact fun V => .lt (termFn s) (termFn t)
  | mem t X => exact fun V => .mem (V X).2 (termFn t)
  | not _ a => exact fun V => .not (a V)
  | and _ _ a b => exact fun V => .and (a V) (b V)
  | ball t _ a => exact fun V => (Sig0.ball (termFn t) (a V)).of_iff fun v => sat_ball
/-- An arithmetical formula gives a relation in `Ari`. -/
theorem Arith.ari {n k : ℕ} {φ : Fml Tm n k} (h : Arith φ) : ∀ V : Fin k → 𝔐.sets, Ari 𝔐 fun v => Sat φ v V := by
  induction h with
  | eq s t => exact fun V => .base (.eq (termFn s) (termFn t))
  | lt s t => exact fun V => .base (.lt (termFn s) (termFn t))
  | mem t X => exact fun V => .base (.mem (V X).2 (termFn t))
  | not _ a => exact fun V => .not (a V)
  | and _ _ a b => exact fun V => .and (a V) (b V)
  | all _ a => exact fun V => .all (a V)

/-- The parameters of a relation as values of variables: each number variable of φ is a variable of the relation or has a fixed value. -/
def val {n m : ℕ} (σ : Fin m → Fin n ⊕ 𝔐.N) (v : Fin n → 𝔐.N) : Fin m → 𝔐.N := fun i => Sum.elim v id (σ i)
def IsF {n : ℕ} (P : (Fin n → 𝔐.N) → Prop) : Prop := ∃ m k, ∃ φ : Fml Tm m k, Bdd φ ∧ ∃ (σ : Fin m → Fin n ⊕ 𝔐.N) (V : Fin k → 𝔐.sets), ∀ v, P v ↔ Sat φ (val σ v) V

theorem Bdd.sub {n k : ℕ} {φ : Fml Tm n k} (h : Bdd φ) : ∀ {m l : ℕ} (σ : Fin n → Tm m) (τ : Fin k → Fin l), Bdd (φ.sub σ τ) := by
  induction h with
  | eq s t => exact fun _ _ => .eq _ _
  | lt s t => exact fun _ _ => .lt _ _
  | mem t X => exact fun _ _ => .mem _ _
  | not _ a => exact fun _ _ => .not (a _ _)
  | and _ _ a b => exact fun _ _ => .and (a _ _) (b _ _)
  | @ball n k t φ _ a =>
    intro m l σ τ
    have : (φ.ball t).sub σ τ = (φ.sub (lft σ) τ).ball (t.sub σ) := by
      have e : (up t : Tm (n+1)).sub (lft σ) = (up (t.sub σ) : Tm (m+1)) := by
        change (t.sub _).sub _ = (t.sub _).sub _
        induction t with
        | var i => rfl
        | zero => rfl
        | one => rfl
        | add _ _ a b => simp only [Tm.sub, a, b]
        | mul _ _ a b => simp only [Tm.sub, a, b]
      simp only [Fml.ball, Fml.imp, Fml.sub, e]; rfl
    rw [this]; exact .ball _ (a _ _)

theorem isTm {n : ℕ} {f : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 f) : ∃ m, ∃ t : Tm m, ∃ σ : Fin m → Fin n ⊕ 𝔐.N, ∀ v, f v = ev t (val σ v) := by
  have two {s t : (Fin n → 𝔐.N) → 𝔐.N} : (∃ m, ∃ t : Tm m, ∃ σ : Fin m → Fin n ⊕ 𝔐.N, ∀ v, s v = ev t (val σ v)) → (∃ m, ∃ t' : Tm m, ∃ σ : Fin m → Fin n ⊕ 𝔐.N, ∀ v, t v = ev t' (val σ v)) →
      ∃ m, ∃ a b : Tm m, ∃ σ : Fin m → Fin n ⊕ 𝔐.N, ∀ v, s v = ev a (val σ v) ∧ t v = ev b (val σ v) := by
    rintro ⟨m, a, σ, ha⟩ ⟨m', b, σ', hb⟩
    refine ⟨m + m', a.sub fun i => .var (i.castAdd m'), b.sub fun i => .var (i.natAdd m), Fin.append σ σ', fun v => ⟨(ha v).trans ?_, (hb v).trans ?_⟩⟩
    · refine .trans ?_ (Tm.val_sub _ _ a).symm; exact congrArg (fun w => a.val w) (funext fun i => by simp [val, Tm.val])
    · refine .trans ?_ (Tm.val_sub _ _ b).symm; exact congrArg (fun w => b.val w) (funext fun i => by simp [val, Tm.val])
  induction h with
  | var i => exact ⟨1, .var 0, fun _ => .inl i, fun _ => rfl⟩
  | const a => exact ⟨1, .var 0, fun _ => .inr a, fun _ => rfl⟩
  | add _ _ a b => obtain ⟨m, a, b, σ, h⟩ := two a b; exact ⟨m, .add a b, σ, fun v => congrArg₂ _ (h v).1 (h v).2⟩
  | mul _ _ a b => obtain ⟨m, a, b, σ, h⟩ := two a b; exact ⟨m, .mul a b, σ, fun v => congrArg₂ _ (h v).1 (h v).2⟩

/-- **Each relation in `Sig0` is given by a bounded formula and values for its other variables.** -/
theorem isF {n : ℕ} {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : IsF P := by
  have join {n m m' : ℕ} (σ : Fin m → Fin n ⊕ 𝔐.N) (σ' : Fin m' → Fin n ⊕ 𝔐.N) (v : Fin n → 𝔐.N) :
      (fun i => ((Tm.var (i.castAdd m') : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ v ∧ (fun i => ((Tm.var (i.natAdd m) : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ' v :=
    ⟨funext fun i => by simp [val, Tm.val], funext fun i => by simp [val, Tm.val]⟩
  induction h with
  | eq a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', 0, _, .eq (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), Fin.append σ σ', nil, fun v => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | lt a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', 0, _, .lt (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), Fin.append σ σ', nil, fun v => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | @mem _ _ X hX a =>
    obtain ⟨m, a, σ, ha⟩ := isTm a
    exact ⟨m, 1, _, .mem a 0, σ, fun _ => ⟨X, hX⟩, fun v => by change _ ∈ X ↔ _ ∈ X; exact iff_of_eq (congrArg (· ∈ X) (ha v))⟩
  | not _ a => obtain ⟨m, k, φ, h, σ, V, e⟩ := a; exact ⟨m, k, _, h.not, σ, V, fun v => not_congr (e v)⟩
  | and _ _ a b =>
    obtain ⟨m, k, φ, h, σ, V, e⟩ := a; obtain ⟨m', k', φ', h', σ', V', e'⟩ := b
    refine ⟨m + m', k + k', _, (h.sub (fun i => .var (i.castAdd m')) (Fin.castAdd k')).and (h'.sub (fun i => .var (i.natAdd m)) (Fin.natAdd k)), Fin.append σ σ', Fin.append V V', fun v => ?_⟩
    refine and_congr ((e v).trans ?_) ((e' v).trans ?_)
    · refine .trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm; rw [(join σ σ' v).1]; congr 1; funext i; simp
    · refine .trans (iff_of_eq ?_) (sat_sub φ' _ _ _ _).symm; rw [(join σ σ' v).2]; congr 1; funext i; simp
  | @ball n _ _ a _ b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', k, φ, h, σ', V, e⟩ := b
    -- the variable 0 of the relation becomes the variable 0 of the formula
    let ρ : Fin m' → Tm (m + m' + 1) := fun i => Sum.elim (Fin.cases v0 fun _ => .var (i.natAdd m).succ) (fun _ => .var (i.natAdd m).succ) (σ' i)
    let σ'' : Fin m' → Fin n ⊕ 𝔐.N := fun i => Sum.elim (Fin.cases (.inr 0) fun j => .inl j) .inr (σ' i)
    refine ⟨m + m', k, _, .ball (a.sub fun i => .var (i.castAdd m')) (h.sub ρ id), Fin.append σ σ'', V, fun v => ?_⟩
    rw [sat_ball]
    refine forall_congr' fun x => imp_congr ?_ ((e _).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm))
    · rw [ha]; exact iff_of_eq (congrArg _ ((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ'' v).1)).symm)
    · congr 1; funext i
      simp only [ρ, val]
      rcases q : σ' i with j | c
      · induction j using Fin.cases with
        | zero => rfl
        | succ j => simp [Tm.val, val, σ'', q]
      · simp [Tm.val, val, σ'', q]

/-- For a relation with one or two variables in front: the variables 0, 1 of the formula are the variables of the relation, the others are parameters. -/
theorem isF_two {P : (Fin 2 → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : ∃ m k, ∃ φ : Fml Tm (m+2) k, Bdd φ ∧ ∃ (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets), ∀ x a, P (Fin.cons x fun _ => a) ↔ Sat φ (cns x (cns a p)) V := by
  obtain ⟨m, k, φ, h, σ, V, e⟩ := isF h
  let ρ : Fin m → Tm (m+2) := fun i => Sum.elim (Fin.cases v0 fun _ => v1) (fun _ => .var i.succ.succ) (σ i)
  refine ⟨m, k, _, h.sub ρ id, fun i => Sum.elim (fun _ => 0) id (σ i), V, fun x a => (e _).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)⟩
  congr 1; funext i
  simp only [ρ, val]
  rcases q : σ i with j | c
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl
  · simp [Tm.val, q]

/-! ### Sentences and theories -/

/-- A formula without free variables. -/
abbrev Sentence : Type := Fml Tm 0 0
/-- φ is true in 𝔐. -/
def Tru (𝔐 : Model.{u}) (φ : Sentence) : Prop := Sat φ (nil (α := 𝔐.N)) nil
/-- 𝔐 is a model of T. -/
def Mod (𝔐 : Model.{u}) (T : Set Sentence) : Prop := ∀ φ ∈ T, Tru 𝔐 φ
/-- **φ is true in every model of T** (with numbers in the universe u). -/
def Ent (T : Set Sentence) (φ : Sentence) : Prop := ∀ 𝔐 : Model.{u}, Mod 𝔐 T → Tru 𝔐 φ

/-- The eight basic axioms, as in the book. -/
def basic : Set Sentence := {
  .all ∼(.add v0 .one ≐ .zero),
  .all (.all (.add v1 .one ≐ .add v0 .one ⟹ v1 ≐ v0)),
  .all (.add v0 .zero ≐ v0),
  .all (.all (.add v1 (.add v0 .one) ≐ .add (.add v1 v0) .one)),
  .all (.mul v0 .zero ≐ .zero),
  .all (.all (.mul v1 (.add v0 .one) ≐ .add (.mul v1 v0) v1)),
  .all ∼(v0 ≺ .zero),
  .all (.all (v1 ≺ .add v0 .one ⟺ v1 ≺ v0 ⋎ v1 ≐ v0)) }

/-- Induction for φ, whose variable number 0 is the variable of the induction: `(φ(0) ∧ ∀a (φ(a) → φ(a+1))) → ∀a φ(a)`, closed. -/
def indAx {m k : ℕ} (φ : Fml Tm (m+1) k) : Sentence := (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all).cl
/-- Comprehension for φ: `∃X ∀a (a ∈ X ↔ φ(a))`, closed. -/
def compAx {m k : ℕ} (φ : Fml Tm (m+1) k) : Sentence := (Fml.exS (.all (v0 ε X0 ⟺ φ.upS))).cl
/-- Comprehension for φ under the condition that ψ is equivalent: `∀a (φ(a) ↔ ψ(a)) → ∃X ∀a (a ∈ X ↔ φ(a))`, closed. -/
def dcompAx {m k : ℕ} (φ ψ : Fml Tm (m+1) k) : Sentence := (Fml.all (φ ⟺ ψ) ⟹ Fml.exS (.all (v0 ε X0 ⟺ φ.upS))).cl

/-- **The axioms of RCA₀.** -/
def RCA : Set Sentence := basic ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+2) k, Bdd θ ∧ χ = indAx θ.ex} ∪ {χ | ∃ m k, ∃ θ ψ : Fml Tm (m+2) k, Bdd θ ∧ Bdd ψ ∧ χ = dcompAx θ.ex ψ.all}
/-- **ACA₀**: with comprehension for all arithmetical formulas. -/
def ACA : Set Sentence := RCA ∪ {χ | ∃ m k, ∃ φ : Fml Tm (m+1) k, Arith φ ∧ χ = compAx φ}

theorem tru_ind {m k : ℕ} (φ : Fml Tm (m+1) k) : Tru 𝔐 (indAx φ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), Sat φ (cns 0 p) V → (∀ a, Sat φ (cns a p) V → Sat φ (cns (a + 1) p) V) → ∀ a, Sat φ (cns a p) V := by
  refine (sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  simp only [sat_imp, sat_and, sat_at, sat_all, sat_next, and_imp]; rfl
theorem tru_comp {m k : ℕ} (φ : Fml Tm (m+1) k) : Tru 𝔐 (compAx φ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), {a | Sat φ (cns a p) V} ∈ 𝔐.sets := by
  refine (sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  simp only [sat_exS, sat_all, sat_iff, sat_mem, ev_v0, X0_val, sat_upS]
  exact ⟨fun ⟨X, h⟩ => (Set.ext h : X.1 = _) ▸ X.2, fun h => ⟨⟨_, h⟩, fun _ => Iff.rfl⟩⟩
theorem tru_dcomp {m k : ℕ} (φ ψ : Fml Tm (m+1) k) :
    Tru 𝔐 (dcompAx φ ψ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), (∀ a, Sat φ (cns a p) V ↔ Sat ψ (cns a p) V) → {a | Sat φ (cns a p) V} ∈ 𝔐.sets := by
  refine (sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  simp only [sat_imp, sat_exS, sat_all, sat_iff, sat_mem, ev_v0, X0_val, sat_upS]
  exact forall_congr' fun _ => ⟨fun ⟨X, h⟩ => (Set.ext h : X.1 = _) ▸ X.2, fun h => ⟨⟨_, h⟩, fun _ => Iff.rfl⟩⟩

theorem basic_iff : Mod 𝔐 basic ↔ (∀ x : 𝔐.N, x + 1 ≠ 0) ∧ (∀ x y : 𝔐.N, x + 1 = y + 1 → x = y) ∧ (∀ x : 𝔐.N, x + 0 = x) ∧ (∀ x y : 𝔐.N, x + (y + 1) = (x + y) + 1) ∧ (∀ x : 𝔐.N, x * 0 = 0) ∧
    (∀ x y : 𝔐.N, x * (y + 1) = x * y + x) ∧ (∀ x : 𝔐.N, ¬ x < 0) ∧ ∀ x y : 𝔐.N, x < y + 1 ↔ x < y ∨ x = y := by
  simp only [Mod, basic, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, Tru, sat_all, sat_not, sat_imp, sat_iff, sat_or]
  rfl

/-- **A structure is a model of the set RCA iff it satisfies `RCA0`.** -/
theorem rca_iff : Mod 𝔐 RCA ↔ RCA0 𝔐 := by
  constructor
  · intro H
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basic_iff.mp fun φ h => H φ (.inl (.inl h))
    refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, fun P h => ?_, fun P h h' => ?_⟩
    · obtain ⟨_, s, e⟩ := h
      obtain ⟨m, k, θ, hθ, p, V, f⟩ := isF_two s
      have q (a : 𝔐.N) : P a ↔ Sat θ.ex (cns a p) V := (e fun _ => a).trans (.trans (exists_congr fun x => f x a) sat_ex.symm)
      obtain rfl : P = fun a => Sat θ.ex (cns a p) V := funext fun a => propext (q a)
      exact (tru_ind _).mp (H _ (.inl (.inr ⟨m, k, θ, hθ, rfl⟩))) V p
    · obtain ⟨_, s, e⟩ := h; obtain ⟨_, s', e'⟩ := h'
      obtain ⟨m, k, θ, hθ, p, V, f⟩ := isF_two s
      obtain ⟨m', k', ψ, hψ, p', V', f'⟩ := isF_two s'
      have q (a : 𝔐.N) : P a ↔ Sat θ.ex (cns a p) V := (e fun _ => a).trans (.trans (exists_congr fun x => f x a) sat_ex.symm)
      have q' (a : 𝔐.N) : P a ↔ Sat ψ.all (cns a p') V' := (e' fun _ => a).trans (forall_congr' fun x => f' x a)
      -- the parameters of both formulas together
      let ρ : Fin (m+2) → Tm (m + m' + 2) := Fin.cons v0 (Fin.cons v1 fun i => .var (i.castAdd m').succ.succ)
      let ρ' : Fin (m'+2) → Tm (m + m' + 2) := Fin.cons v0 (Fin.cons v1 fun i => .var (i.natAdd m).succ.succ)
      have r (x a : 𝔐.N) : Sat (θ.sub ρ (Fin.castAdd k')) (cns x (cns a (Fin.append p p'))) (Fin.append V V') ↔ Sat θ (cns x (cns a p)) V := by
        refine (sat_sub θ _ _ _ _).trans (iff_of_eq ?_)
        congr 1
        · funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i; simp [ρ, Tm.val]
        · funext i; simp
      have r' (x a : 𝔐.N) : Sat (ψ.sub ρ' (Fin.natAdd k)) (cns x (cns a (Fin.append p p'))) (Fin.append V V') ↔ Sat ψ (cns x (cns a p')) V' := by
        refine (sat_sub ψ _ _ _ _).trans (iff_of_eq ?_)
        congr 1
        · funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i; simp [ρ', Tm.val]
        · funext i; simp
      have := (tru_dcomp _ _).mp (H _ (.inr ⟨m + m', k + k', _, _, hθ.sub ρ (Fin.castAdd k'), hψ.sub ρ' (Fin.natAdd k), rfl⟩)) (Fin.append V V') (Fin.append p p')
      simp only [sat_ex, sat_all, r, r'] at this
      have w := this fun a => sat_ex.symm.trans ((q a).symm.trans (q' a))
      exact (Set.ext fun a => (q a).trans sat_ex : {x | P x} = _) ▸ w
  · intro R φ h
    rcases h with (h | ⟨m, k, θ, hθ, rfl⟩) | ⟨m, k, θ, ψ, hθ, hψ, rfl⟩
    · exact basic_iff.mpr ⟨RCA0.succ_ne_zero, RCA0.succ_inj, RCA0.add_zero, RCA0.add_succ, RCA0.mul_zero, RCA0.mul_succ, RCA0.not_lt_zero, RCA0.lt_succ⟩ φ h
    all_goals
      have par (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N) {θ : Fml Tm (m+2) k} (h : Bdd θ) : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => Sat θ (cns (w 0) (cns (w 1) p)) V :=
        (h.sig0 V).subst (σ := fun i w => (cns (w 0) (cns (w 1) p) : Fin (m+2) → 𝔐.N) i) fun i => Fin.cases (.var 0) (fun i => Fin.cases (.var 1) (fun i => .const _) i) i
    · exact (tru_ind _).mpr fun V p => RCA0.induction (fun a => Sat θ.ex (cns a p) V) ⟨_, par V p hθ, fun v => sat_ex⟩
    · exact (tru_dcomp _ _).mpr fun V p e => RCA0.comprehension (fun a => Sat θ.ex (cns a p) V) ⟨_, par V p hθ, fun v => sat_ex⟩ ⟨_, par V p hψ, fun v => e _⟩

/-- **A structure is a model of ACA iff it satisfies `RCA0` and `SigmaCA`.** -/
theorem aca_iff : Mod 𝔐 ACA ↔ RCA0 𝔐 ∧ SigmaCA 𝔐 := by
  constructor
  · intro H
    refine ⟨rca_iff.mp fun φ h => H φ (.inl h), fun P h => ?_⟩
    obtain ⟨_, s, e⟩ := h
    obtain ⟨m, k, θ, hθ, p, V, f⟩ := isF_two s
    have := (tru_comp θ.ex).mp (H _ (.inr ⟨m, k, _, .not (.all (.not hθ.arith)), rfl⟩)) V p
    exact (Set.ext fun a => (e fun _ => a).trans (.trans (exists_congr fun x => f x a) sat_ex.symm) : {x | P x} = _) ▸ this
  · rintro ⟨R, A⟩ φ (h | ⟨m, k, φ, hφ, rfl⟩)
    · exact rca_iff.mpr R φ h
    · refine (tru_comp φ).mpr fun V p => ?_
      have := (hφ.ari V).sig0 A
      exact set0 (P := fun a => Sat φ (cns a p) V) (this.subst (σ := fun i w => (cns (w 0) p : Fin (m+1) → 𝔐.N) i) fun i => Fin.cases (.var 0) (fun i => .const _) i)

/-! ### Structures with a separate sort of sets -/

/-- A structure for the two-sorted language: the sets are any objects, with a relation E for ∈. -/
structure Str where
  N : Type u
  [zero : Zero N]
  [one : One N]
  [add : Add N]
  [mul : Mul N]
  [lt : LT N]
  S : Type u
  E : N → S → Prop
attribute [instance] Str.zero Str.one Str.add Str.mul Str.lt

/-- Each set as the set of its elements. -/
def Str.mod (A : Str.{u}) : Model.{u} := { N := A.N, sets := Set.range fun X : A.S => {x | A.E x X} }
/-- Truth in a two-sorted structure. -/
def SatS (A : Str.{u}) : {n k : ℕ} → Fml Tm n k → (Fin n → A.N) → (Fin k → A.S) → Prop
  | _, _, .eq s t, v, _ => s.val (𝔐 := A.mod) v = t.val (𝔐 := A.mod) v
  | _, _, .lt s t, v, _ => s.val (𝔐 := A.mod) v < t.val (𝔐 := A.mod) v
  | _, _, .mem t X, v, V => A.E (t.val (𝔐 := A.mod) v) (V X)
  | _, _, .not φ, v, V => ¬ SatS A φ v V
  | _, _, .and φ ψ, v, V => SatS A φ v V ∧ SatS A ψ v V
  | _, _, .all φ, v, V => ∀ x, SatS A φ (cns x v) V
  | _, _, .allS φ, v, V => ∀ X, SatS A φ v (cns X V)

theorem satS_iff (A : Str.{u}) {n k : ℕ} (φ : Fml Tm n k) : ∀ (v : Fin n → A.N) (V : Fin k → A.S), SatS A φ v V ↔ Sat (𝔐 := A.mod) φ v fun i => ⟨_, V i, rfl⟩ := by
  induction φ with
  | eq s t => exact fun _ _ => Iff.rfl
  | lt s t => exact fun _ _ => Iff.rfl
  | mem t X => exact fun _ _ => Iff.rfl
  | not _ a => exact fun v V => not_congr (a v V)
  | and _ _ a b => exact fun v V => and_congr (a v V) (b v V)
  | all _ a => exact fun v V => forall_congr' fun x => a _ V
  | allS φ a =>
    intro v V
    have e (X : A.S) : SatS A φ v (cns X V) ↔ Sat (𝔐 := A.mod) φ v (cns ⟨_, X, rfl⟩ fun i => ⟨_, V i, rfl⟩) := by
      refine (a _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
    exact ⟨fun h ⟨_, X, q⟩ => by subst q; exact (e X).mp (h X), fun h X => (e X).mpr (h _)⟩

/-- **Entailment is the same over all two-sorted structures.** So nothing is lost by taking the sets of a `Model` as sets of numbers. -/
theorem ent_iff_str (T : Set Sentence) (φ : Sentence) : Ent.{u} T φ ↔ ∀ A : Str.{u}, (∀ ψ ∈ T, SatS A ψ nil nil) → SatS A φ nil nil := by
  have e (A : Str.{u}) (ψ : Sentence) : SatS A ψ nil nil ↔ Tru A.mod ψ := (satS_iff A ψ _ _).trans (iff_of_eq (by unfold Tru; congr 1; exact nil_eq _))
  constructor
  · exact fun H A h => (e A φ).mpr (H _ fun ψ hψ => (e A ψ).mp (h ψ hψ))
  · intro H 𝔐 h
    let A : Str.{u} := { N := 𝔐.N, S := 𝔐.sets, E := fun x X => x ∈ X.1 }
    have q : A.mod = 𝔐 := by
      have : (Set.range fun X : 𝔐.sets => {x | x ∈ X.1}) = 𝔐.sets := by ext Y; exact ⟨fun ⟨X, h⟩ => h ▸ X.2, fun h => ⟨⟨Y, h⟩, rfl⟩⟩
      cases 𝔐; simp only [Str.mod, A]; congr
    have := H A fun ψ hψ => (e A ψ).mpr (q ▸ h ψ hψ)
    exact q ▸ (e A φ).mp this

#print axioms rca_iff
#print axioms aca_iff
#print axioms ent_iff_str
end LogicUnity.CrossRepo.WeakBase.Syn
