import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic

/-!
# The usual Peano arithmetic, written without a look at the text of `gentzen-rca` for G7

Taken over unchanged from `lanes/main/agents-2026-12-23/gentzen-read/scratch/UsualPa.lean`; only the namespace, this sentence and the last lines (axiom prints) differ.

Reference for the comparison with PAT. **Language, terms, formulas, free variables, substitution and truth are those of mathlib** (`FirstOrder.Language`); only the list of function symbols, the axioms and the rules are written here.

The system is that of S. C. Kleene, *Introduction to Metamathematics*, §19 (postulates 1–21) — *from memory, the book was not opened* — cut down to mathlib's primitive signs ⊥, →, ∀:
* 1a, 1b, 2 (modus ponens), 8 (with ¬A as A → ⊥), 9 and 10; the postulates for &, ∨, ∃ fall away, because mathlib defines these signs;
* 13 (induction, for every formula, other free variables are parameters), 14–21 (arithmetic, with equality axioms 16 and 17). As in Kleene, a = a is not an axiom.
* Differences: 14–21 are stated for all terms and not for variables (the instances follow by generalization and 10); the conclusion of 13 is ∀x A(x) and not A(x) (equivalent by 9 and 10).

A formula with a place for x is `φ : LA.BoundedFormula ℕ 1`: free variables are numbers, and x is the one bound variable that is still open. `φ.all : LA.Formula ℕ` is ∀x φ.
-/

namespace LogicUnity.CrossRepo.UsualPa
open FirstOrder FirstOrder.Language

inductive Fn : ℕ → Type
  | zero : Fn 0
  | succ : Fn 1
  | add : Fn 2
  | mul : Fn 2
/-- 0, S, +, ·; equality is built into mathlib's formulas; no other relation. -/
def LA : Language := ⟨Fn, fun _ => Empty⟩

variable {α : Type}
def O : LA.Term α := Constants.term (L := LA) Fn.zero
def S (t : LA.Term α) : LA.Term α := Functions.apply₁ (L := LA) Fn.succ t
def plus (s t : LA.Term α) : LA.Term α := Functions.apply₂ (L := LA) Fn.add s t
def times (s t : LA.Term α) : LA.Term α := Functions.apply₂ (L := LA) Fn.mul s t
/-- The free variable a. -/
abbrev x (a : ℕ) : LA.Term ℕ := .var a

abbrev Form := LA.Formula ℕ
/-- A formula A(x) with one place. -/
abbrev Form1 := LA.BoundedFormula ℕ 1

/-- A(t). -/
def inst (φ : Form1) (t : LA.Term ℕ) : Form := φ.toFormula.subst (Sum.elim Term.var fun _ => t)
/-- A(Sx), again with one place. -/
def next (φ : Form1) : Form1 :=
  BoundedFormula.relabel (n := 1) (k := 0) id (φ.toFormula.subst (Sum.elim (fun a => Term.var (Sum.inl a)) fun i => S (Term.var (Sum.inr i))))

/-- **Derivable in Peano arithmetic.** The numbers are Kleene's. -/
inductive PA : Form → Prop
  | k1a (φ ψ : Form) : PA (φ.imp (ψ.imp φ))
  | k1b (φ ψ χ : Form) : PA ((φ.imp ψ).imp ((φ.imp (ψ.imp χ)).imp (φ.imp χ)))
  | k2 {φ ψ : Form} : PA φ → PA (φ.imp ψ) → PA ψ
  | k8 (φ : Form) : PA (((φ.imp ⊥).imp ⊥).imp φ)
  /-- from C → A(a) follows C → ∀x A(x), if a is not free in C or A(x) -/
  | k9 {ψ : Form} {φ : Form1} (a : ℕ) : a ∉ ψ.freeVarFinset → a ∉ φ.freeVarFinset → PA (ψ.imp (inst φ (x a))) → PA (ψ.imp φ.all)
  | k10 (φ : Form1) (t : LA.Term ℕ) : PA (φ.all.imp (inst φ t))
  | k13 (φ : Form1) : PA ((inst φ O).imp ((φ.imp (next φ)).all.imp φ.all))
  | k14 (s t : LA.Term ℕ) : PA (((S s).equal (S t)).imp (s.equal t))
  | k15 (s : LA.Term ℕ) : PA (((S s).equal O).imp ⊥)
  | k16 (r s t : LA.Term ℕ) : PA ((r.equal s).imp ((r.equal t).imp (s.equal t)))
  | k17 (s t : LA.Term ℕ) : PA ((s.equal t).imp ((S s).equal (S t)))
  | k18 (s : LA.Term ℕ) : PA ((plus s O).equal s)
  | k19 (s t : LA.Term ℕ) : PA ((plus s (S t)).equal (S (plus s t)))
  | k20 (s : LA.Term ℕ) : PA ((times s O).equal O)
  | k21 (s t : LA.Term ℕ) : PA ((times s (S t)).equal (plus (times s t) s))

/-! ### Meaning: true in every structure with the arithmetical axioms and induction for definable sets -/

section
variable {M : Type*} [LA.Structure M]
def zr : M := Structure.funMap (L := LA) Fn.zero ![]
def sc (a : M) : M := Structure.funMap (L := LA) Fn.succ ![a]
def ad (a b : M) : M := Structure.funMap (L := LA) Fn.add ![a, b]
def ml (a b : M) : M := Structure.funMap (L := LA) Fn.mul ![a, b]
@[simp] theorem r_O (v : α → M) : (O : LA.Term α).realize v = zr := by
  simp only [O, Constants.term, Term.realize, zr]; congr 1; exact Subsingleton.elim _ _
@[simp] theorem r_S (v : α → M) (t : LA.Term α) : (S t).realize v = sc (t.realize v) := Term.realize_functions_apply₁
@[simp] theorem r_plus (v : α → M) (s t : LA.Term α) : (plus s t).realize v = ad (s.realize v) (t.realize v) := Term.realize_functions_apply₂
@[simp] theorem r_times (v : α → M) (s t : LA.Term α) : (times s t).realize v = ml (s.realize v) (t.realize v) := Term.realize_functions_apply₂

/-- **`inst` is A(t).** -/
theorem r_inst (φ : Form1) (t : LA.Term ℕ) (v : ℕ → M) : Formula.Realize (inst φ t) v ↔ φ.Realize v fun _ => t.realize v := by
  rw [inst, Formula.Realize, BoundedFormula.realize_subst]
  exact BoundedFormula.realize_toFormula φ _
/-- **`next` is A(Sx).** -/
theorem r_next (φ : Form1) (v : ℕ → M) (m : Fin 1 → M) : (next φ).Realize v m ↔ φ.Realize v fun _ => sc (m 0) := by
  have h : (next φ).Realize v m ↔ Formula.Realize (φ.toFormula.subst (Sum.elim (fun a => Term.var (Sum.inl a)) fun i => S (Term.var (Sum.inr i))) : LA.Formula (ℕ ⊕ Fin 1)) (Sum.elim v m) := by
    refine (BoundedFormula.realize_relabel (m := 1) (n := 0)).trans (iff_of_eq ?_)
    unfold Formula.Realize; congr 1; exact Subsingleton.elim _ _
  rw [h, Formula.Realize, BoundedFormula.realize_subst]
  refine (BoundedFormula.realize_toFormula φ _).trans (iff_of_eq ?_)
  congr 1; funext i; fin_cases i; simp
/-- Variables that are not free do not matter. -/
theorem r_term {n : ℕ} {v w : ℕ → M} {m : Fin n → M} (t : LA.Term (ℕ ⊕ Fin n)) (h : ∀ a ∈ t.varFinsetLeft, v a = w a) : t.realize (Sum.elim v m) = t.realize (Sum.elim w m) := by
  induction t with
  | var i => cases i with
    | inl a => exact h a (by simp)
    | inr i => rfl
  | func f ts ih => simp only [Term.realize]; congr 1; funext i; exact ih i fun a k => h a (by simp only [Term.varFinsetLeft, Finset.mem_biUnion]; exact ⟨i, Finset.mem_univ _, k⟩)
theorem r_free {n : ℕ} (φ : LA.BoundedFormula ℕ n) {v w : ℕ → M} : ∀ {m : Fin n → M}, (∀ a ∈ φ.freeVarFinset, v a = w a) → (φ.Realize v m ↔ φ.Realize w m) := by
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t => exact fun h => by simp only [BoundedFormula.Realize]; rw [r_term s fun a k => h a (by simp [k]), r_term t fun a k => h a (by simp [k])]
  | rel R => exact R.elim
  | imp f g a b => exact fun h => imp_congr (a fun c k => h c (by simp [k])) (b fun c k => h c (by simp [k]))
  | all f a => exact fun h => forall_congr' fun c => a h
end

/-- The usual semantic side: S injective, 0 no successor, the recursion equations, and induction for every set definable with parameters. -/
structure Model (M : Type*) [LA.Structure M] : Prop where
  inj : ∀ a b : M, sc a = sc b → a = b
  ne : ∀ a : M, sc a ≠ zr
  a0 : ∀ a : M, ad a zr = a
  aS : ∀ a b : M, ad a (sc b) = sc (ad a b)
  m0 : ∀ a : M, ml a zr = zr
  mS : ∀ a b : M, ml a (sc b) = ad (ml a b) a
  ind : ∀ (φ : Form1) (v : ℕ → M), φ.Realize v (fun _ => zr) → (∀ a, φ.Realize v (fun _ => a) → φ.Realize v fun _ => sc a) → ∀ a, φ.Realize v fun _ => a

theorem snoc1 {M : Type*} (m : Fin 0 → M) (a : M) : (Fin.snoc m a : Fin 1 → M) = fun _ => a := by funext i; fin_cases i; rfl

/-- **Soundness**: what is derivable is true in every model, for all values of the free variables. -/
theorem PA.sound {M : Type*} [LA.Structure M] (h : Model M) {φ : Form} (d : PA φ) : ∀ v : ℕ → M, Formula.Realize φ v := by
  have all1 (φ : Form1) (v : ℕ → M) : Formula.Realize (φ.all : Form) v ↔ ∀ a, φ.Realize v fun _ => a :=
    forall_congr' fun a => iff_of_eq (congrArg (φ.Realize v) (snoc1 _ a))
  induction d with
  | k1a φ ψ => exact fun v a _ => a
  | k1b φ ψ χ => exact fun v a b c => b c (a c)
  | k2 _ _ a b => exact fun v => b v (a v)
  | k8 φ => exact fun v a => by_contra a
  | @k9 ψ φ a c c' _ ih =>
    refine fun v p => (all1 φ v).mpr fun b => ?_
    have up (e : ℕ) (g : e ≠ a) : Function.update v a b e = v e := Function.update_of_ne g _ _
    have q := (r_inst φ (x a) (Function.update v a b)).mp (ih (Function.update v a b) ((r_free ψ fun e k => up e fun g => c (g ▸ k)).mpr p))
    rw [Term.realize_var, Function.update_self] at q
    exact (r_free φ fun e k => up e fun g => c' (g ▸ k)).mp q
  | k10 φ t => exact fun v p => (r_inst φ t v).mpr ((all1 φ v).mp p _)
  | k13 φ =>
    refine fun v p q => (all1 φ v).mpr (h.ind φ v ?_ fun a r => ?_)
    · have := (r_inst φ O v).mp p; rwa [r_O] at this
    · exact (r_next φ v _).mp ((all1 _ v).mp q a r)
  | k14 s t => intro v p; exact Formula.realize_equal.mpr (h.inj _ _ (by simpa using Formula.realize_equal.mp p))
  | k15 s => intro v p; exact h.ne _ (by simpa using Formula.realize_equal.mp p)
  | k16 r s t => intro v p q; exact Formula.realize_equal.mpr ((Formula.realize_equal.mp p).symm.trans (Formula.realize_equal.mp q))
  | k17 s t => intro v p; refine Formula.realize_equal.mpr ?_; rw [r_S, r_S, Formula.realize_equal.mp p]
  | k18 s => exact fun v => Formula.realize_equal.mpr (by simp [h.a0])
  | k19 s t => exact fun v => Formula.realize_equal.mpr (by simp [h.aS])
  | k20 s => exact fun v => Formula.realize_equal.mpr (by simp [h.m0])
  | k21 s t => exact fun v => Formula.realize_equal.mpr (by simp [h.mS])

instance : LA.Structure ℕ where
  funMap := fun {n} (f : Fn n) => match n, f with
    | _, .zero => fun _ => 0
    | _, .succ => fun v => v 0 + 1
    | _, .add => fun v => v 0 + v 1
    | _, .mul => fun v => v 0 * v 1
  RelMap := fun r => r.elim

/-- The numbers are a model. -/
theorem nat_model : Model ℕ where
  inj _ _ h := Nat.succ.inj h
  ne a h := Nat.succ_ne_zero a h
  a0 _ := rfl
  aS _ _ := rfl
  m0 _ := rfl
  mS _ _ := rfl
  ind _ _ z s a := Nat.rec z s a

/-! ### Tests -/

namespace PA
variable {A B C : Form} {r s t : LA.Term ℕ}
theorem K (h : PA A) : PA (B.imp A) := k2 h (k1a _ _)
theorem comp (h : PA (A.imp B)) (k : PA (B.imp C)) : PA (A.imp C) := k2 (K k) (k2 h (k1b _ _ _))
/-- a = a, from 16 and 18 -/
theorem refl (t : LA.Term ℕ) : PA (t.equal t) := k2 (k18 t) (k2 (k18 t) (k16 (plus t O) t t))
theorem symm (s t : LA.Term ℕ) : PA ((s.equal t).imp (t.equal s)) := k2 (k16 s t s) (k2 (K (refl s)) (k1b _ _ _))
theorem tr (h : PA (r.equal s)) (k : PA (s.equal t)) : PA (r.equal t) := k2 k (k2 (k2 h (symm r s)) (k16 s r t))
/-- **Generalization**, with its condition: from A(a) follows ∀x A(x), if a is not free in A(x). -/
theorem gen {φ : Form1} (a : ℕ) (h : a ∉ φ.freeVarFinset) (d : PA (inst φ (x a))) : PA φ.all :=
  k2 (k2 (k1a _ _) (k2 (k1a _ _) (k1b ⊥ (BoundedFormula.imp ⊥ ⊥) ⊥))) (k9 a (by rintro ⟨⟩) h (K d))

/-- 0 + x = x, with a place for x. -/
def lz : Form1 := (plus O (.var (.inr 0))).bdEqual (.var (.inr 0))
theorem vec1 {β : Type*} (f : Fin 1 → β) (a : β) (h : f 0 = a) : f = ![a] := by funext i; fin_cases i; exact h
theorem vec2 {β : Type*} (f : Fin 2 → β) (a b : β) (h : f 0 = a) (k : f 1 = b) : f = ![a, b] := by funext i; fin_cases i; exacts [h, k]
theorem lz_inst (t : LA.Term ℕ) : inst lz t = (plus O t).equal t := by
  simp [inst, lz, plus, O, BoundedFormula.toFormula, BoundedFormula.subst, BoundedFormula.mapTermRel, Term.bdEqual, Term.equal, Functions.apply₂, Constants.term, Term.subst]
  funext i; fin_cases i
  · simp [Term.subst]; try exact funext fun j => j.elim0
  · rfl
theorem lz_next (t : LA.Term ℕ) : inst (next lz) t = (plus O (S t)).equal (S t) := by
  simp [inst, next, lz, plus, O, S, BoundedFormula.toFormula, BoundedFormula.subst, BoundedFormula.relabel, BoundedFormula.mapTermRel, Term.bdEqual, Term.equal, Functions.apply₂, Functions.apply₁, Constants.term, Term.subst]
  refine ⟨funext fun i => ?_, funext fun i => by fin_cases i; rfl⟩
  fin_cases i
  · simp [Term.subst]; try exact funext fun j => j.elim0
  · simp [Term.subst]; try exact funext fun j => by fin_cases j; rfl
/-- **0 + x = x for all x**, by induction. -/
theorem zero_add : PA lz.all := by
  refine k2 (gen (φ := lz.imp (next lz)) 0 (by decide) ?_) (k2 ?_ (k13 lz))
  · change PA ((inst lz (x 0)).imp (inst (next lz) (x 0)))
    rw [lz_inst, lz_next]
    exact comp (k17 _ _) (k2 (k2 (k19 O (x 0)) (symm _ _)) (k16 _ _ _))
  · rw [lz_inst]; exact k18 O
end PA

/-- Control: 0 = S0 is not derivable. -/
theorem not_one : ¬ PA ((O : LA.Term ℕ).equal (S O)) := fun d => by
  have := Formula.realize_equal.mp (d.sound nat_model fun _ => 0)
  simp only [r_O, r_S] at this
  exact Nat.succ_ne_zero _ this.symm
end LogicUnity.CrossRepo.UsualPa
