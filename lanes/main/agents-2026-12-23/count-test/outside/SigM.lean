import UnifC
import BetaModels

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Agreement of coded models for uniformly definable relations.** `un_abs`: a uniformly definable relation of a set has the same truth value in all models with the same numbers.
`sig₂`: "there is W with column 0 = X, such that R for all Z with column 0 = W" is Σ¹₂, so models that agree in the sense of `Same 2` (BetaModels) agree on it. -/
namespace QiOutside

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model liftEnv)
open BMSBounds (ArithMatrix)
open Chains (Cls)
open LaverZ2.Search (last)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} {n : ℕ} {B F : SortContext sig}

/-- Formulas with the set symbol read by a predicate, in a model with the same numbers. -/
theorem holds_sub (C : Family M) (Q : Num M → Prop) (p : Fm n) : ∀ v : Fin n → Num M, p.holds (M := model C) Q v ↔ p.holds Q v := by
  have t : ∀ {n : ℕ} (v : Fin n → Num M) (t : LogicUnity.CrossRepo.BoundedForm.Tm n), tval (M := model C) v t = tval v t := by
    intro n v t
    induction t with
    | var i => rfl
    | zero => rfl
    | succ a ih => exact congrArg (succ (M := M)) ih
    | add a b ih jh => exact congrArg₂ (LaverZ2.Search.add (M := M)) ih jh
    | mul a b ih jh => exact congrArg₂ (LaverZ2.Search.mul (M := M)) ih jh
  induction p with
  | eq a b => intro v; exact Iff.of_eq (congrArg₂ Eq (t v a) (t v b))
  | mem a => intro v; exact Iff.of_eq (congrArg Q (t v a))
  | neg p ih => intro v; exact not_congr (ih v)
  | conj p q ih jh => intro v; exact and_congr (ih v) (jh v)
  | all p ih => intro v; exact forall_congr' fun x => ih _

section
variable {A U : Family M} [Tru (model A)] [Th0 (model A)] [Tru (model U)] [Th0 (model U)] {R : Pt → Prop}

/-- **Absoluteness.** -/
theorem un_abs {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) (Z : Real (model A)) (Z' : Real (model U)) (h : Z.1 = Z'.1) (q : Num M) :
    R ⟨model A, ‹_›, ‹_›, Z⟩ q ↔ R ⟨model U, ‹_›, ‹_›, Z'⟩ q := by
  obtain ⟨p, hp⟩ := r
  refine (hp ⟨⟨model A, ‹_›, ‹_›, Z⟩, q⟩).symm.trans (Iff.trans ?_ (hp ⟨⟨model U, ‹_›, ‹_›, Z'⟩, q⟩))
  refine (holds_sub A (member · Z.1) p _).trans (Iff.trans (Iff.of_eq ?_) (holds_sub U (member · Z'.1) p _).symm)
  rw [h]; congr 1

theorem un_abs₂ {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (r : Un₂ R) (Z : Real (model A)) (Z' : Real (model U)) (h : Z.1 = Z'.1) (x y : Num M) :
    R ⟨model A, ‹_›, ‹_›, Z⟩ x y ↔ R ⟨model U, ‹_›, ‹_›, Z'⟩ x y := by
  obtain ⟨p, hp⟩ := r
  refine (hp ⟨⟨⟨model A, ‹_›, ‹_›, Z⟩, x⟩, y⟩).symm.trans (Iff.trans ?_ (hp ⟨⟨⟨model U, ‹_›, ‹_›, Z'⟩, x⟩, y⟩))
  refine (holds_sub A (member · Z.1) p _).trans (Iff.trans (Iff.of_eq ?_) (holds_sub U (member · Z'.1) p _).symm)
  rw [h]; congr 1
theorem un_abs₃ {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop} (r : Un₃ R) (Z : Real (model A)) (Z' : Real (model U)) (h : Z.1 = Z'.1) (x y z : Num M) :
    R ⟨model A, ‹_›, ‹_›, Z⟩ x y z ↔ R ⟨model U, ‹_›, ‹_›, Z'⟩ x y z := by
  obtain ⟨p, hp⟩ := r
  refine (hp ⟨⟨⟨⟨model A, ‹_›, ‹_›, Z⟩, x⟩, y⟩, z⟩).symm.trans (Iff.trans ?_ (hp ⟨⟨⟨⟨model U, ‹_›, ‹_›, Z'⟩, x⟩, y⟩, z⟩))
  refine (holds_sub A (member · Z.1) p _).trans (Iff.trans (Iff.of_eq ?_) (holds_sub U (member · Z'.1) p _).symm)
  rw [h]; congr 1

theorem write_ar (p : Fm n) : ∀ {B F : SortContext sig} (X : ST B F) (e : Fin n → NT B F), ArithMatrix (p.write (some X) e) := by
  induction p with
  | eq a b => intro _ _ _ _; exact rfl
  | mem a => intro _ _ _ _; exact trivial
  | neg p ih => intro _ _ X e; exact ih X e
  | conj p q ih jh => intro _ _ X e; exact ⟨ih X e, jh X e⟩
  | all p ih => intro _ _ X e; exact ⟨rfl, ih _ _⟩

/-- Column 0 of W is X. -/
def C0 {M : Str} (W X : Real M) : Prop := ∀ x, member (pair (zero M) x) W ↔ member x X
def c0F (W X : ST B F) : Formula sig B F :=
  .forallE N (.iff (Fm.write (n := 1) (.mem (tpair .zero (.var 0))) (some (W.weakenBound N)) fun _ => last) (Fm.write (n := 1) (.mem (.var 0)) (some (X.weakenBound N)) fun _ => last))
theorem c0F_ar (W X : ST B F) : ArithMatrix (c0F W X) := ⟨rfl, write_ar _ _ _, write_ar _ _ _⟩
theorem c0F_read {M : Str} (W X : ST B F) (η : Env M B F) : (c0F W X).satisfies η ↔ C0 (W.eval η) (X.eval η) := by
  refine forall_congr' fun x => iff_congr ((Fm.read _ _ _ _).trans ?_) ((Fm.read _ _ _ _).trans ?_)
  · simp only [Fm.holds, setOf, tval_pair, Term.eval_weakenBound]; exact Iff.rfl
  · simp only [Fm.holds, setOf, Term.eval_weakenBound]; exact Iff.rfl

/-- The formula: there is W with column 0 = X, such that p(q) for all Z with column 0 = W. -/
def sgF (p : Fm 1) : Formula sig [] [S, N] :=
  .existsE S (.conj (c0F (.bvar .here) (.fvar .here)) (.forallE S (.imp (c0F (.bvar .here) (.bvar (.there .here))) (p.write (some (.bvar .here)) fun _ => .fvar (.there .here)))))
theorem sgF_cls (p : Fm 1) : Cls false 1 (sgF p) :=
  .ex (.conj (.arith (c0F_ar _ _)) (.up (u := true) (.all (.imp (.arith (c0F_ar _ _)) (.arith (write_ar _ _ _))))))

def Sg (M : Str) [Tru M] [Th0 M] (R : ∀ P : Pt, Num P.M → Prop) (X : Real M) (q : Num M) : Prop := ∃ W : Real M, C0 W X ∧ ∀ Z : Real M, C0 Z W → R ⟨M, ‹_›, ‹_›, Z⟩ q
def sgE {M : Str} (X : Real M) (q : Num M) : Env M [] [S, N] := ((Env.empty (M := M)).pushFree (sort := N) q).pushFree (sort := S) X
theorem sgF_read {M : Str} [T : Tru M] [H : Th0 M] {p : Fm 1} {R : ∀ P : Pt, Num P.M → Prop} (hp : ∀ d : Ux.nil.more.D, p.holds (member · d.1.Z) (Ux.nil.more.v d) ↔ R d.1 d.2) (X : Real M) (q : Num M) :
    (sgF p).satisfies (sgE X q) ↔ Sg M R X q := by
  refine exists_congr fun W => and_congr ((c0F_read _ _ _).trans Iff.rfl) (forall_congr' fun Z => imp_congr ((c0F_read _ _ _).trans Iff.rfl) ((Fm.read _ _ _ _).trans ((Iff.of_eq ?_).trans (hp ⟨⟨M, T, H, Z⟩, q⟩))))
  congr 1; funext i; fin_cases i; rfl

/-- **Agreement on Σ¹₂ statements with a uniformly definable matrix.** -/
theorem sig₂ (s : Chains.Same 2 A U) {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) (X : Real (model A)) (X' : Real (model U)) (h : X.1 = X'.1) (q : Num M) :
    Sg (model A) R X q ↔ Sg (model U) R X' q := by
  obtain ⟨p, hp⟩ := r
  refine (sgF_read hp X q).symm.trans (Iff.trans (s _ (.base (by decide) (sgF_cls p)) _ _ ?_) (sgF_read hp X' q))
  apply Env.ext
  · intro _ i; cases i
  · intro _ i
    match i with
    | .here => exact h
    | .there .here => rfl
end
#print axioms un_abs
#print axioms sig₂
end QiOutside
