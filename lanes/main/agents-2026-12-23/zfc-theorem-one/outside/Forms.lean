import FiniteSearch
import LogicUnity.CrossRepo.BoundedForm

/-! Not part of our library (needs outside modules, see `zfc-total-f/outside/OutsideBridge.lean`).

Formulas with number quantifiers and one set parameter, read in every structure for the language of second order arithmetic, and their translation
into the outside syntax (`Fm.read`, `Fm.arithmetic`). `Df Φ`: the uniform relation `Φ` is given by such a formula. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open LaverZ2.Search (add mul zeroT succT addT mulT last lift)

abbrev Str := Structure.{0,0,0,0} sig

variable {M : Str} {n m k : ℕ} {B F : SortContext sig}

def tval (v : Fin n → Num M) : Tm n → Num M
  | .var i => v i
  | .zero => zero M
  | .succ a => succ (tval v a)
  | .add a b => add (tval v a) (tval v b)
  | .mul a b => mul (tval v a) (tval v b)

def twrite (e : Fin n → NT B F) : Tm n → NT B F
  | .var i => e i
  | .zero => zeroT
  | .succ a => succT (twrite e a)
  | .add a b => addT (twrite e a) (twrite e b)
  | .mul a b => mulT (twrite e a) (twrite e b)

theorem twrite_eval (e : Fin n → NT B F) (η : Env M B F) (t : Tm n) : (twrite e t).eval η = tval (fun i => (e i).eval η) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ a ih => exact congrArg succ ih
  | add a b ia ib => exact congrArg₂ add ia ib
  | mul a b ia ib => exact congrArg₂ mul ia ib

def tsub (σ : Fin n → Tm m) : Tm n → Tm m
  | .var i => σ i
  | .zero => .zero
  | .succ a => .succ (tsub σ a)
  | .add a b => .add (tsub σ a) (tsub σ b)
  | .mul a b => .mul (tsub σ a) (tsub σ b)

theorem tval_sub (σ : Fin n → Tm m) (v : Fin m → Num M) (t : Tm n) : tval v (tsub σ t) = tval (fun i => tval v (σ i)) t := by
  induction t <;> simp_all [tval, tsub]

def twk (t : Tm n) : Tm (n + 1) := tsub (fun i => .var i.succ) t
theorem tval_wk (v : Fin n → Num M) (x : Num M) (t : Tm n) : tval (Fin.cons x v : Fin (n + 1) → Num M) (twk t) = tval v t := by
  rw [twk, tval_sub]; rfl

def tpair (a b : Tm n) : Tm n := .add (.mul (.add a b) (.add a b)) a
theorem tval_pair (v : Fin n → Num M) (a b : Tm n) : tval v (tpair a b) = pair (tval v a) (tval v b) := rfl

inductive Fm : ℕ → Type
  | eq {n : ℕ} (a b : Tm n) : Fm n
  | mem {n : ℕ} (a : Tm n) : Fm n
  | neg {n : ℕ} (p : Fm n) : Fm n
  | conj {n : ℕ} (p q : Fm n) : Fm n
  | all {n : ℕ} (p : Fm (n + 1)) : Fm n

/-- The set parameter is read as `P`, the newest variable is 0. -/
def Fm.holds (P : Num M → Prop) : {n : ℕ} → Fm n → (Fin n → Num M) → Prop
  | _, .eq a b, v => tval v a = tval v b
  | _, .mem a, v => P (tval v a)
  | _, .neg p, v => ¬ p.holds P v
  | _, .conj p q, v => p.holds P v ∧ q.holds P v
  | _, .all p, v => ∀ x, p.holds P (Fin.cons x v)

def Fm.write : {n : ℕ} → {B F : SortContext sig} → Fm n → Option (ST B F) → (Fin n → NT B F) → Formula sig B F
  | _, _, _, .eq a b, _, e => .equal (twrite e a) (twrite e b)
  | _, _, _, .mem _, none, _ => .falsum
  | _, _, _, .mem a, some X, e => .rel () (.cons (twrite e a) (.cons X .nil))
  | _, _, _, .neg p, X, e => .neg (p.write X e)
  | _, _, _, .conj p q, X, e => .conj (p.write X e) (q.write X e)
  | _, _, _, .all p, X, e => .forallE N (p.write (X.map fun X => X.weakenBound N) (Fin.cons last fun i => lift (e i)))

def setOf (η : Env M B F) : Option (ST B F) → Num M → Prop
  | none => fun _ => False
  | some X => fun x => member x (X.eval η)

theorem Fm.read (p : Fm n) : ∀ {B F : SortContext sig} (X : Option (ST B F)) (e : Fin n → NT B F) (η : Env M B F),
    (p.write X e).satisfies η ↔ p.holds (setOf η X) fun i => (e i).eval η := by
  induction p with
  | eq a b => intro B F X e η; simp only [Fm.write, Formula.satisfies, Fm.holds, twrite_eval]
  | mem a =>
    intro B F X e η
    cases X with
    | none => exact Iff.rfl
    | some X =>
      show member ((twrite e a).eval η) (X.eval η) ↔ _
      rw [twrite_eval]; rfl
  | neg p ih => intro B F X e η; exact not_congr (ih X e η)
  | conj p q ih jh => intro B F X e η; exact and_congr (ih X e η) (jh X e η)
  | all p ih =>
    intro B F X e η
    refine forall_congr' fun x => (ih _ _ _).trans (Iff.of_eq ?_)
    congr 1
    · cases X with
      | none => rfl
      | some X => funext y; simp only [Option.map_some, setOf, Term.eval_weakenBound]
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      simp only [Fin.cons_succ, lift, Term.eval_weakenBound]

theorem Fm.arithmetic (p : Fm n) : ∀ {B F : SortContext sig} (e : Fin n → NT B F), Arithmetic (p.write none e) := by
  induction p with
  | eq a b => intro _ _ _; exact rfl
  | mem a => intro _ _ _; exact trivial
  | neg p ih => intro _ _ e; exact ih e
  | conj p q ih jh => intro _ _ e; exact ⟨ih e, jh e⟩
  | all p ih => intro _ _ e; exact ⟨rfl, ih _⟩

def Fm.sub : {n m : ℕ} → Fm n → (Fin n → Tm m) → Fm m
  | _, _, .eq a b, σ => .eq (tsub σ a) (tsub σ b)
  | _, _, .mem a, σ => .mem (tsub σ a)
  | _, _, .neg p, σ => .neg (p.sub σ)
  | _, _, .conj p q, σ => .conj (p.sub σ) (q.sub σ)
  | _, _, .all p, σ => .all (p.sub (Fin.cons (.var 0) fun i => twk (σ i)))

theorem Fm.holds_sub (P : Num M → Prop) (p : Fm n) : ∀ {m : ℕ} (σ : Fin n → Tm m) (v : Fin m → Num M),
    (p.sub σ).holds P v ↔ p.holds P fun i => tval v (σ i) := by
  induction p with
  | eq a b => intro m σ v; simp only [Fm.sub, Fm.holds, tval_sub]
  | mem a => intro m σ v; simp only [Fm.sub, Fm.holds, tval_sub]
  | neg p ih => intro m σ v; exact not_congr (ih σ v)
  | conj p q ih jh => intro m σ v; exact and_congr (ih σ v) (jh σ v)
  | all p ih =>
    intro m σ v
    refine forall_congr' fun x => (ih _ _).trans (Iff.of_eq ?_)
    congr 1; funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp only [Fin.cons_succ, tval_wk]

/-! ### Uniformly definable relations -/

/-- A relation on the numbers of each structure, with a set as parameter. -/
abbrev URel (n : ℕ) := ∀ M : Str, (Num M → Prop) → (Fin n → Num M) → Prop

/-- It is given by one formula with number quantifiers. -/
def Df (Φ : URel n) : Prop := ∃ p : Fm n, ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M), p.holds P v ↔ Φ M P v

theorem Df.of_iff {Φ Ψ : URel n} (h : Df Φ) (e : ∀ M P v, Ψ M P v ↔ Φ M P v) : Df Ψ := by
  obtain ⟨p, h⟩ := h; exact ⟨p, fun M P v => (h M P v).trans (e M P v).symm⟩
theorem df_eq (a b : Tm n) : Df fun M _ v => tval (M := M) v a = tval v b := ⟨.eq a b, fun _ _ _ => Iff.rfl⟩
theorem df_mem (a : Tm n) : Df fun _ P v => P (tval v a) := ⟨.mem a, fun _ _ _ => Iff.rfl⟩
theorem Df.not {Φ : URel n} (h : Df Φ) : Df fun M P v => ¬ Φ M P v := by
  obtain ⟨p, h⟩ := h; exact ⟨.neg p, fun M P v => not_congr (h M P v)⟩
theorem Df.and {Φ Ψ : URel n} (h : Df Φ) (g : Df Ψ) : Df fun M P v => Φ M P v ∧ Ψ M P v := by
  obtain ⟨p, h⟩ := h; obtain ⟨q, g⟩ := g; exact ⟨.conj p q, fun M P v => and_congr (h M P v) (g M P v)⟩
theorem Df.or {Φ Ψ : URel n} (h : Df Φ) (g : Df Ψ) : Df fun M P v => Φ M P v ∨ Ψ M P v :=
  (h.not.and g.not).not.of_iff fun M P v => by tauto
theorem Df.imp {Φ Ψ : URel n} (h : Df Φ) (g : Df Ψ) : Df fun M P v => Φ M P v → Ψ M P v :=
  (h.and g.not).not.of_iff fun M P v => by tauto
theorem Df.iff {Φ Ψ : URel n} (h : Df Φ) (g : Df Ψ) : Df fun M P v => Φ M P v ↔ Ψ M P v :=
  ((h.imp g).and (g.imp h)).of_iff fun M P v => by tauto
theorem Df.all {Φ : URel (n + 1)} (h : Df Φ) : Df fun M P v => ∀ x, Φ M P (Fin.cons x v) := by
  obtain ⟨p, h⟩ := h; exact ⟨.all p, fun M P v => forall_congr' fun x => h M P _⟩
theorem Df.ex {Φ : URel (n + 1)} (h : Df Φ) : Df fun M P v => ∃ x, Φ M P (Fin.cons x v) :=
  h.not.all.not.of_iff fun M P v => by push Not; rfl
theorem df_const (p : Prop) : Df (n := n) fun _ _ _ => p := by
  by_cases h : p
  · exact (df_eq .zero .zero).of_iff fun _ _ _ => by simp [h]
  · exact (df_eq .zero .zero).not.of_iff fun _ _ _ => by simp [h]
theorem Df.sub {Φ : URel n} (h : Df Φ) (σ : Fin n → Tm m) : Df fun M P v => Φ M P fun i => tval v (σ i) := by
  obtain ⟨p, h⟩ := h; exact ⟨p.sub σ, fun M P v => (p.holds_sub P σ v).trans (h M P _)⟩

theorem df_below (a b : Tm n) : Df fun M _ v => below (M := M) (tval v a) (tval v b) :=
  (df_eq (.add (twk a) (.succ (.var 0))) (twk b)).ex.of_iff fun M P v => by
    simp only [tval, tval_wk]; rfl

/-- The outside formula in two variables. -/
theorem Df.formula {Φ : URel 2} (h : Df Φ) : ∃ φ : OpenFormula sig [N, N], Arithmetic φ ∧
    ∀ (M : Str) (y x : Num M), φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M y x) ↔ Φ M (fun _ => False) ![y, x] := by
  obtain ⟨p, h⟩ := h
  refine ⟨p.write none ![.fvar .here, .fvar (.there .here)], p.arithmetic _, fun M y x => ?_⟩
  rw [p.read, ← h]
  refine Iff.of_eq ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- The set given by a relation with three number parameters and a set as parameter. -/
theorem Df.set {Φ : URel 4} (h : Df Φ) (hM : Theory.Models M Z2) (P : Real M) (a b c : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ Φ M (member · P) ![x, a, b, c] := by
  obtain ⟨p, h⟩ := h
  let φ : OpenFormula sig (N :: [N, N, N, S]) := p.write (some (.fvar (.there (.there (.there (.there .here))))))
    ![.fvar .here, .fvar (.there .here), .fvar (.there (.there .here)), .fvar (.there (.there (.there .here)))]
  obtain ⟨Q, hQ⟩ := Z2BM4.DiagramColumns.comprehension_read φ (hM _ (.comprehension φ))
    ((((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) c).pushFree (sort := N) b |>.pushFree (sort := N) a)
  refine ⟨Q, fun x => (hQ x).trans ?_⟩
  rw [p.read, ← h]
  refine Iff.of_eq ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- Induction. -/
theorem Df.induct {Φ : URel 4} (h : Df Φ) (hM : Theory.Models M Z2) (P : Real M) (a b c : Num M)
    (base : Φ M (member · P) ![zero M, a, b, c])
    (step : ∀ x, Φ M (member · P) ![x, a, b, c] → Φ M (member · P) ![succ x, a, b, c]) (x : Num M) : Φ M (member · P) ![x, a, b, c] := by
  obtain ⟨Q, hQ⟩ := h.set hM P a b c
  have ind : ∀ Q : Real M, (member (zero M) Q ∧ (∀ i, member i Q → member (succ i) Q)) → ∀ i, member i Q := hM _ .induction
  exact (hQ x).1 (ind Q ⟨(hQ _).2 base, fun i hi => (hQ _).2 (step i ((hQ i).1 hi))⟩ x)

/-- The least element. -/
theorem Df.least {Φ : URel 4} (h : Df Φ) (hM : Theory.Models M Z2) (P : Real M) (a b c : Num M)
    (ex : ∃ x, Φ M (member · P) ![x, a, b, c]) :
    ∃ x, Φ M (member · P) ![x, a, b, c] ∧ ∀ y, below y x → ¬ Φ M (member · P) ![y, a, b, c] := by
  by_contra no
  push Not at no
  have none : Df (n := 4) fun M P v => ∀ y, below y (v 0) → ¬ Φ M P ![y, v 1, v 2, v 3] := by
    refine ((df_below (.var 0) (.var 1)).imp (h.sub ![.var 0, .var 2, .var 3, .var 4]).not).all.of_iff fun M P v => ?_
    refine forall_congr' fun y => imp_congr Iff.rfl (not_congr (Iff.of_eq ?_))
    congr 1; funext i; fin_cases i <;> rfl
  have key : ∀ x, ∀ y, below y x → ¬ Φ M (member · P) ![y, a, b, c] := fun x =>
    none.induct hM P a b c (fun y hy => (Z2BM4.DiagramColumns.below_zero hM y hy).elim) (fun x ih y hy => by
      rcases (Z2BM4.DiagramColumns.below_succ hM y x).1 hy with hy | rfl
      · exact ih y hy
      · intro hx
        obtain ⟨z, hz, hz'⟩ := no y hx
        exact ih z hz hz') x
  obtain ⟨x, hx⟩ := ex
  exact key (succ x) x ((Z2BM4.DiagramColumns.below_succ hM x x).2 (.inr rfl)) hx

/-! ### Arithmetical formulas of the outside syntax -/

mutual
/-- A term as one of ours; terms for sets have no meaning here. -/
def ofTerm (e : Variable B N → Tm n) (f : Variable F N → Tm n) : {s : sig.SortSymbol} → Term sig B F s → Tm n
  | .num, .bvar x => e x
  | .num, .fvar x => f x
  | .set, .bvar _ => .zero
  | .set, .fvar _ => .zero
  | _, .app g a => match g, ofArgs e f a with
    | .zero, _ => .zero
    | .succ, [a] => .succ a
    | .add, [a, b] => .add a b
    | .mul, [a, b] => .mul a b
    | _, _ => .zero
def ofArgs (e : Variable B N → Tm n) (f : Variable F N → Tm n) : {l : List sig.SortSymbol} → Arguments sig B F l → List (Tm n)
  | _, .nil => []
  | _, .cons t a => ofTerm e f t :: ofArgs e f a
end

/-- The numbers of the environment are the values of the terms. -/
structure Fits (e : Variable B N → Tm n) (f : Variable F N → Tm n) (v : Fin n → Num M) (η : Env M B F) : Prop where
  bound : ∀ x, η.boundVal x = tval v (e x)
  free : ∀ x, η.freeVal x = tval v (f x)

theorem ofTerm_eval_aux {e : Variable B N → Tm n} {f : Variable F N → Tm n} {v : Fin n → Num M} {η : Env M B F} (h : Fits e f v η) :
    ∀ {s : sig.SortSymbol} (t : Term sig B F s) (hs : s = N), cast (congrArg M.Carrier hs) (t.eval η) = tval v (ofTerm e f t)
  | _, .bvar x, rfl => h.bound x
  | _, .fvar x, rfl => h.free x
  | _, .app Func.zero .nil, _ => rfl
  | _, .app Func.succ (.cons a .nil), _ => congrArg succ (ofTerm_eval_aux h a rfl)
  | _, .app Func.add (.cons a (.cons b .nil)), _ => congrArg₂ add (ofTerm_eval_aux h a rfl) (ofTerm_eval_aux h b rfl)
  | _, .app Func.mul (.cons a (.cons b .nil)), _ => congrArg₂ mul (ofTerm_eval_aux h a rfl) (ofTerm_eval_aux h b rfl)

theorem ofTerm_eval {e : Variable B N → Tm n} {f : Variable F N → Tm n} {v : Fin n → Num M} {η : Env M B F} (h : Fits e f v η)
    (t : NT B F) : t.eval η = tval v (ofTerm e f t) := ofTerm_eval_aux h t rfl

/-- The environment for a new variable. -/
def econs (e : Variable B N → Tm n) : Variable (N :: B) N → Tm (n + 1)
  | .here => .var 0
  | .there x => twk (e x)

theorem Fits.push {e : Variable B N → Tm n} {f : Variable F N → Tm n} {v : Fin n → Num M} {η : Env M B F} (h : Fits e f v η) (x : Num M) :
    Fits (econs e) (fun y => twk (f y)) (Fin.cons x v : Fin (n + 1) → Num M) (η.pushBound (sort := N) x) := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · cases y with
    | here => rfl
    | there y => exact (h.bound y).trans (tval_wk v x _).symm
  · exact (h.free y).trans (tval_wk v x _).symm

/-- **An arithmetical formula of the outside syntax is one of ours.** -/
theorem df_of_arithmetic : ∀ {B F : SortContext sig} (A : Formula sig B F), Arithmetic A → ∀ {n : ℕ} (e : Variable B N → Tm n)
    (f : Variable F N → Tm n), ∃ p : Fm n, ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B F), Fits e f v η →
      (p.holds P v ↔ A.satisfies η) := by
  intro B F A
  induction A with
  | falsum => intro _ n e f; exact ⟨.neg (.eq .zero .zero), fun M P v η _ => by simp [Fm.holds, Formula.satisfies]⟩
  | truth => intro _ n e f; exact ⟨.eq .zero .zero, fun M P v η _ => by simp [Fm.holds, Formula.satisfies]⟩
  | rel => intro h; exact h.elim
  | equal a b =>
    intro h n e f
    obtain rfl : _ = N := h
    exact ⟨.eq (ofTerm e f a) (ofTerm e f b), fun M P v η h => by
      simp only [Fm.holds, Formula.satisfies, ofTerm_eval h]⟩
  | neg A ih =>
    intro h n e f
    obtain ⟨p, hp⟩ := ih h e f
    exact ⟨.neg p, fun M P v η h => not_congr (hp M P v η h)⟩
  | conj A C ih jh =>
    intro h n e f
    obtain ⟨p, hp⟩ := ih h.1 e f; obtain ⟨q, hq⟩ := jh h.2 e f
    exact ⟨.conj p q, fun M P v η h => and_congr (hp M P v η h) (hq M P v η h)⟩
  | disj A C ih jh =>
    intro h n e f
    obtain ⟨p, hp⟩ := ih h.1 e f; obtain ⟨q, hq⟩ := jh h.2 e f
    exact ⟨.neg (.conj (.neg p) (.neg q)), fun M P v η h => by
      simp only [Fm.holds, Formula.satisfies, hp M P v η h, hq M P v η h]; tauto⟩
  | imp A C ih jh =>
    intro h n e f
    obtain ⟨p, hp⟩ := ih h.1 e f; obtain ⟨q, hq⟩ := jh h.2 e f
    exact ⟨.neg (.conj p (.neg q)), fun M P v η h => by
      simp only [Fm.holds, Formula.satisfies, hp M P v η h, hq M P v η h]; tauto⟩
  | iff A C ih jh =>
    intro h n e f
    obtain ⟨p, hp⟩ := ih h.1 e f; obtain ⟨q, hq⟩ := jh h.2 e f
    exact ⟨.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p))), fun M P v η h => by
      simp only [Fm.holds, Formula.satisfies, hp M P v η h, hq M P v η h]; tauto⟩
  | forallE s A ih =>
    intro h n e f
    obtain rfl : s = N := h.1
    obtain ⟨p, hp⟩ := ih h.2 (econs e) (fun y => twk (f y))
    exact ⟨.all p, fun M P v η h => forall_congr' fun x => hp M P _ _ (h.push x)⟩
  | existsE s A ih =>
    intro h n e f
    obtain rfl : s = N := h.1
    obtain ⟨p, hp⟩ := ih h.2 (econs e) (fun y => twk (f y))
    exact ⟨.neg (.all (.neg p)), fun M P v η h => by
      simp only [Fm.holds, Formula.satisfies]; push Not
      exact exists_congr fun x => hp M P _ _ (h.push x)⟩

/-- The relation of an arithmetical formula in two variables. -/
theorem df_formula {φ : OpenFormula sig [N, N]} (h : Arithmetic φ) (a b : Tm n) :
    Df fun M _ v => φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M (tval v a) (tval v b)) := by
  obtain ⟨p, hp⟩ := df_of_arithmetic φ h (n := n) (fun x => nomatch x) (fun x => match x with | .here => a | .there .here => b)
  refine ⟨p, fun M P v => hp M P v _ ⟨fun x => (nomatch x), fun x => ?_⟩⟩
  match x with
  | .here => rfl
  | .there .here => rfl

end QiOutside
