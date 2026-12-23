import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel

/-!
# Bounded formulas

`Bdd φ`: every quantifier of φ has the form "for all x below a variable". `bdd_initial`: truth of a bounded
formula does not change between a structure and an initial part of it. `within_bdd`, `rule_bdd`: a formula with
all quantifiers restricted to the elements below a new variable is bounded, so "C is given by the rule φ" is
the statement that one bounded formula holds at all pairs, for every formula φ.

`andF`, `orF`, `notF`, `iffF`, `allB`, `exB`: names for connectives and bounded quantifiers.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set FirstOrder

set_option autoImplicit false

universe u v

/-- All quantifiers are bounded by variables. -/
inductive Bdd : ∀ {n : ℕ}, Lset.BoundedFormula Empty n → Prop
  | bot {n : ℕ} : Bdd (.falsum : Lset.BoundedFormula Empty n)
  | eq {n : ℕ} (i j : Fin n) : Bdd (eqF i j)
  | lt {n : ℕ} (i j : Fin n) : Bdd (ltF i j)
  | mem {n : ℕ} (i j : Fin n) : Bdd (memF i j)
  | big {n : ℕ} (i : Fin n) : Bdd (bigF i)
  | imp {n : ℕ} {φ ψ : Lset.BoundedFormula Empty n} : Bdd φ → Bdd ψ → Bdd (φ.imp ψ)
  | all {n : ℕ} (j : Fin n) {φ : Lset.BoundedFormula Empty (n+1)} : Bdd φ →
      Bdd (.all (.imp (ltF (Fin.last n) j.castSucc) φ))

section Names
variable {n : ℕ}

def notF (φ : Lset.BoundedFormula Empty n) : Lset.BoundedFormula Empty n := .imp φ .falsum
def andF (φ ψ : Lset.BoundedFormula Empty n) : Lset.BoundedFormula Empty n := notF (.imp φ (notF ψ))
def orF (φ ψ : Lset.BoundedFormula Empty n) : Lset.BoundedFormula Empty n := .imp (notF φ) ψ
def iffF (φ ψ : Lset.BoundedFormula Empty n) : Lset.BoundedFormula Empty n := andF (.imp φ ψ) (.imp ψ φ)
/-- For all x below the variable j. -/
def allB (j : Fin n) (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) : Lset.BoundedFormula Empty n :=
  .all (.imp (ltF (Fin.last n) j.castSucc) (φ (Fin.last n)))
/-- For some x below the variable j. -/
def exB (j : Fin n) (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) : Lset.BoundedFormula Empty n :=
  notF (allB j fun x => notF (φ x))
/-- For some x. -/
def exA (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) : Lset.BoundedFormula Empty n :=
  notF (.all (notF (φ (Fin.last n))))

theorem Bdd.not {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) : Bdd (notF φ) := .imp h .bot
theorem Bdd.and {φ ψ : Lset.BoundedFormula Empty n} (h : Bdd φ) (h' : Bdd ψ) : Bdd (andF φ ψ) :=
  (Bdd.imp h h'.not).not
theorem Bdd.or {φ ψ : Lset.BoundedFormula Empty n} (h : Bdd φ) (h' : Bdd ψ) : Bdd (orF φ ψ) := .imp h.not h'
theorem Bdd.iff {φ ψ : Lset.BoundedFormula Empty n} (h : Bdd φ) (h' : Bdd ψ) : Bdd (iffF φ ψ) :=
  (Bdd.imp h h').and (.imp h' h)
theorem Bdd.ex (j : Fin n) {φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)} (h : Bdd (φ (Fin.last n))) :
    Bdd (exB j φ) := (Bdd.all j h.not).not

variable {A : Type u} [LinearOrder A] (C : A → A → Prop) (P : A → Prop) (v : Fin n → A)

theorem sat_notF (φ : Lset.BoundedFormula Empty n) : Sat C P (notF φ) v ↔ ¬ Sat C P φ v := Iff.rfl
theorem sat_andF (φ ψ : Lset.BoundedFormula Empty n) : Sat C P (andF φ ψ) v ↔ Sat C P φ v ∧ Sat C P ψ v := by
  change ¬ (Sat C P φ v → ¬ Sat C P ψ v) ↔ _; tauto
theorem sat_orF (φ ψ : Lset.BoundedFormula Empty n) : Sat C P (orF φ ψ) v ↔ Sat C P φ v ∨ Sat C P ψ v := by
  change (¬ Sat C P φ v → Sat C P ψ v) ↔ _; tauto
theorem sat_iffF (φ ψ : Lset.BoundedFormula Empty n) : Sat C P (iffF φ ψ) v ↔ (Sat C P φ v ↔ Sat C P ψ v) := by
  rw [iffF, sat_andF, sat_imp, sat_imp]; tauto
theorem sat_allB (j : Fin n) (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) :
    Sat C P (allB j φ) v ↔ ∀ x, x < v j → Sat C P (φ (Fin.last n)) (Fin.snoc v x) := by
  simp only [allB, sat_all, sat_imp, sat_lt, Fin.snoc_last, Fin.snoc_castSucc]
theorem sat_exB (j : Fin n) (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) :
    Sat C P (exB j φ) v ↔ ∃ x, x < v j ∧ Sat C P (φ (Fin.last n)) (Fin.snoc v x) := by
  rw [exB, sat_notF, sat_allB]; simp only [sat_notF]; push Not; rfl
theorem sat_exA (φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)) :
    Sat C P (exA φ) v ↔ ∃ x, Sat C P (φ (Fin.last n)) (Fin.snoc v x) := by
  rw [exA, sat_notF, sat_all]; simp only [sat_notF]; push Not; rfl

end Names

/-! ### Initial parts -/

/-- **Bounded formulas are absolute for initial parts.** -/
theorem bdd_initial {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B] {e : A → B} (he : StrictMono e)
    (init : ∀ a b, b < e a → ∃ a', b = e a') {C : A → A → Prop} {P : A → Prop} {C' : B → B → Prop} {P' : B → Prop}
    (hC : ∀ a b, C a b ↔ C' (e a) (e b)) (hP : ∀ a, P a ↔ P' (e a)) {n : ℕ} {φ : Lset.BoundedFormula Empty n}
    (h : Bdd φ) : ∀ v : Fin n → A, Sat C P φ v ↔ Sat C' P' φ (e ∘ v) := by
  induction h with
  | bot => intro v; exact Iff.rfl
  | eq i j => intro v; exact he.injective.eq_iff.symm
  | lt i j => intro v; exact he.lt_iff_lt.symm
  | mem i j => intro v; exact hC _ _
  | big i => intro v; exact hP _
  | imp _ _ h h' => intro v; exact imp_congr (h v) (h' v)
  | all j _ h =>
    intro v
    simp only [sat_all, sat_imp, sat_lt, Fin.snoc_last, Fin.snoc_castSucc, h, Fin.comp_snoc]
    constructor
    · intro a y hy
      obtain ⟨x, rfl⟩ := init _ _ hy
      exact a x (he.lt_iff_lt.mp hy)
    · exact fun a x hx => a _ (he hx)

/-- The case of the elements below a point. -/
theorem bdd_below {A : Type u} [LinearOrder A] {C : A → A → Prop} {P : A → Prop} {b : A} {n : ℕ}
    {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) (v : Fin n → Iio b) :
    SatBelow C P b φ v ↔ Sat C P φ fun k => (v k).1 :=
  bdd_initial (e := fun x : Iio b => x.1) (fun _ _ h => h) (fun a y hy => ⟨⟨y, lt_trans hy a.2⟩, rfl⟩)
    (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) h v

/-! ### Rules are bounded -/

theorem within_bdd : ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n), Bdd (within φ) := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n; exact .bot
  · intro n i j; exact .eq i.succ j.succ
  · intro n i j
    have e : within (ltF i j) = ltF i.succ j.succ := by
      change Language.BoundedFormula.rel _ _ = Language.BoundedFormula.rel _ _
      congr 1; funext k; fin_cases k <;> rfl
    rw [e]; exact .lt _ _
  · intro n i j
    have e : within (memF i j) = memF i.succ j.succ := by
      change Language.BoundedFormula.rel _ _ = Language.BoundedFormula.rel _ _
      congr 1; funext k; fin_cases k <;> rfl
    rw [e]; exact .mem _ _
  · intro n i
    have e : within (bigF i) = bigF i.succ := by
      change Language.BoundedFormula.rel _ _ = Language.BoundedFormula.rel _ _
      congr 1; funext k; fin_cases k; rfl
    rw [e]; exact .big _
  · intro n φ ψ h h'; exact .imp h h'
  · intro n φ h; exact .all (0 : Fin (n+1)) h

/-- **The statement that C is given by the rule φ is bounded, for every formula φ.** -/
theorem rule_bdd (φ : Lset.BoundedFormula Empty 1) : Bdd (rule φ) := by
  have h := within_bdd 1 φ
  have k : Bdd (notF (.imp (ltF 1 0) (notF (within φ)))) := (Bdd.imp (.lt _ _) h.not).not
  exact (Bdd.imp (.imp (.mem _ _) k) (Bdd.imp k (.mem _ _)).not).not

end LogicUnity.CrossRepo.MainCoitPart
