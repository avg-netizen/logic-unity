import LogicUnity.CrossRepo.RoadCrossRootMainCoitCompare
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.ElementaryMaps

/-!
# Levels of a hierarchy of sets of ordinals over a predicate

A structure for the language `Lset` is an ordered set A with a relation C and a predicate P. C a b says that a
is in the set with the number b, and P b that this set is large. `Obeys C P φ`: the set with the number b
consists of the a < b that satisfy φ in the structure of all c < b. So one formula makes each set from the
earlier sets and from the predicate on them.

`hier φ N`: the hierarchy that φ gives on all ordinals, where a set is large if it is in N.
`level`: a well-ordered structure that obeys φ, and in which P is N after passing to ordinals, is the part of
`hier φ N` below its order type.
`within φ`: the formula with all quantifiers restricted to the elements below a new variable.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false

universe u v

/-- The relation symbols. -/
inductive Sym : ℕ → Type
  | lt : Sym 2
  | mem : Sym 2
  | big : Sym 1

/-- The language of order, membership and largeness. -/
def Lset : Language := ⟨fun _ => Empty, Sym⟩

section Structures
variable {A : Type u} [LinearOrder A]

/-- The structure with membership C and largeness P. -/
@[reducible] def str (C : A → A → Prop) (P : A → Prop) : Lset.Structure A where
  funMap f := Empty.elim f
  RelMap := fun
    | Sym.lt => fun x => x 0 < x 1
    | Sym.mem => fun x => C (x 0) (x 1)
    | Sym.big => fun x => P (x 0)

/-- Truth of a formula at a tuple. -/
def Sat (C : A → A → Prop) (P : A → Prop) {n : ℕ} (φ : Lset.BoundedFormula Empty n) (v : Fin n → A) : Prop :=
  letI := str C P
  φ.Realize default v

/-- Every term is a variable. -/
theorem term_var {n : ℕ} (t : Lset.Term (Empty ⊕ Fin n)) : ∃ i : Fin n, t = .var (.inr i) := by
  cases t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

variable (C : A → A → Prop) (P : A → Prop) {n : ℕ} (v : Fin n → A)

/-- Atoms and connectives. -/
abbrev x_ {n : ℕ} (i : Fin n) : Lset.Term (Empty ⊕ Fin n) := .var (.inr i)
abbrev ltF {n : ℕ} (i j : Fin n) : Lset.BoundedFormula Empty n := .rel (l := 2) Sym.lt ![x_ i, x_ j]
abbrev memF {n : ℕ} (i j : Fin n) : Lset.BoundedFormula Empty n := .rel (l := 2) Sym.mem ![x_ i, x_ j]
abbrev bigF {n : ℕ} (i : Fin n) : Lset.BoundedFormula Empty n := .rel (l := 1) Sym.big ![x_ i]
abbrev eqF {n : ℕ} (i j : Fin n) : Lset.BoundedFormula Empty n := .equal (x_ i) (x_ j)

@[simp] theorem sat_lt (i j : Fin n) : Sat C P (ltF i j) v ↔ v i < v j := Iff.rfl
@[simp] theorem sat_mem (i j : Fin n) : Sat C P (memF i j) v ↔ C (v i) (v j) := Iff.rfl
@[simp] theorem sat_big (i : Fin n) : Sat C P (bigF i) v ↔ P (v i) := Iff.rfl
@[simp] theorem sat_eq (i j : Fin n) : Sat C P (eqF i j) v ↔ v i = v j := Iff.rfl
@[simp] theorem sat_bot : Sat C P (.falsum : Lset.BoundedFormula Empty n) v ↔ False := Iff.rfl
@[simp] theorem sat_imp (φ ψ : Lset.BoundedFormula Empty n) :
    Sat C P (φ.imp ψ) v ↔ (Sat C P φ v → Sat C P ψ v) := Iff.rfl
@[simp] theorem sat_all (φ : Lset.BoundedFormula Empty (n+1)) :
    Sat C P φ.all v ↔ ∀ x, Sat C P φ (Fin.snoc v x) := Iff.rfl

/-- Induction on formulas with the atoms of `Lset`. -/
theorem formula_ind {T : ∀ n : ℕ, Lset.BoundedFormula Empty n → Prop} (bot : ∀ n, T n .falsum)
    (eq : ∀ n i j, T n (eqF i j)) (lt : ∀ n i j, T n (ltF i j)) (mem : ∀ n i j, T n (memF i j))
    (big : ∀ n i, T n (bigF i)) (imp : ∀ n φ ψ, T n φ → T n ψ → T n (φ.imp ψ))
    (all : ∀ n (φ : Lset.BoundedFormula Empty (n+1)), T (n+1) φ → T n φ.all) :
    ∀ n φ, T n φ := by
  intro n φ
  induction φ with
  | falsum => exact bot _
  | equal t t' =>
    obtain ⟨i, rfl⟩ := term_var t
    obtain ⟨j, rfl⟩ := term_var t'
    exact eq _ i j
  | rel R t =>
    choose i hi using fun k => term_var (t k)
    obtain rfl : t = fun k => .var (.inr (i k)) := funext hi
    cases R with
    | lt =>
      have e : (fun k => .var (.inr (i k)) : Fin 2 → Lset.Term (Empty ⊕ Fin _)) = ![x_ (i 0), x_ (i 1)] := by
        funext k; fin_cases k <;> rfl
      rw [e]; exact lt _ _ _
    | mem =>
      have e : (fun k => .var (.inr (i k)) : Fin 2 → Lset.Term (Empty ⊕ Fin _)) = ![x_ (i 0), x_ (i 1)] := by
        funext k; fin_cases k <;> rfl
      rw [e]; exact mem _ _ _
    | big =>
      have e : (fun k => .var (.inr (i k)) : Fin 1 → Lset.Term (Empty ⊕ Fin _)) = ![x_ (i 0)] := by
        funext k; fin_cases k; rfl
      rw [e]; exact big _ _
  | imp _ _ h h' => exact imp _ _ _ h h'
  | all _ h => exact all _ _ h

end Structures

/-- An isomorphism respects formulas. -/
theorem sat_iso {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B] (e : A ≃o B) {C : A → A → Prop}
    {P : A → Prop} {C' : B → B → Prop} {P' : B → Prop} (hC : ∀ a b, C a b ↔ C' (e a) (e b))
    (hP : ∀ a, P a ↔ P' (e a)) : ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n) (v : Fin n → A),
    Sat C P φ v ↔ Sat C' P' φ (e ∘ v) := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n v; simp
  · intro n i j v; simp
  · intro n i j v; simp
  · intro n i j v; simpa using hC _ _
  · intro n i v; simpa using hP _
  · intro n φ ψ h h' v; simp only [sat_imp, h, h']
  · intro n φ h v
    simp only [sat_all, h]
    constructor
    · intro a y
      obtain ⟨x, rfl⟩ := e.surjective y
      have := a x
      rwa [Fin.comp_snoc] at this
    · intro a x
      rw [Fin.comp_snoc]; exact a _

/-! ### Formulas below a point -/

/-- The variable 0 is a bound; the others keep their order. -/
def within : ∀ {n : ℕ}, Lset.BoundedFormula Empty n → Lset.BoundedFormula Empty (n+1)
  | _, .falsum => .falsum
  | _, .equal t t' => .equal (t.relabel (Sum.map id Fin.succ)) (t'.relabel (Sum.map id Fin.succ))
  | _, .rel R t => .rel R fun k => (t k).relabel (Sum.map id Fin.succ)
  | _, .imp φ ψ => .imp (within φ) (within ψ)
  | n, .all φ => .all (.imp (ltF (Fin.last (n+1)) 0) (within φ))

section Below
variable {A : Type u} [LinearOrder A] (C : A → A → Prop) (P : A → Prop)

/-- Truth in the structure of the elements below b. -/
def SatBelow (b : A) {n : ℕ} (φ : Lset.BoundedFormula Empty n) (v : Fin n → Iio b) : Prop :=
  Sat (A := Iio b) (fun x y => C x.1 y.1) (fun x => P x.1) φ v

theorem sat_within (b : A) : ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n) (v : Fin n → Iio b),
    Sat C P (within φ) (Fin.cons b fun k => (v k).1) ↔ SatBelow C P b φ v := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n v; exact Iff.rfl
  · intro n i j v; exact Subtype.ext_iff.symm
  · intro n i j v; exact Iff.rfl
  · intro n i j v; exact Iff.rfl
  · intro n i v; exact Iff.rfl
  · intro n φ ψ h h' v
    exact imp_congr (h v) (h' v)
  · intro n φ h v
    have e (x : A) : (Fin.snoc (Fin.cons b fun k => (v k).1 : Fin (n+1) → A) x : Fin (n+2) → A) =
        Fin.cons b (Fin.snoc (fun k => (v k).1) x : Fin (n+1) → A) := by
      rw [Fin.cons_snoc_eq_snoc_cons]
    change (∀ x, Sat C P (ltF (Fin.last (n+1)) 0) (Fin.snoc _ x) → Sat C P (within φ) (Fin.snoc _ x)) ↔
      ∀ x : Iio b, SatBelow C P b φ (Fin.snoc v x)
    have k (x : Iio b) : (Fin.snoc (fun k => (v k).1) x.1 : Fin (n+1) → A) =
        fun k => ((Fin.snoc v x : Fin (n+1) → Iio b) k).1 := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
    constructor
    · intro a x
      rw [← h, ← k, ← e]
      refine a x.1 ?_
      rw [sat_lt, Fin.snoc_last, e]
      exact x.2
    · intro a x hx
      have hx : x < b := by
        rw [sat_lt, Fin.snoc_last, e] at hx
        simpa using hx
      have := (h _).mpr (a ⟨x, hx⟩)
      rwa [← k ⟨x, hx⟩, ← e] at this

/-- **The rule φ.** -/
def Obeys (φ : Lset.BoundedFormula Empty 1) : Prop :=
  ∀ b a, C a b ↔ ∃ h : a < b, SatBelow C P b φ fun _ => ⟨a, h⟩

/-- The rule as a formula about b and a. -/
def rule (φ : Lset.BoundedFormula Empty 1) : Lset.BoundedFormula Empty 2 :=
  .imp (.imp (.imp (memF 1 0) (.imp (.imp (ltF 1 0) (.imp (within φ) .falsum)) .falsum))
    (.imp (.imp (.imp (.imp (ltF 1 0) (.imp (within φ) .falsum)) .falsum) (memF 1 0)) .falsum)) .falsum

theorem sat_rule (φ : Lset.BoundedFormula Empty 1) (b a : A) :
    Sat C P (rule φ) ![b, a] ↔ (C a b ↔ ∃ h : a < b, SatBelow C P b φ fun _ => ⟨a, h⟩) := by
  have w : (∃ h : a < b, SatBelow C P b φ fun _ => ⟨a, h⟩) ↔ a < b ∧ Sat C P (within φ) ![b, a] := by
    have e (h : a < b) : SatBelow C P b φ (fun _ => ⟨a, h⟩) ↔ Sat C P (within φ) ![b, a] := by
      rw [← sat_within]
      refine iff_of_eq (congrArg _ ?_)
      funext k; refine Fin.cases rfl (fun j => ?_) k
      fin_cases j; rfl
    exact ⟨fun ⟨h, s⟩ => ⟨h, (e h).mp s⟩, fun ⟨h, s⟩ => ⟨h, (e h).mpr s⟩⟩
  rw [w]
  simp only [rule, sat_imp, sat_mem, sat_lt, sat_bot]
  change _ ↔ (C a b ↔ a < b ∧ Sat C P (within φ) ![b, a])
  have e0 : (![b, a] : Fin 2 → A) 0 = b := rfl
  have e1 : (![b, a] : Fin 2 → A) 1 = a := rfl
  rw [e0, e1]
  tauto

theorem obeys_iff (φ : Lset.BoundedFormula Empty 1) : Obeys C P φ ↔ ∀ v : Fin 2 → A, Sat C P (rule φ) v := by
  constructor
  · intro h v
    have e : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
    rw [e, sat_rule]; exact h _ _
  · intro h b a
    exact (sat_rule C P φ b a).mp (h _)

end Below

/-! ### The hierarchy on the ordinals -/

/-- **The hierarchy with the rule φ over the predicate N.** -/
def hier (φ : Lset.BoundedFormula Empty 1) (N : Set (Set Ordinal.{u})) (b : Ordinal.{u}) : Set Ordinal.{u} :=
  {a | ∃ h : a < b, Sat (A := Iio b) (fun x y => x.1 ∈ hier φ N y.1) (fun x => hier φ N x.1 ∈ N) φ
    fun _ => ⟨a, h⟩}
termination_by b
decreasing_by
  · exact y.2
  · exact x.2

theorem hier_eq (φ : Lset.BoundedFormula Empty 1) (N : Set (Set Ordinal.{u})) (a b : Ordinal.{u}) :
    a ∈ hier φ N b ↔ ∃ h : a < b, SatBelow (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) b φ
      fun _ => ⟨a, h⟩ := by
  conv_lhs => rw [hier]
  rfl

/-- The hierarchy obeys its rule. -/
theorem hier_obeys (φ : Lset.BoundedFormula Empty 1) (N : Set (Set Ordinal.{u})) :
    Obeys (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) φ := fun b a => hier_eq φ N a b

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A]

/-- The place of an element in a well-order. -/
noncomputable def place (a : A) : Ordinal.{u} := typein (α := A) (· < ·) a

theorem place_lt {a b : A} : place a < place b ↔ a < b := typein_lt_typein _

theorem place_inj {a b : A} (h : place a = place b) : a = b := typein_injective _ h

theorem place_onto {o : Ordinal.{u}} (h : o < typeLT A) : ∃ a : A, place a = o := typein_surj (α := A) (· < ·) h

/-- The elements below b are the ordinals below the place of b. -/
noncomputable def belowIso (b : A) : Iio b ≃o Iio (place b) :=
  StrictMono.orderIsoOfSurjective (fun a => ⟨place a.1, place_lt.mpr a.2⟩) (fun _ _ h => place_lt.mpr h) fun o => by
    obtain ⟨a, ha⟩ := place_onto (A := A) (o := o.1) (lt_trans o.2 (typein_lt_type _ _))
    exact ⟨⟨a, place_lt.mp (ha ▸ o.2)⟩, Subtype.ext ha⟩

/-- **A well-ordered structure that obeys φ is a level of the hierarchy**, if its largeness predicate is N. -/
theorem level {C : A → A → Prop} {P : A → Prop} {φ : Lset.BoundedFormula Empty 1} (o : Obeys C P φ)
    {N : Set (Set Ordinal.{u})} (hN : ∀ b, P b ↔ place '' {a | C a b} ∈ N) (b : A) :
    place '' {a | C a b} = hier φ N (place b) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have key (a : A) (h : a < b) : SatBelow C P b φ (fun _ => ⟨a, h⟩) ↔
        place a ∈ hier φ N (place b) := by
      rw [hier_eq]
      have h' : place a < place b := place_lt.mpr h
      refine Iff.trans ?_ ⟨fun s => ⟨h', s⟩, fun s => s.2⟩
      refine sat_iso (belowIso b) ?_ ?_ 1 φ _
      · intro x y
        change C x.1 y.1 ↔ place x.1 ∈ hier φ N (place y.1)
        rw [← ih y.1 y.2]
        exact ⟨fun c => ⟨_, c, rfl⟩, fun ⟨z, c, e⟩ => place_inj e ▸ c⟩
      · intro x
        change P x.1 ↔ hier φ N (place x.1) ∈ N
        rw [← ih x.1 x.2]; exact hN x.1
    ext c
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h, s⟩ := (o b a).mp ha
      exact (key a h).mp s
    · intro hc
      obtain ⟨h, -⟩ := (hier_eq φ N c (place b)).mp hc
      obtain ⟨a, rfl⟩ := place_onto (A := A) (lt_trans h (typein_lt_type _ _))
      have h' := place_lt.mp h
      exact ⟨a, (o b a).mpr ⟨h', (key a h').mpr hc⟩, rfl⟩

end Level
end LogicUnity.CrossRepo.MainCoitPart
