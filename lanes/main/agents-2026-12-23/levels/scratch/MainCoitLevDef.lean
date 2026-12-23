import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.ModelTheory.Semantics

/-!
# The levels of the constructible hierarchy relative to a predicate

`Lin` is the language with membership and one unary predicate. `Def V X`: the sets of elements of X that are definable over
(X, ∈, V) by a formula with parameters from X. `Lev V α`: the union of `Def V (Lev V β)` over β < α. V is a class of sets
that is used as a predicate only.

`lev_succ`, `lev_limit`: the usual recursion. `lev_transitive`, `lev_mono`, `rank_lt`. `ord_mem`: the ordinals of `Lev V α` are
the ordinals below α.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace Rel

/-- Membership and a predicate. -/
inductive Sy : ℕ → Type
  | mem : Sy 2
  | big : Sy 1

def Lin : Language := ⟨fun _ => Empty, Sy⟩

abbrev F (n : ℕ) := Lin.BoundedFormula Empty n

section Formulas
variable {A : Type v} (E : A → A → Prop) (V : A → Prop) {n : ℕ}

@[reducible] def st : Lin.Structure A where
  funMap f := Empty.elim f
  RelMap := fun
    | Sy.mem => fun x => E (x 0) (x 1)
    | Sy.big => fun x => V (x 0)

/-- Truth of a formula in (A, E, V). -/
def Tr (φ : F n) (v : Fin n → A) : Prop :=
  letI := st E V
  φ.Realize default v

theorem term_var {n : ℕ} (t : Lin.Term (Empty ⊕ Fin n)) : ∃ i : Fin n, t = .var (.inr i) := by
  cases t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

def eq' (i j : Fin n) : F n := .equal (.var (.inr i)) (.var (.inr j))
def mem' (i j : Fin n) : F n := .rel (l := 2) Sy.mem ![.var (.inr i), .var (.inr j)]
def big' (i : Fin n) : F n := .rel (l := 1) Sy.big ![.var (.inr i)]
def imp' (φ ψ : F n) : F n := .imp φ ψ
def all' (φ : Fin (n+1) → F (n+1)) : F n := .all (φ (Fin.last n))
def bot' : F n := .falsum
def not' (φ : F n) : F n := imp' φ bot'
def and' (φ ψ : F n) : F n := not' (imp' φ (not' ψ))
def or' (φ ψ : F n) : F n := imp' (not' φ) ψ
def iff' (φ ψ : F n) : F n := and' (imp' φ ψ) (imp' ψ φ)
def ex' (φ : Fin (n+1) → F (n+1)) : F n := not' (all' fun x => not' (φ x))

variable (v : Fin n → A)

theorem tr_eq (i j : Fin n) : Tr E V (eq' i j) v ↔ v i = v j := Iff.rfl
theorem tr_mem (i j : Fin n) : Tr E V (mem' i j) v ↔ E (v i) (v j) := Iff.rfl
theorem tr_big (i : Fin n) : Tr E V (big' i) v ↔ V (v i) := Iff.rfl
theorem tr_bot : Tr E V (bot' : F n) v ↔ False := Iff.rfl
theorem tr_imp (φ ψ : F n) : Tr E V (imp' φ ψ) v ↔ (Tr E V φ v → Tr E V ψ v) := Iff.rfl
theorem tr_all (φ : Fin (n+1) → F (n+1)) :
    Tr E V (all' φ) v ↔ ∀ x, Tr E V (φ (Fin.last n)) (Fin.snoc v x) := Iff.rfl
theorem tr_not (φ : F n) : Tr E V (not' φ) v ↔ ¬ Tr E V φ v := Iff.rfl
theorem tr_and (φ ψ : F n) : Tr E V (and' φ ψ) v ↔ Tr E V φ v ∧ Tr E V ψ v := by
  change ¬ (Tr E V φ v → ¬ Tr E V ψ v) ↔ _; tauto
theorem tr_or (φ ψ : F n) : Tr E V (or' φ ψ) v ↔ Tr E V φ v ∨ Tr E V ψ v := by
  change (¬ Tr E V φ v → Tr E V ψ v) ↔ _; tauto
theorem tr_iff (φ ψ : F n) : Tr E V (iff' φ ψ) v ↔ (Tr E V φ v ↔ Tr E V ψ v) := by
  rw [iff', tr_and, tr_imp, tr_imp]; tauto
theorem tr_ex (φ : Fin (n+1) → F (n+1)) :
    Tr E V (ex' φ) v ↔ ∃ x, Tr E V (φ (Fin.last n)) (Fin.snoc v x) := by
  rw [ex', tr_not, tr_all]; simp only [tr_not]; push Not; rfl

/-- Induction on formulas. -/
theorem formula_ind {T : ∀ n : ℕ, F n → Prop} (bot : ∀ n, T n bot') (eq : ∀ n i j, T n (eq' i j))
    (mem : ∀ n i j, T n (mem' i j)) (big : ∀ n i, T n (big' i))
    (imp : ∀ n φ ψ, T n φ → T n ψ → T n (imp' φ ψ))
    (all : ∀ n (φ : F (n+1)), T (n+1) φ → T n (all' fun _ => φ)) : ∀ n φ, T n φ := by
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
    | mem =>
      have e : (fun k => .var (.inr (i k)) : Fin 2 → Lin.Term (Empty ⊕ Fin _)) =
          ![.var (.inr (i 0)), .var (.inr (i 1))] := by
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [e]; exact mem _ _ _
    | big =>
      have e : (fun k => .var (.inr (i k)) : Fin 1 → Lin.Term (Empty ⊕ Fin _)) = ![.var (.inr (i 0))] := by
        exact funext (Fin.forall_fin_one.mpr rfl)
      rw [e]; exact big _ _
  | imp _ _ h h' => exact imp _ _ _ h h'
  | all _ h => exact all _ _ h

/-- Change of variables. -/
theorem exists_sub : ∀ (n : ℕ) (φ : F n) (m : ℕ) (ρ : Fin n → Fin m), ∃ ψ : F m, ∀ {A : Type v} (E : A → A → Prop)
    (V : A → Prop) (w : Fin m → A), Tr E V ψ w ↔ Tr E V φ (w ∘ ρ) := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun n m ρ => ⟨bot', fun E V w => Iff.rfl⟩
  · exact fun n i j m ρ => ⟨eq' (ρ i) (ρ j), fun E V w => Iff.rfl⟩
  · exact fun n i j m ρ => ⟨mem' (ρ i) (ρ j), fun E V w => Iff.rfl⟩
  · exact fun n i m ρ => ⟨big' (ρ i), fun E V w => Iff.rfl⟩
  · intro n φ ψ h h' m ρ
    obtain ⟨a, ha⟩ := h m ρ
    obtain ⟨b, hb⟩ := h' m ρ
    exact ⟨imp' a b, fun E V w => imp_congr (ha E V w) (hb E V w)⟩
  · intro n φ h m ρ
    obtain ⟨a, ha⟩ := h (m+1) (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1))
    refine ⟨all' fun _ => a, fun E V w => ?_⟩
    rw [tr_all, tr_all]
    refine forall_congr' fun x => (ha E V _).trans (iff_of_eq (congrArg _ ?_))
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

noncomputable def sub {n m : ℕ} (φ : F n) (ρ : Fin n → Fin m) : F m := (exists_sub.{v} n φ m ρ).choose

theorem tr_sub {n m : ℕ} (φ : F n) (ρ : Fin n → Fin m) (w : Fin m → A) :
    Tr E V (sub.{v} φ ρ) w ↔ Tr E V φ (w ∘ ρ) := (exists_sub.{v} n φ m ρ).choose_spec E V w

end Formulas

/-! ### Definable subsets -/

/-- Truth in (X, ∈, V). -/
def In' (V X : Set ZFSet.{u}) {n : ℕ} (φ : F n) (v : Fin n → X) : Prop :=
  Tr (fun x y : X => x.1 ∈ y.1) (fun x : X => x.1 ∈ V) φ v

/-- **The subsets of X that are definable over (X, ∈, V) with parameters**, as sets. -/
def Def (V X : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {y | ∃ (n : ℕ) (φ : F (n+1)) (p : Fin n → X), ∀ z, z ∈ y ↔ ∃ h : z ∈ X, In' V X φ (Fin.snoc p ⟨z, h⟩)}

/-- **The levels.** -/
def Lev (V : Set ZFSet.{u}) (a : Ordinal.{u}) : Set ZFSet.{u} := {y | ∃ b : Iio a, y ∈ Def V (Lev V b.1)}
termination_by a
decreasing_by exact b.2

variable {V : Set ZFSet.{u}}

theorem mem_lev {a : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ Lev V a ↔ ∃ b < a, y ∈ Def V (Lev V b) := by
  rw [Lev]
  exact ⟨fun ⟨b, h⟩ => ⟨b.1, b.2, h⟩, fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩⟩

theorem lev_mono {a b : Ordinal.{u}} (h : a ≤ b) : Lev V a ⊆ Lev V b := fun y hy => by
  obtain ⟨c, hc, m⟩ := mem_lev.mp hy
  exact mem_lev.mpr ⟨c, hc.trans_le h, m⟩

/-- X is transitive. -/
def Trans' (X : Set ZFSet.{u}) : Prop := ∀ x ∈ X, ∀ y ∈ x, y ∈ X

theorem def_sub {X : Set ZFSet.{u}} {y : ZFSet.{u}} (h : y ∈ Def V X) {z : ZFSet.{u}} (hz : z ∈ y) : z ∈ X := by
  obtain ⟨n, φ, p, e⟩ := h
  exact ((e z).mp hz).1

theorem sub_def {X : Set ZFSet.{u}} (t : Trans' X) : X ⊆ Def V X := by
  intro x hx
  refine ⟨1, mem' 1 0, fun _ => ⟨x, hx⟩, fun z => ⟨fun h => ⟨t x hx z h, h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **The levels are transitive.** -/
theorem lev_transitive (a : Ordinal.{u}) : Trans' (Lev V a) := by
  intro x hx y hy
  obtain ⟨b, hb, m⟩ := mem_lev.mp hx
  exact lev_mono hb.le (def_sub m hy)

/-- **Successor levels.** -/
theorem lev_succ (a : Ordinal.{u}) : Lev V (Order.succ a) = Def V (Lev V a) := by
  refine subset_antisymm (fun y hy => ?_) fun y hy => mem_lev.mpr ⟨a, Order.lt_succ a, hy⟩
  obtain ⟨b, hb, m⟩ := mem_lev.mp hy
  rcases (Order.lt_succ_iff.mp hb).lt_or_eq with l | rfl
  · exact sub_def (lev_transitive a) (mem_lev.mpr ⟨b, l, m⟩)
  · exact m

theorem lev_zero : Lev V 0 = ∅ := by
  ext y
  refine ⟨fun h => ?_, fun h => h.elim⟩
  obtain ⟨b, hb, -⟩ := mem_lev.mp h
  exact absurd hb not_lt_zero

/-- **Limit levels.** -/
theorem lev_limit {a : Ordinal.{u}} (h : Order.IsSuccLimit a) : Lev V a = ⋃ b ∈ Iio a, Lev V b := by
  ext y
  simp only [mem_iUnion, mem_Iio, exists_prop]
  constructor
  · intro hy
    obtain ⟨b, hb, m⟩ := mem_lev.mp hy
    exact ⟨_, h.succ_lt hb, by rw [lev_succ]; exact m⟩
  · rintro ⟨b, hb, m⟩
    exact lev_mono hb.le m

theorem rank_lt {a : Ordinal.{u}} : ∀ {y : ZFSet.{u}}, y ∈ Lev V a → y.rank < a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro y hy
    obtain ⟨b, hb, m⟩ := mem_lev.mp hy
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun z hz => ih b hb (def_sub m hz)) hb

/-- A definable class of elements of a level is a set of the next level. -/
theorem lev_cut {a : Ordinal.{u}} {n : ℕ} (φ : F (n+1)) (p : Fin n → Lev V a) : ∃ y ∈ Lev V (Order.succ a),
    ∀ z, z ∈ y ↔ ∃ h : z ∈ Lev V a, In' V (Lev V a) φ (Fin.snoc p ⟨z, h⟩) := by
  let y := ZFSet.sep (fun z => ∃ h : z ∈ Lev V a, In' V (Lev V a) φ (Fin.snoc p ⟨z, h⟩)) (ZFSet.vonNeumann a)
  have e (z) : z ∈ y ↔ ∃ h : z ∈ Lev V a, In' V (Lev V a) φ (Fin.snoc p ⟨z, h⟩) := by
    rw [ZFSet.mem_sep]
    exact ⟨fun h => h.2, fun h => ⟨ZFSet.mem_vonNeumann.mpr (rank_lt h.1), h⟩⟩
  exact ⟨y, by rw [lev_succ]; exact ⟨n, φ, p, e⟩, e⟩

/-! ### Ordinals -/

local postfix:max "↟" => Fin.castSucc

/-- z is transitive. -/
def transF {n : ℕ} (z : Fin n) : F n := all' fun y => imp' (mem' y z↟) (all' fun w => imp' (mem' w y↟) (mem' w z↟↟))

/-- z is an ordinal. -/
def ordF {n : ℕ} (z : Fin n) : F n := and' (transF z) (all' fun y => imp' (mem' y z↟) (transF y))

variable {X : Set ZFSet.{u}}

theorem tr_transF (t : Trans' X) {n : ℕ} (z : Fin n) (v : Fin n → X) :
    In' V X (transF z) v ↔ (v z).1.IsTransitive := by
  simp only [In', transF, tr_all, tr_imp, tr_mem, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h y hy w hw
    have y' := t _ (v z).2 y hy
    exact h ⟨y, y'⟩ hy ⟨w, t _ y' w hw⟩ hw
  · exact fun h y hy w hw => h _ hy hw

theorem tr_ordF (t : Trans' X) {n : ℕ} (z : Fin n) (v : Fin n → X) :
    In' V X (ordF z) v ↔ (v z).1.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  have h1 := tr_transF (V := V) t z v
  simp only [In', ordF, tr_and, tr_all, tr_imp, tr_mem] at h1 ⊢
  refine and_congr h1 ?_
  have h2 (y : X) := tr_transF (V := V) t (Fin.last n) (Fin.snoc v y : Fin (n+1) → X)
  simp only [In', Fin.snoc_last] at h2
  simp only [h2, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h y hy => h ⟨y, t _ (v z).2 y hy⟩ hy, fun h y hy => h _ hy⟩

/-- **The ordinals of a level.** -/
theorem ord_mem (a b : Ordinal.{u}) : b.toZFSet ∈ Lev V a ↔ b < a := by
  constructor
  · intro h
    have := rank_lt h
    rwa [Ordinal.rank_toZFSet] at this
  · intro h
    induction b using WellFoundedLT.induction generalizing a with
    | ind b ih =>
      refine mem_lev.mpr ⟨b, h, 0, ordF 0, Fin.elim0, fun z => ?_⟩
      constructor
      · intro hz
        obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        refine ⟨ih c hc b hc, (tr_ordF (lev_transitive b) _ _).mpr ?_⟩
        exact ZFSet.isOrdinal_toZFSet c
      · rintro ⟨hz, o⟩
        have o : z.IsOrdinal := (tr_ordF (lev_transitive b) _ _).mp o
        rw [← o.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt hz)

end Rel
end LogicUnity.CrossRepo.MainCoitPart
