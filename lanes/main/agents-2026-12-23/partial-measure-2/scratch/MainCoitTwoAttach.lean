import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder

/-!
# Structures of sets above any structure with definable choice

M has definable choice, and almost all points of Ω are not successors. `attach M m`: the order Ω followed by
m further points. The rule `turn`: as long as no large set has occurred, the next set consists of the earlier
points that are not successors; afterwards it consists of the earlier successors. The set with the number Ω,
the first new point, is large; the sets before and after it are not.

`attach_obeys`: the structure obeys the rule. `attach_type`: its iterate along θ has the order type θ + m.
`order_initial`: for the order structure on any regular uncountable cardinal all hypotheses of
`Long.initial_part` hold, with different order types for different m.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set FirstOrder
open MainCoit (Stage clubs)
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### More about formulas -/

section Formulas
variable {A : Type u} [LinearOrder A] (C : A → A → Prop) (P : A → Prop) {n : ℕ} (v : Fin n → A)

theorem sat_ex (φ : Lset.BoundedFormula Empty (n+1)) :
    Sat C P φ.ex v ↔ ∃ x, Sat C P φ (Fin.snoc v x) := by
  letI := str C P
  exact Language.BoundedFormula.realize_ex

theorem sat_inf (φ ψ : Lset.BoundedFormula Empty n) : Sat C P (φ ⊓ ψ) v ↔ Sat C P φ v ∧ Sat C P ψ v := by
  letI := str C P
  exact Language.BoundedFormula.realize_inf

theorem sat_not (φ : Lset.BoundedFormula Empty n) : Sat C P φ.not v ↔ ¬ Sat C P φ v := by
  letI := str C P
  exact Language.BoundedFormula.realize_not

theorem sat_iff (φ ψ : Lset.BoundedFormula Empty n) :
    Sat C P (φ.iff ψ) v ↔ (Sat C P φ v ↔ Sat C P ψ v) := by
  letI := str C P
  exact Language.BoundedFormula.realize_iff

/-- a has an immediate predecessor. -/
def Suc (a : A) : Prop := ∃ y, y < a ∧ ¬ ∃ z, y < z ∧ z < a

def sucF (i : Fin n) : Lset.BoundedFormula Empty n :=
  .ex (ltF (Fin.last n) i.castSucc ⊓
    (Language.BoundedFormula.ex (ltF (Fin.last n).castSucc (Fin.last (n+1)) ⊓
      ltF (Fin.last (n+1)) i.castSucc.castSucc)).not)

theorem sat_suc (i : Fin n) : Sat C P (sucF i) v ↔ Suc (v i) := by
  simp only [sucF, sat_ex, sat_inf, sat_not, sat_lt, Fin.snoc_last, Fin.snoc_castSucc, Suc]

/-- The rule. -/
def turn : Lset.BoundedFormula Empty 1 := (sucF 0).iff (.ex (bigF (Fin.last 1)))

theorem sat_turn (w : Fin 1 → A) : Sat C P turn w ↔ (Suc (w 0) ↔ ∃ x, P x) := by
  simp only [turn, sat_iff, sat_suc, sat_ex, sat_big, Fin.snoc_last]

/-- The rule as a formula about a and b. -/
def turnF : Lset.BoundedFormula Empty 2 :=
  ltF 0 1 ⊓ (sucF 0).iff (.ex (ltF (Fin.last 2) (1 : Fin 2).castSucc ⊓ bigF (Fin.last 2)))

theorem sat_turnF (w : Fin 2 → A) :
    Sat C P turnF w ↔ w 0 < w 1 ∧ (Suc (w 0) ↔ ∃ x, x < w 1 ∧ P x) := by
  simp only [turnF, sat_inf, sat_iff, sat_suc, sat_ex, sat_lt, sat_big, Fin.snoc_last, Fin.snoc_castSucc]

end Formulas

/-! ### Relations of a structure with choice -/

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {n : ℕ}

theorem rel_univ : (univ : Set (Fin n → Ω)) ∈ M.rel n := by
  have := M.compl (M.empty_mem n)
  rwa [compl_empty] at this

theorem rel_const (p : Prop) : {_s : Fin n → Ω | p} ∈ M.rel n := by
  by_cases h : p
  · simpa [h] using M.rel_univ (n := n)
  · simpa [h] using M.empty_mem n

theorem rel_union {R S : Set (Fin n → Ω)} (hR : R ∈ M.rel n) (hS : S ∈ M.rel n) : R ∪ S ∈ M.rel n := by
  have := M.compl (M.inter (M.compl hR) (M.compl hS))
  rwa [compl_inter, compl_compl, compl_compl] at this

theorem rel_all {ι : Type*} [Finite ι] (R : ι → Set (Fin n → Ω)) (h : ∀ i, R i ∈ M.rel n) :
    {s | ∀ i, s ∈ R i} ∈ M.rel n := by
  classical
  have := Fintype.ofFinite ι
  have key (G : Finset ι) : {s | ∀ i ∈ G, s ∈ R i} ∈ M.rel n := by
    induction G using Finset.induction with
    | empty => simpa using M.rel_univ (n := n)
    | insert a G _ ih =>
      convert M.inter (h a) ih using 1
      ext s; simp
  simpa using key Finset.univ

theorem rel_some {ι : Type*} [Finite ι] (R : ι → Set (Fin n → Ω)) (h : ∀ i, R i ∈ M.rel n) :
    {s | ∃ i, s ∈ R i} ∈ M.rel n := by
  convert M.compl (M.rel_all (fun i => (R i)ᶜ) fun i => M.compl (h i)) using 1
  ext s; simp

theorem rel_ex (ch : M.Choice) {R : Set (Fin (n+1) → Ω)} (hR : R ∈ M.rel (n+1)) :
    {s | ∃ x, sn s x ∈ R} ∈ M.rel n := by
  obtain ⟨f, hf, c⟩ := ch hR
  have := M.pull (n := n) (g := Fin.lastCases (motive := fun _ => (Fin n → Ω) → Ω) f fun k v => v k) hR
    (fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa using hf
      · simpa using M.coord j)
  convert this using 1
  ext s
  have e : (fun k : Fin (n+1) => Fin.lastCases (motive := fun _ => (Fin n → Ω) → Ω) f
      (fun k v => v k) k s) = sn s (f s) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]
  change (∃ x, sn s x ∈ R) ↔ _ ∈ R
  rw [e]
  exact ⟨fun ⟨x, hx⟩ => c s x hx, fun h => ⟨_, h⟩⟩

end Measured

/-! ### The order with new points -/

/-- m points. -/
abbrev Pts (m : ℕ) : Type u := ULift.{u} (Fin m)

section Attach
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) (m : ℕ) {n k : ℕ}

/-- Functions into Ω ⊕ₗ m that take each new value on a relation, and are otherwise functions of M. -/
def attFn (n : ℕ) : Set ((Fin n → Ω) → Ω ⊕ₗ Pts.{u} m) :=
  {f | (∀ i, {s | f s = Sum.inrₗ i} ∈ M.rel n) ∧ ∃ g ∈ M.fn n, ∀ s x, f s = Sum.inlₗ x → g s = x}

/-- Relations on Ω ⊕ₗ m that become relations of M after substitution. -/
def AttRel (k : ℕ) (R : Set (Fin k → Ω ⊕ₗ Pts.{u} m)) : Prop :=
  ∀ (n : ℕ) (g : Fin k → (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m), (∀ i, g i ∈ attFn M m n) →
    {s | (fun i => g i s) ∈ R} ∈ M.rel n

variable {M m}

theorem inl_ne_inr (x : Ω) (i : Pts.{u} m) : (Sum.inlₗ x : Ω ⊕ₗ Pts.{u} m) ≠ Sum.inrₗ i := by
  intro h; exact Sum.inl_ne_inr (toLex.injective h)

theorem inlL_inj {x y : Ω} (h : (Sum.inlₗ x : Ω ⊕ₗ Pts.{u} m) = Sum.inlₗ y) : x = y :=
  Sum.inl_injective (toLex.injective h)

theorem inrL_inj {i j : Pts.{u} m} (h : (Sum.inrₗ i : Ω ⊕ₗ Pts.{u} m) = Sum.inrₗ j) : i = j :=
  Sum.inr_injective (toLex.injective h)

theorem inlL_lt {x y : Ω} : (Sum.inlₗ x : Ω ⊕ₗ Pts.{u} m) < Sum.inlₗ y ↔ x < y := Sum.Lex.inl_lt_inl_iff

theorem inrL_lt {i j : Pts.{u} m} : (Sum.inrₗ i : Ω ⊕ₗ Pts.{u} m) < Sum.inrₗ j ↔ i < j := Sum.Lex.inr_lt_inr_iff

theorem att_inl {f : (Fin n → Ω) → Ω} (h : f ∈ M.fn n) : (fun s => Sum.inlₗ (f s)) ∈ attFn M m n := by
  refine ⟨fun i => ?_, f, h, fun s x e => inlL_inj e⟩
  simpa [inl_ne_inr] using M.empty_mem n

theorem att_inr (ch : M.Choice) (i : Pts.{u} m) : (fun _ => Sum.inrₗ i) ∈ attFn M m n := by
  obtain ⟨g, hg⟩ := Measured.choice_nonempty ch n
  exact ⟨fun j => M.rel_const _, g, hg, fun s x e => absurd e.symm (inl_ne_inr _ _)⟩

theorem att_comp {l : ℕ} {f : (Fin l → Ω) → Ω ⊕ₗ Pts.{u} m} {g : Fin l → (Fin n → Ω) → Ω}
    (hf : f ∈ attFn M m l) (hg : ∀ k, g k ∈ M.fn n) : (fun s => f fun k => g k s) ∈ attFn M m n := by
  obtain ⟨h1, f', hf', h2⟩ := hf
  exact ⟨fun i => M.pull (h1 i) hg, _, M.comp hf' hg, fun s x e => h2 _ x e⟩

/-- The function g₁, …, g_k, x with a new variable x in Ω. -/
theorem att_new {R : Set (Fin (k+1) → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m (k+1) R)
    {g : Fin k → (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hg : ∀ i, g i ∈ attFn M m n) :
    ∃ R' ∈ M.rel (n+1), ∀ s x, sn s x ∈ R' ↔
      (Fin.snoc (fun i => g i s) (Sum.inlₗ x) : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R := by
  let G : Fin (k+1) → (Fin (n+1) → Ω) → Ω ⊕ₗ Pts.{u} m :=
    Fin.lastCases (motive := fun _ => (Fin (n+1) → Ω) → Ω ⊕ₗ Pts.{u} m) (fun t => Sum.inlₗ (t (Fin.last n)))
      fun i t => g i fun j => t j.castSucc
  refine ⟨_, hR (n+1) G fun i => ?_, fun s x => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [G] using att_inl (m := m) (M.coord (Fin.last n))
    · simpa [G] using att_comp (hg j) fun k => M.coord k.castSucc
  · refine iff_of_eq (congrArg (· ∈ R) ?_)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [G, sn]

/-- The value of the last variable at a new point. -/
theorem att_point (ch : M.Choice) {R : Set (Fin (k+1) → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m (k+1) R)
    {g : Fin k → (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hg : ∀ i, g i ∈ attFn M m n) (i : Pts.{u} m) :
    {s | (Fin.snoc (fun i => g i s) (Sum.inrₗ i) : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R} ∈ M.rel n := by
  have := hR n (Fin.snoc (α := fun _ => (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m) g fun _ => Sum.inrₗ i) (fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using att_inr ch i
    · simpa using hg j)
  convert this using 1
  ext s
  refine iff_of_eq (congrArg (· ∈ R) ?_)
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem att_ex (ch : M.Choice) {R : Set (Fin (k+1) → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m (k+1) R) :
    AttRel M m k {v | ∃ a, (Fin.snoc v a : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R} := by
  intro n g hg
  obtain ⟨R', h', e⟩ := att_new hR hg
  convert Measured.rel_union (Measured.rel_ex ch h') (Measured.rel_some _ fun i => att_point ch hR hg i) using 1
  ext s
  simp only [mem_setOf_eq, mem_union, e]
  constructor
  · rintro ⟨a, ha⟩
    rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact .inl ⟨x, ha⟩
    · exact .inr ⟨i, ha⟩
  · rintro (⟨x, hx⟩ | ⟨i, hi⟩)
    exacts [⟨_, hx⟩, ⟨_, hi⟩]

theorem att_compl {R : Set (Fin k → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m k R) : AttRel M m k Rᶜ :=
  fun n g hg => M.compl (hR n g hg)

theorem att_lt {f g : (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hf : f ∈ attFn M m n) (hg : g ∈ attFn M m n) :
    {s | f s < g s} ∈ M.rel n := by
  obtain ⟨h1, f', hf', h2⟩ := hf
  obtain ⟨h1', g', hg', h2'⟩ := hg
  have a := M.rel_all _ fun i => M.compl (h1 i)
  have b := M.rel_some _ h1'
  have c := M.rel_some (fun p : Pts.{u} m × Pts.{u} m =>
    {_s : Fin n → Ω | p.1 < p.2} ∩ ({s | f s = Sum.inrₗ p.1} ∩ {s | g s = Sum.inrₗ p.2}))
    fun p => M.inter (M.rel_const _) (M.inter (h1 _) (h1' _))
  convert M.rel_union (M.inter a (M.rel_union b (M.lt hf' hg'))) c using 1
  ext s
  simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, Prod.exists]
  rcases lex_cases (f s) with ⟨x, hx⟩ | ⟨i, hi⟩ <;> rcases lex_cases (g s) with ⟨y, hy⟩ | ⟨j, hj⟩
  · rw [hx, hy, h2 s x hx, h2' s y hy]
    simp only [inl_ne_inr, not_false_eq_true, implies_true, true_and, and_false, exists_false,
      or_false, false_or, inlL_lt]
  · rw [hx, hj]
    simp only [inl_ne_inr, not_false_eq_true, implies_true, true_and, false_and, and_false, exists_false, or_false]
    exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (.inl ⟨j, rfl⟩)
  · rw [hi, hy]
    refine iff_of_false Sum.Lex.not_inr_lt_inl ?_
    rintro (⟨h, -⟩ | ⟨p, q, -, -, h⟩)
    · exact h i rfl
    · exact inl_ne_inr _ _ h
  · rw [hi, hj]
    rw [inrL_lt]
    constructor
    · exact fun h => .inr ⟨i, j, h, rfl, rfl⟩
    · rintro (⟨h, -⟩ | ⟨p, q, h, e, e'⟩)
      · exact absurd rfl (h i)
      · rwa [inrL_inj e, inrL_inj e']

theorem att_eq {f g : (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hf : f ∈ attFn M m n) (hg : g ∈ attFn M m n) :
    {s | f s = g s} ∈ M.rel n := by
  convert M.inter (M.compl (att_lt hf hg)) (M.compl (att_lt hg hf)) using 1
  ext s
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_lt]
  exact ⟨fun e => ⟨e.ge, e.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- Formulas define such relations if the two symbols do. -/
theorem att_formula (ch : M.Choice) {C : Ω ⊕ₗ Pts.{u} m → Ω ⊕ₗ Pts.{u} m → Prop} {P : Ω ⊕ₗ Pts.{u} m → Prop}
    (hC : AttRel M m 2 {v | C (v 0) (v 1)}) (hP : AttRel M m 1 {v | P (v 0)}) :
    ∀ (k : ℕ) (φ : Lset.BoundedFormula Empty k), AttRel M m k {v | Sat C P φ v} := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k n g _; exact M.empty_mem n
  · intro k i j n g hg; exact att_eq (hg i) (hg j)
  · intro k i j n g hg; exact att_lt (hg i) (hg j)
  · intro k i j n g hg
    exact hC n ![g i, g j] (by intro l; fin_cases l; exacts [hg i, hg j])
  · intro k i n g hg
    exact hP n ![g i] (by intro l; fin_cases l; exact hg i)
  · intro k φ ψ h h' n g hg
    convert M.rel_union (M.compl (h n g hg)) (h' n g hg) using 1
    ext s
    exact imp_iff_not_or
  · intro k φ h
    convert att_compl (att_ex ch (att_compl h)) using 1
    ext v
    simp

/-! ### The structure -/

/-- The first new point. -/
def First (b : Ω ⊕ₗ Pts.{u} m) : Prop := ∃ i : Pts.{u} m, i.down.1 = 0 ∧ b = Sum.inrₗ i

variable (Ω m) in
/-- Membership by the rule. -/
def attC (a b : Ω ⊕ₗ Pts.{u} m) : Prop := a < b ∧ (Suc a ↔ ∃ x, x < b ∧ First x)

theorem first_rel : AttRel M m 1 {v | First (v 0)} := by
  intro n g hg
  convert M.rel_some (fun i : Pts.{u} m => {_s : Fin n → Ω | i.down.1 = 0} ∩ {s | g 0 s = Sum.inrₗ i})
    fun i => M.inter (M.rel_const _) ((hg 0).1 i) using 1
  ext s; exact Iff.rfl

theorem attC_rel (ch : M.Choice) : AttRel M m 2 {v | attC Ω m (v 0) (v 1)} := by
  have h : AttRel M m 2 {v | Sat (fun _ _ : Ω ⊕ₗ Pts.{u} m => False) First turnF v} :=
    att_formula ch (C := fun _ _ => False) (fun n g _ => M.empty_mem n) first_rel 2 turnF
  convert h using 1
  ext v
  exact (sat_turnF _ _ v).symm

theorem suc_inl (x : Ω) : Suc (Sum.inlₗ x : Ω ⊕ₗ Pts.{u} m) ↔ Suc x := by
  constructor
  · rintro ⟨y, hy, no⟩
    rcases lex_cases y with ⟨y, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨y, inlL_lt.mp hy, fun ⟨z, h1, h2⟩ =>
        no ⟨Sum.inlₗ z, Sum.Lex.inl_strictMono h1, Sum.Lex.inl_strictMono h2⟩⟩
    · exact absurd hy Sum.Lex.not_inr_lt_inl
  · rintro ⟨y, hy, no⟩
    refine ⟨Sum.inlₗ y, Sum.Lex.inl_strictMono hy, ?_⟩
    rintro ⟨z, h1, h2⟩
    rcases lex_cases z with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · exact no ⟨z, inlL_lt.mp h1, inlL_lt.mp h2⟩
    · exact absurd h2 Sum.Lex.not_inr_lt_inl

/-- The large sets are the one with the number of the first new point. -/
theorem large_first (lim : {x : Ω | ¬ Suc x} ∈ M.D) (b : Ω ⊕ₗ Pts.{u} m) :
    {x | attC Ω m (Sum.inlₗ x) b} ∈ M.D ↔ First b := by
  rcases lex_cases b with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · refine iff_of_false (fun h => ?_) (fun ⟨i, _, e⟩ => inl_ne_inr _ _ e)
    obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem h (M.tail y))
    exact absurd (inlL_lt.mp h1.1) (not_lt.mpr (le_of_lt h2))
  · have ex : (∃ x, x < (Sum.inrₗ i : Ω ⊕ₗ Pts.{u} m) ∧ First x) ↔ i.down.1 ≠ 0 := by
      constructor
      · rintro ⟨x, l, j, hj, rfl⟩ h
        have l : j < i := inrL_lt.mp l
        have : j.down.1 < i.down.1 := l
        omega
      · intro h
        have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.down.2
        refine ⟨Sum.inrₗ ⟨⟨0, this⟩⟩, Sum.Lex.inr_strictMono ?_, _, rfl, rfl⟩
        change (⟨0, this⟩ : Fin m) < i.down
        exact Nat.pos_of_ne_zero h
    have fi : First (Sum.inrₗ i : Ω ⊕ₗ Pts.{u} m) ↔ i.down.1 = 0 :=
      ⟨fun ⟨j, hj, e⟩ => inrL_inj e ▸ hj, fun h => ⟨i, h, rfl⟩⟩
    have e (x : Ω) : attC Ω m (Sum.inlₗ x) (Sum.inrₗ i) ↔ (Suc x ↔ i.down.1 ≠ 0) := by
      rw [attC, ex, suc_inl]
      exact and_iff_right (Sum.Lex.inl_lt_inr _ _)
    simp only [e, fi]
    by_cases h : i.down.1 = 0
    · simpa [h] using lim
    · refine iff_of_false (fun h' => ?_) h
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem h' lim)
      exact h2 (h1.mpr h)

variable (m) in
/-- **The structure Ω + m.** -/
def attach (ch : M.Choice) (lim : {x : Ω | ¬ Suc x} ∈ M.D) : Long M (Ω ⊕ₗ Pts.{u} m) where
  inc := Sum.inlₗ
  inc_strict := Sum.Lex.inl_strictMono
  initial a x h := (lex_cases a).resolve_right fun ⟨_, e⟩ => Sum.Lex.not_inr_lt_inl (e ▸ h)
  fn := attFn M m
  comp := att_comp
  inc_fn := att_inl
  back h := h.2
  C := attC Ω m
  define := by
    intro n k φ g hg
    simp only [large_first lim]
    exact att_formula ch (attC_rel ch) first_rel k φ n g hg
  witness := by
    classical
    intro n k φ g hg
    simp only [large_first lim]
    have hR := att_formula ch (attC_rel (m := m) ch) first_rel (k+1) φ
    obtain ⟨R', h', e⟩ := att_new hR hg
    obtain ⟨f, hf, c⟩ := ch h'
    let Q (s : Fin n → Ω) (i : Pts.{u} m) : Prop :=
      Sat (attC Ω m) First φ (Fin.snoc (fun i => g i s) (Sum.inrₗ i))
    have hQ (i) : {s | Q s i} ∈ M.rel n := att_point ch hR hg i
    let w (s : Fin n → Ω) : Ω ⊕ₗ Pts.{u} m := if ∃ x, sn s x ∈ R' then Sum.inlₗ (f s) else
      if h : ∃ i, Q s i then Sum.inrₗ (wellFounded_lt.min {i | Q s i} h) else Sum.inlₗ (f s)
    refine ⟨w, ⟨fun i => ?_, f, hf, fun s x e => ?_⟩, fun s a ha => ?_⟩
    · convert M.inter (M.compl (Measured.rel_ex ch h')) (M.inter (hQ i)
        (M.rel_all (fun j : Pts.{u} m => {s | j < i → ¬ Q s j}) fun j => by
          by_cases l : j < i
          · simp only [l, true_implies]; exact M.compl (hQ j)
          · simp only [l, false_implies]; exact M.rel_const True)) using 1
      ext s
      simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
      by_cases h1 : ∃ x, sn s x ∈ R'
      · simp only [w, if_pos h1]
        exact iff_of_false (inl_ne_inr _ _) fun h => h.1 h1
      · by_cases h2 : ∃ i, Q s i
        · simp only [w, if_neg h1, dif_pos h2]
          constructor
          · intro e
            have e := inrL_inj e
            refine ⟨h1, ?_, fun j hj hj' => ?_⟩
            · have := wellFounded_lt.min_mem {i | Q s i} h2
              rwa [e] at this
            · have := wellFounded_lt.not_lt_min {i | Q s i} hj'
              rw [e] at this
              exact this hj
          · rintro ⟨-, h3, h4⟩
            congr 1
            refine le_antisymm (not_lt.mp (wellFounded_lt.not_lt_min {i | Q s i} h3)) (not_lt.mp fun l => ?_)
            exact h4 _ l (wellFounded_lt.min_mem {i | Q s i} h2)
        · simp only [w, if_neg h1, dif_neg h2]
          exact iff_of_false (inl_ne_inr _ _) fun h => h2 ⟨i, h.2.1⟩
    · by_cases h1 : ∃ x, sn s x ∈ R'
      · simp only [w, if_pos h1] at e; exact inlL_inj e
      · by_cases h2 : ∃ i, Q s i
        · simp only [w, if_neg h1, dif_pos h2] at e
          exact absurd e.symm (inl_ne_inr _ _)
        · simp only [w, if_neg h1, dif_neg h2] at e; exact inlL_inj e
    · by_cases h1 : ∃ x, sn s x ∈ R'
      · obtain ⟨x, hx⟩ := id h1
        simp only [w, if_pos h1]
        exact (e _ _).mp (c s x hx)
      · have h2 : ∃ i, Q s i := by
          rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩
          · exact absurd ⟨x, (e _ _).mpr ha⟩ h1
          · exact ⟨i, ha⟩
        simp only [w, if_neg h1, dif_pos h2]
        exact wellFounded_lt.min_mem {i | Q s i} h2

variable (ch : M.Choice) (lim : {x : Ω | ¬ Suc x} ∈ M.D)

theorem attach_large : (attach m ch lim).P = First := funext fun b => propext (large_first lim b)

/-- **The structure obeys the rule.** -/
theorem attach_obeys : Obeys (attach m ch lim).C (attach m ch lim).P turn := by
  intro b a
  rw [attach_large]
  change (a < b ∧ (Suc a ↔ ∃ x, x < b ∧ First x)) ↔ _
  have s (h : a < b) : Suc (⟨a, h⟩ : Iio b) ↔ Suc a := by
    constructor
    · rintro ⟨y, hy, no⟩
      exact ⟨y.1, hy, fun ⟨z, h1, h2⟩ => no ⟨⟨z, lt_trans h2 h⟩, h1, h2⟩⟩
    · rintro ⟨y, hy, no⟩
      exact ⟨⟨y, lt_trans hy h⟩, hy, fun ⟨z, h1, h2⟩ => no ⟨z.1, h1, h2⟩⟩
  have e : (∃ x : Iio b, First x.1) ↔ ∃ x, x < b ∧ First x :=
    ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨x, h, h'⟩ => ⟨⟨x, h⟩, h'⟩⟩
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, (sat_turn _ _ _).mpr (by rw [s h, e]; exact h')⟩
  · rintro ⟨h, h'⟩
    have := (sat_turn _ _ _).mp h'
    rw [s h, e] at this
    exact ⟨h, this⟩

/-! ### The order type of the iterates -/

section Iterates
variable {I : Type u} [LinearOrder I]

theorem new_names (i : Pts.{u} m) : (fun _ => Sum.inrₗ i) ∈ (attach m ch lim).names I :=
  ⟨0, _, Fin.elim0, att_inr ch i, rfl⟩

/-- A new point in the iterate. -/
noncomputable def newPt (i : Pts.{u} m) : (attach m ch lim).Iter I :=
  (attach m ch lim).el _ (new_names ch lim i)

theorem nm_new (i : Pts.{u} m) :
    M.ae {s : I → Ω | (attach m ch lim).nm (newPt ch lim i) s = Sum.inrₗ i} := (attach m ch lim).nm_el _

/-- The iterate of Ω + m is the iterate of Ω, followed by m points. -/
noncomputable def attachIso : M.Iter I ⊕ₗ Pts.{u} m ≃o (attach m ch lim).Iter I := by
  let L := attach m ch lim
  let e (z : M.Iter I ⊕ₗ Pts.{u} m) : L.Iter I := Sum.elim L.inc' (newPt ch lim) (ofLex z)
  refine StrictMono.orderIsoOfSurjective e ?_ ?_
  · intro a b h
    rcases lex_cases a with ⟨p, rfl⟩ | ⟨i, rfl⟩ <;> rcases lex_cases b with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · exact L.inc'_strict (inlL_lt.mp h)
    · exact (L.el_lt (hf := L.inc_names (M.nm_mem p)) (hg := new_names ch lim j)).mpr
        (ae_of_forall _ fun s => Sum.Lex.inl_lt_inr _ _)
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · exact (L.el_lt (hf := new_names ch lim i) (hg := new_names ch lim j)).mpr
        (ae_of_forall _ fun s => inrL_lt.mpr (inrL_lt.mp h))
  · intro q
    by_cases h : ∃ i, M.ae {s : I → Ω | L.nm q s = Sum.inrₗ i}
    · obtain ⟨i, hi⟩ := h
      refine ⟨Sum.inrₗ i, ?_⟩
      change newPt ch lim i = q
      rw [← L.el_nm q]
      exact L.el_eq.mpr (AE.mono hi fun s m => Eq.symm m)
    · push Not at h
      have all : M.ae {s : I → Ω | ∀ i : Pts.{u} m, ¬ L.nm q s = Sum.inrₗ i} := by
        rw [← Measured.mem_prod]
        refine Filter.eventually_all.mpr fun i => ?_
        have t : M.Tame {s : I → Ω | L.nm q s = Sum.inrₗ i} := by
          have := L.tame (eqF 0 1) ![L.nm q, fun _ => Sum.inrₗ i] (by
            intro k; fin_cases k
            exacts [L.nm_mem q, new_names ch lim i])
          simp only [Long.Holds, sat_eq] at this
          exact this
        exact (M.ae_compl t).mpr (h i)
      obtain ⟨p, hp⟩ := L.inc'_range (q := q) (AE.mono all fun s m =>
        (lex_cases _).resolve_right fun ⟨i, e⟩ => m i e)
      exact ⟨Sum.inlₗ p, hp.symm⟩

end Iterates

section Stages
variable {θ : Cardinal.{u}} [WellFoundedLT ((attach m ch lim).Iter (Stage θ))]

/-- **The iterate along θ has the order type θ + m.** -/
theorem attach_type (h : ℵ₀ < θ) (f : M.size < θ) :
    typeLT ((attach m ch lim).Iter (Stage θ)) = θ.ord + m := by
  have := (attach m ch lim).base_wellFounded (I := Stage θ)
  have w : WellFoundedLT (M.Iter (Stage θ) ⊕ₗ Pts.{u} m) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  have := M.height_eq h f
  rw [← (attachIso ch lim (I := Stage θ)).toRelIsoLT.ordinalType_congr]
  change Ordinal.type (Sum.Lex ((· < ·) : M.Iter (Stage θ) → M.Iter (Stage θ) → Prop)
    ((· < ·) : Pts.{u} m → Pts.{u} m → Prop)) = _
  rw [Ordinal.type_sum_lex]
  congr 1
  simp

/-- The first new point is large in the iterate, the others are not. -/
theorem attach_new_large (i : Pts.{u} m) : (attach m ch lim).P' (newPt (I := Stage θ) ch lim i) ↔ i.down.1 = 0 := by
  have fi : First (Sum.inrₗ i : Ω ⊕ₗ Pts.{u} m) ↔ i.down.1 = 0 :=
    ⟨fun ⟨j, hj, e⟩ => inrL_inj e ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  rw [← fi]
  unfold Long.P'
  rw [attach_large]
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := M.ae_ne (AE.inter h (nm_new ch lim i))
    have h2 : (attach m ch lim).nm (newPt ch lim i) s = Sum.inrₗ i := h2
    have h1 : First ((attach m ch lim).nm (newPt ch lim i) s) := h1
    rwa [h2] at h1
  · intro h
    refine AE.mono (nm_new ch lim i) fun s e => ?_
    have e : (attach m ch lim).nm (newPt ch lim i) s = Sum.inrₗ i := e
    change First _
    rw [e]; exact h

end Stages
end Attach

/-! ### The order structure -/

section Order
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem order_limits : {x : Pt θ | ¬ Suc x} ∈ (order r h).D := by
  refine Filter.mem_of_superset ((mem_club (r := r) (h := h)).mpr ⟨_, club_mult h 1, subset_rfl⟩) ?_
  rintro x hx ⟨y, l, no⟩
  have hx : W 1 ∣ (x : Ordinal.{u}) := hx
  have l : (y : Ordinal.{u}) < x := l
  have w : (1 : Ordinal.{u}) < W 1 := by
    rw [W, pow_one]; exact one_lt_omega0
  have s : Order.succ (y : Ordinal.{u}) < x := by
    refine lt_of_le_of_ne (Order.succ_le_of_lt l) fun e => ?_
    -- the distance from y to x would be 1, but it is at least ω
    have := (rest l hx).2
    rw [← e, Order.succ_eq_add_one, Ordinal.add_sub_cancel] at this
    exact absurd w (not_lt.mpr this)
  exact no ⟨⟨_, s.trans x.2⟩, Order.lt_succ (y : Ordinal.{u}), s⟩

/-- The ordinals below θ + m with the sets of the rule `turn`. -/
noncomputable def tower (m : ℕ) : Long (order r h) (Pt θ ⊕ₗ Pts.{u+1} m) := attach m (order_choice r h) (order_limits r h)

instance (m : ℕ) {I : Type (u+1)} [LinearOrder I] [WellFoundedLT I] : WellFoundedLT ((tower r h m).Iter I) :=
  have : WellFoundedLT (Pt θ ⊕ₗ Pts.{u+1} m) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  (tower r h m).wellFounded (order_common r h)

/-- **All hypotheses of the theorem on initial parts hold here, and the initial part is proper.** Two regular
uncountable cardinals θ and θ', and m < m'. For κ regular and above the numbers of functions, the iterate
of θ + m along κ is a proper initial part of the iterate of θ' + m'. -/
theorem order_initial {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {κ : Cardinal.{u+1}}
    (rκ : κ.IsRegular) (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ) {m m' : ℕ}
    (l : m < m') :
    typeLT ((tower r h m).Iter (Stage κ)) = κ.ord + m ∧ typeLT ((tower r' h' m').Iter (Stage κ)) = κ.ord + m' ∧
    ∃ e : InitialSeg ((· < ·) : (tower r h m).Iter (Stage κ) → (tower r h m).Iter (Stage κ) → Prop)
        ((· < ·) : (tower r' h' m').Iter (Stage κ) → (tower r' h' m').Iter (Stage κ) → Prop),
      ¬ Function.Surjective e ∧
      (∀ p q, (tower r h m).C' p q ↔ (tower r' h' m').C' (e p) (e q)) ∧
      ∀ q, (tower r h m).P' q ↔ (tower r' h' m').P' (e q) := by
  have w1 : WellFoundedLT ((attach m (order_choice r h) (order_limits r h)).Iter (Stage κ)) :=
    inferInstanceAs (WellFoundedLT ((tower r h m).Iter (Stage κ)))
  have w2 : WellFoundedLT ((attach m' (order_choice r' h') (order_limits r' h')).Iter (Stage κ)) :=
    inferInstanceAs (WellFoundedLT ((tower r' h' m').Iter (Stage κ)))
  have t1 : typeLT ((tower r h m).Iter (Stage κ)) = κ.ord + m :=
    attach_type (θ := κ) (order_choice r h) (order_limits r h) hκ f
  have t2 : typeLT ((tower r' h' m').Iter (Stage κ)) = κ.ord + m' :=
    attach_type (θ := κ) (order_choice r' h') (order_limits r' h') hκ g
  have lt : κ.ord + (m : Ordinal.{u+1}) < κ.ord + m' := (add_lt_add_iff_left _).mpr (by exact_mod_cast l)
  obtain ⟨e, pl, c, p⟩ := (tower r h m).initial_part (tower r' h' m') rκ hκ f g
    (attach_obeys (order_choice r h) (order_limits r h)) (attach_obeys (order_choice r' h') (order_limits r' h'))
    (by rw [t1, t2]; exact lt.le)
  refine ⟨t1, t2, e, fun s => ?_, c, p⟩
  obtain ⟨q, hq⟩ := place_onto (A := (tower r' h' m').Iter (Stage κ)) (o := κ.ord + m) (by rw [t2]; exact lt)
  obtain ⟨x, rfl⟩ := s q
  rw [pl] at hq
  have : place x < typeLT ((tower r h m).Iter (Stage κ)) := typein_lt_type _ _
  rw [hq, t1] at this
  exact lt_irrefl _ this

end Order
end LogicUnity.CrossRepo.MainCoitPart
