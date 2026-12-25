import LogicUnity.CrossRepo.RnAdditiveComponents
import Proofs.N61.FiniteSourceBridge
import Proofs.N61.CoreExtraction
import R1Calculator.Correctness
import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Lex
import Mathlib.Data.Countable.Defs

/-!
# Carlson (2001) Additive Order-1 Core, Isominimal Realizations, `Core(R₁⁺) = Iio μ`, and Categoricity Across Arbitrary Sound Additive Hierarchies

Formalizes unconditionally in Lean Timothy J. Carlson,
*Elementary Patterns of Resemblance* (Ann. Pure Appl. Logic 108 (2001), 19–77, §§3–5 & 9):

1. **Cantor-Normal-Form Additive Words (`AddWord`)**: descending lists over a linear order `ι`
   with lexicographic order, total ordinal-mimicking addition `⊕`, and exact ordinal evaluation
   `evalWord` for any log-strict assignment `f : ι → Ordinal`.
2. **Sound Additive Ambient Hierarchies (`SoundAddHierarchy`)**: any downward-closed domain
   `dom ⊆ Ordinal` containing `0` (covering both initial segments `Iio λ` for `0 < λ` and all of
   `Ordinal`) with standard ordinal `0, +, <` and a partial order `r₁` respecting `<` satisfying
   one-way `Σ₁`-reflection (`FiniteCopy`-style).
3. **Fair Reflection Sequences & Collapse to `R₁⁺` (Carlson 2001, Lemmas 5.3, 5.5, 5.7, 5.8)**:
   every finite additive pattern covered in a `SoundAddHierarchy B` generates a fair reflection
   sequence whose union collapses to an initial segment `(Iic α; 0, +, <, Q₁ 1)` of
   `R₁⁺ = canon (· ≤ 1) true`, with every `B`-covering extending to the collapse.
4. **Unique Pointwise-Least Isominimal Realizations & Exact Core of `R₁⁺` (Theorems 5.9, 5.10, 5.12)**:
   every `B`-covered finite additive pattern has a unique pointwise-least `B`-cover, which is
   `B`-isominimal, `AddClosed`, and `(0, +, <, r₁)`-isomorphic to it; and
   `addCore (R₁⁺) = sourceCore 1 true Q₁ = Set.Iio epsilonIntersectionMin`.
5. **Additive Order-1 Categoricity (Theorem 9.1 & Corollary 9.2)**: for every
   `SoundAddHierarchy B`, `addCore B` is `(0, +, <, r₁)`-isomorphic to an initial segment
   `Set.Iio γ` of `addCore (R₁⁺) = Set.Iio epsilonIntersectionMin` (`γ ≤ epsilonIntersectionMin`),
   instantiated on every additive `R_n⁺` presentation (`presents A true R`, `A 1`) and every
   initial segment `Iio λ` (`0 < λ`).
6. **`R1Calculator` decidable checks below `ε₀`** (`by decide`).
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnAdditiveCategoricity

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnAdditiveComponents
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev Q1 : Rows := canon (· ≤ 1) true
private theorem hQ1 : presents (· ≤ 1) true Q1 := presents_canon _ _
private noncomputable abbrev μ : O := epsilonIntersectionMin

/-! ### 1. Ordinal log-strictness and Cantor-normal-form `AddWord` -/

section AddWord

theorem add_eq_right_of_lt_principal {x p : O} (hp : IsPrincipal (· + ·) p) (hxp : x < p) :
    x + p = p := by
  have hsub_ge : p ≤ p - x := by
    by_contra hlt
    push Not at hlt
    have h2 : x + (p - x) < p := hp hxp hlt
    rw [Ordinal.add_sub_cancel_of_le hxp.le] at h2
    exact lt_irrefl p h2
  have hsub_eq : p - x = p := le_antisymm (Ordinal.sub_le_self p x) hsub_ge
  conv_lhs => rw [← hsub_eq]
  exact Ordinal.add_sub_cancel_of_le hxp.le

/-- A nonzero ordinal `x` is absorbed on the left by `y` iff `log ω x < log ω y`. -/
theorem add_eq_right_of_log_lt {x y : O} (hy : y ≠ 0) (h : log ω x < log ω y) :
    x + y = y := by
  have hx : x < (ω : O) ^ log ω y := by
    by_cases hx0 : x = 0
    · subst hx0; exact opow_pos _ omega0_pos
    · exact (lt_opow_succ_log_self one_lt_omega0 x).trans_le
        (opow_le_opow_right omega0_pos (Order.succ_le_of_lt h))
  have hle : (ω : O) ^ log ω y ≤ y := opow_log_le_self ω hy
  have habs : x + (ω : O) ^ log ω y = (ω : O) ^ log ω y :=
    add_eq_right_of_lt_principal (isPrincipal_add_omega0_opow (log ω y)) hx
  calc x + y = x + ((ω : O) ^ log ω y + (y - (ω : O) ^ log ω y)) := by
        rw [Ordinal.add_sub_cancel_of_le hle]
    _ = (x + (ω : O) ^ log ω y) + (y - (ω : O) ^ log ω y) := (add_assoc _ _ _).symm
    _ = (ω : O) ^ log ω y + (y - (ω : O) ^ log ω y) := by rw [habs]
    _ = y := Ordinal.add_sub_cancel_of_le hle

theorem log_lt_of_add_eq_right {x y : O} (hx : 0 < x) (h : x + y = y) :
    log ω x < log ω y := by
  have hy : y ≠ 0 := by
    intro hy0; subst hy0; rw [add_zero] at h; exact hx.ne' h
  by_contra hle
  push Not at hle
  have h1 : (ω : O) ^ log ω y ≤ x :=
    (opow_le_opow_right omega0_pos hle).trans (opow_log_le_self ω hx.ne')
  have h2 : y < (ω : O) ^ (log ω y + 1) := by
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 y
  have hmul : ∀ n : ℕ, x * (n : O) + y = y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, add_assoc, h, ih]
  have hle_n : ∀ n : ℕ, (ω : O) ^ log ω y * (n : O) ≤ y := fun n =>
    calc (ω : O) ^ log ω y * (n : O) ≤ x * (n : O) := mul_le_mul_left h1 _
      _ ≤ x * (n : O) + y := le_self_add
      _ = y := hmul n
  have hsup : (ω : O) ^ (log ω y + 1) ≤ y := by
    have heq : (ω : O) ^ (log ω y + 1) = ⨆ n : ℕ, (ω : O) ^ log ω y * (n : O) := by
      rw [opow_add, opow_one, ← Ordinal.mul_iSup, iSup_natCast]
    rw [heq]
    exact Ordinal.iSup_le hle_n
  exact h2.not_ge hsup

theorem add_eq_right_iff_log_lt {x y : O} (hx : 0 < x) (hy : 0 < y) :
    x + y = y ↔ log ω x < log ω y :=
  ⟨log_lt_of_add_eq_right hx, add_eq_right_of_log_lt hy.ne'⟩

theorem log_lt_of_lt_principal {x y : O} (hx : 0 < x) (hy : IsPrincipal (· + ·) y) (hxy : x < y) :
    log ω x < log ω y :=
  log_lt_of_add_eq_right hx (add_eq_right_of_lt_principal hy hxy)

private theorem mem_takeWhile_true {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · assumption
      · exact ih hx'
    · simp at hx

private theorem head_dropWhile_false {α : Type*} {p : α → Bool} {l : List α} {a : α} {r : List α}
    (h : l.dropWhile p = a :: r) : p a = false := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · cases h; simp_all

/-- Descending lists of elements of a linear order `ι`, representing Cantor normal form sums. -/
@[ext]
structure AddWord (ι : Type*) [LinearOrder ι] where
  val : List ι
  pairwise : val.Pairwise (· ≥ ·)

namespace AddWord

variable {ι : Type*} [LinearOrder ι]

private theorem lex_irrefl (l : List ι) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h; cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons h' => exact ih h'

private theorem lex_trans {l₁ l₂ l₃ : List ι}
    (h₁₂ : List.Lex (· < ·) l₁ l₂) (h₂₃ : List.Lex (· < ·) l₂ l₃) :
    List.Lex (· < ·) l₁ l₃ := by
  induction h₁₂ generalizing l₃ with
  | nil => cases h₂₃ with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab => cases h₂₃ with
    | rel hbc => exact List.Lex.rel (hab.trans hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih => cases h₂₃ with
    | rel hbc => exact List.Lex.rel hbc
    | cons h' => exact List.Lex.cons (ih h')

private theorem lex_trichotomy (l₁ l₂ : List ι) :
    List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b t => exact Or.inl List.Lex.nil
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b t₂ =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (List.Lex.rel hab)
      · rcases ih t₂ with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hba))

instance : LinearOrder (AddWord ι) where
  lt u v := List.Lex (· < ·) u.val v.val
  le u v := u = v ∨ List.Lex (· < ·) u.val v.val
  le_refl u := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | h₁
    · exact hvw
    · rcases hvw with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (lex_trans h₁ h₂)
  le_antisymm u v huv hvu := by
    rcases huv with rfl | h₁
    · rfl
    · rcases hvu with rfl | h₂
      · rfl
      · exact False.elim (lex_irrefl u.val (lex_trans h₁ h₂))
  le_total u v := by
    rcases lex_trichotomy u.val v.val with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (AddWord.ext h))
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge u v := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact lex_irrefl _ h
      · exact lex_irrefl _ (lex_trans h h')
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h
  toDecidableLE := Classical.decRel _

theorem lt_iff_lex {u v : AddWord ι} : u < v ↔ List.Lex (· < ·) u.val v.val := Iff.rfl

def zero : AddWord ι := ⟨[], List.Pairwise.nil⟩

def singleton (x : ι) : AddWord ι := ⟨[x], List.pairwise_singleton _ _⟩

theorem zero_le (w : AddWord ι) : zero ≤ w := by
  by_contra hlt
  push Not at hlt
  have hlex : List.Lex (· < ·) w.val [] := hlt
  cases hw : w.val with
  | nil => rw [hw] at hlex; cases hlex
  | cons a t => rw [hw] at hlex; cases hlex

theorem zero_lt_singleton (x : ι) : zero < singleton x := List.Lex.nil

theorem singleton_lt_singleton {x y : ι} : singleton x < singleton y ↔ x < y := by
  constructor
  · intro h; cases h with
    | rel hxy => exact hxy
    | cons h => cases h
  · intro h; exact List.Lex.rel h

theorem singleton_le_singleton {x y : ι} : singleton x ≤ singleton y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, singleton_lt_singleton]

theorem mem_lt_of_lt_singleton {w : AddWord ι} {a : ι} (hw : w < singleton a) :
    ∀ x ∈ w.val, x < a := by
  cases hw_val : w.val with
  | nil => intro x hx; cases hx
  | cons b l =>
    have hlt : List.Lex (· < ·) (b :: l) [a] := hw_val ▸ hw
    have hba : b < a := by
      cases hlt with
      | rel h => exact h
      | cons h => cases h
    have hpair : (b :: l).Pairwise (· ≥ ·) := hw_val ▸ w.pairwise
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hba
    · exact lt_of_le_of_lt ((List.pairwise_cons.mp hpair).1 x hx') hba

theorem singleton_le_of_head_ge {w : AddWord ι} {a b : ι} {l : List ι}
    (hw : w.val = b :: l) (hba : a ≤ b) : singleton a ≤ w := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rw [← not_lt]
    intro h
    have h' : List.Lex (· < ·) (a :: l) [a] := hw ▸ h
    cases h' with
    | rel hlt => exact lt_irrefl _ hlt
    | cons h'' => cases h''
  · exact le_of_lt (show List.Lex (· < ·) [a] w.val by rw [hw]; exact List.Lex.rel hlt)

theorem head_ge_of_singleton_le {w : AddWord ι} {a : ι} (hw : singleton a ≤ w) :
    ∃ b l, w.val = b :: l ∧ a ≤ b := by
  cases h : w.val with
  | nil =>
    exfalso
    have h0 : w = zero := AddWord.ext h
    rw [h0] at hw
    exact (zero_lt_singleton a).not_ge hw
  | cons b l =>
    refine ⟨b, l, rfl, ?_⟩
    by_contra hlt
    push Not at hlt
    have : w < singleton a := show List.Lex (· < ·) w.val [a] by rw [h]; exact List.Lex.rel hlt
    exact this.not_ge hw

/-- Ordinal-mimicking total addition on `AddWord ι`. -/
def add (u v : AddWord ι) : AddWord ι :=
  match hv : v.val with
  | [] => u
  | b :: t =>
    ⟨u.val.takeWhile (fun x => decide (b ≤ x)) ++ v.val, by
      rw [List.pairwise_append]
      refine ⟨u.pairwise.sublist (List.takeWhile_sublist _), v.pairwise, ?_⟩
      intro x hx y hy
      have hxb : b ≤ x := of_decide_eq_true (mem_takeWhile_true (p := fun z => decide (b ≤ z)) hx)
      have hpair : (b :: t).Pairwise (· ≥ ·) := hv ▸ v.pairwise
      have hyb : y ≤ b := by
        rw [hv] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpair).1 y hy'
      exact hyb.trans hxb⟩

/-- Evaluate an `AddWord ι` in `Ordinal` given an assignment `f : ι → Ordinal`. -/
def evalList (f : ι → O) : List ι → O
  | [] => 0
  | a :: l => f a + evalList f l

def evalWord (f : ι → O) (w : AddWord ι) : O := evalList f w.val

/-- A function `f : ι → O` is log-strict on a set `S` if every `f x > 0` and
`x < y → log ω (f x) < log ω (f y)`. -/
def IsLogStrictOn (f : ι → O) (S : Set ι) : Prop :=
  (∀ x ∈ S, 0 < f x) ∧ (∀ x ∈ S, ∀ y ∈ S, x < y → log ω (f x) < log ω (f y))

theorem evalList_lt_opow_log {f : ι → O} {S : Set ι} (hf : IsLogStrictOn f S)
    {b : ι} (hb : b ∈ S) {l : List ι} (hl : ∀ x ∈ l, x ∈ S ∧ x < b) :
    evalList f l < (ω : O) ^ log ω (f b) := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a t ih =>
    simp only [evalList]
    have haS := (hl a (List.mem_cons_self ..)).1
    have hab := (hl a (List.mem_cons_self ..)).2
    have hfa : f a < (ω : O) ^ log ω (f b) :=
      (lt_opow_succ_log_self one_lt_omega0 (f a)).trans_le
        (opow_le_opow_right omega0_pos (Order.succ_le_of_lt (hf.2 a haS b hb hab)))
    have hft : evalList f t < (ω : O) ^ log ω (f b) :=
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact isPrincipal_add_omega0_opow (log ω (f b)) hfa hft

theorem evalList_strictMono {f : ι → O} {S : Set ι} (hf : IsLogStrictOn f S)
    {l₁ l₂ : List ι} (hp₁ : l₁.Pairwise (· ≥ ·))
    (hS₁ : ∀ x ∈ l₁, x ∈ S) (hS₂ : ∀ x ∈ l₂, x ∈ S)
    (hlex : List.Lex (· < ·) l₁ l₂) :
    evalList f l₁ < evalList f l₂ := by
  induction hlex with
  | @nil b t =>
    simp only [evalList]
    exact lt_of_lt_of_le (hf.1 b (hS₂ b (List.mem_cons_self ..))) le_self_add
  | @rel a t₁ b t₂ hab =>
    simp only [evalList]
    have hlt : evalList f (a :: t₁) < (ω : O) ^ log ω (f b) := by
      apply evalList_lt_opow_log hf (hS₂ b (List.mem_cons_self ..))
      intro x hx
      refine ⟨hS₁ x hx, ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact lt_of_le_of_lt ((List.pairwise_cons.mp hp₁).1 x hx') hab
    exact lt_of_lt_of_le hlt
      ((opow_log_le_self ω (hf.1 b (hS₂ b (List.mem_cons_self ..))).ne').trans le_self_add)
  | @cons a t₁ t₂ _ ih =>
    simp only [evalList]
    exact (add_lt_add_iff_left (f a)).mpr
      (ih (List.pairwise_cons.mp hp₁).2
        (fun x hx => hS₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hS₂ x (List.mem_cons_of_mem _ hx)))

theorem evalWord_strictMono {f : ι → O} {S : Set ι} (hf : IsLogStrictOn f S)
    {u v : AddWord ι} (hu : ∀ x ∈ u.val, x ∈ S) (hv : ∀ x ∈ v.val, x ∈ S) (huv : u < v) :
    evalWord f u < evalWord f v :=
  evalList_strictMono hf u.pairwise hu hv huv

theorem evalWord_mono {f : ι → O} {S : Set ι} (hf : IsLogStrictOn f S)
    {u v : AddWord ι} (hu : ∀ x ∈ u.val, x ∈ S) (hv : ∀ x ∈ v.val, x ∈ S) (huv : u ≤ v) :
    evalWord f u ≤ evalWord f v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (evalWord_strictMono hf hu hv hlt)

omit [LinearOrder ι] in
theorem evalList_append (f : ι → O) (l₁ l₂ : List ι) :
    evalList f (l₁ ++ l₂) = evalList f l₁ + evalList f l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons a t ih => simp [evalList, ih, add_assoc]

theorem evalWord_add {f : ι → O} {S : Set ι} (hf : IsLogStrictOn f S)
    {u v : AddWord ι} (hu : ∀ x ∈ u.val, x ∈ S) (hv : ∀ x ∈ v.val, x ∈ S) :
    evalWord f (add u v) = evalWord f u + evalWord f v := by
  unfold evalWord add
  split
  · rename_i hv_val
    simp [hv_val, evalList]
  · rename_i b t hv_val
    simp only [evalList_append]
    have hsplit :=
      (List.takeWhile_append_dropWhile (p := fun x => decide (b ≤ x)) (l := u.val)).symm
    conv_rhs => rw [hsplit, evalList_append, add_assoc]
    congr 1
    set d := u.val.dropWhile (fun x => decide (b ≤ x))
    have hd_lt : ∀ x ∈ d, x ∈ S ∧ x < b := by
      have hpair : d.Pairwise (· ≥ ·) := u.pairwise.sublist (List.dropWhile_sublist _)
      have hsub : ∀ x ∈ d, x ∈ u.val := fun x hx => (List.dropWhile_sublist _).subset hx
      cases hd_eq : d with
      | nil => intro x hx; cases hx
      | cons a r =>
        have ha_false : decide (b ≤ a) = false :=
          head_dropWhile_false (p := fun z => decide (b ≤ z)) hd_eq
        have hab : a < b := lt_of_not_ge (of_decide_eq_false ha_false)
        have hpair' : (a :: r).Pairwise (· ≥ ·) := hd_eq ▸ hpair
        intro x hx
        refine ⟨hu x (hsub x (hd_eq ▸ hx)), ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact lt_of_le_of_lt ((List.pairwise_cons.mp hpair').1 x hx') hab
    have hlt_pow : evalList f d < (ω : O) ^ log ω (f b) :=
      evalList_lt_opow_log hf (hv b (hv_val ▸ List.mem_cons_self ..)) hd_lt
    have hfb_pos : 0 < f b := hf.1 b (hv b (hv_val ▸ List.mem_cons_self ..))
    have hfb_le : (ω : O) ^ log ω (f b) ≤ f b := opow_log_le_self ω hfb_pos.ne'
    have habs : evalList f d + (ω : O) ^ log ω (f b) = (ω : O) ^ log ω (f b) :=
      add_eq_right_of_lt_principal (isPrincipal_add_omega0_opow (log ω (f b))) hlt_pow
    have hsum : evalList f d + f b = f b := by
      calc evalList f d + f b
          = evalList f d + ((ω : O) ^ log ω (f b) + (f b - (ω : O) ^ log ω (f b))) := by
            rw [Ordinal.add_sub_cancel_of_le hfb_le]
        _ = (evalList f d + (ω : O) ^ log ω (f b)) + (f b - (ω : O) ^ log ω (f b)) :=
            (add_assoc _ _ _).symm
        _ = (ω : O) ^ log ω (f b) + (f b - (ω : O) ^ log ω (f b)) := by rw [habs]
        _ = f b := Ordinal.add_sub_cancel_of_le hfb_le
    rw [hv_val]
    simp only [evalList, ← add_assoc, hsum]

theorem evalWord_zero (f : ι → O) : evalWord f zero = 0 := rfl

theorem evalWord_singleton (f : ι → O) (x : ι) : evalWord f (singleton x) = f x := by
  simp [evalWord, singleton, evalList]

theorem evalWord_congr {f g : ι → O} {w : AddWord ι} (h : ∀ x ∈ w.val, f x = g x) :
    evalWord f w = evalWord g w := by
  unfold evalWord
  rcases w with ⟨l, hpair⟩
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [evalList, h a (List.mem_cons_self ..),
      ih (List.pairwise_cons.mp hpair).2 (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem singleton_le_of_mem {w : AddWord ι} {x : ι} (hx : x ∈ w.val) :
    singleton x ≤ w := by
  cases hw : w.val with
  | nil => rw [hw] at hx; cases hx
  | cons a t =>
    rw [hw] at hx
    have hxa : x ≤ a := by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (List.pairwise_cons.mp (hw ▸ w.pairwise)).1 x hx'
    exact singleton_le_of_head_ge hw hxa

theorem lt_singleton_iff {w : AddWord ι} {a : ι} :
    w < singleton a ↔ ∀ x ∈ w.val, x < a := by
  constructor
  · intro hlt x hx
    have hle : singleton x ≤ w := singleton_le_of_mem hx
    exact singleton_lt_singleton.mp (lt_of_le_of_lt hle hlt)
  · intro hall
    cases hw : w.val with
    | nil =>
      change List.Lex (· < ·) w.val [a]
      rw [hw]; exact List.Lex.nil
    | cons c t =>
      change List.Lex (· < ·) w.val [a]
      rw [hw]
      exact List.Lex.rel (hall c (hw ▸ List.mem_cons_self ..))

/-- Exact left-subtraction on descending words: for `u ≤ w`, `add u (sub u w) = w`, and
every letter of `sub u w` already appears in `w`. -/
def subList : List ι → List ι → List ι
  | [], l₂ => l₂
  | _ :: _, [] => []
  | a :: t₁, b :: t₂ => if a = b then subList t₁ t₂ else b :: t₂

theorem subList_sublist : ∀ (l₁ l₂ : List ι), (subList l₁ l₂).Sublist l₂
  | [], _ => List.Sublist.refl _
  | _ :: _, [] => List.nil_sublist _
  | a :: t₁, b :: t₂ => by
    unfold subList
    split
    · exact (subList_sublist t₁ t₂).trans (List.sublist_cons_self b t₂)
    · exact List.Sublist.refl _

theorem add_subList_eq : ∀ (l₁ l₂ : List ι),
    l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
    (l₁ = l₂ ∨ List.Lex (· < ·) l₁ l₂) →
    match subList l₁ l₂ with
    | [] => l₁ = l₂
    | b :: t => l₁.takeWhile (fun x => decide (b ≤ x)) ++ (b :: t) = l₂
  | [], l₂, _, _, _ => by
    cases l₂ with
    | nil => rfl
    | cons b t => simp [subList]
  | a :: t₁, [], _, _, hle => by
    rcases hle with h | h
    · cases h
    · cases h
  | a :: t₁, b :: t₂, hp₁, hp₂, hle => by
    unfold subList
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      have hle' : t₁ = t₂ ∨ List.Lex (· < ·) t₁ t₂ := by
        rcases hle with h | h
        · exact Or.inl (List.cons.inj h).2
        · cases h with
          | rel hlt => exact False.elim (lt_irrefl a hlt)
          | cons hlex => exact Or.inr hlex
      have ih := add_subList_eq t₁ t₂ (List.pairwise_cons.mp hp₁).2
        (List.pairwise_cons.mp hp₂).2 hle'
      cases hs : subList t₁ t₂ with
      | nil =>
        rw [hs] at ih; exact congrArg (a :: ·) ih
      | cons c r =>
        rw [hs] at ih
        have hc_mem : c ∈ t₂ := (subList_sublist t₁ t₂).subset (hs ▸ List.mem_cons_self ..)
        have hca : c ≤ a := (List.pairwise_cons.mp hp₂).1 c hc_mem
        simp only [List.takeWhile_cons, decide_eq_true_eq.mpr hca]
        exact congrArg (a :: ·) ih
    · rw [if_neg hab]
      have hlt : a < b := by
        rcases hle with h | h
        · exact False.elim (hab (List.cons.inj h).1)
        · cases h with
          | rel hlt => exact hlt
          | cons _ => exact False.elim (hab rfl)
      simp [hlt.not_ge]

def sub (u w : AddWord ι) : AddWord ι :=
  ⟨subList u.val w.val, w.pairwise.sublist (subList_sublist u.val w.val)⟩

theorem sub_mem_subset {u w : AddWord ι} {x : ι} (hx : x ∈ (sub u w).val) : x ∈ w.val :=
  (subList_sublist u.val w.val).subset hx

theorem mem_add_subset {u v : AddWord ι} {x : ι} (hx : x ∈ (add u v).val) :
    x ∈ u.val ∨ x ∈ v.val := by
  unfold add at hx
  split at hx
  · exact Or.inl hx
  · rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl ((List.takeWhile_prefix _).sublist.subset h1)
    · exact Or.inr h2

theorem add_sub_eq {u w : AddWord ι} (huw : u ≤ w) : add u (sub u w) = w := by
  have hle : u.val = w.val ∨ List.Lex (· < ·) u.val w.val := by
    rcases eq_or_lt_of_le huw with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt
  have h := add_subList_eq u.val w.val u.pairwise w.pairwise hle
  apply AddWord.ext
  unfold add
  split
  · rename_i hnil
    change subList u.val w.val = [] at hnil
    rw [hnil] at h; exact h
  · rename_i b t hcons
    change subList u.val w.val = b :: t at hcons
    dsimp only
    change u.val.takeWhile (fun x => decide (b ≤ x)) ++ subList u.val w.val = w.val
    rw [hcons] at h ⊢
    exact h

end AddWord

end AddWord

/-! ### 2. Sound Additive Ambient Hierarchies (`SoundAddHierarchy`) & Pattern Relations -/

section SoundAddHierarchy

/-- A sound additive ambient hierarchy `(dom; 0, +, <, r₁)` in the sense of Carlson (2001) §9:
`dom` is a nonempty downward-closed set of ordinals (e.g. `Iio λ` for `0 < λ` or `Set.univ`),
with standard ordinal `0, +, <`, and `r₁` is a partial order on `dom` respecting `<` satisfying
one-way `Σ₁`-reflection (`FiniteCopy`-style). -/
structure SoundAddHierarchy where
  dom : Set O
  zero_mem : (0 : O) ∈ dom
  down_closed : ∀ {a b : O}, b ∈ dom → a < b → a ∈ dom
  r₁ : O → O → Prop
  r₁_refl : ∀ {a : O}, a ∈ dom → r₁ a a
  r₁_le : ∀ {a b : O}, r₁ a b → a ≤ b
  r₁_trans : ∀ {a b c : O}, r₁ a b → r₁ b c → r₁ a c
  r₁_between : ∀ {a b c : O}, r₁ a c → a ≤ b → b ≤ c → r₁ a b
  r₁_reflect : ∀ {a b : O}, a ∈ dom → b ∈ dom → r₁ a b →
    ∀ F : Finset O, (∀ x ∈ F, x < b) →
      ∃ f : O → O, (∀ x ∈ F, f x < a) ∧ (∀ x ∈ F, x < a → f x = x) ∧
        (∀ x ∈ F, ∀ y ∈ F, x ≤ y ↔ f x ≤ f y) ∧
        (∀ x ∈ F, ∀ y ∈ F, r₁ x y ↔ r₁ (f x) (f y)) ∧
        (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z ↔ f x + f y = f z)

namespace SoundAddHierarchy

/-- In any `SoundAddHierarchy`, `a < b` with `r₁ a b` forces `a` to be additively principal
(Carlson 2001, §9, paragraph 4 of Theorem 9.1). -/
theorem r₁_principal (B : SoundAddHierarchy) {a b : O}
    (ha : a ∈ B.dom) (hb : b ∈ B.dom) (hab : a < b) (hr : B.r₁ a b) :
    IsPrincipal (· + ·) a := by
  intro u v hu hv
  by_contra hge
  push Not at hge
  have hlt_a : u + v ≠ a := by
    intro heq
    let F : Finset O := {u, v, a}
    have hF : ∀ x ∈ F, x < b := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu.trans hab
      · exact hv.trans hab
      · exact hab
    obtain ⟨f, hfa, hfix, _, _, hadd⟩ := B.r₁_reflect ha hb hr F hF
    have hfu : f u = u := hfix u (by simp [F]) hu
    have hfv : f v = v := hfix v (by simp [F]) hv
    have hsum : f u + f v = f a :=
      (hadd u (by simp [F]) v (by simp [F]) a (by simp [F])).mp heq
    rw [hfu, hfv, heq] at hsum
    exact (hfa a (by simp [F])).ne hsum.symm
  -- If u + v > a, then since u < a, let w = a - u < a? Wait: a = u + (a - u), and a - u ≤ v < a!
  have hsub : a - u < a := by
    have hle : u + (a - u) = a := Ordinal.add_sub_cancel_of_le hu.le
    have hsub_le_v : a - u ≤ v := by
      by_contra hlt'
      push Not at hlt'
      have : u + v < u + (a - u) := (add_lt_add_iff_left u).mpr hlt'
      rw [hle] at this
      exact hge.not_gt this
    exact lt_of_le_of_lt hsub_le_v hv
  let F : Finset O := {u, a - u, a}
  have hF : ∀ x ∈ F, x < b := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu.trans hab
    · exact hsub.trans hab
    · exact hab
  obtain ⟨f, hfa, hfix, _, _, hadd⟩ := B.r₁_reflect ha hb hr F hF
  have hfu : f u = u := hfix u (by simp [F]) hu
  have hfv : f (a - u) = a - u := hfix (a - u) (by simp [F]) hsub
  have heq : u + (a - u) = a := Ordinal.add_sub_cancel_of_le hu.le
  have hsum : f u + f (a - u) = f a :=
    (hadd u (by simp [F]) (a - u) (by simp [F]) a (by simp [F])).mp heq
  rw [hfu, hfv, heq] at hsum
  exact (hfa a (by simp [F])).ne hsum.symm

/-- Restricting any `SoundAddHierarchy` to a nonempty initial segment `Iio λ` (`0 < λ`). -/
def restrictIio (B : SoundAddHierarchy) {lam : O} (hlam : 0 < lam)
    (hsub : Set.Iio lam ⊆ B.dom) : SoundAddHierarchy where
  dom := Set.Iio lam
  zero_mem := hlam
  down_closed hb hab := hab.trans hb
  r₁ a b := a < lam ∧ b < lam ∧ B.r₁ a b
  r₁_refl ha := ⟨ha, ha, B.r₁_refl (hsub ha)⟩
  r₁_le h := B.r₁_le h.2.2
  r₁_trans h1 h2 := ⟨h1.1, h2.2.1, B.r₁_trans h1.2.2 h2.2.2⟩
  r₁_between h1 hab hbc := ⟨h1.1, lt_of_le_of_lt hbc h1.2.1, B.r₁_between h1.2.2 hab hbc⟩
  r₁_reflect ha hb hr F hF := by
    obtain ⟨f, hfa, hfix, hord, hr1, hadd⟩ :=
      B.r₁_reflect (hsub ha) (hsub hb) hr.2.2 F hF
    refine ⟨f, hfa, hfix, hord, ?_, hadd⟩
    intro x hx y hy
    have hx_lam : x < lam := (hF x hx).trans hb
    have hy_lam : y < lam := (hF y hy).trans hb
    have hfx_lam : f x < lam := (hfa x hx).trans ha
    have hfy_lam : f y < lam := (hfa y hy).trans ha
    simp only [hx_lam, hy_lam, hfx_lam, hfy_lam, true_and]
    exact hr1 x hx y hy

/-- Every additive presentation `presents (· ≤ k) true R` (`1 ≤ k`) induces a
`SoundAddHierarchy` on all of `Ordinal`. -/
def ofPresents {R : Rows} {k : ℕ} (hR : presents (· ≤ k) true R) (hk : 1 ≤ k) :
    SoundAddHierarchy where
  dom := Set.univ
  zero_mem := trivial
  down_closed _ _ := trivial
  r₁ := R 1
  r₁_refl _ := row_reflexive hR one_pos hk _
  r₁_le h := presented_row_le hR hk h
  r₁_trans h1 h2 := rowOne_transitive hR hk h1 h2
  r₁_between h1 hab hbc := rowOne_between hR hk hab hbc h1
  r₁_reflect _ _ hr F hF := by
    have hfc := ((rowOne_iff_finiteCopy hR hk _ _).mp hr).2
    obtain ⟨f, hfa, hfix, hord, hrows, hadd⟩ := hfc F hF
    exact ⟨f, hfa, hfix, hord, fun x hx y hy => hrows 1 hk x hx y hy, hadd rfl⟩

/-- The canonical additive `R₁⁺` hierarchy on `Ordinal`. -/
def R1Plus : SoundAddHierarchy := ofPresents hQ1 le_rfl

end SoundAddHierarchy

end SoundAddHierarchy

/-! ### 3. Finite Additive Patterns, Reflection Step, and Fair Collapse (Carlson 2001, §§4–5) -/

section FairReflection

private abbrev W := AddWord ℚ

/-- A word `w : AddWord ℚ` uses only letters from `I`. -/
def InDom (I : Finset ℚ) (w : W) : Prop := ∀ x ∈ w.val, x ∈ I

theorem inDom_mono {I₁ I₂ : Finset ℚ} (h : I₁ ⊆ I₂) {w : W} (hw : InDom I₁ w) : InDom I₂ w :=
  fun x hx => h (hw x hx)

theorem inDom_zero (I : Finset ℚ) : InDom I AddWord.zero := fun _ hx => by cases hx

theorem inDom_singleton {I : Finset ℚ} {x : ℚ} (hx : x ∈ I) : InDom I (AddWord.singleton x) := by
  intro y hy
  simp only [AddWord.singleton, List.mem_singleton] at hy
  exact hy ▸ hx

theorem inDom_add {I : Finset ℚ} {u v : W} (hu : InDom I u) (hv : InDom I v) :
    InDom I (AddWord.add u v) := by
  unfold AddWord.add
  split
  · exact hu
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hu x ((List.takeWhile_sublist _).subset hx1)
    · exact hv x hx2

/-- One-step `≤₁` relation generated by a finite set of edges `E ⊆ ℚ × AddWord ℚ`. -/
def StepRel (E : Finset (ℚ × W)) (u v : W) : Prop :=
  ∃ p ∈ E, u = AddWord.singleton p.1 ∧ u ≤ v ∧ v ≤ p.2

/-- The `≤₁` relation generated by `E`: reflexive-transitive closure of `StepRel E`. -/
def Rel (E : Finset (ℚ × W)) : W → W → Prop :=
  Relation.ReflTransGen (StepRel E)

theorem rel_refl (E : Finset (ℚ × W)) (u : W) : Rel E u u :=
  Relation.ReflTransGen.refl

theorem rel_trans {E : Finset (ℚ × W)} {u v w : W} (h1 : Rel E u v) (h2 : Rel E v w) :
    Rel E u w :=
  Relation.ReflTransGen.trans h1 h2

theorem rel_of_mem {E : Finset (ℚ × W)} {p : ℚ × W} (hp : p ∈ E)
    (hle : AddWord.singleton p.1 ≤ p.2) : Rel E (AddWord.singleton p.1) p.2 :=
  Relation.ReflTransGen.single ⟨p, hp, rfl, hle, le_rfl⟩

theorem rel_le {E : Finset (ℚ × W)} {u v : W} (h : Rel E u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, _, huv, _⟩ := hstep
    exact ih.trans huv

theorem rel_between {E : Finset (ℚ × W)} {u v w : W}
    (huw : Rel E u w) (huv : u ≤ v) (hvw : v ≤ w) : Rel E u v := by
  induction huw with
  | refl =>
    have : v = u := le_antisymm hvw huv
    subst this; exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    by_cases hvb : v ≤ b
    · exact ih hvb
    · push Not at hvb
      obtain ⟨p, hp, hbp, _, hcp⟩ := hbc
      exact Relation.ReflTransGen.tail hab ⟨p, hp, hbp, hvb.le, hvw.trans hcp⟩

theorem rel_singleton_of_lt {E : Finset (ℚ × W)} {u v : W}
    (h : Rel E u v) (hlt : u < v) : ∃ i, u = AddWord.singleton i := by
  induction h with
  | refl => exact False.elim (lt_irrefl _ hlt)
  | @tail b c hab hbc ih =>
    by_cases hub : u = b
    · subst hub
      obtain ⟨p, _, rfl, _, _⟩ := hbc
      exact ⟨p.1, rfl⟩
    · exact ih (lt_of_le_of_ne (rel_le hab) hub)

theorem rel_mono {E₁ E₂ : Finset (ℚ × W)} (hE : E₁ ⊆ E₂) {u v : W} (h : Rel E₁ u v) :
    Rel E₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨p, hp, h1, h2, h3⟩ => ⟨p, hE hp, h1, h2, h3⟩) h

/-- Validity of a finite additive pattern state `(I, E, m)`. -/
def ValidPat (I : Finset ℚ) (E : Finset (ℚ × W)) (m : W) : Prop :=
  InDom I m ∧ ∀ p ∈ E, p.1 ∈ I ∧ InDom I p.2 ∧ AddWord.singleton p.1 < p.2 ∧ p.2 ≤ m

/-- A covering of `(I, E, m)` into a `SoundAddHierarchy B`. -/
def PatCover (B : SoundAddHierarchy) (I : Finset ℚ) (E : Finset (ℚ × W)) (m : W)
    (h : ℚ → O) : Prop :=
  AddWord.IsLogStrictOn h (I : Set ℚ) ∧
  AddWord.evalWord h m ∈ B.dom ∧
  ∀ p ∈ E, B.r₁ (h p.1) (AddWord.evalWord h p.2)

theorem patCover_eval_mem {B : SoundAddHierarchy} {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    {h : ℚ → O} (hV : ValidPat I E m) (hC : PatCover B I E m h)
    {w : W} (hw : InDom I w) (hwm : w ≤ m) : AddWord.evalWord h w ∈ B.dom := by
  rcases eq_or_lt_of_le hwm with rfl | hlt
  · exact hC.2.1
  · exact B.down_closed hC.2.1 (AddWord.evalWord_strictMono hC.1 hw hV.1 hlt)

theorem patCover_rel {B : SoundAddHierarchy} {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    {h : ℚ → O} (hV : ValidPat I E m) (hC : PatCover B I E m h)
    {u v : W} (_hu : InDom I u) (hv : InDom I v) (hvm : v ≤ m) (hrel : Rel E u v) :
    B.r₁ (AddWord.evalWord h u) (AddWord.evalWord h v) := by
  induction hrel with
  | refl => exact B.r₁_refl (patCover_eval_mem hV hC hv hvm)
  | @tail b c hab hbc ih =>
    obtain ⟨p, hp, rfl, hbp, hcp⟩ := hbc
    have hb_dom : InDom I (AddWord.singleton p.1) := inDom_singleton (hV.2 p hp).1
    have hbm : AddWord.singleton p.1 ≤ m := hbp.trans hvm
    have h1 := ih hb_dom hbm
    have h2 : B.r₁ (AddWord.evalWord h (AddWord.singleton p.1)) (AddWord.evalWord h p.2) := by
      rw [AddWord.evalWord_singleton]
      exact hC.2.2 p hp
    have hle1 : AddWord.evalWord h (AddWord.singleton p.1) ≤ AddWord.evalWord h c :=
      AddWord.evalWord_mono hC.1 hb_dom hv hbp
    have hle2 : AddWord.evalWord h c ≤ AddWord.evalWord h p.2 :=
      AddWord.evalWord_mono hC.1 hv (hV.2 p hp).2.1 hcp
    exact B.r₁_trans h1 (B.r₁_between h2 hle1 hle2)

/-- Every `i` has a greatest `Rel E`-target in `W` (since `E` is finite), which is either
`AddWord.singleton i` or `p.2` for some `p ∈ E`. -/
theorem rel_exists_max (E : Finset (ℚ × W)) (i : ℚ) :
    ∃ c : W, Rel E (AddWord.singleton i) c ∧
      (∀ v : W, Rel E (AddWord.singleton i) v → v ≤ c) ∧
      (c = AddWord.singleton i ∨ ∃ p ∈ E, c = p.2) := by
  let S : Finset W :=
    insert (AddWord.singleton i)
      ((E.filter (fun p =>
        AddWord.singleton p.1 ≤ p.2 ∧
        Rel E (AddWord.singleton i) (AddWord.singleton p.1))).image Prod.snd)
  have hS : S.Nonempty := ⟨AddWord.singleton i, Finset.mem_insert_self _ _⟩
  let c := S.max' hS
  have hc_mem : c ∈ S := Finset.max'_mem S hS
  refine ⟨c, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hc_mem with heq | himg
    · rw [heq]; exact rel_refl E _
    · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp himg
      obtain ⟨hpE, hle, hrel⟩ := Finset.mem_filter.mp hp
      rw [← hpc]
      exact rel_trans hrel (rel_of_mem hpE hle)
  · intro v hv
    induction hv with
    | refl => exact Finset.le_max' S _ (Finset.mem_insert_self _ _)
    | @tail b d hab hbd _ =>
      obtain ⟨p, hpE, rfl, hpd, hdp⟩ := hbd
      have hle : AddWord.singleton p.1 ≤ p.2 := hpd.trans hdp
      have hp_mem : p.2 ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpE, hle, hab⟩, rfl⟩)
      exact hdp.trans (Finset.le_max' S _ hp_mem)
  · rcases Finset.mem_insert.mp hc_mem with heq | himg
    · exact Or.inl heq
    · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp himg
      exact Or.inr ⟨p, (Finset.mem_filter.mp hp).1, hpc.symm⟩

/-- Lift a map `g : ℚ → ℚ` to `AddWord ℚ` when `g` is monotone on the word's letters. -/
def mapWord (g : ℚ → ℚ) (w : W) (hg : ∀ x ∈ w.val, ∀ y ∈ w.val, x ≤ y → g x ≤ g y) : W :=
  ⟨w.val.map g, by
    rw [List.pairwise_map]
    refine w.pairwise.imp_of_mem ?_
    intro x y hx hy hxy
    exact hg y hy x hx hxy⟩

/-- Finite set of all `AddWord ℚ` over `I` of length `≤ L`. -/
def wordsBounded (I : Finset ℚ) : ℕ → Finset W
  | 0 => {AddWord.zero}
  | L + 1 =>
    let prev := wordsBounded I L
    prev ∪ (I.biUnion fun a => prev.biUnion fun w =>
      if h : (a :: w.val).Pairwise (· ≥ ·) then {⟨a :: w.val, h⟩} else ∅)

theorem mem_wordsBounded_iff {I : Finset ℚ} {L : ℕ} {w : W} :
    w ∈ wordsBounded I L ↔ InDom I w ∧ w.val.length ≤ L := by
  induction L generalizing w with
  | zero =>
    simp only [wordsBounded, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨inDom_zero I, rfl⟩
    · rintro ⟨_, h⟩; exact AddWord.ext h
  | succ L ih =>
    simp only [wordsBounded, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨a, ha, w', hw', hmem⟩)
      · obtain ⟨hd, hl⟩ := ih.mp h
        exact ⟨hd, Nat.le_succ_of_le hl⟩
      · split at hmem
        · rename_i hp
          rw [Finset.mem_singleton] at hmem
          subst hmem
          obtain ⟨hd, hl⟩ := ih.mp hw'
          refine ⟨?_, Nat.succ_le_succ hl⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha
          · exact hd x hx'
        · simp at hmem
    · rintro ⟨hd, hl⟩
      rcases Nat.le_succ_iff.mp hl with hle | heq
      · exact Or.inl (ih.mpr ⟨hd, hle⟩)
      · cases hw : w.val with
        | nil =>
          exact Or.inl (ih.mpr ⟨hd, by rw [hw]; exact Nat.zero_le L⟩)
        | cons a t =>
          right
          have hpair : (a :: t).Pairwise (· ≥ ·) := hw ▸ w.pairwise
          let w' : W := ⟨t, (List.pairwise_cons.mp hpair).2⟩
          refine ⟨a, hd a (hw ▸ List.mem_cons_self ..), w', ih.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx; exact hd x (hw ▸ List.mem_cons_of_mem _ hx)
          · change t.length ≤ L
            rw [hw, List.length_cons] at heq; omega
          · rw [dif_pos hpair, Finset.mem_singleton]
            exact AddWord.ext hw

theorem tail_mem_wordsBounded {I : Finset ℚ} {L : ℕ} {a : ℚ} {t : List ℚ}
    {hp : (a :: t).Pairwise (· ≥ ·)} (h : (⟨a :: t, hp⟩ : W) ∈ wordsBounded I L) :
    (⟨t, (List.pairwise_cons.mp hp).2⟩ : W) ∈ wordsBounded I L := by
  obtain ⟨hd, hl⟩ := mem_wordsBounded_iff.mp h
  refine mem_wordsBounded_iff.mpr ⟨fun x hx => hd x (List.mem_cons_of_mem _ hx), ?_⟩
  exact Nat.le_trans (Nat.le_succ _) hl

/-! #### Rational insertion strictly between `I.filter (· < a)` and `a` -/

/-- Lower sentinel strictly below `a` and `≥` every `x ∈ I` with `x < a`. -/
def belowSentinel (I : Finset ℚ) (a : ℚ) : ℚ :=
  if h : (I.filter (· < a)).Nonempty then (I.filter (· < a)).max' h else a - 1

theorem belowSentinel_lt (I : Finset ℚ) (a : ℚ) : belowSentinel I a < a := by
  unfold belowSentinel
  split
  · rename_i h
    exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · linarith

theorem le_belowSentinel {I : Finset ℚ} {a x : ℚ} (hx : x ∈ I) (hxa : x < a) :
    x ≤ belowSentinel I a := by
  unfold belowSentinel
  have hne : (I.filter (· < a)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
  rw [dif_pos hne]
  exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxa⟩)

/-- Insert a finite set `J` of rationals strictly between `belowSentinel I a` and `a`. -/
def gIdx (I : Finset ℚ) (a : ℚ) (J : Finset ℚ) (x : ℚ) : ℚ :=
  if hx : x ∈ J then
    let lo := belowSentinel I a
    let r : ℕ := ((J.orderIsoOfFin rfl).symm ⟨x, hx⟩).val
    lo + (a - lo) * (((r + 1 : ℕ) : ℚ) / ((J.card + 1 : ℕ) : ℚ))
  else x

theorem gIdx_lt_a {I : Finset ℚ} {a : ℚ} {J : Finset ℚ} {j : ℚ} (hj : j ∈ J) :
    gIdx I a J j < a := by
  simp only [gIdx, dif_pos hj]
  set lo := belowSentinel I a
  have hlo : lo < a := belowSentinel_lt I a
  set r := ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩).val
  have hr : r < J.card := ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩).isLt
  have hpos : (0 : ℚ) < ((J.card + 1 : ℕ) : ℚ) := by positivity
  have hfrac : (((r + 1 : ℕ) : ℚ) / ((J.card + 1 : ℕ) : ℚ)) < 1 := by
    rw [div_lt_one hpos]
    exact_mod_cast Nat.succ_lt_succ hr
  nlinarith

theorem belowSentinel_lt_gIdx {I : Finset ℚ} {a : ℚ} {J : Finset ℚ} {j : ℚ} (hj : j ∈ J) :
    belowSentinel I a < gIdx I a J j := by
  simp only [gIdx, dif_pos hj]
  set lo := belowSentinel I a
  have hlo : lo < a := belowSentinel_lt I a
  have hpos1 : (0 : ℚ) < (((((J.orderIsoOfFin rfl).symm ⟨j, hj⟩).val + 1 : ℕ) : ℚ)) := by positivity
  have hpos2 : (0 : ℚ) < ((J.card + 1 : ℕ) : ℚ) := by positivity
  have hfrac : (0 : ℚ) < (((((J.orderIsoOfFin rfl).symm ⟨j, hj⟩).val + 1 : ℕ) : ℚ) /
      ((J.card + 1 : ℕ) : ℚ)) := div_pos hpos1 hpos2
  nlinarith

theorem gIdx_not_mem {I : Finset ℚ} {a : ℚ} {J : Finset ℚ} {j : ℚ} (hj : j ∈ J) :
    gIdx I a J j ∉ I := by
  intro hmem
  have hlt := gIdx_lt_a (I := I) (a := a) hj
  have hle := le_belowSentinel hmem hlt
  exact (belowSentinel_lt_gIdx (I := I) (a := a) hj).not_ge hle

theorem gIdx_of_not_mem {I : Finset ℚ} {a : ℚ} {J : Finset ℚ} {x : ℚ} (hx : x ∉ J) :
    gIdx I a J x = x := dif_neg hx

theorem gIdx_strictMono_on {I : Finset ℚ} {a : ℚ} {J : Finset ℚ}
    (hJ : ∀ j ∈ J, a ≤ j) {x y : ℚ}
    (hx : (x ∈ I ∧ x < a) ∨ x ∈ J) (hy : (y ∈ I ∧ y < a) ∨ y ∈ J) (hxy : x < y) :
    gIdx I a J x < gIdx I a J y := by
  rcases hx with ⟨hxI, hxa⟩ | hxJ
  · have hx_not : x ∉ J := fun h => hxa.not_ge (hJ x h)
    rw [gIdx_of_not_mem hx_not]
    rcases hy with ⟨_, hya⟩ | hyJ
    · have hy_not : y ∉ J := fun h => hya.not_ge (hJ y h)
      rw [gIdx_of_not_mem hy_not]; exact hxy
    · exact lt_of_le_of_lt (le_belowSentinel hxI hxa) (belowSentinel_lt_gIdx hyJ)
  · rcases hy with ⟨_, hya⟩ | hyJ
    · exact False.elim ((hxy.trans hya).not_ge (hJ x hxJ))
    · simp only [gIdx, dif_pos hxJ, dif_pos hyJ]
      set lo := belowSentinel I a
      have hlo : lo < a := belowSentinel_lt I a
      have hlt_fin : ((J.orderIsoOfFin rfl).symm ⟨x, hxJ⟩).val <
          ((J.orderIsoOfFin rfl).symm ⟨y, hyJ⟩).val := by
        have : (⟨x, hxJ⟩ : J) < ⟨y, hyJ⟩ := hxy
        exact ((J.orderIsoOfFin rfl).symm.strictMono this)
      have hpos : (0 : ℚ) < ((J.card + 1 : ℕ) : ℚ) := by positivity
      have hfrac : (((((J.orderIsoOfFin rfl).symm ⟨x, hxJ⟩).val + 1 : ℕ) : ℚ) /
            ((J.card + 1 : ℕ) : ℚ)) <
          (((((J.orderIsoOfFin rfl).symm ⟨y, hyJ⟩).val + 1 : ℕ) : ℚ) /
            ((J.card + 1 : ℕ) : ℚ)) := by
        rw [div_lt_div_iff_of_pos_right hpos]
        exact_mod_cast Nat.succ_lt_succ hlt_fin
      nlinarith

/-- Key descending-word lemma: if `w ∈ AddWord I` and `w ≥ singleton (gIdx I a J j)`, then
`w ≥ singleton a`. -/
theorem singleton_le_of_gIdx_le {I : Finset ℚ} {a : ℚ} {J : Finset ℚ} {j : ℚ} (hj : j ∈ J)
    {w : W} (hw : InDom I w) (hle : AddWord.singleton (gIdx I a J j) ≤ w) :
    AddWord.singleton a ≤ w := by
  obtain ⟨c, l, hval, hc⟩ := AddWord.head_ge_of_singleton_le hle
  have hcI : c ∈ I := hw c (hval ▸ List.mem_cons_self ..)
  have hca : a ≤ c := by
    by_contra hlt
    push Not at hlt
    have h1 := le_belowSentinel hcI hlt
    have h2 := belowSentinel_lt_gIdx (I := I) (a := a) hj
    exact (lt_of_le_of_lt h1 h2).not_ge hc
  exact AddWord.singleton_le_of_head_ge hval hca

/-! #### Single reflection step `reflectStep` (Carlson 2001, Lemma 5.3) -/

/-- Active reflection targets: indecomposables `j ∈ I` with `a ≤ j` and `[j] < c`. -/
def reflectJ (I : Finset ℚ) (a : ℚ) (c : W) : Finset ℚ :=
  I.filter (fun j => a ≤ j ∧ AddWord.singleton j < c)

theorem reflectJ_sub {I : Finset ℚ} {a : ℚ} {c : W} : reflectJ I a c ⊆ I :=
  Finset.filter_subset _ _

theorem reflectJ_ge {I : Finset ℚ} {a : ℚ} {c : W} {j : ℚ} (hj : j ∈ reflectJ I a c) :
    a ≤ j := (Finset.mem_filter.mp hj).2.1

theorem reflectJ_singleton_lt {I : Finset ℚ} {a : ℚ} {c : W} {j : ℚ} (hj : j ∈ reflectJ I a c) :
    AddWord.singleton j < c := (Finset.mem_filter.mp hj).2.2

/-- Map a word `w` with `InDom I w` and `w < c` via `gIdx I a (reflectJ I a c)`. -/
def reflectWord (I : Finset ℚ) (a : ℚ) (c : W) (w : W) : W :=
  if h : InDom I w ∧ w < c then
    mapWord (gIdx I a (reflectJ I a c)) w (by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hxI : x ∈ I := h.1 x hx
        have hyI : y ∈ I := h.1 y hy
        have hxc : AddWord.singleton x < c := lt_of_le_of_lt (AddWord.singleton_le_of_mem hx) h.2
        have hyc : AddWord.singleton y < c := lt_of_le_of_lt (AddWord.singleton_le_of_mem hy) h.2
        have hx' : (x ∈ I ∧ x < a) ∨ x ∈ reflectJ I a c := by
          rcases lt_or_ge x a with hxa | hax
          · exact Or.inl ⟨hxI, hxa⟩
          · exact Or.inr (Finset.mem_filter.mpr ⟨hxI, hax, hxc⟩)
        have hy' : (y ∈ I ∧ y < a) ∨ y ∈ reflectJ I a c := by
          rcases lt_or_ge y a with hya | hay
          · exact Or.inl ⟨hyI, hya⟩
          · exact Or.inr (Finset.mem_filter.mpr ⟨hyI, hay, hyc⟩)
        exact (gIdx_strictMono_on (fun j hj => reflectJ_ge hj) hx' hy' hlt).le)
  else AddWord.zero

theorem reflectWord_val {I : Finset ℚ} {a : ℚ} {c : W} {w : W}
    (hw : InDom I w) (hwc : w < c) :
    (reflectWord I a c w).val = w.val.map (gIdx I a (reflectJ I a c)) := by
  simp [reflectWord, dif_pos (And.intro hw hwc), mapWord]

theorem reflectWord_inDom {I : Finset ℚ} {a : ℚ} {c : W} {w : W}
    (hw : InDom I w) (hwc : w < c) :
    InDom (I ∪ (reflectJ I a c).image (gIdx I a (reflectJ I a c))) (reflectWord I a c w) := by
  intro y hy
  rw [reflectWord_val hw hwc, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxI : x ∈ I := hw x hx
  by_cases hxa : x < a
  · have hnot : x ∉ reflectJ I a c := fun h => hxa.not_ge (reflectJ_ge h)
    rw [gIdx_of_not_mem hnot]
    exact Finset.mem_union_left _ hxI
  · push Not at hxa
    have hxJ : x ∈ reflectJ I a c := Finset.mem_filter.mpr
      ⟨hxI, hxa, lt_of_le_of_lt (AddWord.singleton_le_of_mem hx) hwc⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxJ)

theorem reflectWord_lt_singleton {I : Finset ℚ} {a : ℚ} {c : W} {w : W}
    (hw : InDom I w) (hwc : w < c) :
    reflectWord I a c w < AddWord.singleton a := by
  rw [AddWord.lt_singleton_iff]
  intro y hy
  rw [reflectWord_val hw hwc, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  by_cases hxa : x < a
  · have hnot : x ∉ reflectJ I a c := fun h => hxa.not_ge (reflectJ_ge h)
    rw [gIdx_of_not_mem hnot]; exact hxa
  · push Not at hxa
    have hxJ : x ∈ reflectJ I a c := Finset.mem_filter.mpr
      ⟨hw x hx, hxa, lt_of_le_of_lt (AddWord.singleton_le_of_mem hx) hwc⟩
    exact gIdx_lt_a hxJ

theorem reflectWord_strictMono {I : Finset ℚ} {a : ℚ} {c : W} {u v : W}
    (hu : InDom I u) (huc : u < c) (hv : InDom I v) (hvc : v < c) (huv : u < v) :
    reflectWord I a c u < reflectWord I a c v := by
  change List.Lex (· < ·) (reflectWord I a c u).val (reflectWord I a c v).val
  rw [reflectWord_val hu huc, reflectWord_val hv hvc]
  have hg : ∀ x ∈ u.val, ∀ y ∈ v.val, x < y →
      gIdx I a (reflectJ I a c) x < gIdx I a (reflectJ I a c) y := by
    intro x hx y hy hxy
    have hxI := hu x hx; have hyI := hv y hy
    have hxc := lt_of_le_of_lt (AddWord.singleton_le_of_mem hx) huc
    have hyc := lt_of_le_of_lt (AddWord.singleton_le_of_mem hy) hvc
    have hx' : (x ∈ I ∧ x < a) ∨ x ∈ reflectJ I a c := by
      rcases lt_or_ge x a with h | h
      · exact Or.inl ⟨hxI, h⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨hxI, h, hxc⟩)
    have hy' : (y ∈ I ∧ y < a) ∨ y ∈ reflectJ I a c := by
      rcases lt_or_ge y a with h | h
      · exact Or.inl ⟨hyI, h⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨hyI, h, hyc⟩)
    exact gIdx_strictMono_on (fun j hj => reflectJ_ge hj) hx' hy' hxy
  have haux : ∀ (l₁ l₂ : List ℚ),
      (∀ x ∈ l₁, ∀ y ∈ l₂, x < y → gIdx I a (reflectJ I a c) x < gIdx I a (reflectJ I a c) y) →
      List.Lex (· < ·) l₁ l₂ →
      List.Lex (· < ·) (l₁.map (gIdx I a (reflectJ I a c))) (l₂.map (gIdx I a (reflectJ I a c))) := by
    intro l₁ l₂ hmono hlex
    induction hlex with
    | nil => exact List.Lex.nil
    | rel hxy =>
      exact List.Lex.rel (hmono _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) hxy)
    | cons _ ih =>
      exact List.Lex.cons (ih (fun x hx y hy =>
        hmono x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))
  exact haux u.val v.val hg huv

theorem reflectWord_singleton {I : Finset ℚ} {a : ℚ} {c : W} {x : ℚ}
    (hx : x ∈ I) (hxc : AddWord.singleton x < c) :
    reflectWord I a c (AddWord.singleton x) = AddWord.singleton (gIdx I a (reflectJ I a c) x) := by
  apply AddWord.ext
  rw [reflectWord_val (inDom_singleton hx) hxc]
  rfl

theorem reflectWord_fix_of_lt {I : Finset ℚ} {a : ℚ} {c : W} {w : W}
    (hw : InDom I w) (hwc : w < c) (hwa : w < AddWord.singleton a) :
    reflectWord I a c w = w := by
  apply AddWord.ext
  rw [reflectWord_val hw hwc]
  have hlt : ∀ x ∈ w.val, gIdx I a (reflectJ I a c) x = x := fun x hx =>
    gIdx_of_not_mem (fun h => ((AddWord.lt_singleton_iff.mp hwa) x hx).not_ge (reflectJ_ge h))
  generalize w.val = l at hlt ⊢
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, hlt x (List.mem_cons_self ..),
      ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy))]

theorem reflectWord_add {I : Finset ℚ} {a : ℚ} {c : W} {u v : W}
    (hu : InDom I u) (huc : u < c) (hv : InDom I v) (hvc : v < c)
    (huvc : AddWord.add u v < c) :
    reflectWord I a c (AddWord.add u v) =
      AddWord.add (reflectWord I a c u) (reflectWord I a c v) := by
  have huv_dom : InDom I (AddWord.add u v) := inDom_add hu hv
  apply AddWord.ext
  rw [reflectWord_val huv_dom huvc]
  cases hv_val : v.val with
  | nil =>
    have hv0 : v = AddWord.zero := AddWord.ext hv_val
    subst hv0
    have h0 : reflectWord I a c AddWord.zero = AddWord.zero := by
      apply AddWord.ext; rw [reflectWord_val (inDom_zero I) hvc]; rfl
    have hadd0 : ∀ z : W, AddWord.add z AddWord.zero = z := by
      intro z; apply AddWord.ext; simp [AddWord.add, AddWord.zero]
    rw [h0, hadd0, hadd0, reflectWord_val hu huc]
  | cons b t =>
    have hrv_val : (reflectWord I a c v).val =
        gIdx I a (reflectJ I a c) b :: t.map (gIdx I a (reflectJ I a c)) := by
      rw [reflectWord_val hv hvc, hv_val, List.map_cons]
    have hru_val : (reflectWord I a c u).val = u.val.map (gIdx I a (reflectJ I a c)) :=
      reflectWord_val hu huc
    have h_lhs : (AddWord.add u v).val =
        u.val.takeWhile (fun x => decide (b ≤ x)) ++ (b :: t) := by
      unfold AddWord.add
      split
      · rename_i hnil; rw [hv_val] at hnil; cases hnil
      · rename_i b₁ t₁ hcons
        rw [hv_val] at hcons
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        dsimp only; rw [hv_val]
    have h_rhs : (AddWord.add (reflectWord I a c u) (reflectWord I a c v)).val =
        (reflectWord I a c u).val.takeWhile
          (fun x => decide (gIdx I a (reflectJ I a c) b ≤ x)) ++
          (gIdx I a (reflectJ I a c) b :: t.map (gIdx I a (reflectJ I a c))) := by
      unfold AddWord.add
      split
      · rename_i hnil; rw [hrv_val] at hnil; cases hnil
      · rename_i b₁ t₁ hcons
        rw [hrv_val] at hcons
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        dsimp only; rw [hrv_val]
    rw [h_lhs, h_rhs, List.map_append, List.map_cons, hru_val]
    congr 1
    have hpred : ∀ x ∈ u.val,
        decide (b ≤ x) = decide (gIdx I a (reflectJ I a c) b ≤ gIdx I a (reflectJ I a c) x) := by
      intro x hx
      have hxI := hu x hx
      have hbI := hv b (hv_val ▸ List.mem_cons_self ..)
      have hxc := lt_of_le_of_lt (AddWord.singleton_le_of_mem hx) huc
      have hbc := lt_of_le_of_lt
        (AddWord.singleton_le_of_mem (hv_val ▸ List.mem_cons_self ..)) hvc
      have hx' : (x ∈ I ∧ x < a) ∨ x ∈ reflectJ I a c := by
        rcases lt_or_ge x a with h | h
        · exact Or.inl ⟨hxI, h⟩
        · exact Or.inr (Finset.mem_filter.mpr ⟨hxI, h, hxc⟩)
      have hb' : (b ∈ I ∧ b < a) ∨ b ∈ reflectJ I a c := by
        rcases lt_or_ge b a with h | h
        · exact Or.inl ⟨hbI, h⟩
        · exact Or.inr (Finset.mem_filter.mpr ⟨hbI, h, hbc⟩)
      simp only [decide_eq_decide]
      constructor
      · intro hbx
        rcases eq_or_lt_of_le hbx with rfl | hlt
        · exact le_rfl
        · exact (gIdx_strictMono_on (fun j hj => reflectJ_ge hj) hb' hx' hlt).le
      · intro hgbx
        by_contra hlt; push Not at hlt
        exact hgbx.not_gt (gIdx_strictMono_on (fun j hj => reflectJ_ge hj) hx' hb' hlt)
    have htw : ∀ (l : List ℚ),
        (∀ x ∈ l, decide (b ≤ x) =
          decide (gIdx I a (reflectJ I a c) b ≤ gIdx I a (reflectJ I a c) x)) →
        (l.takeWhile (fun x => decide (b ≤ x))).map (gIdx I a (reflectJ I a c)) =
        (l.map (gIdx I a (reflectJ I a c))).takeWhile
          (fun x => decide (gIdx I a (reflectJ I a c) b ≤ x)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x r ihr =>
        simp only [List.takeWhile_cons, List.map_cons]
        rw [hl x (List.mem_cons_self ..)]
        split
        · simp [ihr (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        · simp
    exact htw u.val hpred

/-- One reflection step on `(I, E)` with bound `m`, target `(a, c)`, and word length `L`. -/
noncomputable def reflectStep (I : Finset ℚ) (E : Finset (ℚ × W)) (m : W)
    (a : ℚ) (c : W) (L : ℕ) : Finset ℚ × Finset (ℚ × W) :=
  if _h : a ∈ I ∧ InDom I c ∧ c ≤ m ∧ Rel E (AddWord.singleton a) c then
    let J := reflectJ I a c
    let g := gIdx I a J
    let I' := I ∪ J.image g
    let E_new := J.biUnion fun j =>
      ((wordsBounded I L).filter (fun w =>
        AddWord.singleton j < w ∧ w < c ∧ Rel E (AddWord.singleton j) w)).image
        (fun w => (g j, reflectWord I a c w))
    (I', E ∪ E_new)
  else (I, E)

theorem reflectStep_sub {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W} {a : ℚ} {c : W} {L : ℕ} :
    I ⊆ (reflectStep I E m a c L).1 ∧ E ⊆ (reflectStep I E m a c L).2 := by
  unfold reflectStep
  split
  · exact ⟨Finset.subset_union_left, Finset.subset_union_left⟩
  · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem reflectStep_valid {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I E m) (a : ℚ) (c : W) (L : ℕ) :
    ValidPat (reflectStep I E m a c L).1 (reflectStep I E m a c L).2 m := by
  unfold reflectStep
  split
  · rename_i hact
    obtain ⟨haI, _hcI, hcm, hrel_ac⟩ := hact
    refine ⟨inDom_mono Finset.subset_union_left hV.1, ?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hpE | hpNew
    · obtain ⟨h1, h2, h3, h4⟩ := hV.2 p hpE
      exact ⟨Finset.mem_union_left _ h1, inDom_mono Finset.subset_union_left h2, h3, h4⟩
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hpNew
      obtain ⟨j, hjJ, w, ⟨hwB, hjw, hwc, _⟩, rfl⟩ := hpNew
      obtain ⟨hwI, _⟩ := mem_wordsBounded_iff.mp hwB
      have ha_le_m : AddWord.singleton a ≤ m := (rel_le hrel_ac).trans hcm
      have hlt_sing : AddWord.singleton (gIdx I a (reflectJ I a c) j) < reflectWord I a c w := by
        rw [← reflectWord_singleton (reflectJ_sub hjJ) (reflectJ_singleton_lt hjJ)]
        exact reflectWord_strictMono (inDom_singleton (reflectJ_sub hjJ))
          (reflectJ_singleton_lt hjJ) hwI hwc hjw
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjJ),
        reflectWord_inDom hwI hwc, hlt_sing, (reflectWord_lt_singleton hwI hwc).le.trans ha_le_m⟩
  · exact hV

/-- Exactness of `reflectStep`: no new `Rel` edges are created from any `u ∈ AddWord I`. -/
theorem reflectStep_exact {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I E m) (a : ℚ) (c : W) (L : ℕ)
    {u v : W} (hu : InDom I u) (hrel : Rel (reflectStep I E m a c L).2 u v) :
    Rel E u v := by
  unfold reflectStep at hrel
  split at hrel
  · induction hrel with
    | refl => exact rel_refl E u
    | @tail b d hab hbd ih =>
      obtain ⟨p, hp, rfl, h1, h2⟩ := hbd
      rcases Finset.mem_union.mp hp with hpE | hpNew
      · exact Relation.ReflTransGen.tail ih ⟨p, hpE, rfl, h1, h2⟩
      · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hpNew
        obtain ⟨j, hjJ, w, ⟨hwB, _, hwc, _⟩, hp_eq⟩ := hpNew
        obtain ⟨hwI, _⟩ := mem_wordsBounded_iff.mp hwB
        have hp1 : p.1 = gIdx I a (reflectJ I a c) j := by rw [← hp_eq]
        have hp2 : p.2 = reflectWord I a c w := by rw [← hp_eq]
        rw [hp1] at ih h1
        rw [hp2] at h2
        cases ih with
        | refl =>
          exact False.elim (gIdx_not_mem (I := I) (a := a) hjJ (hu _ (List.mem_cons_self ..)))
        | tail h_prev h_last =>
          obtain ⟨q, hqE, rfl, hq1, hq2⟩ := h_last
          have hq_dom : InDom I q.2 := (hV.2 q hqE).2.1
          have ha_le_q2 : AddWord.singleton a ≤ q.2 :=
            singleton_le_of_gIdx_le hjJ hq_dom hq2
          have hd_lt_a : d < AddWord.singleton a :=
            lt_of_le_of_lt h2 (reflectWord_lt_singleton hwI hwc)
          exact Relation.ReflTransGen.tail h_prev
            ⟨q, hqE, rfl, hq1.trans h1, hd_lt_a.le.trans ha_le_q2⟩
  · exact hrel

/-- Carlson (2001), Lemma 5.3: every covering of `(I, E, m)` into a `SoundAddHierarchy B`
extends to a covering of `reflectStep I E m a c L` agreeing on `I`. -/
theorem patCover_reflectStep {B : SoundAddHierarchy} {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I E m) {h : ℚ → O} (hC : PatCover B I E m h)
    (a : ℚ) (c : W) (L : ℕ) :
    ∃ h' : ℚ → O,
      PatCover B (reflectStep I E m a c L).1 (reflectStep I E m a c L).2 m h' ∧
      ∀ x ∈ I, h' x = h x := by
  unfold reflectStep
  split
  · rename_i hact
    obtain ⟨haI, hcI, hcm, hrel_ac⟩ := hact
    set J := reflectJ I a c
    set g := gIdx I a J
    by_cases hJ_empty : J = ∅
    · refine ⟨h, ?_, fun _ _ => rfl⟩
      simp [hJ_empty, hC]
    · have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ_empty
      obtain ⟨j₀, hj₀⟩ := hJ_ne
      have ha_lt_c : AddWord.singleton a < c :=
        lt_of_le_of_lt (AddWord.singleton_le_singleton.mpr (reflectJ_ge hj₀))
          (reflectJ_singleton_lt hj₀)
      have ha_lt_eval_c : h a < AddWord.evalWord h c := by
        rw [← AddWord.evalWord_singleton h a]
        exact AddWord.evalWord_strictMono hC.1 (inDom_singleton haI) hcI ha_lt_c
      have hr_ac : B.r₁ (h a) (AddWord.evalWord h c) := by
        have := patCover_rel hV hC (inDom_singleton haI) hcI hcm hrel_ac
        rwa [AddWord.evalWord_singleton] at this
      have ha_dom : h a ∈ B.dom := by
        rw [← AddWord.evalWord_singleton h a]
        exact patCover_eval_mem hV hC (inDom_singleton haI) (ha_lt_c.le.trans hcm)
      have hc_dom : AddWord.evalWord h c ∈ B.dom := patCover_eval_mem hV hC hcI hcm
      have ha_princ : Ordinal.IsPrincipal (· + ·) (h a) :=
        B.r₁_principal ha_dom hc_dom ha_lt_eval_c hr_ac
      set L' := max L 1
      let W_lt : Finset W := (wordsBounded I L').filter (fun w => w < c)
      let F : Finset O := W_lt.image (AddWord.evalWord h)
      have hF_lt : ∀ y ∈ F, y < AddWord.evalWord h c := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hwB, hwc⟩ := Finset.mem_filter.mp hw
        exact AddWord.evalWord_strictMono hC.1 (mem_wordsBounded_iff.mp hwB).1 hcI hwc
      obtain ⟨f, hfa, hfix, hord, hr1, hadd⟩ := B.r₁_reflect ha_dom hc_dom hr_ac F hF_lt
      have hord_lt : ∀ x ∈ F, ∀ y ∈ F, x < y ↔ f x < f y := by
        intro x hx y hy
        exact lt_iff_lt_of_le_iff_le (hord y hy x hx)
      have h0_mem : AddWord.zero ∈ W_lt := by
        refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨inDom_zero I, Nat.zero_le _⟩, ?_⟩
        exact lt_of_le_of_lt (AddWord.zero_le _) ha_lt_c
      have h0_F : (0 : O) ∈ F := by
        rw [← AddWord.evalWord_zero h]; exact Finset.mem_image_of_mem _ h0_mem
      have hf0 : f 0 = 0 := hfix 0 h0_F (hC.1.1 a haI)
      have hsing_F : ∀ x ∈ I, AddWord.singleton x < c → h x ∈ F := by
        intro x hxI hxc
        rw [← AddWord.evalWord_singleton h x]
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, hxc⟩)
        exact mem_wordsBounded_iff.mpr ⟨inDom_singleton hxI, Nat.le_max_right L 1⟩
      -- Define h' using `Classical.choose` on the injective map `g` on `J`
      let h' : ℚ → O := fun x =>
        if hx : ∃ j ∈ J, g j = x then f (h (Classical.choose hx)) else h x
      have hg_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, g j₁ = g j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact False.elim ((gIdx_strictMono_on (fun j hj => reflectJ_ge hj)
            (Or.inr hj₁) (Or.inr hj₂) hlt).ne heq)
        · rfl
        · exact False.elim ((gIdx_strictMono_on (fun j hj => reflectJ_ge hj)
            (Or.inr hj₂) (Or.inr hj₁) hgt).ne heq.symm)
      have hh'_eq : ∀ x ∈ I, h' x = h x := by
        intro x hxI
        simp only [h']
        rw [dif_neg]
        rintro ⟨j, hjJ, rfl⟩
        exact gIdx_not_mem (I := I) (a := a) hjJ hxI
      have hh'_new : ∀ j ∈ J, h' (g j) = f (h j) := by
        intro j hjJ
        have hex : ∃ j' ∈ J, g j' = g j := ⟨j, hjJ, rfl⟩
        simp only [h', dif_pos hex]
        obtain ⟨hj'J, hgeq⟩ := Classical.choose_spec hex
        rw [hg_inj _ hj'J j hjJ hgeq]
      have hlog_h' : AddWord.IsLogStrictOn h' ((I ∪ J.image g : Finset ℚ) : Set ℚ) := by
        constructor
        · intro x hx
          simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
            Finset.mem_coe] at hx
          rcases hx with hxI | ⟨j, hjJ, rfl⟩
          · rw [hh'_eq x hxI]; exact hC.1.1 x hxI
          · rw [hh'_new j hjJ, ← hf0]
            exact (hord_lt 0 h0_F (h j) (hsing_F j (reflectJ_sub hjJ) (reflectJ_singleton_lt hjJ))).mp
              (hC.1.1 j (reflectJ_sub hjJ))
        · intro x hx y hy hxy
          simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
            Finset.mem_coe] at hx hy
          rcases hx with hxI | ⟨j₁, hj₁, rfl⟩
          · rcases hy with hyI | ⟨j₂, hj₂, rfl⟩
            · rw [hh'_eq x hxI, hh'_eq y hyI]; exact hC.1.2 x hxI y hyI hxy
            · rw [hh'_eq x hxI, hh'_new j₂ hj₂]
              have hxa : x < a := hxy.trans (gIdx_lt_a hj₂)
              have hxj₂ : x < j₂ := lt_of_lt_of_le hxa (reflectJ_ge hj₂)
              have hxc : AddWord.singleton x < c :=
                (AddWord.singleton_lt_singleton.mpr hxa).trans ha_lt_c
              have hxF : h x ∈ F := hsing_F x hxI hxc
              have hjF : h j₂ ∈ F := hsing_F j₂ (reflectJ_sub hj₂) (reflectJ_singleton_lt hj₂)
              have hfx : f (h x) = h x := by
                refine hfix (h x) hxF ?_
                have := AddWord.evalWord_strictMono hC.1 (inDom_singleton hxI)
                  (inDom_singleton haI) (AddWord.singleton_lt_singleton.mpr hxa)
                rwa [AddWord.evalWord_singleton, AddWord.evalWord_singleton] at this
              have hsum : h x + h j₂ = h j₂ :=
                add_eq_right_of_log_lt (hC.1.1 j₂ (reflectJ_sub hj₂)).ne'
                  (hC.1.2 x hxI j₂ (reflectJ_sub hj₂) hxj₂)
              have hfsum : f (h x) + f (h j₂) = f (h j₂) :=
                (hadd (h x) hxF (h j₂) hjF (h j₂) hjF).mp hsum
              rw [hfx] at hfsum
              exact log_lt_of_add_eq_right (hC.1.1 x hxI) hfsum
          · rcases hy with hyI | ⟨j₂, hj₂, rfl⟩
            · rw [hh'_new j₁ hj₁, hh'_eq y hyI]
              have hay : a ≤ y := by
                by_contra hya; push Not at hya
                exact (belowSentinel_lt_gIdx (I := I) (a := a) hj₁).not_ge
                  (hxy.le.trans (le_belowSentinel hyI hya))
              have hjF : h j₁ ∈ F := hsing_F j₁ (reflectJ_sub hj₁) (reflectJ_singleton_lt hj₁)
              have hfj_pos : 0 < f (h j₁) := by
                rw [← hf0]; exact (hord_lt 0 h0_F (h j₁) hjF).mp (hC.1.1 j₁ (reflectJ_sub hj₁))
              have hfj_lt_ha : f (h j₁) < h a := hfa (h j₁) hjF
              have hlt1 : Ordinal.log Ordinal.omega0 (f (h j₁)) <
                  Ordinal.log Ordinal.omega0 (h a) :=
                log_lt_of_lt_principal hfj_pos ha_princ hfj_lt_ha
              have hle2 : Ordinal.log Ordinal.omega0 (h a) ≤ Ordinal.log Ordinal.omega0 (h y) := by
                rcases eq_or_lt_of_le hay with rfl | hlt
                · exact le_rfl
                · exact (hC.1.2 a haI y hyI hlt).le
              exact lt_of_lt_of_le hlt1 hle2
            · rw [hh'_new j₁ hj₁, hh'_new j₂ hj₂]
              have hj₁₂ : j₁ < j₂ := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with rfl | hgt
                · exact hxy.ne rfl
                · exact hxy.not_gt (gIdx_strictMono_on (fun j hj => reflectJ_ge hj)
                    (Or.inr hj₂) (Or.inr hj₁) hgt)
              have hj₁F : h j₁ ∈ F := hsing_F j₁ (reflectJ_sub hj₁) (reflectJ_singleton_lt hj₁)
              have hj₂F : h j₂ ∈ F := hsing_F j₂ (reflectJ_sub hj₂) (reflectJ_singleton_lt hj₂)
              have hsum : h j₁ + h j₂ = h j₂ :=
                add_eq_right_of_log_lt (hC.1.1 j₂ (reflectJ_sub hj₂)).ne'
                  (hC.1.2 j₁ (reflectJ_sub hj₁) j₂ (reflectJ_sub hj₂) hj₁₂)
              have hfsum : f (h j₁) + f (h j₂) = f (h j₂) :=
                (hadd (h j₁) hj₁F (h j₂) hj₂F (h j₂) hj₂F).mp hsum
              have hf1_pos : 0 < f (h j₁) := by
                rw [← hf0]; exact (hord_lt 0 h0_F (h j₁) hj₁F).mp (hC.1.1 j₁ (reflectJ_sub hj₁))
              exact log_lt_of_add_eq_right hf1_pos hfsum
      -- Helper: evalWord h' agrees with evalWord h on InDom I
      have heval_eq : ∀ w : W, InDom I w → AddWord.evalWord h' w = AddWord.evalWord h w := by
        intro w hw
        exact AddWord.evalWord_congr (fun x hx => hh'_eq x (hw x hx))
      -- Helper: evalWord h' (reflectWord I a c w) = f (evalWord h w) for w ∈ W_lt
      have heval_reflect : ∀ w : W, w ∈ W_lt →
          AddWord.evalWord h' (reflectWord I a c w) = f (AddWord.evalWord h w) := by
        intro w
        rcases w with ⟨l, hpair⟩
        induction l with
        | nil =>
          intro _
          have h0_eq : (⟨[], hpair⟩ : W) = AddWord.zero := AddWord.ext rfl
          rw [h0_eq]
          have href0 : reflectWord I a c AddWord.zero = AddWord.zero := by
            apply AddWord.ext
            rw [reflectWord_val (inDom_zero I) (lt_of_le_of_lt (AddWord.zero_le _) ha_lt_c)]
            rfl
          rw [href0, AddWord.evalWord_zero, AddWord.evalWord_zero, hf0]
        | cons x t ih =>
          intro hw
          obtain ⟨hwB, hwc⟩ := Finset.mem_filter.mp hw
          have hwI : InDom I ⟨x :: t, hpair⟩ := (mem_wordsBounded_iff.mp hwB).1
          have htB : (⟨t, (List.pairwise_cons.mp hpair).2⟩ : W) ∈ wordsBounded I L' :=
            tail_mem_wordsBounded hwB
          have htw : (⟨t, (List.pairwise_cons.mp hpair).2⟩ : W) < (⟨x :: t, hpair⟩ : W) := by
            cases t with
            | nil => exact List.Lex.nil
            | cons y t' =>
              have hxy : x ≥ y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
              rcases eq_or_lt_of_le hxy with rfl | hlt
              · have haux2 : ∀ (z : ℚ) (l' : List ℚ), (z :: l').Pairwise (· ≥ ·) →
                    List.Lex (· < ·) l' (z :: l') := by
                  intro z l' hp'
                  induction l' generalizing z with
                  | nil => exact List.Lex.nil
                  | cons u r ihr =>
                    have hzu : z ≥ u := (List.pairwise_cons.mp hp').1 u (List.mem_cons_self ..)
                    rcases eq_or_lt_of_le hzu with rfl | hlt'
                    · exact List.Lex.cons (ihr u (List.pairwise_cons.mp hp').2)
                    · exact List.Lex.rel hlt'
                exact haux2 y (y :: t') hpair
              · exact List.Lex.rel hlt
          have htc : (⟨t, (List.pairwise_cons.mp hpair).2⟩ : W) < c := htw.trans hwc
          have ht_mem : (⟨t, (List.pairwise_cons.mp hpair).2⟩ : W) ∈ W_lt :=
            Finset.mem_filter.mpr ⟨htB, htc⟩
          have iht := ih (List.pairwise_cons.mp hpair).2 ht_mem
          have hxI : x ∈ I := hwI x (List.mem_cons_self ..)
          have hxc : AddWord.singleton x < c :=
            lt_of_le_of_lt (AddWord.singleton_le_of_mem (List.mem_cons_self ..)) hwc
          have hgx_eq : h' (g x) = f (h x) := by
            by_cases hxa : x < a
            · have hnot : x ∉ J := fun h => hxa.not_ge (reflectJ_ge h)
              have hgx_id : g x = x := gIdx_of_not_mem hnot
              rw [hgx_id, hh'_eq x hxI]
              have hx_lt_ha : h x < h a := by
                have := AddWord.evalWord_strictMono hC.1 (inDom_singleton hxI)
                  (inDom_singleton haI) (AddWord.singleton_lt_singleton.mpr hxa)
                rwa [AddWord.evalWord_singleton, AddWord.evalWord_singleton] at this
              exact (hfix (h x) (hsing_F x hxI hxc) hx_lt_ha).symm
            · push Not at hxa
              exact hh'_new x (Finset.mem_filter.mpr ⟨hxI, hxa, hxc⟩)
          have hval_rw : (reflectWord I a c ⟨x :: t, hpair⟩).val =
              g x :: (reflectWord I a c ⟨t, (List.pairwise_cons.mp hpair).2⟩).val := by
            rw [reflectWord_val hwI hwc,
              reflectWord_val (mem_wordsBounded_iff.mp htB).1 htc, List.map_cons]
          have heval_step : AddWord.evalWord h' (reflectWord I a c ⟨x :: t, hpair⟩) =
              h' (g x) + AddWord.evalWord h' (reflectWord I a c ⟨t, (List.pairwise_cons.mp hpair).2⟩) := by
            unfold AddWord.evalWord
            rw [hval_rw]
            rfl
          rw [heval_step, hgx_eq, iht]
          have hxF : h x ∈ F := hsing_F x hxI hxc
          have htF : AddWord.evalWord h ⟨t, (List.pairwise_cons.mp hpair).2⟩ ∈ F :=
            Finset.mem_image_of_mem _ ht_mem
          have hwF : AddWord.evalWord h ⟨x :: t, hpair⟩ ∈ F := Finset.mem_image_of_mem _ hw
          exact (hadd (h x) hxF _ htF _ hwF).mp rfl
      refine ⟨h', ⟨hlog_h', ?_, ?_⟩, hh'_eq⟩
      · rw [heval_eq m hV.1]; exact hC.2.1
      · intro p hp
        rcases Finset.mem_union.mp hp with hpE | hpNew
        · obtain ⟨hp1, hp2, _⟩ := hV.2 p hpE
          rw [hh'_eq p.1 hp1, heval_eq p.2 hp2]
          exact hC.2.2 p hpE
        · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hpNew
          obtain ⟨j, hjJ, w, ⟨hwB, _, hwc, hrel_jw⟩, rfl⟩ := hpNew
          obtain ⟨hwI, hwL⟩ := mem_wordsBounded_iff.mp hwB
          have hw_mem : w ∈ W_lt := Finset.mem_filter.mpr
            ⟨mem_wordsBounded_iff.mpr ⟨hwI, hwL.trans (Nat.le_max_left L 1)⟩, hwc⟩
          rw [hh'_new j hjJ, heval_reflect w hw_mem]
          have hjF : h j ∈ F := hsing_F j (reflectJ_sub hjJ) (reflectJ_singleton_lt hjJ)
          have hwF : AddWord.evalWord h w ∈ F := Finset.mem_image_of_mem _ hw_mem
          have hr_jw : B.r₁ (h j) (AddWord.evalWord h w) := by
            have := patCover_rel hV hC (inDom_singleton (reflectJ_sub hjJ)) hwI (hwc.le.trans hcm) hrel_jw
            rwa [AddWord.evalWord_singleton] at this
          exact (hr1 (h j) hjF (AddWord.evalWord h w) hwF).mp hr_jw
  · exact ⟨h, hC, fun _ _ => rfl⟩

/-! #### Fair reflection sequence and ordinal collapse (Carlson 2001, Lemmas 5.7 & 5.8) -/

instance instCountableW : Countable W :=
  Function.Injective.countable (f := AddWord.val) (fun _ _ h => AddWord.ext h)

instance instNonemptyW : Nonempty W := ⟨AddWord.zero⟩

/-- Surjective enumeration of `ℚ × W × ℕ` where every triple occurs at arbitrarily large indices. -/
noncomputable def fairQuery : ℕ → ℚ × W × ℕ :=
  let enum : ℕ → ℚ × W × ℕ := Classical.choose (exists_surjective_nat (ℚ × W × ℕ))
  fun n => enum (Nat.unpair n).1

theorem fairQuery_infinitely_often (a : ℚ) (c : W) (L N : ℕ) :
    ∃ n ≥ N, fairQuery n = (a, c, L) := by
  have hsurj : Function.Surjective (Classical.choose (exists_surjective_nat (ℚ × W × ℕ))) :=
    Classical.choose_spec (exists_surjective_nat (ℚ × W × ℕ))
  obtain ⟨k, hk⟩ := hsurj (a, c, L)
  refine ⟨Nat.pair k N, Nat.right_le_pair k N, ?_⟩
  simp only [fairQuery, Nat.unpair_pair, hk]

/-- Stage `n` of the fair reflection sequence starting from `(I₀, E₀, m)`. -/
noncomputable def fairStage (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) :
    ℕ → Finset ℚ × Finset (ℚ × W)
  | 0 => (I₀, E₀)
  | n + 1 =>
    let st := fairStage I₀ E₀ m n
    let q := fairQuery n
    reflectStep st.1 st.2 m q.1 q.2.1 q.2.2

noncomputable def fairI (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) (n : ℕ) : Finset ℚ :=
  (fairStage I₀ E₀ m n).1

noncomputable def fairE (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) (n : ℕ) : Finset (ℚ × W) :=
  (fairStage I₀ E₀ m n).2

theorem fairStage_mono {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W} {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) :
    fairI I₀ E₀ m n₁ ⊆ fairI I₀ E₀ m n₂ ∧ fairE I₀ E₀ m n₁ ⊆ fairE I₀ E₀ m n₂ := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @step k _ ih =>
    exact ⟨ih.1.trans reflectStep_sub.1, ih.2.trans reflectStep_sub.2⟩

theorem fairStage_valid {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) (n : ℕ) :
    ValidPat (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m := by
  induction n with
  | zero => exact hV
  | succ k ih => exact reflectStep_valid ih _ _ _

theorem fairStage_exact {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {u v : W}
    (hu : InDom (fairI I₀ E₀ m n₁) u) (hrel : Rel (fairE I₀ E₀ m n₂) u v) :
    Rel (fairE I₀ E₀ m n₁) u v := by
  induction h with
  | refl => exact hrel
  | @step k hk ih =>
    have hu_k : InDom (fairI I₀ E₀ m k) u := inDom_mono (fairStage_mono hk).1 hu
    exact ih (reflectStep_exact (fairStage_valid hV k) _ _ _ hu_k hrel)

/-- The limit domain `P_ω = {w : W | w ≤ m ∧ ∃ n, InDom (fairI n) w}`. -/
def fairDom (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) : Set W :=
  {w : W | w ≤ m ∧ ∃ n, InDom (fairI I₀ E₀ m n) w}

theorem fairDom_add {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W} {u v : W}
    (hu : u ∈ fairDom I₀ E₀ m) (hv : v ∈ fairDom I₀ E₀ m) (huv : AddWord.add u v ≤ m) :
    AddWord.add u v ∈ fairDom I₀ E₀ m := by
  obtain ⟨_, n₁, hn₁⟩ := hu; obtain ⟨_, n₂, hn₂⟩ := hv
  exact ⟨huv, max n₁ n₂, inDom_add (inDom_mono (fairStage_mono (le_max_left n₁ n₂)).1 hn₁)
    (inDom_mono (fairStage_mono (le_max_right n₁ n₂)).1 hn₂)⟩

/-- The limit relation `Rel_ω u v ↔ ∃ n, Rel (fairE n) u v`. -/
def fairRel (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) (u v : W) : Prop :=
  ∃ n, Rel (fairE I₀ E₀ m n) u v

theorem fairRel_iff_at {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {n : ℕ} {u v : W} (hu : InDom (fairI I₀ E₀ m n) u) :
    fairRel I₀ E₀ m u v ↔ Rel (fairE I₀ E₀ m n) u v := by
  constructor
  · rintro ⟨k, hk⟩
    rcases le_total n k with hnk | hkn
    · exact fairStage_exact hV hnk hu hk
    · exact rel_mono (fairStage_mono hkn).2 hk
  · intro h; exact ⟨n, h⟩

/-- Carlson (2001), Lemma 5.7(2): any covering `h₀` of `(I₀, E₀, m)` into a `SoundAddHierarchy B`
extends to a limit covering `h_ω : ℚ → O` agreeing on `I₀` and covering every stage `n`. -/
theorem patCover_fairOmega {B : SoundAddHierarchy} {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {h₀ : ℚ → O} (hC : PatCover B I₀ E₀ m h₀) :
    ∃ h_ω : ℚ → O,
      (∀ x ∈ I₀, h_ω x = h₀ x) ∧
      (∀ n, PatCover B (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m h_ω) := by
  -- Build dependent sequence `seq n : {h : ℚ → O // PatCover B (fairI n) (fairE n) m h}`
  let seq : ∀ n : ℕ, {h : ℚ → O // PatCover B (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m h} :=
    Nat.rec ⟨h₀, hC⟩ (fun n prev =>
      let hex := patCover_reflectStep (fairStage_valid hV n) prev.2
        (fairQuery n).1 (fairQuery n).2.1 (fairQuery n).2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩)
  have hstep : ∀ n x, x ∈ fairI I₀ E₀ m n → (seq (n + 1)).1 x = (seq n).1 x := by
    intro n x hx
    exact (Classical.choose_spec (patCover_reflectStep (fairStage_valid hV n) (seq n).2
      (fairQuery n).1 (fairQuery n).2.1 (fairQuery n).2.2)).2 x hx
  have hagree : ∀ {n₁ n₂} (_ : n₁ ≤ n₂) x, x ∈ fairI I₀ E₀ m n₁ →
      (seq n₂).1 x = (seq n₁).1 x := by
    intro n₁ n₂ hle x hx
    induction hle with
    | refl => rfl
    | @step k hk ih =>
      rw [hstep k x ((fairStage_mono hk).1 hx), ih]
  let h_ω : ℚ → O := fun x =>
    if hx : ∃ n, x ∈ fairI I₀ E₀ m n then (seq (Classical.choose hx)).1 x else 0
  have hh_ω : ∀ n x, x ∈ fairI I₀ E₀ m n → h_ω x = (seq n).1 x := by
    intro n x hx
    have hex : ∃ k, x ∈ fairI I₀ E₀ m k := ⟨n, hx⟩
    simp only [h_ω, dif_pos hex]
    set k := Classical.choose hex
    have hk : x ∈ fairI I₀ E₀ m k := Classical.choose_spec hex
    rcases le_total k n with hkn | hnk
    · exact (hagree hkn x hk).symm
    · exact hagree hnk x hx
  refine ⟨h_ω, fun x hx => hh_ω 0 x hx, fun n => ?_⟩
  have hCn := (seq n).2
  have hVn := fairStage_valid hV n
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_, fun p hp => ?_⟩
  · rw [hh_ω n x hx]; exact hCn.1.1 x hx
  · rw [hh_ω n x hx, hh_ω n y hy]; exact hCn.1.2 x hx y hy hxy
  · rw [AddWord.evalWord_congr (fun x hx => hh_ω n x (hVn.1 x hx))]; exact hCn.2.1
  · obtain ⟨hp1, hp2, _⟩ := hVn.2 p hp
    rw [hh_ω n p.1 hp1, AddWord.evalWord_congr (fun x hx => hh_ω n x (hp2 x hx))]
    exact hCn.2.2 p hp

/-- Helper: any strictly monotone function `g : Set.Iic α → O` satisfies `ξ ≤ g ξ`. -/
theorem le_of_strictMono_Iic {α : O} {g : Set.Iic α → O}
    (hg : StrictMono g) (x : Set.Iic α) : x.1 ≤ g x := by
  rcases x with ⟨ξ, hξ⟩
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    by_contra hlt; push Not at hlt
    have hlt_α : g ⟨ξ, hξ⟩ ≤ α := hlt.le.trans hξ
    have h1 := ih (g ⟨ξ, hξ⟩) hlt hlt_α
    have h2 : g ⟨g ⟨ξ, hξ⟩, hlt_α⟩ < g ⟨ξ, hξ⟩ := hg hlt
    exact h1.not_gt h2

/-- Helper: `AddWord.evalWord h_ω` is strictly monotone on `fairDom`. -/
theorem evalWord_fairOmega_strictMono {B : SoundAddHierarchy}
    {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    {h_ω : ℚ → O} (hC_ω : ∀ n, PatCover B (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m h_ω)
    {u v : W} (hu : u ∈ fairDom I₀ E₀ m) (hv : v ∈ fairDom I₀ E₀ m) (huv : u < v) :
    AddWord.evalWord h_ω u < AddWord.evalWord h_ω v := by
  obtain ⟨_, n₁, hn₁⟩ := hu
  obtain ⟨_, n₂, hn₂⟩ := hv
  let N := max n₁ n₂
  exact AddWord.evalWord_strictMono (hC_ω N).1
    (inDom_mono (fairStage_mono (le_max_left _ _)).1 hn₁)
    (inDom_mono (fairStage_mono (le_max_right _ _)).1 hn₂) huv

/-- Helper: `fairDom` is well-ordered whenever `(I₀, E₀, m)` has a covering into some `B`. -/
theorem fairDom_wf {B : SoundAddHierarchy} {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {h₀ : ℚ → O} (hC : PatCover B I₀ E₀ m h₀) :
    WellFounded ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop) := by
  obtain ⟨h_ω, _, hC_ω⟩ := patCover_fairOmega hV hC
  refine Subrelation.wf (r := InvImage (· < ·) (fun x : fairDom I₀ E₀ m => AddWord.evalWord h_ω x.1))
    ?_ (InvImage.wf _ wellFounded_lt)
  intro u v huv
  exact evalWord_fairOmega_strictMono hC_ω u.2 v.2 huv

/-- Collapse order isomorphism `fairDom ≃o Set.Iic α` (where `α = typein (<) m`). -/
theorem fairCollapse_exists {B : SoundAddHierarchy} {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {h₀ : ℚ → O} (hC : PatCover B I₀ E₀ m h₀) :
    ∃ (α : O) (φ : fairDom I₀ E₀ m ≃o Set.Iic α),
      (φ ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩).1 = 0 ∧
      (φ ⟨m, ⟨le_rfl, 0, hV.1⟩⟩).1 = α ∧
      (∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
        (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1) := by
  have hwf := fairDom_wf hV hC
  haveI : IsWellOrder (fairDom I₀ E₀ m) (· < ·) :=
    { wf := hwf }
  let hm : m ∈ fairDom I₀ E₀ m := ⟨le_rfl, 0, hV.1⟩
  let h0 : AddWord.zero ∈ fairDom I₀ E₀ m := ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩
  let α : O := Ordinal.typein ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop) ⟨m, hm⟩
  have hle_α : ∀ x : fairDom I₀ E₀ m,
      Ordinal.typein ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop) x ≤ α := by
    intro x
    exact (Ordinal.typein_le_typein ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop)).mpr
      (not_lt.mpr x.2.1)
  have hlt_type : ∀ ξ ≤ α,
      ξ < Ordinal.type ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop) := by
    intro ξ hξ
    exact lt_of_le_of_lt hξ
      (Ordinal.typein_lt_type ((· < ·) : fairDom I₀ E₀ m → fairDom I₀ E₀ m → Prop) ⟨m, hm⟩)
  let φ : fairDom I₀ E₀ m ≃o Set.Iic α :=
    { toFun := fun x => ⟨Ordinal.typein (· < ·) x, hle_α x⟩
      invFun := fun ξ => Ordinal.enum (· < ·) ⟨ξ.1, hlt_type ξ.1 ξ.2⟩
      left_inv := fun x => Ordinal.enum_typein (· < ·) x
      right_inv := fun ξ => Subtype.ext (Ordinal.typein_enum (· < ·) (hlt_type ξ.1 ξ.2))
      map_rel_iff' := fun {x y} => by
        change Ordinal.typein (· < ·) x ≤ Ordinal.typein (· < ·) y ↔ x ≤ y
        rw [Ordinal.typein_le_typein, not_lt] }
  have hφ0 : (φ ⟨AddWord.zero, h0⟩).1 = 0 := by
    have hleast : ∀ y : fairDom I₀ E₀ m, ¬ y < ⟨AddWord.zero, h0⟩ :=
      fun y hlt => hlt.not_ge (AddWord.zero_le y.1)
    by_contra hne
    have hpos : (0 : O) < (φ ⟨AddWord.zero, h0⟩).1 := pos_iff_ne_zero.mpr hne
    have h0_le_α : (0 : O) ≤ α := zero_le
    let y := φ.symm ⟨0, h0_le_α⟩
    have hy_lt : y < ⟨AddWord.zero, h0⟩ := by
      rw [← φ.lt_iff_lt]
      change (φ y).1 < (φ ⟨AddWord.zero, h0⟩).1
      simpa [y] using hpos
    exact hleast y hy_lt
  refine ⟨α, φ, hφ0, rfl, ?_⟩
  · -- φ (u + v) = φ u + φ v
    obtain ⟨h_ω, _, hC_ω⟩ := patCover_fairOmega hV hC
    -- Strict monotonicity of `AddWord.add u` on `fairDom` (via `evalWord h_ω`)
    have hadd_strict : ∀ (u z₁ z₂ : fairDom I₀ E₀ m), z₁ < z₂ →
        AddWord.add u.1 z₁.1 < AddWord.add u.1 z₂.1 := by
      intro u z₁ z₂ hlt
      obtain ⟨_, n₀, hn₀⟩ := u.2; obtain ⟨_, n₁, hn₁⟩ := z₁.2; obtain ⟨_, n₂, hn₂⟩ := z₂.2
      let N := max n₀ (max n₁ n₂)
      have huN : InDom (fairI I₀ E₀ m N) u.1 :=
        inDom_mono (fairStage_mono (le_max_left n₀ (max n₁ n₂))).1 hn₀
      have hz₁N : InDom (fairI I₀ E₀ m N) z₁.1 :=
        inDom_mono (fairStage_mono ((le_max_left n₁ n₂).trans (le_max_right n₀ (max n₁ n₂)))).1 hn₁
      have hz₂N : InDom (fairI I₀ E₀ m N) z₂.1 :=
        inDom_mono (fairStage_mono ((le_max_right n₁ n₂).trans (le_max_right n₀ (max n₁ n₂)))).1 hn₂
      have heval_lt : AddWord.evalWord h_ω (AddWord.add u.1 z₁.1) <
          AddWord.evalWord h_ω (AddWord.add u.1 z₂.1) := by
        rw [AddWord.evalWord_add (hC_ω N).1 huN hz₁N,
          AddWord.evalWord_add (hC_ω N).1 huN hz₂N]
        exact (add_lt_add_iff_left _).mpr
          (AddWord.evalWord_strictMono (hC_ω N).1 hz₁N hz₂N hlt)
      by_contra hge; push Not at hge
      exact heval_lt.not_ge (AddWord.evalWord_mono (hC_ω N).1
        (inDom_add huN hz₂N) (inDom_add huN hz₁N) hge)
    intro u v huv
    let huv_dom := fairDom_add u.2 v.2 huv
    -- Induction on `φ v` using `WellFoundedLT.induction`
    generalize hξ : (φ v).1 = ξ
    induction ξ using WellFoundedLT.induction generalizing v with
    | ind ξ ih =>
      -- Show `(φ ⟨u + v, _⟩).1 = (φ u).1 + ξ` by antisymmetry
      apply le_antisymm
      · -- `(φ ⟨u + v, _⟩).1 ≤ (φ u).1 + ξ`
        by_contra hgt; push Not at hgt
        let w := φ.symm ⟨(φ u).1 + ξ, hgt.le.trans (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).2⟩
        have hw_val : (φ w).1 = (φ u).1 + ξ := by simp [w]
        have hu_le_w : u ≤ w := by
          rw [← φ.le_iff_le]
          change (φ u).1 ≤ (φ w).1
          rw [hw_val]; exact le_self_add
        have hw_lt : w < ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩ := by
          rw [← φ.lt_iff_lt]
          change (φ w).1 < (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1
          rw [hw_val]; exact hgt
        -- Write `w = u + z` with `z = sub u w ∈ fairDom`, `z < v`
        let z_raw := AddWord.sub u.1 w.1
        have hz_add : AddWord.add u.1 z_raw = w.1 := AddWord.add_sub_eq hu_le_w
        have hz_dom : z_raw ∈ fairDom I₀ E₀ m := by
          obtain ⟨hwm, n, hn⟩ := w.2
          refine ⟨?_, n, fun x hx => hn x (AddWord.sub_mem_subset hx)⟩
          have hz_le_w : z_raw ≤ w.1 := by
            obtain ⟨_, nu, hnu⟩ := u.2
            let N := max nu n
            have huN := inDom_mono (fairStage_mono (le_max_left nu n)).1 hnu
            have hwN := inDom_mono (fairStage_mono (le_max_right nu n)).1 hn
            have hzN : InDom (fairI I₀ E₀ m N) z_raw :=
              fun x hx => hwN x (AddWord.sub_mem_subset hx)
            by_contra hgt'; push Not at hgt'
            have h1 := AddWord.evalWord_strictMono (hC_ω N).1 hwN hzN hgt'
            have h2 : AddWord.evalWord h_ω w.1 =
                AddWord.evalWord h_ω u.1 + AddWord.evalWord h_ω z_raw := by
              rw [← hz_add, AddWord.evalWord_add (hC_ω N).1 huN hzN]
            rw [h2] at h1
            exact h1.not_ge le_add_self
          exact hz_le_w.trans hwm
        let z : fairDom I₀ E₀ m := ⟨z_raw, hz_dom⟩
        have hz_lt_v : z < v := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt'
          · have hzv : z_raw = v.1 := (congrArg Subtype.val heq).symm
            rw [hzv] at hz_add
            exact hw_lt.ne (Subtype.ext hz_add.symm)
          · exact hw_lt.not_gt (by change AddWord.add u.1 v.1 < w.1; rw [← hz_add]; exact hadd_strict u v z hlt')
        have hφz_lt : (φ z).1 < ξ := by rw [← hξ]; exact φ.lt_iff_lt.mpr hz_lt_v
        have huz_le_m : AddWord.add u.1 z.1 ≤ m := by rw [hz_add]; exact w.2.1
        have hih := ih (φ z).1 hφz_lt z huz_le_m rfl
        have hih' : (φ w).1 = (φ u).1 + (φ z).1 := by
          have heq_sub : (⟨AddWord.add u.1 z.1, fairDom_add u.2 z.2 huz_le_m⟩ : fairDom I₀ E₀ m) = w :=
            Subtype.ext hz_add
          rw [← heq_sub]; exact hih
        rw [hw_val] at hih'
        exact ((add_lt_add_iff_left (φ u).1).mpr hφz_lt).ne hih'.symm
      · -- `(φ u).1 + ξ ≤ (φ ⟨u + v, _⟩).1`
        rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ ξ) with hξ0 | hξ_pos
        · rw [← hξ0, add_zero]
          have hv0 : v = ⟨AddWord.zero, h0⟩ := by
            apply φ.injective; apply Subtype.ext; rw [hξ, ← hξ0, hφ0]
          have hadd0 : AddWord.add u.1 AddWord.zero = u.1 := by
            apply AddWord.ext; simp [AddWord.add, AddWord.zero]
          have hle_dom : u ≤ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩ := by
            change u.1 ≤ AddWord.add u.1 v.1
            rw [show v.1 = AddWord.zero from congrArg Subtype.val hv0, hadd0]
          exact φ.le_iff_le.mpr hle_dom
        · have hlt_all : ∀ δ < ξ, (φ u).1 + δ < (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 := by
            intro δ hδ
            have hδ_le_α : δ ≤ α := hδ.le.trans (hξ ▸ (φ v).2)
            let z := φ.symm ⟨δ, hδ_le_α⟩
            have hφz : (φ z).1 = δ := by simp [z]
            have hz_lt_v : z < v := by
              rw [← φ.lt_iff_lt]
              change (φ z).1 < (φ v).1
              rw [hφz, hξ]; exact hδ
            have huz_lt : AddWord.add u.1 z.1 < AddWord.add u.1 v.1 := hadd_strict u z v hz_lt_v
            have huz_le : AddWord.add u.1 z.1 ≤ m := huz_lt.le.trans huv
            have hih := ih δ hδ z huz_le hφz
            rw [← hih]
            exact φ.lt_iff_lt.mpr huz_lt
          by_contra hlt; push Not at hlt
          have hu_le_uv : (φ u).1 ≤ (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 := by
            have h0_lt := hlt_all 0 hξ_pos
            rw [add_zero] at h0_lt
            exact h0_lt.le
          let δ := (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 - (φ u).1
          have hsum : (φ u).1 + δ = (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 :=
            Ordinal.add_sub_cancel_of_le hu_le_uv
          have hδ_lt : δ < ξ := by
            by_contra hge; push Not at hge
            have : (φ u).1 + ξ ≤ (φ u).1 + δ := add_le_add_right hge _
            rw [hsum] at this
            exact hlt.not_ge this
          exact (hlt_all δ hδ_lt).ne hsum

/-- Pullback of `Rel E'` starting at a newly inserted singleton `gIdx I a J j`. -/
theorem reflectStep_rel_from_new {I : Finset ℚ} {E : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I E m) {a : ℚ} {c : W} {L : ℕ}
    (hact : a ∈ I ∧ InDom I c ∧ c ≤ m ∧ Rel E (AddWord.singleton a) c)
    {j : ℚ} (hj : j ∈ reflectJ I a c) {d : W}
    (hrel : Rel (reflectStep I E m a c L).2 (AddWord.singleton (gIdx I a (reflectJ I a c) j)) d) :
    ∃ w : W, InDom I w ∧ w < c ∧ Rel E (AddWord.singleton j) w ∧ d ≤ reflectWord I a c w := by
  unfold reflectStep at hrel
  rw [dif_pos hact] at hrel
  induction hrel with
  | refl =>
    refine ⟨AddWord.singleton j, inDom_singleton (reflectJ_sub hj), reflectJ_singleton_lt hj,
      rel_refl E _, ?_⟩
    rw [reflectWord_singleton (reflectJ_sub hj) (reflectJ_singleton_lt hj)]
  | @tail b d' hab hbd ih =>
    obtain ⟨w₁, hw₁I, hw₁c, hrel₁, hb_le⟩ := ih
    obtain ⟨p, hp, rfl, hp1, hp2⟩ := hbd
    have hgj_le_p1 : gIdx I a (reflectJ I a c) j ≤ p.1 :=
      AddWord.singleton_le_singleton.mp (rel_le hab)
    have hp1_lt_a : p.1 < a :=
      AddWord.singleton_lt_singleton.mp (lt_of_le_of_lt hb_le (reflectWord_lt_singleton hw₁I hw₁c))
    have hp1_not_I : p.1 ∉ I := fun hI =>
      (belowSentinel_lt_gIdx (I := I) (a := a) hj).not_ge
        (hgj_le_p1.trans (le_belowSentinel hI hp1_lt_a))
    rcases Finset.mem_union.mp hp with hpE | hpNew
    · exact False.elim (hp1_not_I (hV.2 p hpE).1)
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hpNew
      obtain ⟨j', hj'J, w₂, ⟨hw₂B, _, hw₂c, hrel₂⟩, hp_eq⟩ := hpNew
      have hp1_eq : p.1 = gIdx I a (reflectJ I a c) j' := by rw [← hp_eq]
      have hp2_eq : p.2 = reflectWord I a c w₂ := by rw [← hp_eq]
      rw [hp1_eq] at hb_le hgj_le_p1
      rw [hp2_eq] at hp2
      have hj_le_j' : j ≤ j' := by
        by_contra hlt; push Not at hlt
        exact hgj_le_p1.not_gt (gIdx_strictMono_on (fun x hx => reflectJ_ge hx)
          (Or.inr hj'J) (Or.inr hj) hlt)
      have hj'_le_w₁ : AddWord.singleton j' ≤ w₁ := by
        by_contra hlt; push Not at hlt
        have := reflectWord_strictMono (a := a) hw₁I hw₁c (inDom_singleton (reflectJ_sub hj'J))
          (reflectJ_singleton_lt hj'J) hlt
        rw [reflectWord_singleton (reflectJ_sub hj'J) (reflectJ_singleton_lt hj'J)] at this
        exact hb_le.not_gt this
      have hrel_jj' : Rel E (AddWord.singleton j) (AddWord.singleton j') :=
        rel_between hrel₁ (AddWord.singleton_le_singleton.mpr hj_le_j') hj'_le_w₁
      exact ⟨w₂, (mem_wordsBounded_iff.mp hw₂B).1, hw₂c, rel_trans hrel_jj' hrel₂, hp2⟩

/-- Helper: every `fairDom` element whose `φ`-value is additively principal (and `> 0`) is a
singleton `AddWord.singleton a`. -/
theorem singleton_of_principal_collapse {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    {α : O} {φ : fairDom I₀ E₀ m ≃o Set.Iic α}
    (hφ0 : (φ ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩).1 = 0)
    (hφadd : ∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
      (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1)
    {u : fairDom I₀ E₀ m} (hpos : 0 < (φ u).1) (hprinc : Ordinal.IsPrincipal (· + ·) (φ u).1) :
    ∃ a : ℚ, u.1 = AddWord.singleton a := by
  rcases hu_val : u.1.val with _ | ⟨x, t⟩
  · exfalso
    have hu0 : u = ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ :=
      Subtype.ext (AddWord.ext hu_val)
    rw [hu0, hφ0] at hpos; exact lt_irrefl 0 hpos
  · rcases t with _ | ⟨y, r⟩
    · exact ⟨x, AddWord.ext hu_val⟩
    · exfalso
      obtain ⟨hum, n, hn⟩ := u.2
      have hpair : (x :: y :: r).Pairwise (· ≥ ·) := hu_val ▸ u.1.pairwise
      have hpair_t : (y :: r).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
      let u₁ : W := AddWord.singleton x
      let u₂ : W := ⟨y :: r, hpair_t⟩
      have hu₁_lt : u₁ < u.1 := by
        change List.Lex (· < ·) [x] u.1.val
        rw [hu_val]; exact List.Lex.cons List.Lex.nil
      have hu₂_lt : u₂ < u.1 := by
        change List.Lex (· < ·) (y :: r) u.1.val
        rw [hu_val]
        have hxy : x ≥ y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · have haux : ∀ (z : ℚ) (l' : List ℚ), (z :: l').Pairwise (· ≥ ·) →
              List.Lex (· < ·) l' (z :: l') := by
            intro z l' hp'
            induction l' generalizing z with
            | nil => exact List.Lex.nil
            | cons v l'' ih =>
              have hzv : z ≥ v := (List.pairwise_cons.mp hp').1 v (List.mem_cons_self ..)
              rcases eq_or_lt_of_le hzv with rfl | hlt'
              · exact List.Lex.cons (ih v (List.pairwise_cons.mp hp').2)
              · exact List.Lex.rel hlt'
          exact haux y (y :: r) hpair
        · exact List.Lex.rel hlt
      have hu₁_dom : u₁ ∈ fairDom I₀ E₀ m :=
        ⟨hu₁_lt.le.trans hum, n, inDom_singleton (hn x (hu_val ▸ List.mem_cons_self ..))⟩
      have hu₂_dom : u₂ ∈ fairDom I₀ E₀ m :=
        ⟨hu₂_lt.le.trans hum, n, fun z hz => hn z (hu_val ▸ List.mem_cons_of_mem _ hz)⟩
      have hadd_eq : AddWord.add u₁ u₂ = u.1 := by
        apply AddWord.ext
        have hxy : y ≤ x := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
        simp [AddWord.add, u₁, u₂, AddWord.singleton, hxy, hu_val]
      have hsum := hφadd ⟨u₁, hu₁_dom⟩ ⟨u₂, hu₂_dom⟩ (hadd_eq ▸ hum)
      have heq_sub : (⟨AddWord.add u₁ u₂, fairDom_add hu₁_dom hu₂_dom (hadd_eq ▸ hum)⟩ : fairDom I₀ E₀ m) = u :=
        Subtype.ext hadd_eq
      rw [heq_sub] at hsum
      have h1 : (φ ⟨u₁, hu₁_dom⟩).1 < (φ u).1 := φ.lt_iff_lt.mpr hu₁_lt
      have h2 : (φ ⟨u₂, hu₂_dom⟩).1 < (φ u).1 := φ.lt_iff_lt.mpr hu₂_lt
      exact (hprinc h1 h2).ne hsum.symm

/-- Helper: if `0 < x`, `0 < y`, and `x + y = y`, then `log ω x < log ω y`. -/
private theorem log_lt_of_add_eq {x y : O} (hx : 0 < x) (_hy : 0 < y) (hxy : x + y = y) :
    Ordinal.log Ordinal.omega0 x < Ordinal.log Ordinal.omega0 y := by
  by_contra hge; push Not at hge
  set e := Ordinal.log Ordinal.omega0 y
  have hωe_le_x : Ordinal.omega0 ^ e ≤ x :=
    (Ordinal.opow_le_opow_right Ordinal.omega0_pos hge).trans
      (Ordinal.opow_log_le_self Ordinal.omega0 hx.ne')
  have hωe_pos : (0 : O) < Ordinal.omega0 ^ e := Ordinal.opow_pos e Ordinal.omega0_pos
  have hdiv_lt_ω : y / Ordinal.omega0 ^ e < Ordinal.omega0 := by
    rw [← Ordinal.lt_mul_iff_div_lt hωe_pos.ne']
    have hlt := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 y
    rwa [Ordinal.opow_succ] at hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv_lt_ω
  have hmod_lt : y % Ordinal.omega0 ^ e < Ordinal.omega0 ^ e := Ordinal.mod_lt y hωe_pos.ne'
  have hdecomp : Ordinal.omega0 ^ e * (k : O) + y % Ordinal.omega0 ^ e = y := by
    rw [← hk]; exact Ordinal.div_add_mod y (Ordinal.omega0 ^ e)
  have h1 : Ordinal.omega0 ^ e * ((k : O) + 1) ≤ y := by
    calc Ordinal.omega0 ^ e * ((k : O) + 1)
        = Ordinal.omega0 ^ e * (1 + (k : O)) := by
            congr 1; norm_cast; omega
      _ = Ordinal.omega0 ^ e + Ordinal.omega0 ^ e * (k : O) := by
            rw [mul_add, mul_one]
      _ ≤ x + (Ordinal.omega0 ^ e * (k : O) + y % Ordinal.omega0 ^ e) :=
            add_le_add hωe_le_x le_self_add
      _ = x + y := by rw [hdecomp]
      _ = y := hxy
  have h2 : y < Ordinal.omega0 ^ e * ((k : O) + 1) := by
    rw [← hdecomp, mul_add, mul_one]
    exact (add_lt_add_iff_left _).mpr hmod_lt
  exact h2.not_ge h1

/-- Helper: every singleton `[x] ∈ fairDom` has a positive, additively principal collapse `φ [x]`. -/
private theorem principal_singleton_collapse {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    {α : O} {φ : fairDom I₀ E₀ m ≃o Set.Iic α}
    (hφ0 : (φ ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩).1 = 0)
    (hφadd : ∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
      (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1)
    {x : ℚ} (hx : AddWord.singleton x ∈ fairDom I₀ E₀ m) :
    0 < (φ ⟨AddWord.singleton x, hx⟩).1 ∧
    Ordinal.IsPrincipal (· + ·) (φ ⟨AddWord.singleton x, hx⟩).1 := by
  have hpos : 0 < (φ ⟨AddWord.singleton x, hx⟩).1 := by
    rw [← hφ0]
    exact φ.lt_iff_lt.mpr (by change List.Lex (· < ·) [] [x]; exact List.Lex.nil)
  refine ⟨hpos, ?_⟩
  intro β γ hβ hγ
  have hβ_le : β ≤ α := hβ.le.trans (φ ⟨AddWord.singleton x, hx⟩).2
  have hγ_le : γ ≤ α := hγ.le.trans (φ ⟨AddWord.singleton x, hx⟩).2
  let u₁ := φ.symm ⟨β, hβ_le⟩
  let u₂ := φ.symm ⟨γ, hγ_le⟩
  have hu₁_lt : u₁.1 < AddWord.singleton x := by
    change u₁ < ⟨AddWord.singleton x, hx⟩
    rw [← φ.lt_iff_lt]; change (φ u₁).1 < _; simpa [u₁] using hβ
  have hu₂_lt : u₂.1 < AddWord.singleton x := by
    change u₂ < ⟨AddWord.singleton x, hx⟩
    rw [← φ.lt_iff_lt]; change (φ u₂).1 < _; simpa [u₂] using hγ
  have hadd_lt : AddWord.add u₁.1 u₂.1 < AddWord.singleton x := by
    rw [AddWord.lt_singleton_iff]
    intro q hq
    rcases AddWord.mem_add_subset hq with hq1 | hq2
    · exact (AddWord.lt_singleton_iff.mp hu₁_lt) q hq1
    · exact (AddWord.lt_singleton_iff.mp hu₂_lt) q hq2
  have hadd_le : AddWord.add u₁.1 u₂.1 ≤ m := hadd_lt.le.trans hx.1
  have hsum := hφadd u₁ u₂ hadd_le
  have hlt_φ : (φ ⟨AddWord.add u₁.1 u₂.1, fairDom_add u₁.2 u₂.2 hadd_le⟩).1 <
      (φ ⟨AddWord.singleton x, hx⟩).1 := φ.lt_iff_lt.mpr hadd_lt
  rw [hsum] at hlt_φ
  simpa [u₁, u₂] using hlt_φ

/-- **Carlson (2001), Lemma 5.8**: the collapse `φ : fairDom I₀ E₀ m ≃o Set.Iic α` of a fair
reflection sequence from any `B`-covered finite pattern `(I₀, E₀, m)` is an exact
`{0, +, <, ≤₁}`-isomorphism onto `(Set.Iic α; 0, +, <, Q₁ 1)` in `R₁⁺`. -/
theorem fairCollapse_iso_R1 {B : SoundAddHierarchy}
    {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hV : ValidPat I₀ E₀ m) {h₀ : ℚ → O} (hC : PatCover B I₀ E₀ m h₀) :
    ∃ (α : O) (φ : fairDom I₀ E₀ m ≃o Set.Iic α),
      (φ ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩).1 = 0 ∧
      (φ ⟨m, ⟨le_rfl, 0, hV.1⟩⟩).1 = α ∧
      (∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
        (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1) ∧
      (∀ u v : fairDom I₀ E₀ m, fairRel I₀ E₀ m u.1 v.1 ↔ Q1 1 (φ u).1 (φ v).1) := by
  obtain ⟨α, φ, hφ0, hφm, hφadd⟩ := fairCollapse_exists hV hC
  refine ⟨α, φ, hφ0, hφm, hφadd, ?_⟩
  -- Prove `∀ v u, fairRel u.1 v.1 ↔ Q1 1 (φ u).1 (φ v).1` by transfinite induction on `(φ v).1`
  have hmain : ∀ (ξ : O) (v : fairDom I₀ E₀ m), (φ v).1 = ξ →
      ∀ u : fairDom I₀ E₀ m, fairRel I₀ E₀ m u.1 v.1 ↔ Q1 1 (φ u).1 (φ v).1 := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro v hξ u
      constructor
      · -- (⇒) `fairRel u.1 v.1 → Q1 1 (φ u).1 (φ v).1`
        intro hrel_uv
        rcases eq_or_ne u v with rfl | hne
        · exact row_reflexive hQ1 one_pos le_rfl (φ u).1
        · obtain ⟨n₀, hn₀⟩ := hrel_uv
          have huv_le : u.1 ≤ v.1 := rel_le hn₀
          have huv_lt : u.1 < v.1 := lt_of_le_of_ne huv_le (fun h => hne (Subtype.ext h))
          obtain ⟨a, ha_eq⟩ := rel_singleton_of_lt hn₀ huv_lt
          obtain ⟨_, n₁, hn₁⟩ := u.2
          obtain ⟨_, n₂, hn₂⟩ := v.2
          have ha_n₁ : a ∈ fairI I₀ E₀ m n₁ := hn₁ a (ha_eq ▸ List.mem_cons_self ..)
          rw [rowOne_iff_finiteCopy hQ1 le_rfl]
          refine ⟨φ.le_iff_le.mpr huv_le, ?_⟩
          intro F hF
          -- Every `x ∈ F` has `x < (φ v).1 ≤ α`, so corresponds to `w_x := φ.symm ⟨x, _⟩ < v`
          have hF_le_α : ∀ x ∈ F, x ≤ α := fun x hx => (hF x hx).le.trans (φ v).2
          -- Choose a single stage `N ≥ max n₀ (max n₁ n₂)` and length `L` covering all `x ∈ F`
          have hex_NL : ∃ N L : ℕ, max n₀ (max n₁ n₂) ≤ N ∧
              ∀ x (hx : x ∈ F), (φ.symm ⟨x, hF_le_α x hx⟩).1 ∈
                wordsBounded (fairI I₀ E₀ m N) L := by
            -- Collect stages and lengths over the finite set `F`
            let stageOf : O → ℕ := fun x =>
              if hx : x ≤ α then Classical.choose (φ.symm ⟨x, hx⟩).2.2 else 0
            let lenOf : O → ℕ := fun x =>
              if hx : x ≤ α then (φ.symm ⟨x, hx⟩).1.val.length else 0
            refine ⟨max (max n₀ (max n₁ n₂)) (F.sup stageOf), F.sup lenOf, le_max_left _ _, ?_⟩
            intro x hx
            have hst : stageOf x ≤ max (max n₀ (max n₁ n₂)) (F.sup stageOf) :=
              (Finset.le_sup hx).trans (le_max_right _ _)
            have hln : lenOf x ≤ F.sup lenOf := Finset.le_sup hx
            have hx_α := hF_le_α x hx
            have hdom_x : InDom (fairI I₀ E₀ m (stageOf x)) (φ.symm ⟨x, hx_α⟩).1 := by
              simp only [stageOf, dif_pos hx_α]
              exact Classical.choose_spec (φ.symm ⟨x, hx_α⟩).2.2
            have hlen_x : (φ.symm ⟨x, hx_α⟩).1.val.length ≤ F.sup lenOf := by
              simpa [lenOf, dif_pos hx_α] using hln
            exact mem_wordsBounded_iff.mpr ⟨inDom_mono (fairStage_mono hst).1 hdom_x, hlen_x⟩
          obtain ⟨N, L, hN_ge, hF_wb⟩ := hex_NL
          obtain ⟨n, hn_ge, hq_n⟩ := fairQuery_infinitely_often a v.1 L N
          have ha_n : a ∈ fairI I₀ E₀ m n :=
            (fairStage_mono ((le_max_left n₁ n₂).trans ((le_max_right n₀ _).trans (hN_ge.trans hn_ge)))).1 ha_n₁
          have hv_n : InDom (fairI I₀ E₀ m n) v.1 :=
            inDom_mono (fairStage_mono ((le_max_right n₁ n₂).trans ((le_max_right n₀ _).trans (hN_ge.trans hn_ge)))).1 hn₂
          have hrel_n : Rel (fairE I₀ E₀ m n) (AddWord.singleton a) v.1 :=
            rel_mono (fairStage_mono ((le_max_left n₀ _).trans (hN_ge.trans hn_ge))).2 (ha_eq ▸ hn₀)
          have hact : a ∈ fairI I₀ E₀ m n ∧ InDom (fairI I₀ E₀ m n) v.1 ∧
              v.1 ≤ m ∧ Rel (fairE I₀ E₀ m n) (AddWord.singleton a) v.1 :=
            ⟨ha_n, hv_n, v.2.1, hrel_n⟩
          have hIn1 : fairI I₀ E₀ m (n + 1) =
              fairI I₀ E₀ m n ∪ (reflectJ (fairI I₀ E₀ m n) a v.1).image
                (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1)) := by
            change (reflectStep (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m
              (fairQuery n).1 (fairQuery n).2.1 (fairQuery n).2.2).1 = _
            rw [hq_n]; unfold reflectStep; rw [dif_pos hact]
          -- Define the copy map `f : O → O`
          have hstep_dom : ∀ x (hx : x ∈ F),
              reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1 ∈
                fairDom I₀ E₀ m := by
            intro x hx
            have hwb := hF_wb x hx
            have hwI : InDom (fairI I₀ E₀ m n) (φ.symm ⟨x, hF_le_α x hx⟩).1 :=
              inDom_mono (fairStage_mono hn_ge).1 (mem_wordsBounded_iff.mp hwb).1
            have hwc : (φ.symm ⟨x, hF_le_α x hx⟩).1 < v.1 := by
              change φ.symm ⟨x, hF_le_α x hx⟩ < v
              rw [← φ.lt_iff_lt]; change (φ (φ.symm ⟨x, hF_le_α x hx⟩)).1 < (φ v).1
              simpa using hF x hx
            refine ⟨(reflectWord_lt_singleton hwI hwc).le.trans (ha_eq ▸ u.2.1), n + 1, ?_⟩
            rw [hIn1]; exact reflectWord_inDom hwI hwc
          let f : O → O := fun x =>
            if hx : x ∈ F then
              (φ ⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1,
                hstep_dom x hx⟩).1
            else 0
          have hw_props : ∀ x (hx : x ∈ F),
              InDom (fairI I₀ E₀ m n) (φ.symm ⟨x, hF_le_α x hx⟩).1 ∧
              (φ.symm ⟨x, hF_le_α x hx⟩).1 ∈ wordsBounded (fairI I₀ E₀ m n) L ∧
              (φ.symm ⟨x, hF_le_α x hx⟩).1 < v.1 := by
            intro x hx
            have hwb := hF_wb x hx
            have hwb_n : (φ.symm ⟨x, hF_le_α x hx⟩).1 ∈ wordsBounded (fairI I₀ E₀ m n) L :=
              mem_wordsBounded_iff.mpr ⟨inDom_mono (fairStage_mono hn_ge).1
                (mem_wordsBounded_iff.mp hwb).1, (mem_wordsBounded_iff.mp hwb).2⟩
            have hwc : (φ.symm ⟨x, hF_le_α x hx⟩).1 < v.1 := by
              change φ.symm ⟨x, hF_le_α x hx⟩ < v
              rw [← φ.lt_iff_lt]; change (φ (φ.symm ⟨x, hF_le_α x hx⟩)).1 < (φ v).1
              simpa using hF x hx
            exact ⟨(mem_wordsBounded_iff.mp hwb_n).1, hwb_n, hwc⟩
          refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
          · -- `∀ x ∈ F, f x < (φ u).1`
            intro x hx
            simp only [f, dif_pos hx]
            obtain ⟨hwI, _, hwc⟩ := hw_props x hx
            have hlt_u : reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1 < u.1 := by
              rw [ha_eq]; exact reflectWord_lt_singleton hwI hwc
            exact φ.lt_iff_lt.mpr hlt_u
          · -- `∀ x ∈ F, x < (φ u).1 → f x = x`
            intro x hx hxu
            simp only [f, dif_pos hx]
            obtain ⟨hwI, _, hwc⟩ := hw_props x hx
            have hwa : (φ.symm ⟨x, hF_le_α x hx⟩).1 < AddWord.singleton a := by
              rw [← ha_eq]; change φ.symm ⟨x, hF_le_α x hx⟩ < u
              rw [← φ.lt_iff_lt]; change (φ (φ.symm ⟨x, hF_le_α x hx⟩)).1 < (φ u).1
              simpa using hxu
            have hfix_w := reflectWord_fix_of_lt hwI hwc hwa
            have heq_sub : (⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1,
                hstep_dom x hx⟩ : fairDom I₀ E₀ m) = φ.symm ⟨x, hF_le_α x hx⟩ :=
              Subtype.ext hfix_w
            rw [heq_sub]; simp
          · -- `∀ x ∈ F, ∀ y ∈ F, x ≤ y ↔ f x ≤ f y`
            intro x hx y hy
            simp only [f, dif_pos hx, dif_pos hy]
            obtain ⟨hwxI, _, hwxc⟩ := hw_props x hx
            obtain ⟨hwyI, _, hwyc⟩ := hw_props y hy
            change x ≤ y ↔ (φ ⟨reflectWord _ _ _ _, _⟩).1 ≤ (φ ⟨reflectWord _ _ _ _, _⟩).1
            rw [show (φ ⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1,
                hstep_dom x hx⟩).1 ≤
                (φ ⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨y, hF_le_α y hy⟩).1,
                hstep_dom y hy⟩).1 ↔
                reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1 ≤
                reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨y, hF_le_α y hy⟩).1 from φ.le_iff_le]
            constructor
            · intro hxy
              have hw_le : (φ.symm ⟨x, hF_le_α x hx⟩).1 ≤ (φ.symm ⟨y, hF_le_α y hy⟩).1 :=
                φ.symm.le_iff_le.mpr hxy
              rcases eq_or_lt_of_le hw_le with heq | hlt
              · rw [heq]
              · exact (reflectWord_strictMono hwxI hwxc hwyI hwyc hlt).le
            · intro hrf
              by_contra hgt; push Not at hgt
              have hw_gt : (φ.symm ⟨y, hF_le_α y hy⟩).1 < (φ.symm ⟨x, hF_le_α x hx⟩).1 :=
                φ.symm.lt_iff_lt.mpr hgt
              exact hrf.not_gt (reflectWord_strictMono hwyI hwyc hwxI hwxc hw_gt)
          · -- `∀ i ≤ 1, ∀ x ∈ F, ∀ y ∈ F, Q1 i x y ↔ Q1 i (f x) (f y)`
            intro i hi x hx y hy
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
            · -- `i = 0`: `Q1 0 x y ↔ x ≤ y`
              rw [hQ1.1 x y, hQ1.1 (f x) (f y)]
              simp only [f, dif_pos hx, dif_pos hy]
              obtain ⟨hwxI, _, hwxc⟩ := hw_props x hx
              obtain ⟨hwyI, _, hwyc⟩ := hw_props y hy
              change x ≤ y ↔ (φ ⟨reflectWord _ _ _ _, _⟩).1 ≤ (φ ⟨reflectWord _ _ _ _, _⟩).1
              rw [show (φ ⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1,
                  hstep_dom x hx⟩).1 ≤
                  (φ ⟨reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨y, hF_le_α y hy⟩).1,
                  hstep_dom y hy⟩).1 ↔
                  reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨x, hF_le_α x hx⟩).1 ≤
                  reflectWord (fairI I₀ E₀ m n) a v.1 (φ.symm ⟨y, hF_le_α y hy⟩).1 from φ.le_iff_le]
              constructor
              · intro hxy
                have hw_le : (φ.symm ⟨x, hF_le_α x hx⟩).1 ≤ (φ.symm ⟨y, hF_le_α y hy⟩).1 :=
                  φ.symm.le_iff_le.mpr hxy
                rcases eq_or_lt_of_le hw_le with heq | hlt
                · rw [heq]
                · exact (reflectWord_strictMono hwxI hwxc hwyI hwyc hlt).le
              · intro hrf
                by_contra hgt; push Not at hgt
                have hw_gt : (φ.symm ⟨y, hF_le_α y hy⟩).1 < (φ.symm ⟨x, hF_le_α x hx⟩).1 :=
                  φ.symm.lt_iff_lt.mpr hgt
                exact hrf.not_gt (reflectWord_strictMono hwyI hwyc hwxI hwxc hw_gt)
            obtain ⟨hwxI, hwxB, hwxc⟩ := hw_props x hx
            obtain ⟨hwyI, hwyB, hwyc⟩ := hw_props y hy
            let wx := φ.symm ⟨x, hF_le_α x hx⟩
            let wy := φ.symm ⟨y, hF_le_α y hy⟩
            let rwx : fairDom I₀ E₀ m := ⟨reflectWord (fairI I₀ E₀ m n) a v.1 wx.1, hstep_dom x hx⟩
            let rwy : fairDom I₀ E₀ m := ⟨reflectWord (fairI I₀ E₀ m n) a v.1 wy.1, hstep_dom y hy⟩
            have hfx_eq : f x = (φ rwx).1 := dif_pos hx
            have hfy_eq : f y = (φ rwy).1 := dif_pos hy
            rw [hfx_eq, hfy_eq]
            have hwy_lt_ξ : (φ wy).1 < ξ := by rw [← hξ]; simpa [wy] using hF y hy
            have hrwy_lt_ξ : (φ rwy).1 < ξ := by
              rw [← hξ]
              have : rwy < u := by
                change reflectWord (fairI I₀ E₀ m n) a v.1 wy.1 < u.1
                rw [ha_eq]; exact reflectWord_lt_singleton hwyI hwyc
              exact (φ.lt_iff_lt.mpr this).trans (φ.lt_iff_lt.mpr huv_lt)
            have hih1 := ih (φ wy).1 hwy_lt_ξ wy rfl wx
            have hih2 := ih (φ rwy).1 hrwy_lt_ξ rwy rfl rwx
            have hx_eq : x = (φ wx).1 := by simp [wx]
            have hy_eq : y = (φ wy).1 := by simp [wy]
            rw [hx_eq, hy_eq, ← hih1, ← hih2]
            rw [fairRel_iff_at hV hwxI]
            have hrwxI : InDom (fairI I₀ E₀ m (n + 1)) rwx.1 := by
              rw [hIn1]; exact reflectWord_inDom hwxI hwxc
            rw [fairRel_iff_at hV hrwxI]
            have hstep_eq : fairE I₀ E₀ m (n + 1) =
                (reflectStep (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m a v.1 L).2 := by
              change (reflectStep (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m
                (fairQuery n).1 (fairQuery n).2.1 (fairQuery n).2.2).2 = _
              rw [hq_n]
            rw [hstep_eq]
            constructor
            · intro hrel_xy
              rcases eq_or_ne wx.1 wy.1 with heq | hne_xy
              · change Rel _ (reflectWord _ _ _ wx.1) (reflectWord _ _ _ wy.1)
                rw [heq]; exact rel_refl _ _
              · have hlt_xy : wx.1 < wy.1 := lt_of_le_of_ne (rel_le hrel_xy) hne_xy
                obtain ⟨b, hb_eq⟩ := rel_singleton_of_lt hrel_xy hlt_xy
                have hbI : b ∈ fairI I₀ E₀ m n := hwxI b (hb_eq ▸ List.mem_cons_self ..)
                have hbc : AddWord.singleton b < v.1 := hb_eq ▸ hwxc
                by_cases hba : b < a
                · have hfix_b : reflectWord (fairI I₀ E₀ m n) a v.1 wx.1 = wx.1 :=
                    reflectWord_fix_of_lt hwxI hwxc (hb_eq ▸ AddWord.singleton_lt_singleton.mpr hba)
                  change Rel _ (reflectWord _ _ _ wx.1) (reflectWord _ _ _ wy.1)
                  rw [hfix_b]
                  have hle1 : wx.1 ≤ reflectWord (fairI I₀ E₀ m n) a v.1 wy.1 := by
                    rw [← hfix_b]
                    exact (reflectWord_strictMono hwxI hwxc hwyI hwyc hlt_xy).le
                  have hle2 : reflectWord (fairI I₀ E₀ m n) a v.1 wy.1 ≤ wy.1 := by
                    by_cases hya : wy.1 < AddWord.singleton a
                    · rw [reflectWord_fix_of_lt hwyI hwyc hya]
                    · push Not at hya
                      exact (reflectWord_lt_singleton hwyI hwyc).le.trans hya
                  exact rel_mono reflectStep_sub.2 (rel_between hrel_xy hle1 hle2)
                · push Not at hba
                  have hbJ : b ∈ reflectJ (fairI I₀ E₀ m n) a v.1 :=
                    Finset.mem_filter.mpr ⟨hbI, hba, hbc⟩
                  have hsing_r : reflectWord (fairI I₀ E₀ m n) a v.1 wx.1 =
                      AddWord.singleton (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) b) := by
                    rw [hb_eq]; exact reflectWord_singleton hbI hbc
                  change Rel _ (reflectWord _ _ _ wx.1) (reflectWord _ _ _ wy.1)
                  rw [hsing_r]
                  have hmem_new : (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) b,
                      reflectWord (fairI I₀ E₀ m n) a v.1 wy.1) ∈
                      (reflectStep (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m a v.1 L).2 := by
                    unfold reflectStep; rw [dif_pos hact]
                    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hbJ, ?_⟩)
                    refine Finset.mem_image.mpr ⟨wy.1, Finset.mem_filter.mpr
                      ⟨hwyB, hb_eq ▸ hlt_xy, hwyc, hb_eq ▸ hrel_xy⟩, rfl⟩
                  have hle_new : AddWord.singleton
                      (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) b) ≤
                      reflectWord (fairI I₀ E₀ m n) a v.1 wy.1 := by
                    rw [← hsing_r]
                    exact (reflectWord_strictMono hwxI hwxc hwyI hwyc hlt_xy).le
                  exact rel_of_mem hmem_new hle_new
            · intro hrel_r
              rcases eq_or_ne wx.1 wy.1 with heq | hne_xy
              · rw [heq]; exact rel_refl _ _
              · have hlt_xy : wx.1 < wy.1 := by
                  by_contra hge; push Not at hge
                  have hgt_xy : wy.1 < wx.1 := lt_of_le_of_ne hge hne_xy.symm
                  exact (rel_le hrel_r).not_gt (reflectWord_strictMono hwyI hwyc hwxI hwxc hgt_xy)
                have hlt_r : rwx.1 < rwy.1 := reflectWord_strictMono hwxI hwxc hwyI hwyc hlt_xy
                obtain ⟨b', hb'_eq⟩ := rel_singleton_of_lt hrel_r hlt_r
                -- Since `rwx.1 = reflectWord wx.1` is a singleton, `wx.1` is a singleton `[b]`!
                have hwx_len : wx.1.val.length = 1 := by
                  have h1 : (reflectWord (fairI I₀ E₀ m n) a v.1 wx.1).val.length = 1 := by
                    change rwx.1.val.length = 1; rw [hb'_eq]; rfl
                  rw [reflectWord_val hwxI hwxc, List.length_map] at h1
                  exact h1
                rcases hwx_val : wx.1.val with _ | ⟨b, t⟩
                · rw [hwx_val] at hwx_len; cases hwx_len
                · rcases t with _ | ⟨_, _⟩
                  · have hb_eq : wx.1 = AddWord.singleton b := AddWord.ext hwx_val
                    have hbI : b ∈ fairI I₀ E₀ m n := hwxI b (hwx_val ▸ List.mem_cons_self ..)
                    have hbc : AddWord.singleton b < v.1 := hb_eq ▸ hwxc
                    by_cases hba : b < a
                    · have hfix_b : rwx.1 = wx.1 :=
                        reflectWord_fix_of_lt hwxI hwxc (hb_eq ▸ AddWord.singleton_lt_singleton.mpr hba)
                      rw [hfix_b] at hrel_r
                      have hrel_old := reflectStep_exact (fairStage_valid hV n) a v.1 L hwxI hrel_r
                      by_cases hya : wy.1 < AddWord.singleton a
                      · rwa [show rwy.1 = wy.1 from reflectWord_fix_of_lt hwyI hwyc hya] at hrel_old
                      · push Not at hya
                        -- `wy.1 ≥ [a]`, so `rwy.1 ≥ [gIdx a]`, so `hrel_old` gives `Rel (fairE n) wx.1 [a]`
                        have haJ : a ∈ reflectJ (fairI I₀ E₀ m n) a v.1 :=
                          Finset.mem_filter.mpr ⟨ha_n, le_rfl, ha_eq ▸ huv_lt⟩
                        have hga_le_rwy : AddWord.singleton
                            (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) a) ≤ rwy.1 := by
                          rw [← reflectWord_singleton ha_n (ha_eq ▸ huv_lt)]
                          rcases eq_or_lt_of_le hya with heq | hlt
                          · rw [heq]
                          · exact (reflectWord_strictMono (inDom_singleton ha_n) (ha_eq ▸ huv_lt)
                              hwyI hwyc hlt).le
                        have hrel_xa : Rel (fairE I₀ E₀ m n) wx.1 (AddWord.singleton a) := by
                          rcases Relation.ReflTransGen.cases_tail hrel_old with heq_r | ⟨z, h_prev, h_last⟩
                          · have hle_b : AddWord.singleton
                                (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) a) ≤
                                AddWord.singleton b := by
                              rw [← hb_eq, ← heq_r]; exact hga_le_rwy
                            have hga_le_b : gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) a ≤ b :=
                              AddWord.singleton_le_singleton.mp hle_b
                            exact False.elim ((belowSentinel_lt_gIdx (I := fairI I₀ E₀ m n) (a := a) haJ).not_ge
                              (hga_le_b.trans (le_belowSentinel hbI hba)))
                          · obtain ⟨q, hqE, rfl, hq1, hq2⟩ := h_last
                            have ha_le_q2 := singleton_le_of_gIdx_le haJ
                              ((fairStage_valid hV n).2 q hqE).2.1 (hga_le_rwy.trans hq2)
                            have hq1_le_a : AddWord.singleton q.1 ≤ AddWord.singleton a :=
                              (hq1.trans (reflectWord_lt_singleton hwyI hwyc).le)
                            exact Relation.ReflTransGen.tail h_prev ⟨q, hqE, rfl, hq1_le_a, ha_le_q2⟩
                        exact rel_trans hrel_xa (rel_between hrel_n hya hwyc.le)
                    · push Not at hba
                      have hbJ : b ∈ reflectJ (fairI I₀ E₀ m n) a v.1 :=
                        Finset.mem_filter.mpr ⟨hbI, hba, hbc⟩
                      have hrwx_eq : rwx.1 = AddWord.singleton
                          (gIdx (fairI I₀ E₀ m n) a (reflectJ (fairI I₀ E₀ m n) a v.1) b) := by
                        change reflectWord _ _ _ wx.1 = _
                        rw [hb_eq]; exact reflectWord_singleton hbI hbc
                      rw [hrwx_eq] at hrel_r
                      obtain ⟨w, hwI, hwc, hrel_bw, hrwy_le⟩ :=
                        reflectStep_rel_from_new (fairStage_valid hV n) hact hbJ hrel_r
                      have hwy_le_w : wy.1 ≤ w := by
                        by_contra hgt; push Not at hgt
                        exact hrwy_le.not_gt (reflectWord_strictMono hwI hwc hwyI hwyc hgt)
                      rw [hb_eq]
                      exact rel_between hrel_bw (hb_eq ▸ hlt_xy.le) hwy_le_w
                  · rw [hwx_val] at hwx_len; simp at hwx_len
          · -- `true = true → ∀ x y z ∈ F, x + y = z ↔ f x + f y = f z`
            intro _ x hx y hy z hz
            simp only [f, dif_pos hx, dif_pos hy, dif_pos hz]
            obtain ⟨hwxI, _, hwxc⟩ := hw_props x hx
            obtain ⟨hwyI, _, hwyc⟩ := hw_props y hy
            obtain ⟨hwzI, _, hwzc⟩ := hw_props z hz
            let wx := φ.symm ⟨x, hF_le_α x hx⟩
            let wy := φ.symm ⟨y, hF_le_α y hy⟩
            let wz := φ.symm ⟨z, hF_le_α z hz⟩
            let rwx : fairDom I₀ E₀ m := ⟨reflectWord (fairI I₀ E₀ m n) a v.1 wx.1, hstep_dom x hx⟩
            let rwy : fairDom I₀ E₀ m := ⟨reflectWord (fairI I₀ E₀ m n) a v.1 wy.1, hstep_dom y hy⟩
            let rwz : fairDom I₀ E₀ m := ⟨reflectWord (fairI I₀ E₀ m n) a v.1 wz.1, hstep_dom z hz⟩
            have hadd_le_m : AddWord.add rwx.1 rwy.1 ≤ m := by
              -- `rwx < [a]`, `rwy < [a]`, so `rwx + rwy < [a] ≤ m` (letters all `< a`)!
              have hlt_a : AddWord.add rwx.1 rwy.1 < AddWord.singleton a := by
                rw [AddWord.lt_singleton_iff]
                intro q hq
                rcases AddWord.mem_add_subset hq with hq1 | hq2
                · exact (AddWord.lt_singleton_iff.mp (reflectWord_lt_singleton hwxI hwxc)) q hq1
                · exact (AddWord.lt_singleton_iff.mp (reflectWord_lt_singleton hwyI hwyc)) q hq2
              exact hlt_a.le.trans (ha_eq ▸ u.2.1)
            have hφ_rsum := hφadd rwx rwy hadd_le_m
            constructor
            · intro hsum
              -- `x + y = z` implies `AddWord.add wx.1 wy.1 = wz.1`
              have hxy_le : AddWord.add wx.1 wy.1 ≤ m := by
                -- First show `AddWord.add wx.1 wy.1 ≤ wz.1 ≤ m`? Even simpler: use `evalWord` or `hφadd`!
                -- Wait: we know `x + y = z < (φ v).1 ≤ α`, so `AddWord.add wx.1 wy.1` might need `≤ m`
                -- before calling `hφadd`! Check: `x ≤ z` and `y ≤ z`, and if `AddWord.add wx.1 wy.1 > wz.1`,
                -- wait: `wz.1 < v.1 ≤ m`! Could `AddWord.add wx.1 wy.1 > m` while `x + y = z`?
                -- NO! By `hφadd` on `{u, v}`? Wait: `φ (wx + wy) = x + y = z` ONLY IF `wx + wy ≤ m`!
                -- Check: `wx.1 ≤ m`, `wy.1 ≤ m`, `x + y = z ≤ α`:
                -- Since `z = x + y` and `x ≤ z`, `y = z - x`, wait: `wx ≤ wz` so `sub wx wz` exists in `fairDom`!
                -- And `φ (sub wx wz) = z - x = y = φ wy`, so `sub wx wz = wy`, so `add wx wy = wz ≤ m`!!
                have hwx_le_wz : wx ≤ wz :=
                  φ.symm.le_iff_le.mpr (Subtype.mk_le_mk.mpr (hsum ▸ le_self_add))
                let d := AddWord.sub wx.1 wz.1
                have hd_add : AddWord.add wx.1 d = wz.1 := AddWord.add_sub_eq hwx_le_wz
                have hd_dom : d ∈ fairDom I₀ E₀ m := by
                  obtain ⟨hwzm, kz, hkz⟩ := wz.2
                  refine ⟨?_, kz, fun q hq => hkz q (AddWord.sub_mem_subset hq)⟩
                  obtain ⟨h_ω, _, hC_ω⟩ := patCover_fairOmega hV hC
                  obtain ⟨_, kx, hkx⟩ := wx.2
                  let K := max kx kz
                  have hwxK := inDom_mono (fairStage_mono (le_max_left kx kz)).1 hkx
                  have hwzK := inDom_mono (fairStage_mono (le_max_right kx kz)).1 hkz
                  have hdK : InDom (fairI I₀ E₀ m K) d := fun q hq => hwzK q (AddWord.sub_mem_subset hq)
                  have hd_le_wz : d ≤ wz.1 := by
                    by_contra hgt; push Not at hgt
                    have h1 := AddWord.evalWord_strictMono (hC_ω K).1 hwzK hdK hgt
                    have h2 : AddWord.evalWord h_ω wz.1 = AddWord.evalWord h_ω wx.1 + AddWord.evalWord h_ω d := by
                      rw [← hd_add, AddWord.evalWord_add (hC_ω K).1 hwxK hdK]
                    rw [h2] at h1; exact h1.not_ge le_add_self
                  exact hd_le_wz.trans hwzm
                have hsum_d := hφadd wx ⟨d, hd_dom⟩ (hd_add ▸ wz.2.1)
                have hsum_d' : (φ wz).1 = (φ wx).1 + (φ ⟨d, hd_dom⟩).1 := by
                  have heq_sub : (⟨AddWord.add wx.1 d, fairDom_add wx.2 hd_dom (hd_add ▸ wz.2.1)⟩ : fairDom I₀ E₀ m) = wz :=
                    Subtype.ext hd_add
                  rw [← heq_sub]; exact hsum_d
                have hd_eq_wy : (⟨d, hd_dom⟩ : fairDom I₀ E₀ m) = wy := by
                  apply φ.injective; apply Subtype.ext
                  have h1 : x + (φ ⟨d, hd_dom⟩).1 = x + (φ wy).1 := by
                    simpa [wx, wy, wz, hsum] using hsum_d'.symm
                  exact add_left_cancel h1
                have : AddWord.add wx.1 wy.1 = wz.1 := by
                  rw [← show d = wy.1 from congrArg Subtype.val hd_eq_wy]; exact hd_add
                rw [this]; exact wz.2.1
              have hxy_eq_z : AddWord.add wx.1 wy.1 = wz.1 := by
                have hsum_xy := hφadd wx wy hxy_le
                have heq_φ : (φ ⟨AddWord.add wx.1 wy.1, fairDom_add wx.2 wy.2 hxy_le⟩) = φ wz := by
                  apply Subtype.ext; rw [hsum_xy]; simpa [wx, wy, wz] using hsum
                exact congrArg Subtype.val (φ.injective heq_φ)
              rw [← hφ_rsum]
              exact congrArg (fun t => (φ t).1) (Subtype.ext (by
                change AddWord.add (reflectWord _ _ _ wx.1) (reflectWord _ _ _ wy.1) =
                  reflectWord _ _ _ wz.1
                rw [← reflectWord_add hwxI hwxc hwyI hwyc (hxy_eq_z ▸ hwzc), hxy_eq_z]))
            · intro hfsum
              rw [← hφ_rsum] at hfsum
              have hr_eq : AddWord.add rwx.1 rwy.1 = rwz.1 :=
                congrArg Subtype.val (φ.injective (Subtype.ext hfsum))
              -- Show `AddWord.add wx.1 wy.1 = wz.1` (by trichotomy / `reflectWord_add`!)
              -- Since `rwx ≤ rwz`, `wx ≤ wz`, so `d = sub wx wz ∈ fairDom` with `add wx d = wz < v`!
              have hwx_le_wz : wx ≤ wz := by
                have hrle : rwx ≤ rwz := by
                  rw [← φ.le_iff_le]; change (φ rwx).1 ≤ (φ rwz).1
                  rw [← hfsum, hφ_rsum]; exact le_self_add
                by_contra hgt; push Not at hgt
                exact hrle.not_gt (reflectWord_strictMono hwzI hwzc hwxI hwxc hgt)
              let d := AddWord.sub wx.1 wz.1
              have hd_add : AddWord.add wx.1 d = wz.1 := AddWord.add_sub_eq hwx_le_wz
              have hdI : InDom (fairI I₀ E₀ m n) d := fun q hq => hwzI q (AddWord.sub_mem_subset hq)
              have hd_le_wz : d ≤ wz.1 := by
                obtain ⟨h_ω, _, hC_ω⟩ := patCover_fairOmega hV hC
                by_contra hgt; push Not at hgt
                have h1 := AddWord.evalWord_strictMono (hC_ω n).1 hwzI hdI hgt
                have h2 : AddWord.evalWord h_ω wz.1 = AddWord.evalWord h_ω wx.1 + AddWord.evalWord h_ω d := by
                  rw [← hd_add, AddWord.evalWord_add (hC_ω n).1 hwxI hdI]
                rw [h2] at h1; exact h1.not_ge le_add_self
              have hdc : d < v.1 := lt_of_le_of_lt hd_le_wz hwzc
              have hrd_eq : AddWord.add rwx.1 (reflectWord (fairI I₀ E₀ m n) a v.1 d) = rwz.1 := by
                change AddWord.add (reflectWord _ _ _ wx.1) (reflectWord _ _ _ d) =
                  reflectWord _ _ _ wz.1
                rw [← reflectWord_add hwxI hwxc hdI hdc (hd_add ▸ hwzc), hd_add]
              have hd_eq_wy : d = wy.1 := by
                -- Both `reflectWord d` and `rwy.1` add to `rwx.1` to give `rwz.1`!
                have hrd_dom : reflectWord (fairI I₀ E₀ m n) a v.1 d ∈ fairDom I₀ E₀ m := by
                  refine ⟨(reflectWord_lt_singleton hdI hdc).le.trans (ha_eq ▸ u.2.1), n + 1, ?_⟩
                  rw [hIn1]; exact reflectWord_inDom hdI hdc
                have hadd_d_le : AddWord.add rwx.1 (reflectWord (fairI I₀ E₀ m n) a v.1 d) ≤ m :=
                  hrd_eq ▸ rwz.2.1
                have hsum1 := hφadd rwx ⟨reflectWord (fairI I₀ E₀ m n) a v.1 d, hrd_dom⟩ hadd_d_le
                have hsum1' : (φ rwz).1 = (φ rwx).1 + (φ ⟨reflectWord _ _ _ d, hrd_dom⟩).1 := by
                  have heq_sub : (⟨AddWord.add rwx.1 (reflectWord _ _ _ d),
                      fairDom_add rwx.2 hrd_dom hadd_d_le⟩ : fairDom I₀ E₀ m) = rwz :=
                    Subtype.ext hrd_eq
                  rw [← heq_sub]; exact hsum1
                have hr_eq_d : reflectWord (fairI I₀ E₀ m n) a v.1 d = rwy.1 := by
                  have hφ_eq : (φ ⟨reflectWord _ _ _ d, hrd_dom⟩).1 = (φ rwy).1 := by
                    have h1 : (φ rwx).1 + (φ ⟨reflectWord _ _ _ d, hrd_dom⟩).1 =
                        (φ rwx).1 + (φ rwy).1 := by rw [← hsum1', ← hfsum, hφ_rsum]
                    exact add_left_cancel h1
                  exact congrArg Subtype.val (φ.injective (Subtype.ext hφ_eq))
                by_contra hne_dy
                rcases lt_or_gt_of_ne hne_dy with hlt | hgt
                · exact (reflectWord_strictMono hdI hdc hwyI hwyc hlt).ne hr_eq_d
                · exact (reflectWord_strictMono hwyI hwyc hdI hdc hgt).ne hr_eq_d.symm
              have hxy_eq_z : AddWord.add wx.1 wy.1 = wz.1 := hd_eq_wy ▸ hd_add
              have hsum_xy := hφadd wx wy (hxy_eq_z ▸ wz.2.1)
              have heq_sub : (⟨AddWord.add wx.1 wy.1,
                  fairDom_add wx.2 wy.2 (hxy_eq_z ▸ wz.2.1)⟩ : fairDom I₀ E₀ m) = wz :=
                Subtype.ext hxy_eq_z
              rw [heq_sub] at hsum_xy
              simpa [wx, wy, wz] using hsum_xy.symm
      · -- (⇐) `Q1 1 (φ u).1 (φ v).1 → fairRel u.1 v.1`
        intro hq_uv
        rcases eq_or_ne u v with rfl | hne
        · exact ⟨0, rel_refl _ _⟩
        · have huv_le : (φ u).1 ≤ (φ v).1 := SoundAddHierarchy.r₁_le SoundAddHierarchy.R1Plus hq_uv
          have huv_lt : (φ u).1 < (φ v).1 :=
            lt_of_le_of_ne huv_le (fun h => hne (φ.injective (Subtype.ext h)))
          have hu_princ : Ordinal.IsPrincipal (· + ·) (φ u).1 :=
            SoundAddHierarchy.r₁_principal SoundAddHierarchy.R1Plus trivial trivial huv_lt hq_uv
          have hu_pos : 0 < (φ u).1 := by
            by_contra hle; push Not at hle
            have hu0 : (φ u).1 = 0 := le_antisymm hle zero_le
            rw [hu0] at hq_uv huv_lt
            have h0 := additive_rowOne_eq_of_zero_or_not_principal hQ1 le_rfl (Or.inl rfl) hq_uv
            exact huv_lt.ne h0.symm
          obtain ⟨a, ha_eq⟩ := singleton_of_principal_collapse hφ0 hφadd hu_pos hu_princ
          obtain ⟨_, n₁, hn₁⟩ := u.2
          obtain ⟨_, n₂, hn₂⟩ := v.2
          let n := max n₁ n₂
          have ha_n : a ∈ fairI I₀ E₀ m n :=
            (fairStage_mono (le_max_left n₁ n₂)).1 (hn₁ a (ha_eq ▸ List.mem_cons_self ..))
          have hv_n : InDom (fairI I₀ E₀ m n) v.1 :=
            inDom_mono (fairStage_mono (le_max_right n₁ n₂)).1 hn₂
          obtain ⟨c_max, hc_rel, hc_max, hc_form⟩ := rel_exists_max (fairE I₀ E₀ m n) a
          by_contra hnot_rel
          have hnot_n : ¬ Rel (fairE I₀ E₀ m n) (AddWord.singleton a) v.1 :=
            fun h => hnot_rel ⟨n, ha_eq ▸ h⟩
          have hc_lt_v : c_max < v.1 := by
            by_contra hge; push Not at hge
            exact hnot_n (rel_between hc_rel (ha_eq ▸ φ.le_iff_le.mp huv_le) hge)
          have hc_dom : InDom (fairI I₀ E₀ m n) c_max := by
            rcases hc_form with rfl | ⟨p, hpE, rfl⟩
            · exact inDom_singleton ha_n
            · exact ((fairStage_valid hV n).2 p hpE).2.1
          have hc_le_m : c_max ≤ m := hc_lt_v.le.trans v.2.1
          -- Piece 1 / Piece 2 partition relative to stage `n` and `a`:
          let InP1 : ℚ → Prop := fun x => ∃ y ∈ fairI I₀ E₀ m n, y < a ∧ x ≤ y
          haveI : DecidablePred InP1 := fun x => Classical.propDecidable (InP1 x)
          let SubI : ℕ → Finset ℚ := fun k =>
            (fairI I₀ E₀ m (n + k)).filter (fun x => AddWord.singleton x ≤ c_max)
          let SubE : ℕ → Finset (ℚ × W) := fun k =>
            (fairE I₀ E₀ m (n + k)).filter (fun p => ¬ InP1 p.1 ∧ p.2 ≤ c_max)
          have hSubI_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → SubI k₁ ⊆ SubI k₂ := by
            intro k₁ k₂ hk x hx
            simp only [SubI, Finset.mem_filter] at hx ⊢
            exact ⟨(fairStage_mono (Nat.add_le_add_left hk n)).1 hx.1, hx.2⟩
          have hSubE_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → SubE k₁ ⊆ SubE k₂ := by
            intro k₁ k₂ hk p hp
            simp only [SubE, Finset.mem_filter] at hp ⊢
            exact ⟨(fairStage_mono (Nat.add_le_add_left hk n)).2 hp.1, hp.2⟩
          -- `SubPatValid`: `(SubI k, SubE k, c_max)` is a valid pattern for every `k`
          have hSubValid : ∀ k, ValidPat (SubI k) (SubE k) c_max := by
            intro k
            refine ⟨?_, ?_⟩
            · intro q hq
              simp only [SubI, Finset.mem_filter]
              exact ⟨(fairStage_mono (Nat.le_add_right n k)).1 (hc_dom q hq),
                AddWord.singleton_le_of_mem hq⟩
            · intro p hp
              simp only [SubE, Finset.mem_filter] at hp
              have hvp := (fairStage_valid hV (n + k)).2 p hp.1
              refine ⟨Finset.mem_filter.mpr ⟨hvp.1, hvp.2.2.1.le.trans hp.2.2⟩, ?_, hvp.2.2.1, hp.2.2⟩
              intro q hq
              exact Finset.mem_filter.mpr ⟨hvp.2.1 q hq,
                (AddWord.singleton_le_of_mem hq).trans hp.2.2⟩
          -- `P2Bound`: every edge in `fairE (n + k)` from a `¬ InP1` letter `≤ c_max` stays `≤ c_max`
          have hP2Bound : ∀ k, ∀ p ∈ fairE I₀ E₀ m (n + k),
              ¬ InP1 p.1 → AddWord.singleton p.1 ≤ c_max → p.2 ≤ c_max := by
            intro k
            induction k with
            | zero =>
              intro p hp hnotP1 hp_le
              have hpI : p.1 ∈ fairI I₀ E₀ m n := (fairStage_valid hV n).2 p hp |>.1
              have ha_le_p1 : a ≤ p.1 := by
                by_contra hlt; push Not at hlt
                exact hnotP1 ⟨p.1, hpI, hlt, le_rfl⟩
              have hrel_ap1 : Rel (fairE I₀ E₀ m n) (AddWord.singleton a) (AddWord.singleton p.1) :=
                rel_between hc_rel (AddWord.singleton_le_singleton.mpr ha_le_p1) hp_le
              have hrel_p1p2 : Rel (fairE I₀ E₀ m n) (AddWord.singleton p.1) p.2 :=
                rel_of_mem hp ((fairStage_valid hV n).2 p hp).2.2.1.le
              exact hc_max p.2 (rel_trans hrel_ap1 hrel_p1p2)
            | succ k ih_k =>
              intro p hp hnotP1 hp_le
              have hstep_E : fairE I₀ E₀ m (n + (k + 1)) =
                  (reflectStep (fairI I₀ E₀ m (n + k)) (fairE I₀ E₀ m (n + k)) m
                    (fairQuery (n + k)).1 (fairQuery (n + k)).2.1 (fairQuery (n + k)).2.2).2 := rfl
              rw [hstep_E] at hp
              set b := (fairQuery (n + k)).1
              set d := (fairQuery (n + k)).2.1
              set L := (fairQuery (n + k)).2.2
              unfold reflectStep at hp
              split_ifs at hp with hact
              · rcases Finset.mem_union.mp hp with hp_old | hp_new
                · exact ih_k p hp_old hnotP1 hp_le
                · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp_new
                  obtain ⟨j, hjJ, w, ⟨hwB, _, hwd, _⟩, hp_eq⟩ := hp_new
                  have hp1_eq : p.1 = gIdx (fairI I₀ E₀ m (n + k)) b (reflectJ (fairI I₀ E₀ m (n + k)) b d) j := by
                    rw [← hp_eq]
                  have hp2_eq : p.2 = reflectWord (fairI I₀ E₀ m (n + k)) b d w := by
                    rw [← hp_eq]
                  have hp2_lt_b : p.2 < AddWord.singleton b := by
                    rw [hp2_eq]; exact reflectWord_lt_singleton (mem_wordsBounded_iff.mp hwB).1 hwd
                  have hb_le_c : AddWord.singleton b ≤ c_max := by
                    by_contra hlt; push Not at hlt
                    have hlt_all : ∀ q ∈ c_max.val, q < b := AddWord.lt_singleton_iff.mp hlt
                    have hp1_lt_c : ∀ q ∈ c_max.val, q < p.1 := by
                      intro q hq
                      have hqI : q ∈ fairI I₀ E₀ m (n + k) :=
                        (fairStage_mono (Nat.le_add_right n k)).1 (hc_dom q hq)
                      rw [hp1_eq]
                      exact lt_of_le_of_lt (le_belowSentinel hqI (hlt_all q hq))
                        (belowSentinel_lt_gIdx (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ)
                    have hc_lt_p1 : c_max < AddWord.singleton p.1 :=
                      AddWord.lt_singleton_iff.mpr hp1_lt_c
                    exact hp_le.not_gt hc_lt_p1
                  exact hp2_lt_b.le.trans hb_le_c
              · exact ih_k p hp hnotP1 hp_le
          -- Chain consequence of `hP2Bound`: any `Rel (fairE (n + k)) [b] d` with `¬ InP1 b` and `[b] ≤ c_max`
          -- stays `≤ c_max` and holds in `SubE k`.
          have hP2Rel : ∀ k {b : ℚ} {d : W}, ¬ InP1 b → AddWord.singleton b ≤ c_max →
              Rel (fairE I₀ E₀ m (n + k)) (AddWord.singleton b) d →
              d ≤ c_max ∧ Rel (SubE k) (AddWord.singleton b) d := by
            intro k b d hnotP1 hb_le hrel
            induction hrel with
            | refl => exact ⟨hb_le, rel_refl _ _⟩
            | @tail x y hbx hxy ih_r =>
              obtain ⟨hx_le, hrel_sub⟩ := ih_r
              obtain ⟨p, hpE, rfl, hp1, hp2⟩ := hxy
              have hb_le_p1 : b ≤ p.1 := AddWord.singleton_le_singleton.mp (rel_le hbx)
              have hnotP1_p : ¬ InP1 p.1 := fun ⟨z, hzI, hza, hpz⟩ =>
                hnotP1 ⟨z, hzI, hza, hb_le_p1.trans hpz⟩
              have hp2_le : p.2 ≤ c_max := hP2Bound k p hpE hnotP1_p hx_le
              have hp_sub : p ∈ SubE k := Finset.mem_filter.mpr ⟨hpE, hnotP1_p, hp2_le⟩
              exact ⟨hp2.trans hp2_le, Relation.ReflTransGen.tail hrel_sub ⟨p, hp_sub, rfl, hp1, hp2⟩⟩
          -- Base cover `h_0` at `k = 0` via `R1Plus.r₁_reflect`
          let L₀ : ℕ := c_max.val.length + (fairE I₀ E₀ m n).sup (fun p => p.2.val.length) + 1
          let W₀ : Finset W := (wordsBounded (fairI I₀ E₀ m n) L₀).filter (fun w => w ≤ c_max)
          have hW₀_dom : ∀ w ∈ W₀, w ∈ fairDom I₀ E₀ m := by
            intro w hw
            simp only [W₀, Finset.mem_filter] at hw
            exact ⟨hw.2.trans hc_le_m, n, (mem_wordsBounded_iff.mp hw.1).1⟩
          let F₀ : Finset O := W₀.attach.image (fun ⟨w, hw⟩ => (φ ⟨w, hW₀_dom w hw⟩).1)
          have hF₀_lt : ∀ x ∈ F₀, x < (φ v).1 := by
            intro x hx
            simp only [F₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
            obtain ⟨w, hw, rfl⟩ := hx
            have hw_lt_v : w < v.1 := lt_of_le_of_lt (Finset.mem_filter.mp hw).2 hc_lt_v
            exact φ.lt_iff_lt.mpr hw_lt_v
          obtain ⟨f, hf_lt, hf_fix, hf_ord, hf_r1, hf_add⟩ :=
            SoundAddHierarchy.r₁_reflect SoundAddHierarchy.R1Plus trivial trivial hq_uv F₀ hF₀_lt
          have hmem_W₀_zero : AddWord.zero ∈ W₀ := by
            simp only [W₀, Finset.mem_filter]
            exact ⟨mem_wordsBounded_iff.mpr ⟨inDom_zero _, Nat.zero_le _⟩, AddWord.zero_le _⟩
          have hmem_W₀_sing : ∀ {x : ℚ}, x ∈ SubI 0 → AddWord.singleton x ∈ W₀ := by
            intro x hx
            simp only [SubI, Finset.mem_filter] at hx
            simp only [W₀, Finset.mem_filter]
            refine ⟨mem_wordsBounded_iff.mpr ⟨inDom_singleton hx.1, ?_⟩, hx.2⟩
            change 1 ≤ L₀; omega
          have hmem_F₀ : ∀ {w : W} (hw : w ∈ W₀), (φ ⟨w, hW₀_dom w hw⟩).1 ∈ F₀ := by
            intro w hw
            exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
          have hf0 : f 0 = 0 := by
            have h0_mem : (0 : O) ∈ F₀ := by
              have := hmem_F₀ hmem_W₀_zero
              rwa [show (φ ⟨AddWord.zero, hW₀_dom AddWord.zero hmem_W₀_zero⟩).1 = 0 from hφ0] at this
            exact hf_fix 0 h0_mem hu_pos
          have hSubI0_dom : ∀ {x : ℚ}, x ∈ SubI 0 → AddWord.singleton x ∈ fairDom I₀ E₀ m :=
            fun hx => hW₀_dom _ (hmem_W₀_sing hx)
          -- Define `h_0 x = ω ^ (log ω (f (φ [x])))` on `SubI 0`
          let h_0 : ℚ → O := fun x =>
            if hx : x ∈ SubI 0 then
              Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 (f (φ ⟨AddWord.singleton x, hSubI0_dom hx⟩).1)
            else 0
          have hf_pos_sing : ∀ {x : ℚ} (hx : x ∈ SubI 0),
              0 < f (φ ⟨AddWord.singleton x, hSubI0_dom hx⟩).1 := by
            intro x hx
            have h0_mem : (0 : O) ∈ F₀ := by
              have := hmem_F₀ hmem_W₀_zero
              rwa [show (φ ⟨AddWord.zero, hW₀_dom AddWord.zero hmem_W₀_zero⟩).1 = 0 from hφ0] at this
            have hx_mem := hmem_F₀ (hmem_W₀_sing hx)
            have hpos_x := (principal_singleton_collapse hφ0 hφadd (hSubI0_dom hx)).1
            rw [← hf0]
            by_contra hle; push Not at hle
            have h1 := (hf_ord _ hx_mem _ h0_mem).mpr hle
            exact hpos_x.not_ge h1
          have hh0_P1 : ∀ {x : ℚ} (hx : x ∈ SubI 0), InP1 x →
              h_0 x = (φ ⟨AddWord.singleton x, hSubI0_dom hx⟩).1 := by
            intro x hx ⟨y, hyI, hya, hxy⟩
            simp only [h_0, dif_pos hx]
            have hxa : x < a := lt_of_le_of_lt hxy hya
            have hφx_lt : (φ ⟨AddWord.singleton x, hSubI0_dom hx⟩).1 < (φ u).1 :=
              φ.lt_iff_lt.mpr (by
                change AddWord.singleton x < u.1
                rw [ha_eq]; exact AddWord.singleton_lt_singleton.mpr hxa)
            rw [hf_fix _ (hmem_F₀ (hmem_W₀_sing hx)) hφx_lt]
            obtain ⟨hpos, hprinc⟩ := principal_singleton_collapse hφ0 hφadd (hSubI0_dom hx)
            rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hprinc) with h0 | ⟨e, he⟩
            · exact False.elim (hpos.ne' h0)
            · rw [← he, Ordinal.log_opow Ordinal.one_lt_omega0]
          have hh0_eval_le : ∀ (w : W) (hw : w ∈ W₀),
              AddWord.evalWord h_0 w ≤ f (φ ⟨w, hW₀_dom w hw⟩).1 := by
            intro w hw
            -- Induction on `w.val`
            rcases w with ⟨l, hp⟩
            induction l with
            | nil =>
              have h0_eq : (φ ⟨⟨[], hp⟩, hW₀_dom ⟨[], hp⟩ hw⟩).1 = 0 := hφ0
              rw [h0_eq, hf0]; exact le_rfl
            | cons q t ih_l =>
              have hpair_t : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp).2
              let w₁ : W := AddWord.singleton q
              let w₂ : W := ⟨t, hpair_t⟩
              have hq_sub0 : q ∈ SubI 0 := by
                have hw' := Finset.mem_filter.mp hw
                exact Finset.mem_filter.mpr ⟨(mem_wordsBounded_iff.mp hw'.1).1 q (List.mem_cons_self ..),
                  (AddWord.singleton_le_of_mem (w := ⟨q :: t, hp⟩) (List.mem_cons_self ..)).trans hw'.2⟩
              have hw₂_le_w : w₂ ≤ ⟨q :: t, hp⟩ := by
                cases t with
                | nil => exact AddWord.zero_le _
                | cons y r =>
                  have hqy : q ≥ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
                  rcases eq_or_lt_of_le hqy with rfl | hlt
                  · have haux : ∀ (z : ℚ) (l' : List ℚ), (z :: l').Pairwise (· ≥ ·) →
                        List.Lex (· < ·) l' (z :: l') := by
                      intro z l' hp'
                      induction l' generalizing z with
                      | nil => exact List.Lex.nil
                      | cons v l'' ih =>
                        have hzv : z ≥ v := (List.pairwise_cons.mp hp').1 v (List.mem_cons_self ..)
                        rcases eq_or_lt_of_le hzv with rfl | hlt'
                        · exact List.Lex.cons (ih v (List.pairwise_cons.mp hp').2)
                        · exact List.Lex.rel hlt'
                    exact le_of_lt (show w₂ < ⟨y :: y :: r, hp⟩ from haux y (y :: r) hp)
                  · exact le_of_lt (show w₂ < ⟨q :: y :: r, hp⟩ from List.Lex.rel hlt)
              have hw₂_W₀ : w₂ ∈ W₀ := by
                have hw' := Finset.mem_filter.mp hw
                refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨?_, ?_⟩, hw₂_le_w.trans hw'.2⟩
                · intro z hz; exact (mem_wordsBounded_iff.mp hw'.1).1 z (List.mem_cons_of_mem _ hz)
                · exact (Nat.le_succ _).trans (mem_wordsBounded_iff.mp hw'.1).2
              have hadd_eq : AddWord.add w₁ w₂ = ⟨q :: t, hp⟩ := by
                apply AddWord.ext
                cases t with
                | nil => simp [AddWord.add, w₁, w₂, AddWord.singleton]
                | cons y r =>
                  have hqy : y ≤ q := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
                  simp [AddWord.add, w₁, w₂, AddWord.singleton, hqy]
              have hφ_sum : (φ ⟨w₁, hW₀_dom w₁ (hmem_W₀_sing hq_sub0)⟩).1 +
                  (φ ⟨w₂, hW₀_dom w₂ hw₂_W₀⟩).1 = (φ ⟨⟨q :: t, hp⟩, hW₀_dom ⟨q :: t, hp⟩ hw⟩).1 := by
                have hs := hφadd ⟨w₁, hW₀_dom w₁ (hmem_W₀_sing hq_sub0)⟩ ⟨w₂, hW₀_dom w₂ hw₂_W₀⟩
                  (hadd_eq ▸ (Finset.mem_filter.mp hw).2.trans hc_le_m)
                have heq : (⟨AddWord.add w₁ w₂, fairDom_add (hW₀_dom w₁ (hmem_W₀_sing hq_sub0))
                    (hW₀_dom w₂ hw₂_W₀) (hadd_eq ▸ (Finset.mem_filter.mp hw).2.trans hc_le_m)⟩ :
                    fairDom I₀ E₀ m) = ⟨⟨q :: t, hp⟩, hW₀_dom ⟨q :: t, hp⟩ hw⟩ := Subtype.ext hadd_eq
                rw [heq] at hs; exact hs.symm
              have hf_sum : f (φ ⟨w₁, hW₀_dom w₁ (hmem_W₀_sing hq_sub0)⟩).1 +
                  f (φ ⟨w₂, hW₀_dom w₂ hw₂_W₀⟩).1 =
                  f (φ ⟨⟨q :: t, hp⟩, hW₀_dom ⟨q :: t, hp⟩ hw⟩).1 :=
                (hf_add _ (hmem_F₀ (hmem_W₀_sing hq_sub0)) _ (hmem_F₀ hw₂_W₀) _ (hmem_F₀ hw)).mp hφ_sum
              have hh0_le_f : h_0 q ≤ f (φ ⟨w₁, hW₀_dom w₁ (hmem_W₀_sing hq_sub0)⟩).1 := by
                simp only [h_0, dif_pos hq_sub0]
                exact Ordinal.opow_log_le_self Ordinal.omega0 (hf_pos_sing hq_sub0).ne'
              change h_0 q + AddWord.evalWord h_0 w₂ ≤ _
              rw [← hf_sum]
              exact add_le_add hh0_le_f (ih_l hpair_t hw₂_W₀)
          have hC₀ : PatCover SoundAddHierarchy.R1Plus (SubI 0) (SubE 0) c_max h_0 := by
            have h0_pos : ∀ x ∈ (SubI 0 : Set ℚ), 0 < h_0 x := by
              intro x hx
              have hx' : x ∈ SubI 0 := hx
              simp only [h_0, dif_pos hx']
              exact Ordinal.opow_pos _ Ordinal.omega0_pos
            have h0_log : ∀ x ∈ (SubI 0 : Set ℚ), ∀ y ∈ (SubI 0 : Set ℚ), x < y →
                Ordinal.log Ordinal.omega0 (h_0 x) < Ordinal.log Ordinal.omega0 (h_0 y) := by
              intro x hx y hy hxy
              have hx' : x ∈ SubI 0 := hx
              have hy' : y ∈ SubI 0 := hy
              simp only [h_0, dif_pos hx', dif_pos hy', Ordinal.log_opow Ordinal.one_lt_omega0]
              have hφ_lt : (φ ⟨AddWord.singleton x, hSubI0_dom hx'⟩).1 <
                  (φ ⟨AddWord.singleton y, hSubI0_dom hy'⟩).1 :=
                φ.lt_iff_lt.mpr (AddWord.singleton_lt_singleton.mpr hxy)
              have hφ_abs : (φ ⟨AddWord.singleton x, hSubI0_dom hx'⟩).1 +
                  (φ ⟨AddWord.singleton y, hSubI0_dom hy'⟩).1 =
                  (φ ⟨AddWord.singleton y, hSubI0_dom hy'⟩).1 :=
                Ordinal.isPrincipal_add_iff_add_left_eq_self.mp
                  (principal_singleton_collapse hφ0 hφadd (hSubI0_dom hy')).2 _ hφ_lt
              have hf_abs : f (φ ⟨AddWord.singleton x, hSubI0_dom hx'⟩).1 +
                  f (φ ⟨AddWord.singleton y, hSubI0_dom hy'⟩).1 =
                  f (φ ⟨AddWord.singleton y, hSubI0_dom hy'⟩).1 :=
                (hf_add _ (hmem_F₀ (hmem_W₀_sing hx')) _ (hmem_F₀ (hmem_W₀_sing hy'))
                  _ (hmem_F₀ (hmem_W₀_sing hy'))).mp hφ_abs
              exact log_lt_of_add_eq (hf_pos_sing hx') (hf_pos_sing hy') hf_abs
            refine ⟨⟨h0_pos, h0_log⟩, trivial, ?_⟩
            intro p hp
            have hp_f := Finset.mem_filter.mp hp
            have hp1_sub0 : p.1 ∈ SubI 0 := (hSubValid 0).2 p hp |>.1
            have hp2_W₀ : p.2 ∈ W₀ := by
              refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨((fairStage_valid hV n).2 p hp_f.1).2.1, ?_⟩, hp_f.2.2⟩
              have hlen : p.2.val.length ≤ (fairE I₀ E₀ m n).sup (fun q => q.2.val.length) :=
                Finset.le_sup (f := fun q : ℚ × W => q.2.val.length) hp_f.1
              omega
            have hlt : AddWord.singleton p.1 < p.2 := ((fairStage_valid hV n).2 p hp_f.1).2.2.1
            have hrel_p : fairRel I₀ E₀ m (AddWord.singleton p.1) p.2 :=
              ⟨n, rel_of_mem hp_f.1 hlt.le⟩
            have hp2_lt_ξ : (φ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩).1 < ξ := by
              rw [← hξ]
              exact φ.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (lt_of_le_of_lt hp_f.2.2 hc_lt_v))
            have hq_p : Q1 1 (φ ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).1
                (φ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩).1 :=
              (ih _ hp2_lt_ξ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩ rfl ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).mp hrel_p
            have hq_fp : Q1 1 (f (φ ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).1)
                (f (φ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩).1) :=
              (hf_r1 _ (hmem_F₀ (hmem_W₀_sing hp1_sub0)) _ (hmem_F₀ hp2_W₀)).mp hq_p
            have hfp_lt : f (φ ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).1 <
                f (φ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩).1 := by
              by_contra hge; push Not at hge
              exact (φ.lt_iff_lt.mpr hlt).not_ge
                ((hf_ord _ (hmem_F₀ hp2_W₀) _ (hmem_F₀ (hmem_W₀_sing hp1_sub0))).mpr hge)
            have hfp1_princ : Ordinal.IsPrincipal (· + ·)
                (f (φ ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).1) :=
              SoundAddHierarchy.r₁_principal SoundAddHierarchy.R1Plus trivial trivial hfp_lt hq_fp
            have hh0_p1_eq : h_0 p.1 = f (φ ⟨AddWord.singleton p.1, hSubI0_dom hp1_sub0⟩).1 := by
              simp only [h_0, dif_pos hp1_sub0]
              rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hfp1_princ) with h0 | ⟨e, he⟩
              · exact False.elim ((hf_pos_sing hp1_sub0).ne' h0)
              · rw [← he, Ordinal.log_opow Ordinal.one_lt_omega0]
            have hle1 : h_0 p.1 ≤ AddWord.evalWord h_0 p.2 := by
              rw [← AddWord.evalWord_singleton h_0 p.1]
              exact AddWord.evalWord_mono ⟨h0_pos, h0_log⟩
                (inDom_singleton hp1_sub0) ((hSubValid 0).2 p hp).2.1 hlt.le
            have hle2 : AddWord.evalWord h_0 p.2 ≤ f (φ ⟨p.2, hW₀_dom p.2 hp2_W₀⟩).1 :=
              hh0_eval_le p.2 hp2_W₀
            rw [hh0_p1_eq] at hle1 ⊢
            exact SoundAddHierarchy.r₁_between SoundAddHierarchy.R1Plus hq_fp hle1 hle2
          -- Inductive extension `h_k` on `(SubI k, SubE k, c_max)` agreeing with `φ [·]` on `InP1`
          have hSubI_dom : ∀ k {x : ℚ}, x ∈ SubI k → AddWord.singleton x ∈ fairDom I₀ E₀ m := by
            intro k x hx
            simp only [SubI, Finset.mem_filter] at hx
            exact ⟨hx.2.trans hc_le_m, n + k, inDom_singleton hx.1⟩
          have hstep_ext : ∀ (k : ℕ) (hk : ℚ → O),
              PatCover SoundAddHierarchy.R1Plus (SubI k) (SubE k) c_max hk →
              (∀ x (hx : x ∈ SubI k), InP1 x → hk x = (φ ⟨AddWord.singleton x, hSubI_dom k hx⟩).1) →
              ∃ hk' : ℚ → O,
                (∀ x ∈ SubI k, hk' x = hk x) ∧
                PatCover SoundAddHierarchy.R1Plus (SubI (k + 1)) (SubE (k + 1)) c_max hk' ∧
                (∀ x (hx : x ∈ SubI (k + 1)), InP1 x →
                  hk' x = (φ ⟨AddWord.singleton x, hSubI_dom (k + 1) hx⟩).1) := by
            intro k hk hCk hP1k
            set b := (fairQuery (n + k)).1
            set d := (fairQuery (n + k)).2.1
            set L := (fairQuery (n + k)).2.2
            have hstep_I : fairI I₀ E₀ m (n + (k + 1)) =
                (reflectStep (fairI I₀ E₀ m (n + k)) (fairE I₀ E₀ m (n + k)) m b d L).1 := rfl
            have hstep_E : fairE I₀ E₀ m (n + (k + 1)) =
                (reflectStep (fairI I₀ E₀ m (n + k)) (fairE I₀ E₀ m (n + k)) m b d L).2 := rfl
            by_cases hact : b ∈ fairI I₀ E₀ m (n + k) ∧ InDom (fairI I₀ E₀ m (n + k)) d ∧
                d ≤ m ∧ Rel (fairE I₀ E₀ m (n + k)) (AddWord.singleton b) d
            · have hI_eq : fairI I₀ E₀ m (n + (k + 1)) = fairI I₀ E₀ m (n + k) ∪
                  (reflectJ (fairI I₀ E₀ m (n + k)) b d).image
                    (gIdx (fairI I₀ E₀ m (n + k)) b (reflectJ (fairI I₀ E₀ m (n + k)) b d)) := by
                rw [hstep_I]; unfold reflectStep; rw [dif_pos hact]
              by_cases hbP1 : InP1 b
              · -- Case 1: `InP1 b` — all new letters satisfy `InP1`, and `SubE (k + 1) = SubE k`
                have hnew_P1 : ∀ x ∈ SubI (k + 1), x ∉ SubI k → InP1 x := by
                  intro x hx hx_not
                  simp only [SubI, Finset.mem_filter] at hx hx_not
                  rw [hI_eq] at hx
                  rcases Finset.mem_union.mp hx.1 with hx_old | hx_new
                  · exact False.elim (hx_not ⟨hx_old, hx.2⟩)
                  · simp only [Finset.mem_image] at hx_new
                    obtain ⟨j, hjJ, rfl⟩ := hx_new
                    obtain ⟨y₀, hy₀I, hy₀a, hby₀⟩ := hbP1
                    exact ⟨y₀, hy₀I, hy₀a, (gIdx_lt_a (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ).le.trans hby₀⟩
                have hSubE_eq : SubE (k + 1) = SubE k := by
                  ext p
                  simp only [SubE, Finset.mem_filter]
                  constructor
                  · intro ⟨hp, hnotP1, hle⟩
                    rw [hstep_E] at hp; unfold reflectStep at hp; rw [dif_pos hact] at hp
                    rcases Finset.mem_union.mp hp with hp_old | hp_new
                    · exact ⟨hp_old, hnotP1, hle⟩
                    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp_new
                      obtain ⟨j, hjJ, _, _, hp_eq⟩ := hp_new
                      obtain ⟨y₀, hy₀I, hy₀a, hby₀⟩ := hbP1
                      have hp1_P1 : InP1 p.1 := by
                        rw [← hp_eq]
                        exact ⟨y₀, hy₀I, hy₀a, (gIdx_lt_a (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ).le.trans hby₀⟩
                      exact False.elim (hnotP1 hp1_P1)
                  · intro ⟨hp, hnotP1, hle⟩
                    exact ⟨(fairStage_mono (Nat.le_succ (n + k))).2 hp, hnotP1, hle⟩
                let hk' : ℚ → O := fun x =>
                  if x ∈ SubI k then hk x
                  else if hx : x ∈ SubI (k + 1) then (φ ⟨AddWord.singleton x, hSubI_dom (k + 1) hx⟩).1
                  else 0
                have hagree : ∀ x ∈ SubI k, hk' x = hk x := fun x hx => if_pos hx
                have hP1k' : ∀ x (hx : x ∈ SubI (k + 1)), InP1 x →
                    hk' x = (φ ⟨AddWord.singleton x, hSubI_dom (k + 1) hx⟩).1 := by
                  intro x hx hxP1
                  by_cases hxk : x ∈ SubI k
                  · rw [hagree x hxk]; exact hP1k x hxk hxP1
                  · simp only [hk', if_neg hxk, dif_pos hx]
                refine ⟨hk', hagree, ?_, hP1k'⟩
                refine ⟨⟨?_, ?_⟩, trivial, ?_⟩
                · intro x hx
                  have hx' : x ∈ SubI (k + 1) := hx
                  by_cases hxk : x ∈ SubI k
                  · rw [hagree x hxk]; exact hCk.1.1 x hxk
                  · simp only [hk', if_neg hxk, dif_pos hx']
                    exact (principal_singleton_collapse hφ0 hφadd (hSubI_dom (k + 1) hx')).1
                · intro x hx y hy hxy
                  have hx' : x ∈ SubI (k + 1) := hx
                  have hy' : y ∈ SubI (k + 1) := hy
                  have hlog_φ : ∀ {z₁ z₂ : ℚ} (hz₁ : z₁ ∈ SubI (k + 1)) (hz₂ : z₂ ∈ SubI (k + 1)),
                      z₁ < z₂ →
                      Ordinal.log Ordinal.omega0 (φ ⟨AddWord.singleton z₁, hSubI_dom (k + 1) hz₁⟩).1 <
                      Ordinal.log Ordinal.omega0 (φ ⟨AddWord.singleton z₂, hSubI_dom (k + 1) hz₂⟩).1 := by
                    intro z₁ z₂ hz₁ hz₂ hzlt
                    obtain ⟨hp1, hpr1⟩ := principal_singleton_collapse hφ0 hφadd (hSubI_dom (k + 1) hz₁)
                    obtain ⟨hp2, hpr2⟩ := principal_singleton_collapse hφ0 hφadd (hSubI_dom (k + 1) hz₂)
                    exact log_lt_of_add_eq hp1 hp2
                      (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hpr2 _
                        (φ.lt_iff_lt.mpr (AddWord.singleton_lt_singleton.mpr hzlt)))
                  by_cases hxk : x ∈ SubI k <;> by_cases hyk : y ∈ SubI k
                  · rw [hagree x hxk, hagree y hyk]; exact hCk.1.2 x hxk y hyk hxy
                  · have hyP1 := hnew_P1 y hy' hyk
                    have hxP1 : InP1 x := by
                      obtain ⟨z, hzI, hza, hyz⟩ := hyP1; exact ⟨z, hzI, hza, hxy.le.trans hyz⟩
                    rw [hP1k' x hx' hxP1, hP1k' y hy' hyP1]
                    exact hlog_φ hx' hy' hxy
                  · have hxP1 := hnew_P1 x hx' hxk
                    by_cases hyP1 : InP1 y
                    · rw [hP1k' x hx' hxP1, hP1k' y hy' hyP1]
                      exact hlog_φ hx' hy' hxy
                    · obtain ⟨y₀, hy₀I, hy₀a, hxy₀⟩ := hxP1
                      have hy₀_subk : y₀ ∈ SubI k :=
                        Finset.mem_filter.mpr ⟨(fairStage_mono (Nat.le_add_right n k)).1 hy₀I,
                          (AddWord.singleton_lt_singleton.mpr hy₀a).le.trans (rel_le hc_rel)⟩
                      have hy₀_lt_y : y₀ < y := by
                        by_contra hge; push Not at hge
                        exact hyP1 ⟨y₀, hy₀I, hy₀a, hge⟩
                      have h1 : Ordinal.log Ordinal.omega0 (hk' x) ≤ Ordinal.log Ordinal.omega0 (hk' y₀) := by
                        rw [hP1k' x hx' ⟨y₀, hy₀I, hy₀a, hxy₀⟩,
                          hP1k' y₀ (hSubI_mono (Nat.le_succ k) hy₀_subk) ⟨y₀, hy₀I, hy₀a, le_rfl⟩]
                        exact Ordinal.log_mono_right Ordinal.omega0
                          (φ.le_iff_le.mpr (AddWord.singleton_le_singleton.mpr hxy₀))
                      have h2 : Ordinal.log Ordinal.omega0 (hk' y₀) < Ordinal.log Ordinal.omega0 (hk' y) := by
                        rw [hagree y₀ hy₀_subk, hagree y hyk]
                        exact hCk.1.2 y₀ hy₀_subk y hyk hy₀_lt_y
                      exact lt_of_le_of_lt h1 h2
                  · rw [hP1k' x hx' (hnew_P1 x hx' hxk), hP1k' y hy' (hnew_P1 y hy' hyk)]
                    exact hlog_φ hx' hy' hxy
                · intro p hp
                  rw [hSubE_eq] at hp
                  have hp_v := (hSubValid k).2 p hp
                  rw [hagree p.1 hp_v.1,
                    AddWord.evalWord_congr (fun q hq => hagree q (hp_v.2.1 q hq))]
                  exact hCk.2.2 p hp
              · by_cases hbc : AddWord.singleton b ≤ c_max
                · -- Case 3: `¬ InP1 b ∧ [b] ≤ c_max` — reflect inside `(SubI k, SubE k, c_max)` via `patCover_reflectStep`
                  obtain ⟨hd_le_c, hrel_sub⟩ := hP2Rel k hbP1 hbc hact.2.2.2
                  have hJ_eq : reflectJ (SubI k) b d = reflectJ (fairI I₀ E₀ m (n + k)) b d := by
                    ext x
                    simp only [reflectJ, SubI, Finset.mem_filter]
                    constructor
                    · intro ⟨⟨hxI, _⟩, hbx, hxd⟩; exact ⟨hxI, hbx, hxd⟩
                    · intro ⟨hxI, hbx, hxd⟩; exact ⟨⟨hxI, hxd.le.trans hd_le_c⟩, hbx, hxd⟩
                  have hBS_eq : belowSentinel (SubI k) b = belowSentinel (fairI I₀ E₀ m (n + k)) b := by
                    unfold belowSentinel
                    have hfilt : (SubI k).filter (· < b) = (fairI I₀ E₀ m (n + k)).filter (· < b) := by
                      ext x
                      simp only [SubI, Finset.mem_filter]
                      constructor
                      · intro ⟨⟨hxI, _⟩, hxb⟩; exact ⟨hxI, hxb⟩
                      · intro ⟨hxI, hxb⟩
                        exact ⟨⟨hxI, (AddWord.singleton_lt_singleton.mpr hxb).le.trans hbc⟩, hxb⟩
                    rw [hfilt]
                  have hgIdx_eq : ∀ j, gIdx (SubI k) b (reflectJ (SubI k) b d) j =
                      gIdx (fairI I₀ E₀ m (n + k)) b (reflectJ (fairI I₀ E₀ m (n + k)) b d) j := by
                    intro j; unfold gIdx; rw [hBS_eq, hJ_eq]
                  have hact_sub : b ∈ SubI k ∧ InDom (SubI k) d ∧ d ≤ c_max ∧
                      Rel (SubE k) (AddWord.singleton b) d := by
                    refine ⟨Finset.mem_filter.mpr ⟨hact.1, hbc⟩, ?_, hd_le_c, hrel_sub⟩
                    intro q hq
                    exact Finset.mem_filter.mpr ⟨hact.2.1 q hq,
                      (AddWord.singleton_le_of_mem hq).trans hd_le_c⟩
                  obtain ⟨hk', hCk'_step, hagree⟩ :=
                    patCover_reflectStep (hSubValid k) hCk b d L
                  have hSubI_step : SubI (k + 1) = (reflectStep (SubI k) (SubE k) c_max b d L).1 := by
                    ext x
                    simp only [SubI, Finset.mem_filter]
                    rw [hI_eq]
                    unfold reflectStep; rw [dif_pos hact_sub]
                    simp only [Finset.mem_union, Finset.mem_image]
                    constructor
                    · intro ⟨hxU, hxc⟩
                      rcases hxU with hx_old | ⟨j, hjJ, rfl⟩
                      · exact Or.inl (Finset.mem_filter.mpr ⟨hx_old, hxc⟩)
                      · refine Or.inr ⟨j, hJ_eq.symm ▸ hjJ, hgIdx_eq j⟩
                    · intro hxR
                      rcases hxR with hx_old | ⟨j, hjJ, rfl⟩
                      · have := Finset.mem_filter.mp hx_old
                        exact ⟨Or.inl this.1, this.2⟩
                      · have hjJ' : j ∈ reflectJ (fairI I₀ E₀ m (n + k)) b d := hJ_eq ▸ hjJ
                        refine ⟨Or.inr ⟨j, hjJ', (hgIdx_eq j).symm⟩, ?_⟩
                        rw [hgIdx_eq j]
                        exact (AddWord.singleton_lt_singleton.mpr
                          (gIdx_lt_a (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ')).le.trans hbc
                  have hSubE_step : SubE (k + 1) ⊆ (reflectStep (SubI k) (SubE k) c_max b d L).2 := by
                    intro p hp
                    simp only [SubE, Finset.mem_filter] at hp
                    rw [hstep_E] at hp; unfold reflectStep at hp; rw [dif_pos hact] at hp
                    unfold reflectStep; rw [dif_pos hact_sub]
                    rcases Finset.mem_union.mp hp.1 with hp_old | hp_new
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_old, hp.2.1, hp.2.2⟩)
                    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp_new
                      obtain ⟨j, hjJ, w, ⟨hwB, hjw, hwd, hrel_jw⟩, hp_eq⟩ := hp_new
                      have hj_notP1 : ¬ InP1 j := fun ⟨z, hzI, hza, hjz⟩ =>
                        hbP1 ⟨z, hzI, hza, (reflectJ_ge hjJ).trans hjz⟩
                      have hj_le_c : AddWord.singleton j ≤ c_max :=
                        (reflectJ_singleton_lt hjJ).le.trans hd_le_c
                      have hrel_jw_sub : Rel (SubE k) (AddWord.singleton j) w :=
                        (hP2Rel k hj_notP1 hj_le_c hrel_jw).2
                      have hwB_sub : w ∈ wordsBounded (SubI k) L := by
                        have h1 := mem_wordsBounded_iff.mp hwB
                        refine mem_wordsBounded_iff.mpr ⟨?_, h1.2⟩
                        intro q hq
                        exact Finset.mem_filter.mpr ⟨h1.1 q hq,
                          (AddWord.singleton_le_of_mem hq).trans (hwd.le.trans hd_le_c)⟩
                      have hrw_eq : reflectWord (SubI k) b d w =
                          reflectWord (fairI I₀ E₀ m (n + k)) b d w := by
                        apply AddWord.ext
                        rw [reflectWord_val (mem_wordsBounded_iff.mp hwB_sub).1 hwd,
                          reflectWord_val (mem_wordsBounded_iff.mp hwB).1 hwd]
                        apply List.map_congr_left
                        intro q _
                        exact hgIdx_eq q
                      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hJ_eq.symm ▸ hjJ, ?_⟩)
                      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB_sub, hjw, hwd, hrel_jw_sub⟩, ?_⟩
                      rw [hgIdx_eq j, hrw_eq]; exact hp_eq
                  have hCk' : PatCover SoundAddHierarchy.R1Plus (SubI (k + 1)) (SubE (k + 1)) c_max hk' := by
                    rw [hSubI_step]
                    exact ⟨hCk'_step.1, hCk'_step.2.1, fun p hp => hCk'_step.2.2 p (hSubE_step hp)⟩
                  have hP1k' : ∀ x (hx : x ∈ SubI (k + 1)), InP1 x →
                      hk' x = (φ ⟨AddWord.singleton x, hSubI_dom (k + 1) hx⟩).1 := by
                    intro x hx hxP1
                    have hxk : x ∈ SubI k := by
                      rw [hSubI_step] at hx; unfold reflectStep at hx; rw [dif_pos hact_sub] at hx
                      rcases Finset.mem_union.mp hx with hx_old | hx_new
                      · exact hx_old
                      · simp only [Finset.mem_image] at hx_new
                        obtain ⟨j, hjJ, rfl⟩ := hx_new
                        obtain ⟨y₀, hy₀I, hy₀a, hxy₀⟩ := hxP1
                        have hy₀_lt_b : y₀ < b := by
                          by_contra hge; push Not at hge
                          exact hbP1 ⟨y₀, hy₀I, hy₀a, hge⟩
                        have hy₀_subk : y₀ ∈ SubI k :=
                          Finset.mem_filter.mpr ⟨(fairStage_mono (Nat.le_add_right n k)).1 hy₀I,
                            (AddWord.singleton_lt_singleton.mpr hy₀_lt_b).le.trans hbc⟩
                        exact False.elim ((belowSentinel_lt_gIdx (I := SubI k) (a := b) hjJ).not_ge
                          (hxy₀.trans (le_belowSentinel hy₀_subk hy₀_lt_b)))
                    rw [hagree x hxk]; exact hP1k x hxk hxP1
                  exact ⟨hk', hagree, hCk', hP1k'⟩
                · -- Case 2: `c_max < [b]` — no new letter is `≤ c_max`, so `SubI` and `SubE` are unchanged
                  push Not at hbc
                  have hSubI_eq : SubI (k + 1) = SubI k := by
                    ext x
                    simp only [SubI, Finset.mem_filter]
                    rw [hI_eq]
                    constructor
                    · intro ⟨hxU, hxc⟩
                      rcases Finset.mem_union.mp hxU with hx_old | hx_new
                      · exact ⟨hx_old, hxc⟩
                      · simp only [Finset.mem_image] at hx_new
                        obtain ⟨j, hjJ, rfl⟩ := hx_new
                        have hc_lt : c_max < AddWord.singleton
                            (gIdx (fairI I₀ E₀ m (n + k)) b (reflectJ (fairI I₀ E₀ m (n + k)) b d) j) := by
                          rw [AddWord.lt_singleton_iff]
                          intro q hq
                          have hqI : q ∈ fairI I₀ E₀ m (n + k) :=
                            (fairStage_mono (Nat.le_add_right n k)).1 (hc_dom q hq)
                          have hqb : q < b := AddWord.lt_singleton_iff.mp hbc q hq
                          exact lt_of_le_of_lt (le_belowSentinel hqI hqb)
                            (belowSentinel_lt_gIdx (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ)
                        exact False.elim (hxc.not_gt hc_lt)
                    · intro ⟨hx_old, hxc⟩
                      exact ⟨Finset.mem_union_left _ hx_old, hxc⟩
                  have hSubE_eq : SubE (k + 1) = SubE k := by
                    ext p
                    simp only [SubE, Finset.mem_filter]
                    constructor
                    · intro ⟨hp, hnotP1, hle⟩
                      rw [hstep_E] at hp; unfold reflectStep at hp; rw [dif_pos hact] at hp
                      rcases Finset.mem_union.mp hp with hp_old | hp_new
                      · exact ⟨hp_old, hnotP1, hle⟩
                      · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp_new
                        obtain ⟨j, hjJ, w, ⟨hwB, hjw, hwd, hrel_jw⟩, hp_eq⟩ := hp_new
                        have hp1_le_c : AddWord.singleton p.1 ≤ c_max := by
                          have hp1_le_p2 : AddWord.singleton p.1 ≤ p.2 := by
                            have hp_in : p ∈ fairE I₀ E₀ m (n + (k + 1)) := by
                              rw [hstep_E]; unfold reflectStep; rw [dif_pos hact]
                              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjJ,
                                Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB, hjw, hwd, hrel_jw⟩, hp_eq⟩⟩)
                            exact ((fairStage_valid hV (n + (k + 1))).2 p hp_in).2.2.1.le
                          exact hp1_le_p2.trans hle
                        have hc_lt : c_max < AddWord.singleton p.1 := by
                          rw [← hp_eq, AddWord.lt_singleton_iff]
                          intro q hq
                          have hqI : q ∈ fairI I₀ E₀ m (n + k) :=
                            (fairStage_mono (Nat.le_add_right n k)).1 (hc_dom q hq)
                          have hqb : q < b := AddWord.lt_singleton_iff.mp hbc q hq
                          exact lt_of_le_of_lt (le_belowSentinel hqI hqb)
                            (belowSentinel_lt_gIdx (I := fairI I₀ E₀ m (n + k)) (a := b) hjJ)
                        exact False.elim (hp1_le_c.not_gt hc_lt)
                    · intro ⟨hp, hnotP1, hle⟩
                      exact ⟨(fairStage_mono (Nat.le_succ (n + k))).2 hp, hnotP1, hle⟩
                  refine ⟨hk, fun _ _ => rfl, hSubI_eq ▸ hSubE_eq ▸ hCk, ?_⟩
                  intro x hx hxP1
                  exact hP1k x (hSubI_eq ▸ hx) hxP1
            · -- `¬ hact`: `fairStage (n + k + 1) = fairStage (n + k)`
              have hI_eq : fairI I₀ E₀ m (n + (k + 1)) = fairI I₀ E₀ m (n + k) := by
                rw [hstep_I]; unfold reflectStep; rw [dif_neg hact]
              have hE_eq : fairE I₀ E₀ m (n + (k + 1)) = fairE I₀ E₀ m (n + k) := by
                rw [hstep_E]; unfold reflectStep; rw [dif_neg hact]
              have hSubI_eq : SubI (k + 1) = SubI k := by simp only [SubI, hI_eq]
              have hSubE_eq : SubE (k + 1) = SubE k := by simp only [SubE, hE_eq]
              refine ⟨hk, fun _ _ => rfl, hSubI_eq ▸ hSubE_eq ▸ hCk, ?_⟩
              intro x hx hxP1
              exact hP1k x (hSubI_eq ▸ hx) hxP1
          -- Build the coherent chain `hSeq : ℕ → { hk : ℚ → O // ... }` by recursion
          let Inv : ℕ → (ℚ → O) → Prop := fun k hk =>
            PatCover SoundAddHierarchy.R1Plus (SubI k) (SubE k) c_max hk ∧
            (∀ x (hx : x ∈ SubI k), InP1 x → hk x = (φ ⟨AddWord.singleton x, hSubI_dom k hx⟩).1)
          let hSeq : (k : ℕ) → { hk : ℚ → O // Inv k hk } := fun k =>
            Nat.rec ⟨h_0, hC₀, fun x hx => hh0_P1 hx⟩
              (fun j prev =>
                let ex := hstep_ext j prev.1 prev.2.1 prev.2.2
                ⟨Classical.choose ex, (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2⟩)
              k
          have hSeq_step : ∀ j x, x ∈ SubI j → (hSeq (j + 1)).1 x = (hSeq j).1 x := by
            intro j x hx
            exact (Classical.choose_spec (hstep_ext j (hSeq j).1 (hSeq j).2.1 (hSeq j).2.2)).1 x hx
          have hSeq_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x ∈ SubI k₁, (hSeq k₂).1 x = (hSeq k₁).1 x := by
            intro k₁ k₂ hk
            induction hk with
            | refl => intro _ _; rfl
            | @step m' hkm ih_m =>
              intro x hx
              rw [hSeq_step m' x (hSubI_mono hkm hx), ih_m x hx]
          let h_ω' : ℚ → O := fun x =>
            if hx : ∃ k, x ∈ SubI k then (hSeq (Classical.choose hx)).1 x else 0
          have h_ω'_eq : ∀ k x, x ∈ SubI k → h_ω' x = (hSeq k).1 x := by
            intro k x hx
            have hex : ∃ j, x ∈ SubI j := ⟨k, hx⟩
            simp only [h_ω', dif_pos hex]
            let j := Classical.choose hex
            have hj : x ∈ SubI j := Classical.choose_spec hex
            rcases le_total j k with hjk | hkj
            · exact (hSeq_mono hjk x hj).symm
            · exact hSeq_mono hkj x hx
          -- Strictly monotone embedding `ψ : Set.Iic (φ u).1 → O` via `evalWord h_ω'`
          let ψ : Set.Iic (φ u).1 → O := fun x =>
            AddWord.evalWord h_ω' (φ.symm ⟨x.1, Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp x.2) (φ u).2)⟩).1
          have hψ_strict : StrictMono ψ := by
            intro x₁ x₂ hlt
            let w₁ := φ.symm ⟨x₁.1, Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp x₁.2) (φ u).2)⟩
            let w₂ := φ.symm ⟨x₂.1, Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp x₂.2) (φ u).2)⟩
            have hw_lt : w₁.1 < w₂.1 := φ.symm.lt_iff_lt.mpr hlt
            have hw₁_le_c : w₁.1 ≤ c_max := by
              have h1 : w₁ ≤ u := by
                rw [← φ.le_iff_le]; change (φ w₁).1 ≤ (φ u).1; simpa [w₁] using Set.mem_Iic.mp x₁.2
              exact le_trans h1 (ha_eq ▸ rel_le hc_rel)
            have hw₂_le_c : w₂.1 ≤ c_max := by
              have h2 : w₂ ≤ u := by
                rw [← φ.le_iff_le]; change (φ w₂).1 ≤ (φ u).1; simpa [w₂] using Set.mem_Iic.mp x₂.2
              exact le_trans h2 (ha_eq ▸ rel_le hc_rel)
            obtain ⟨_, k₁, hk₁⟩ := w₁.2
            obtain ⟨_, k₂, hk₂⟩ := w₂.2
            let K := max k₁ k₂
            have hw₁K : InDom (SubI K) w₁.1 := fun q hq =>
              Finset.mem_filter.mpr ⟨(fairStage_mono (le_trans (le_max_left k₁ k₂) (Nat.le_add_left K n))).1 (hk₁ q hq),
                (AddWord.singleton_le_of_mem hq).trans hw₁_le_c⟩
            have hw₂K : InDom (SubI K) w₂.1 := fun q hq =>
              Finset.mem_filter.mpr ⟨(fairStage_mono (le_trans (le_max_right k₁ k₂) (Nat.le_add_left K n))).1 (hk₂ q hq),
                (AddWord.singleton_le_of_mem hq).trans hw₂_le_c⟩
            change AddWord.evalWord h_ω' w₁.1 < AddWord.evalWord h_ω' w₂.1
            rw [AddWord.evalWord_congr (fun q hq => h_ω'_eq K q (hw₁K q hq)),
              AddWord.evalWord_congr (fun q hq => h_ω'_eq K q (hw₂K q hq))]
            exact AddWord.evalWord_strictMono (hSeq K).2.1.1 hw₁K hw₂K hw_lt
          have hle_ψ := le_of_strictMono_Iic hψ_strict ⟨(φ u).1, Set.mem_Iic.mpr le_rfl⟩
          have ha_sub0 : a ∈ SubI 0 := Finset.mem_filter.mpr ⟨ha_n, rel_le hc_rel⟩
          have hψ_top : ψ ⟨(φ u).1, Set.mem_Iic.mpr le_rfl⟩ = h_0 a := by
            simp only [ψ]
            have hsymm_u : (φ.symm ⟨(φ u).1, (φ u).2⟩).1 = AddWord.singleton a := by
              have : φ.symm ⟨(φ u).1, (φ u).2⟩ = u := by simp
              rw [this, ha_eq]
            rw [hsymm_u, AddWord.evalWord_singleton, h_ω'_eq 0 a ha_sub0]
            rfl
          rw [hψ_top] at hle_ψ
          have hh0_a_lt : h_0 a < (φ u).1 := by
            simp only [h_0, dif_pos ha_sub0]
            have h1 : Ordinal.omega0 ^ Ordinal.log Ordinal.omega0
                (f (φ ⟨AddWord.singleton a, hSubI0_dom ha_sub0⟩).1) ≤
                f (φ ⟨AddWord.singleton a, hSubI0_dom ha_sub0⟩).1 :=
              Ordinal.opow_log_le_self Ordinal.omega0 (hf_pos_sing ha_sub0).ne'
            have h2 : f (φ ⟨AddWord.singleton a, hSubI0_dom ha_sub0⟩).1 < (φ u).1 :=
              hf_lt _ (hmem_F₀ (hmem_W₀_sing ha_sub0))
            exact lt_of_le_of_lt h1 h2
          exact hh0_a_lt.not_ge hle_ψ
  exact fun u v => hmain (φ v).1 v rfl u

end FairReflection

/-! ### 4. Additive Order-1 Core, Unique Isominimal Realizations, and `Core(R₁⁺) = Iio μ` -/

section AdditiveCore

/-- Canonical `Rows` view of a `SoundAddHierarchy B`: row `0` is `≤`, row `1` is `B.r₁`. -/
def SoundAddHierarchy.toRows (B : SoundAddHierarchy) : Rows :=
  fun k x y => if k = 0 then x ≤ y else if k = 1 then B.r₁ x y else False

/-- A finite tuple `f : Fin k → O` realizes the additive order-1 signed diagram `d` inside `B`. -/
def RealizesAddIn (B : SoundAddHierarchy) {k : ℕ} (d : SignedDiagram 1 k) (f : Fin k → O) : Prop :=
  StrictMono f ∧ (∀ i, f i ∈ B.dom) ∧ AddClosed (Set.range f) ∧
    signedDiagram B.toRows 1 true f = d

/-- Pointwise-minimal (`B`-isominimal) realization of `d` inside `B`. -/
def IsominimalIn (B : SoundAddHierarchy) {k : ℕ} (d : SignedDiagram 1 k) (f : Fin k → O) : Prop :=
  RealizesAddIn B d f ∧ ∀ g, RealizesAddIn B d g → g ≤ f → g = f

/-- The additive order-1 core of `B`: union of ranges of all `B`-isominimal realizations. -/
def addCore (B : SoundAddHierarchy) : Set O :=
  {x | ∃ (k : ℕ) (d : SignedDiagram 1 k) (f : Fin k → O), IsominimalIn B d f ∧ x ∈ Set.range f}

theorem ofPresents_toRows_iff {R : Rows} {m : ℕ} (hR : presents (· ≤ m) true R) (hm : 1 ≤ m)
    {k : ℕ} (hk : k ≤ 1) (x y : O) :
    (SoundAddHierarchy.ofPresents hR hm).toRows k x y ↔ R k x y := by
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp [SoundAddHierarchy.toRows, hR.1]
  · simp [SoundAddHierarchy.toRows, SoundAddHierarchy.ofPresents]

theorem signedDiagram_ofPresents_eq {R : Rows} {m : ℕ} (hR : presents (· ≤ m) true R) (hm : 1 ≤ m)
    {k : ℕ} (f : Fin k → O) :
    signedDiagram (SoundAddHierarchy.ofPresents hR hm).toRows 1 true f = signedDiagram R 1 true f := by
  apply Prod.ext
  · funext j i₁ i₂
    have hj : j.val ≤ 1 := Nat.le_of_lt_succ j.isLt
    change decide ((SoundAddHierarchy.ofPresents hR hm).toRows j (f i₁) (f i₂)) =
      decide (R j (f i₁) (f i₂))
    simp [ofPresents_toRows_iff hR hm hj]
  · rfl

theorem realizesAddIn_ofPresents_iff {R : Rows} {m : ℕ} (hR : presents (· ≤ m) true R) (hm : 1 ≤ m)
    {k : ℕ} {d : SignedDiagram 1 k} {f : Fin k → O} :
    RealizesAddIn (SoundAddHierarchy.ofPresents hR hm) d f ↔ RealizesSigned R 1 true d f := by
  rw [RealizesAddIn, RealizesSigned, signedDiagram_ofPresents_eq hR hm]
  simp [SoundAddHierarchy.ofPresents]

theorem isominimalIn_ofPresents_iff {R : Rows} {m : ℕ} (hR : presents (· ≤ m) true R) (hm : 1 ≤ m)
    {k : ℕ} {d : SignedDiagram 1 k} {f : Fin k → O} :
    IsominimalIn (SoundAddHierarchy.ofPresents hR hm) d f ↔ SignedMinimal R 1 true d f := by
  simp only [IsominimalIn, SignedMinimal, realizesAddIn_ofPresents_iff hR hm]

theorem addCore_ofPresents_eq_sourceCore {R : Rows} {m : ℕ} (hR : presents (· ≤ m) true R)
    (hm : 1 ≤ m) :
    addCore (SoundAddHierarchy.ofPresents hR hm) = sourceCore 1 true R := by
  ext x
  simp only [addCore, sourceCore, Set.mem_setOf_eq, isominimalIn_ofPresents_iff hR hm]

theorem addCore_R1Plus_eq_sourceCore :
    addCore SoundAddHierarchy.R1Plus = sourceCore 1 true Q1 :=
  addCore_ofPresents_eq_sourceCore hQ1 le_rfl

/-- Helper: in any `SoundAddHierarchy B`, `0` can only `r₁`-relate to `0`. -/
theorem SoundAddHierarchy.r₁_zero_eq (B : SoundAddHierarchy) {y : O} (hy : y ∈ B.dom)
    (h0y : B.r₁ 0 y) : y = 0 := by
  by_contra hne
  have hy_pos : 0 < y := pos_iff_ne_zero.mpr hne
  obtain ⟨c, _, hc_lt, _, _, _⟩ :=
    B.r₁_reflect B.zero_mem hy h0y {0} (by intro z hz; simp at hz; subst hz; exact hy_pos)
  exact (not_lt_of_ge (Ordinal.zero_le (c 0))) (hc_lt 0 (Finset.mem_singleton_self 0))

/-- Helper: if `RealizesAddIn B₁ d f` and `RealizesAddIn B₂ d g`, then `f` and `g` satisfy the
exact same `0`, `+`, and `r₁` atomic formulas. -/
theorem realizesAddIn_atomic_iff {B₁ B₂ : SoundAddHierarchy} {k : ℕ} {d : SignedDiagram 1 k}
    {f g : Fin k → O} (hf : RealizesAddIn B₁ d f) (hg : RealizesAddIn B₂ d g) :
    (∀ i j, B₁.r₁ (f i) (f j) ↔ B₂.r₁ (g i) (g j)) ∧
    (∀ i, f i = 0 ↔ g i = 0) ∧
    (∀ i j l, f i + f j = f l ↔ g i + g j = g l) := by
  have heq : signedDiagram B₁.toRows 1 true f = signedDiagram B₂.toRows 1 true g :=
    hf.2.2.2.trans hg.2.2.2.symm
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun p => p.2.1) heq
  have h3 := congrArg (fun p => p.2.2) heq
  refine ⟨fun i j => ?_, fun i => ?_, fun i j l => ?_⟩
  · have e := congrFun (congrFun (congrFun h1 ⟨1, by decide⟩) i) j
    change decide (B₁.toRows 1 (f i) (f j)) = decide (B₂.toRows 1 (g i) (g j)) at e
    simp only [SoundAddHierarchy.toRows, one_ne_zero, ↓reduceIte] at e
    exact decide_eq_decide.mp e
  · have e := congrFun h2 i
    change (true && decide (f i = 0)) = (true && decide (g i = 0)) at e
    simp only [Bool.true_and] at e
    exact decide_eq_decide.mp e
  · have e := congrFun (congrFun (congrFun h3 i) j) l
    change (true && decide (f i + f j = f l)) = (true && decide (g i + g j = g l)) at e
    simp only [Bool.true_and] at e
    exact decide_eq_decide.mp e

/-- Helper: if `¬ IsPrincipal (· + ·) x` and `0 < x`, then `x` splits as `a + b = x` with `a, b < x`. -/
theorem exists_add_split_of_not_principal {x : O} (hx0 : 0 < x) (hnp : ¬ IsPrincipal (· + ·) x) :
    ∃ a b : O, a < x ∧ b < x ∧ a + b = x := by
  let a : O := (ω : O) ^ log ω x
  have ha_pos : 0 < a := opow_pos _ omega0_pos
  have ha_le : a ≤ x := opow_log_le_self ω hx0.ne'
  have ha_lt : a < x := lt_of_le_of_ne ha_le (fun h => hnp (h ▸ isPrincipal_add_omega0_opow (log ω x)))
  refine ⟨a, x - a, ha_lt, ?_, Ordinal.add_sub_cancel_of_le ha_le⟩
  by_contra hge; push Not at hge
  have hsub_eq : x - a = x := le_antisymm (Ordinal.sub_le_self x a) hge
  have habs : a + x = x := by
    conv_lhs => rw [← hsub_eq]
    exact Ordinal.add_sub_cancel_of_le ha_le
  have hlog_lt := log_lt_of_add_eq_right ha_pos habs
  have hlog_a : log ω a = log ω x := Ordinal.log_opow one_lt_omega0 (log ω x)
  exact lt_irrefl _ (hlog_a ▸ hlog_lt)

/-- Helper: for any `RealizesAddIn B d f` with `0 < k`, extract a finite valid pattern
`(I₀, E₀, m)` covered by `f` in `B`, along with words `wordOf : Fin k → W` whose evaluation
matches `g` for EVERY `RealizesAddIn B' d g`. -/
theorem extractPattern {B : SoundAddHierarchy} {k : ℕ} (hk : 0 < k)
    {d : SignedDiagram 1 k} {f : Fin k → O} (hf : RealizesAddIn B d f) :
    ∃ (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) (wordOf : Fin k → W),
      ValidPat I₀ E₀ m ∧
      (∀ q ∈ I₀, AddWord.singleton q ≤ m) ∧
      (∀ p ∈ E₀, ∃ i j : Fin k, (i.val : ℚ) = p.1 ∧ wordOf j = p.2 ∧ i < j ∧ B.r₁ (f i) (f j)) ∧
      (∀ i, InDom I₀ (wordOf i) ∧ wordOf i ≤ m) ∧
      (∀ i j, Rel E₀ (wordOf i) (wordOf j) ↔ B.r₁ (f i) (f j)) ∧
      (∀ (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g →
        let h_g : ℚ → O := fun q => if h : ∃ i : Fin k, (i.val : ℚ) = q then g (Classical.choose h) else 0
        PatCover B' I₀ E₀ m h_g ∧ ∀ i, AddWord.evalWord h_g (wordOf i) = g i) := by
  let P_idx : Finset (Fin k) := Finset.univ.filter (fun i => 0 < f i ∧ IsPrincipal (· + ·) (f i))
  let I₀ : Finset ℚ := P_idx.image (fun i : Fin k => (i.val : ℚ))
  let hOf : (Fin k → O) → ℚ → O := fun g q =>
    if h : ∃ i : Fin k, (i.val : ℚ) = q then g (Classical.choose h) else 0
  have hhOf_val : ∀ (g : Fin k → O) (i : Fin k), hOf g (i.val : ℚ) = g i := by
    intro g i
    have hex : ∃ j : Fin k, (j.val : ℚ) = (i.val : ℚ) := ⟨i, rfl⟩
    simp only [hOf, dif_pos hex]
    congr 1
    exact Fin.ext (Nat.cast_injective (Classical.choose_spec hex))
  have hP_g : ∀ {B' : SoundAddHierarchy} {g : Fin k → O}, RealizesAddIn B' d g →
      ∀ i ∈ P_idx, 0 < g i ∧ IsPrincipal (· + ·) (g i) := by
    intro B' g hg i hi
    obtain ⟨_, h0_iff, hadd_iff⟩ := realizesAddIn_atomic_iff hf hg
    have hi' := (Finset.mem_filter.mp hi).2
    have hgi_pos : 0 < g i := pos_iff_ne_zero.mpr (fun h0 => hi'.1.ne' ((h0_iff i).mpr h0))
    refine ⟨hgi_pos, ?_⟩
    by_contra hnp
    obtain ⟨a, b, ha, hb, hab⟩ := exists_add_split_of_not_principal hgi_pos hnp
    obtain ⟨a', ⟨i₁, rfl⟩, b', ⟨i₂, rfl⟩, ha', hb', hab'⟩ :=
      hg.2.2.1 (g i) ⟨i, rfl⟩ ⟨a, b, ha, hb, hab⟩
    have hi₁ : i₁ < i := hg.1.lt_iff_lt.mp ha'
    have hi₂ : i₂ < i := hg.1.lt_iff_lt.mp hb'
    have hf_add : f i₁ + f i₂ = f i := (hadd_iff i₁ i₂ i).mpr hab'
    exact (hi'.2 (hf.1 hi₁) (hf.1 hi₂)).ne hf_add
  have hlog_g : ∀ {B' : SoundAddHierarchy} {g : Fin k → O}, RealizesAddIn B' d g →
      AddWord.IsLogStrictOn (hOf g) (I₀ : Set ℚ) := by
    intro B' g hg
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [hhOf_val]
      exact (hP_g hg i hi).1
    · intro q₁ hq₁ q₂ hq₂ hlt
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hq₂
      rw [hhOf_val, hhOf_val]
      have hi_lt : i₁ < i₂ := by
        change i₁.val < i₂.val
        exact Nat.cast_lt.mp hlt
      exact log_lt_of_lt_principal (hP_g hg i₁ hi₁).1 (hP_g hg i₂ hi₂).2 (hg.1 hi_lt)
  -- Construct `wordOf i` by well-founded induction on `f i`
  have hex_word : ∀ (ξ : O) (i : Fin k), f i = ξ →
      ∃ w : W, InDom I₀ w ∧
        ∀ (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g →
          AddWord.evalWord (hOf g) w = g i := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro i hfi
      by_cases h0 : f i = 0
      · refine ⟨AddWord.zero, inDom_zero I₀, fun B' g hg => ?_⟩
        have hg0 := (realizesAddIn_atomic_iff hf hg).2.1 i |>.mp h0
        simp [AddWord.evalWord_zero, hg0]
      · have hpos : 0 < f i := pos_iff_ne_zero.mpr h0
        by_cases hp : IsPrincipal (· + ·) (f i)
        · have hiP : i ∈ P_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hp⟩
          refine ⟨AddWord.singleton (i.val : ℚ), ?_, fun B' g _ => ?_⟩
          · intro q hq
            simp only [AddWord.singleton, List.mem_singleton] at hq
            subst hq; exact Finset.mem_image.mpr ⟨i, hiP, rfl⟩
          · rw [AddWord.evalWord_singleton, hhOf_val]
        · obtain ⟨a, b, ha, hb, hab⟩ := exists_add_split_of_not_principal hpos hp
          obtain ⟨a', ⟨i₁, rfl⟩, b', ⟨i₂, rfl⟩, ha', hb', hab'⟩ :=
            hf.2.2.1 (f i) ⟨i, rfl⟩ ⟨a, b, ha, hb, hab⟩
          obtain ⟨w₁, hw₁_dom, hw₁_ev⟩ := ih (f i₁) (hfi ▸ ha') i₁ rfl
          obtain ⟨w₂, hw₂_dom, hw₂_ev⟩ := ih (f i₂) (hfi ▸ hb') i₂ rfl
          refine ⟨AddWord.add w₁ w₂, inDom_add hw₁_dom hw₂_dom, fun B' g hg => ?_⟩
          rw [AddWord.evalWord_add (hlog_g hg) hw₁_dom hw₂_dom, hw₁_ev B' g hg, hw₂_ev B' g hg]
          exact (realizesAddIn_atomic_iff hf hg).2.2 i₁ i₂ i |>.mp hab'
  let wordOf : Fin k → W := fun i => Classical.choose (hex_word (f i) i rfl)
  have hword_dom : ∀ i, InDom I₀ (wordOf i) := fun i => (Classical.choose_spec (hex_word (f i) i rfl)).1
  have hword_ev : ∀ i (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g →
      AddWord.evalWord (hOf g) (wordOf i) = g i :=
    fun i => (Classical.choose_spec (hex_word (f i) i rfl)).2
  have hword_lt_iff : ∀ i j, wordOf i < wordOf j ↔ i < j := by
    intro i j
    constructor
    · intro hlt
      exact hf.1.lt_iff_lt.mp (by
        rw [← hword_ev i B f hf, ← hword_ev j B f hf]
        exact AddWord.evalWord_strictMono (hlog_g hf) (hword_dom i) (hword_dom j) hlt)
    · intro hlt
      rcases lt_trichotomy (wordOf i) (wordOf j) with h | h | h
      · exact h
      · have heq := congrArg (AddWord.evalWord (hOf f)) h
        rw [hword_ev i B f hf, hword_ev j B f hf] at heq
        exact False.elim ((hf.1 hlt).ne heq)
      · have hgt := AddWord.evalWord_strictMono (hlog_g hf) (hword_dom j) (hword_dom i) h
        rw [hword_ev i B f hf, hword_ev j B f hf] at hgt
        exact False.elim ((hf.1 hlt).asymm hgt)
  have hword_le_iff : ∀ i j, wordOf i ≤ wordOf j ↔ i ≤ j := by
    intro i j
    rw [← not_lt, ← not_lt, hword_lt_iff]
  have hword_sing : ∀ i ∈ P_idx, wordOf i = AddWord.singleton (i.val : ℚ) := by
    intro i hi
    have hsing_dom : InDom I₀ (AddWord.singleton (i.val : ℚ)) := by
      intro q hq; simp only [AddWord.singleton, List.mem_singleton] at hq
      subst hq; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rcases lt_trichotomy (wordOf i) (AddWord.singleton (i.val : ℚ)) with h | h | h
    · have hlt := AddWord.evalWord_strictMono (hlog_g hf) (hword_dom i) hsing_dom h
      rw [hword_ev i B f hf, AddWord.evalWord_singleton, hhOf_val] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · exact h
    · have hlt := AddWord.evalWord_strictMono (hlog_g hf) hsing_dom (hword_dom i) h
      rw [hword_ev i B f hf, AddWord.evalWord_singleton, hhOf_val] at hlt
      exact False.elim (lt_irrefl _ hlt)
  let topIdx : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  let m : W := wordOf topIdx
  have hword_le_m : ∀ i, wordOf i ≤ m := fun i =>
    (hword_le_iff i topIdx).mpr (Nat.le_sub_one_of_lt i.isLt)
  have hI0_le_m : ∀ q ∈ I₀, AddWord.singleton q ≤ m := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    rw [← hword_sing i hi]
    exact hword_le_m i
  let E₀ : Finset (ℚ × W) :=
    ((P_idx ×ˢ (Finset.univ : Finset (Fin k))).filter (fun p => p.1 < p.2 ∧ B.r₁ (f p.1) (f p.2))).image
      (fun p => ((p.1.val : ℚ), wordOf p.2))
  have hV : ValidPat I₀ E₀ m := by
    refine ⟨hword_dom topIdx, ?_⟩
    intro e he
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hij_prod, hij_lt, _⟩ := Finset.mem_filter.mp hij
    have hiP : i ∈ P_idx := (Finset.mem_product.mp hij_prod).1
    refine ⟨Finset.mem_image.mpr ⟨i, hiP, rfl⟩, hword_dom j, ?_, hword_le_m j⟩
    rw [← hword_sing i hiP]
    exact (hword_lt_iff i j).mpr hij_lt
  have hC_g : ∀ (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g →
      PatCover B' I₀ E₀ m (hOf g) := by
    intro B' g hg
    refine ⟨hlog_g hg, ?_, ?_⟩
    · rw [hword_ev topIdx B' g hg]; exact hg.2.1 topIdx
    · intro e he
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨_, _, hr₁⟩ := Finset.mem_filter.mp hij
      rw [hhOf_val, hword_ev j B' g hg]
      exact (realizesAddIn_atomic_iff hf hg).1 i j |>.mp hr₁
  have hrel_iff : ∀ i j, Rel E₀ (wordOf i) (wordOf j) ↔ B.r₁ (f i) (f j) := by
    intro i j
    constructor
    · intro hrel
      have h := patCover_rel hV (hC_g B f hf) (hword_dom i) (hword_dom j) (hword_le_m j) hrel
      rwa [hword_ev i B f hf, hword_ev j B f hf] at h
    · intro hr₁
      rcases eq_or_ne i j with rfl | hne
      · exact rel_refl E₀ _
      · have hle : f i ≤ f j := B.r₁_le hr₁
        have hij : i < j := lt_of_le_of_ne (hf.1.le_iff_le.mp hle) hne
        have hlt : f i < f j := hf.1 hij
        have hfi_pos : 0 < f i := by
          by_contra h0; push Not at h0
          have hfi0 : f i = 0 := nonpos_iff_eq_zero.mp h0
          have hfj0 := B.r₁_zero_eq (hf.2.1 j) (hfi0 ▸ hr₁)
          rw [hfi0, hfj0] at hlt
          exact lt_irrefl _ hlt
        have hfi_prin : IsPrincipal (· + ·) (f i) :=
          B.r₁_principal (hf.2.1 i) (hf.2.1 j) hlt hr₁
        have hiP : i ∈ P_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi_pos, hfi_prin⟩
        rw [hword_sing i hiP]
        have hmem : ((i.val : ℚ), wordOf j) ∈ E₀ := Finset.mem_image.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiP, Finset.mem_univ j⟩, hij, hr₁⟩, rfl⟩
        exact rel_of_mem hmem (by rw [← hword_sing i hiP]; exact ((hword_lt_iff i j).mpr hij).le)
  have hE0_spec : ∀ p ∈ E₀, ∃ i j : Fin k, (i.val : ℚ) = p.1 ∧ wordOf j = p.2 ∧ i < j ∧ B.r₁ (f i) (f j) := by
    intro p hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hij_lt, hr₁⟩ := Finset.mem_filter.mp hij
    exact ⟨i, j, rfl, rfl, hij_lt, hr₁⟩
  exact ⟨I₀, E₀, m, wordOf, hV, hI0_le_m, hE0_spec, fun i => ⟨hword_dom i, hword_le_m i⟩, hrel_iff,
    fun B' g hg => ⟨hC_g B' g hg, fun i => hword_ev i B' g hg⟩⟩

/-- Helper: if `φ : fairDom I₀ E₀ m ≃o Set.Iic α` preserves `0, +` and `hC : PatCover B I₀ E₀ m h₀`,
then `(φ u).1 + (φ v).1 ≤ α` implies `AddWord.add u.1 v.1 ≤ m`. -/
theorem fairCollapse_add_le_m {B : SoundAddHierarchy} {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)}
    {m : W} {α : O} (hV : ValidPat I₀ E₀ m) {h₀ : ℚ → O} (hC : PatCover B I₀ E₀ m h₀)
    (φ : fairDom I₀ E₀ m ≃o Set.Iic α)
    (hφm : (φ ⟨m, ⟨le_rfl, 0, hV.1⟩⟩).1 = α)
    (hφadd : ∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
      (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1)
    (u v : fairDom I₀ E₀ m) (hle : (φ u).1 + (φ v).1 ≤ α) :
    AddWord.add u.1 v.1 ≤ m := by
  by_contra hgt; push Not at hgt
  obtain ⟨h_ω, _, hC_ω⟩ := patCover_fairOmega hV hC
  let d_w : W := AddWord.sub u.1 m
  have hd_eq : AddWord.add u.1 d_w = m := AddWord.add_sub_eq u.2.1
  have hd_in0 : InDom I₀ d_w := fun q hq => hV.1 q (AddWord.sub_mem_subset hq)
  obtain ⟨_, n_u, hn_u⟩ := u.2
  obtain ⟨_, n_v, hn_v⟩ := v.2
  let N := max n_u n_v
  have huN : InDom (fairI I₀ E₀ m N) u.1 := inDom_mono (fairStage_mono (le_max_left _ _)).1 hn_u
  have hvN : InDom (fairI I₀ E₀ m N) v.1 := inDom_mono (fairStage_mono (le_max_right _ _)).1 hn_v
  have hdN : InDom (fairI I₀ E₀ m N) d_w := inDom_mono (fairStage_mono (Nat.zero_le N)).1 hd_in0
  have hd_le_m : d_w ≤ m := by
    by_contra hdm; push Not at hdm
    have hlt1 := AddWord.evalWord_strictMono (hC_ω N).1 (inDom_mono (fairStage_mono (Nat.zero_le N)).1 hV.1) hdN hdm
    have hle2 : AddWord.evalWord h_ω d_w ≤ AddWord.evalWord h_ω m := by
      rw [← hd_eq, AddWord.evalWord_add (hC_ω N).1 huN hdN]
      exact le_add_self
    exact hlt1.not_ge hle2
  have hd_dom : d_w ∈ fairDom I₀ E₀ m := ⟨hd_le_m, 0, hd_in0⟩
  have hd_lt_v : d_w < v.1 := by
    by_contra hv_le; push Not at hv_le
    have hlt_ev := AddWord.evalWord_strictMono (hC_ω N).1
      (inDom_mono (fairStage_mono (Nat.zero_le N)).1 hV.1) (inDom_add huN hvN) hgt
    rw [← hd_eq, AddWord.evalWord_add (hC_ω N).1 huN hdN,
      AddWord.evalWord_add (hC_ω N).1 huN hvN] at hlt_ev
    have hle_ev := AddWord.evalWord_mono (hC_ω N).1 hvN hdN hv_le
    exact hlt_ev.not_ge (add_le_add_right hle_ev _)
  have hsum_eq : (φ u).1 + (φ ⟨d_w, hd_dom⟩).1 = α := by
    have hle_m : AddWord.add u.1 d_w ≤ m := hd_eq ▸ le_rfl
    rw [← hφadd u ⟨d_w, hd_dom⟩ hle_m]
    have hsub : (⟨AddWord.add u.1 d_w, fairDom_add u.2 hd_dom hle_m⟩ : fairDom I₀ E₀ m) =
        ⟨m, ⟨le_rfl, 0, hV.1⟩⟩ := Subtype.ext hd_eq
    rw [hsub, hφm]
  have hlt_ord : (φ ⟨d_w, hd_dom⟩).1 < (φ v).1 := φ.lt_iff_lt.mpr hd_lt_v
  have hα_lt : α < (φ u).1 + (φ v).1 :=
    lt_of_eq_of_lt hsum_eq.symm (add_lt_add_left hlt_ord (φ u).1)
  exact hα_lt.not_ge hle

/-- Helper: build the collapse realization `(I₀, E₀, m, wordOf, α, φ, f_star)` from any
`RealizesAddIn B d f` with `0 < k`. -/
theorem collapseRealization_props {B : SoundAddHierarchy} {k : ℕ} (hk : 0 < k)
    {d : SignedDiagram 1 k} {f : Fin k → O} (hf : RealizesAddIn B d f) :
    ∃ (I₀ : Finset ℚ) (E₀ : Finset (ℚ × W)) (m : W) (wordOf : Fin k → W) (hV : ValidPat I₀ E₀ m)
      (α : O) (φ : fairDom I₀ E₀ m ≃o Set.Iic α) (f_star : Fin k → O),
      (∀ q ∈ I₀, AddWord.singleton q ≤ m) ∧
      (∀ p ∈ E₀, ∃ i j : Fin k, (i.val : ℚ) = p.1 ∧ wordOf j = p.2 ∧ i < j ∧ B.r₁ (f i) (f j)) ∧
      (∀ i, InDom I₀ (wordOf i) ∧ wordOf i ≤ m) ∧
      (let h_f : ℚ → O := fun q => if h : ∃ i : Fin k, (i.val : ℚ) = q then f (Classical.choose h) else 0
       PatCover B I₀ E₀ m h_f ∧ ∀ i, AddWord.evalWord h_f (wordOf i) = f i) ∧
      (φ ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩).1 = 0 ∧
      (φ ⟨m, ⟨le_rfl, 0, hV.1⟩⟩).1 = α ∧
      (∀ (u v : fairDom I₀ E₀ m) (huv : AddWord.add u.1 v.1 ≤ m),
        (φ ⟨AddWord.add u.1 v.1, fairDom_add u.2 v.2 huv⟩).1 = (φ u).1 + (φ v).1) ∧
      (∀ u v : fairDom I₀ E₀ m, fairRel I₀ E₀ m u.1 v.1 ↔ Q1 1 (φ u).1 (φ v).1) ∧
      (∀ i, f_star i ≤ α) ∧
      RealizesAddIn SoundAddHierarchy.R1Plus d f_star ∧
      (∀ (B' : SoundAddHierarchy) (h₀ : ℚ → O), PatCover B' I₀ E₀ m h₀ →
        ∀ i, f_star i ≤ AddWord.evalWord h₀ (wordOf i)) ∧
      (∀ (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g → f_star ≤ g) := by
  obtain ⟨I₀, E₀, m, wordOf, hV, hI0_le_m, hE0_spec, hword_in, hrel_iff, hcover_all⟩ := extractPattern hk hf
  obtain ⟨hC_f, hev_f⟩ := hcover_all B f hf
  obtain ⟨α, φ, hφ0, hφm, hφadd, hφrel⟩ := fairCollapse_iso_R1 hV hC_f
  let wMem : ∀ i : Fin k, wordOf i ∈ fairDom I₀ E₀ m :=
    fun i => ⟨(hword_in i).2, 0, (hword_in i).1⟩
  let f_star : Fin k → O := fun i => (φ ⟨wordOf i, wMem i⟩).1
  let h_f : ℚ → O := fun q => if h : ∃ i : Fin k, (i.val : ℚ) = q then f (Classical.choose h) else 0
  have hword_lt_iff : ∀ i j, wordOf i < wordOf j ↔ i < j := by
    intro i j
    constructor
    · intro hlt
      exact hf.1.lt_iff_lt.mp (by
        rw [← hev_f i, ← hev_f j]
        exact AddWord.evalWord_strictMono hC_f.1 (hword_in i).1 (hword_in j).1 hlt)
    · intro hlt
      rcases lt_trichotomy (wordOf i) (wordOf j) with h | h | h
      · exact h
      · have heq := congrArg (AddWord.evalWord h_f) h
        rw [hev_f i, hev_f j] at heq
        exact False.elim ((hf.1 hlt).ne heq)
      · have hgt := AddWord.evalWord_strictMono hC_f.1 (hword_in j).1 (hword_in i).1 h
        rw [hev_f i, hev_f j] at hgt
        exact False.elim ((hf.1 hlt).asymm hgt)
  have hf_star_strict : StrictMono f_star := fun i j hij =>
    φ.lt_iff_lt.mpr ((hword_lt_iff i j).mpr hij)
  have hf_star_0 : ∀ i, f_star i = 0 ↔ f i = 0 := by
    intro i
    constructor
    · intro h0
      have hw0 : (⟨wordOf i, wMem i⟩ : fairDom I₀ E₀ m) =
          ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ :=
        φ.injective (Subtype.ext (h0.trans hφ0.symm))
      have hw0' : wordOf i = AddWord.zero := congrArg Subtype.val hw0
      rw [← hev_f i, hw0', AddWord.evalWord_zero]
    · intro h0
      have hw0 : wordOf i = AddWord.zero := by
        rcases eq_or_ne (wordOf i) AddWord.zero with h | hne
        · exact h
        · have hpos : AddWord.zero < wordOf i := lt_of_le_of_ne (AddWord.zero_le _) hne.symm
          have hlt := AddWord.evalWord_strictMono hC_f.1 (inDom_zero I₀) (hword_in i).1 hpos
          rw [AddWord.evalWord_zero, hev_f i, h0] at hlt
          exact False.elim (lt_irrefl _ hlt)
      have hsub : (⟨wordOf i, wMem i⟩ : fairDom I₀ E₀ m) =
          ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ := Subtype.ext hw0
      change (φ ⟨wordOf i, wMem i⟩).1 = 0
      rw [hsub, hφ0]
  have hf_star_add : ∀ i j l, f_star i + f_star j = f_star l ↔ f i + f j = f l := by
    intro i j l
    constructor
    · intro hadd
      have hle_α : (φ ⟨wordOf i, wMem i⟩).1 + (φ ⟨wordOf j, wMem j⟩).1 ≤ α :=
        hadd.le.trans (φ ⟨wordOf l, wMem l⟩).2
      have hadd_le_m := fairCollapse_add_le_m hV hC_f φ hφm hφadd
        ⟨wordOf i, wMem i⟩ ⟨wordOf j, wMem j⟩ hle_α
      have heq_sub : (⟨AddWord.add (wordOf i) (wordOf j),
          fairDom_add (wMem i) (wMem j) hadd_le_m⟩ : fairDom I₀ E₀ m) = ⟨wordOf l, wMem l⟩ := by
        apply φ.injective
        apply Subtype.ext
        rw [hφadd ⟨wordOf i, wMem i⟩ ⟨wordOf j, wMem j⟩ hadd_le_m]
        exact hadd
      have heq_w : AddWord.add (wordOf i) (wordOf j) = wordOf l := congrArg Subtype.val heq_sub
      rw [← hev_f i, ← hev_f j, ← hev_f l, ← AddWord.evalWord_add hC_f.1 (hword_in i).1 (hword_in j).1,
        heq_w]
    · intro hadd
      have heq_w : AddWord.add (wordOf i) (wordOf j) = wordOf l := by
        rcases lt_trichotomy (AddWord.add (wordOf i) (wordOf j)) (wordOf l) with h | h | h
        · have hlt := AddWord.evalWord_strictMono hC_f.1
            (inDom_add (hword_in i).1 (hword_in j).1) (hword_in l).1 h
          rw [AddWord.evalWord_add hC_f.1 (hword_in i).1 (hword_in j).1,
            hev_f i, hev_f j, hev_f l, hadd] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · exact h
        · have hlt := AddWord.evalWord_strictMono hC_f.1
            (hword_in l).1 (inDom_add (hword_in i).1 (hword_in j).1) h
          rw [AddWord.evalWord_add hC_f.1 (hword_in i).1 (hword_in j).1,
            hev_f i, hev_f j, hev_f l, hadd] at hlt
          exact False.elim (lt_irrefl _ hlt)
      have hadd_le_m : AddWord.add (wordOf i) (wordOf j) ≤ m := heq_w ▸ (hword_in l).2
      have hsub : (⟨AddWord.add (wordOf i) (wordOf j),
          fairDom_add (wMem i) (wMem j) hadd_le_m⟩ : fairDom I₀ E₀ m) = ⟨wordOf l, wMem l⟩ :=
        Subtype.ext heq_w
      change (φ ⟨wordOf i, wMem i⟩).1 + (φ ⟨wordOf j, wMem j⟩).1 = (φ ⟨wordOf l, wMem l⟩).1
      rw [← hφadd ⟨wordOf i, wMem i⟩ ⟨wordOf j, wMem j⟩ hadd_le_m, hsub]
  have hf_star_addClosed : AddClosed (Set.range f_star) := by
    rintro x ⟨i, rfl⟩ ⟨a, b, ha, hb, hab⟩
    have hfi_pos : 0 < f i := by
      by_contra h0; push Not at h0
      have hfi0 : f i = 0 := nonpos_iff_eq_zero.mp h0
      have hfs0 := (hf_star_0 i).mpr hfi0
      rw [hfs0] at ha; exact (not_lt_of_ge (Ordinal.zero_le a)) ha
    have hfi_np : ¬ IsPrincipal (· + ·) (f i) := by
      intro hp
      have hlen : (wordOf i).val.length = 1 := by
        rcases hwl : (wordOf i).val with _ | ⟨q, qs⟩
        · have : wordOf i = AddWord.zero := Subtype.ext hwl
          have : f i = 0 := by rw [← hev_f i, this, AddWord.evalWord_zero]
          exact False.elim (hfi_pos.ne' this)
        · rcases qs with _ | ⟨q', qs'⟩
          · rfl
          · let w1 : W := AddWord.singleton q
            let w2 : W := ⟨q' :: qs', (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).2⟩
            have hadd_eq : AddWord.add w1 w2 = wordOf i := by
              have hge : q ≥ q' := (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).1 q' (List.mem_cons_self ..)
              apply Subtype.ext
              change AddWord.addList [q] (q' :: qs') = (wordOf i).val
              rw [hwl]
              simp [AddWord.addList, not_lt.mpr hge]
            have hw1_dom : InDom I₀ w1 := by
              intro r hr; simp only [w1, AddWord.singleton, List.mem_singleton] at hr
              subst hr; exact (hword_in i).1 q (hwl ▸ List.mem_cons_self ..)
            have hw2_dom : InDom I₀ w2 := by
              intro r hr; exact (hword_in i).1 r (hwl ▸ List.mem_cons_of_mem q hr)
            have hw1_lt : w1 < wordOf i := by
              change List.Lex (· < ·) [q] (wordOf i).val
              rw [hwl]; exact List.Lex.rel_tail (by simp)
            have hpos1 : 0 < AddWord.evalWord h_f w1 := by
              rw [AddWord.evalWord_singleton]; exact hC_f.1.1 q (hw1_dom q (List.mem_singleton_self q))
            have hsum : AddWord.evalWord h_f w1 + AddWord.evalWord h_f w2 = f i := by
              rw [← AddWord.evalWord_add hC_f.1 hw1_dom hw2_dom, hadd_eq, hev_f i]
            have h1 := AddWord.evalWord_strictMono hC_f.1 hw1_dom (hword_in i).1 hw1_lt
            rw [hev_f i] at h1
            have h2 : AddWord.evalWord h_f w2 < f i := by
              have hge_qq' : q' ≤ q := (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).1 q' (List.mem_cons_self ..)
              have hlt_pow : AddWord.evalWord h_f w2 < (ω : O) ^ (log ω (AddWord.evalWord h_f w1) + 1) := by
                rw [AddWord.evalWord_singleton]
                exact AddWord.evalWord_lt_opow_succ_log hC_f.1 hw2_dom (hw1_dom q (List.mem_singleton_self q))
                  (fun r hr => by
                    rcases List.mem_cons.mp hr with rfl | hr'
                    · exact hge_qq'
                    · exact le_trans ((List.pairwise_cons.mp (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).2).1 r hr') hge_qq')
              have hpos_w2 : 0 < AddWord.evalWord h_f w2 := by
                have hlt0 : AddWord.zero < w2 := by
                  change List.Lex (· < ·) [] (q' :: qs'); exact List.Lex.nil
                rw [← AddWord.evalWord_zero (f := h_f)]
                exact AddWord.evalWord_strictMono hC_f.1 (inDom_zero I₀) hw2_dom hlt0
              have hlog_ge : log ω (AddWord.evalWord h_f w2) ≤ log ω (AddWord.evalWord h_f w1) :=
                Order.lt_succ_iff.mp ((Ordinal.log_lt_iff_lt_opow one_lt_omega0 hpos_w2.ne').mpr
                  (by simpa [Order.succ_eq_add_one] using hlt_pow))
              rw [← hsum]
              by_contra hle_abs; push Not at hle_abs
              have heq_abs := le_antisymm hle_abs le_add_self
              exact (log_lt_of_add_eq_right hpos1 heq_abs.symm).not_ge hlog_ge
            exact (hp h1 h2).ne hsum
      obtain ⟨q, hq_eq⟩ := List.length_eq_one_iff.mp hlen
      have hw_sing : wordOf i = AddWord.singleton q := Subtype.ext hq_eq
      have hq_dom : AddWord.singleton q ∈ fairDom I₀ E₀ m := hw_sing ▸ wMem i
      have hprin_fs : IsPrincipal (· + ·) (f_star i) := by
        have hsub : (⟨wordOf i, wMem i⟩ : fairDom I₀ E₀ m) = ⟨AddWord.singleton q, hq_dom⟩ :=
          Subtype.ext hw_sing
        change IsPrincipal (· + ·) (φ ⟨wordOf i, wMem i⟩).1
        rw [hsub]
        exact principal_singleton_collapse φ hφadd ⟨AddWord.singleton q, hq_dom⟩ q rfl
      exact (hprin_fs ha hb).ne hab
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_add_split_of_not_principal hfi_pos hfi_np
    obtain ⟨a'', ⟨i₁, rfl⟩, b'', ⟨i₂, rfl⟩, ha'', hb'', hab''⟩ :=
      hf.2.2.1 (f i) ⟨i, rfl⟩ ⟨a', b', ha', hb', hab'⟩
    refine ⟨f_star i₁, ⟨i₁, rfl⟩, f_star i₂, ⟨i₂, rfl⟩,
      hf_star_strict (hf.1.lt_iff_lt.mp ha''),
      hf_star_strict (hf.1.lt_iff_lt.mp hb''),
      (hf_star_add i₁ i₂ i).mpr hab''⟩
  have hf_star_diag : signedDiagram SoundAddHierarchy.R1Plus.toRows 1 true f_star = d := by
    rw [← hf.2.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j i₁ i₂
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj with hj0 | hj1
      · change decide (SoundAddHierarchy.R1Plus.toRows j (f_star i₁) (f_star i₂)) =
          decide (B.toRows j (f i₁) (f i₂))
        simp [SoundAddHierarchy.toRows, hj0, hf_star_strict.le_iff_le, hf.1.le_iff_le]
      · change decide (SoundAddHierarchy.R1Plus.toRows j (f_star i₁) (f_star i₂)) =
          decide (B.toRows j (f i₁) (f i₂))
        simp only [SoundAddHierarchy.toRows, hj1, one_ne_zero, ↓reduceIte,
          SoundAddHierarchy.R1Plus, SoundAddHierarchy.ofPresents]
        have hiff : Q1 1 (f_star i₁) (f_star i₂) ↔ B.r₁ (f i₁) (f i₂) := by
          rw [← hφrel ⟨wordOf i₁, wMem i₁⟩ ⟨wordOf i₂, wMem i₂⟩,
            fairRel_iff_at hV (n := 0) (hword_in i₁).1]
          exact hrel_iff i₁ i₂
        simp [hiff]
    · funext i
      change (true && decide (f_star i = 0)) = (true && decide (f i = 0))
      simp [hf_star_0 i]
    · funext i₁ i₂ i₃
      change (true && decide (f_star i₁ + f_star i₂ = f_star i₃)) =
        (true && decide (f i₁ + f i₂ = f i₃))
      simp [hf_star_add i₁ i₂ i₃]
  have hle_cover : ∀ (B' : SoundAddHierarchy) (h₀ : ℚ → O), PatCover B' I₀ E₀ m h₀ →
      ∀ i, f_star i ≤ AddWord.evalWord h₀ (wordOf i) := by
    intro B' h₀ hC_0 i
    obtain ⟨h_ω, hh_ω_init, hC_ω⟩ := patCover_fairOmega hV hC_0
    let ψ : Set.Iic α → O := fun ξ => AddWord.evalWord h_ω (φ.symm ξ).1
    have hψ_strict : StrictMono ψ := fun ξ₁ ξ₂ hlt =>
      evalWord_fairOmega_strictMono hC_ω (φ.symm ξ₁).2 (φ.symm ξ₂).2 (φ.symm.lt_iff_lt.mpr hlt)
    have hle := le_of_strictMono_Iic hψ_strict (φ ⟨wordOf i, wMem i⟩)
    simp only [ψ, OrderIso.symm_apply_apply] at hle
    have hev_eq : AddWord.evalWord h_ω (wordOf i) = AddWord.evalWord h₀ (wordOf i) :=
      AddWord.evalWord_congr (fun q hq => hh_ω_init q ((hword_in i).1 q hq))
    exact hle.trans_eq hev_eq
  refine ⟨I₀, E₀, m, wordOf, hV, α, φ, f_star, hI0_le_m, hE0_spec, hword_in, ⟨hC_f, hev_f⟩,
    hφ0, hφm, hφadd, hφrel, fun i => (φ ⟨wordOf i, wMem i⟩).2,
    ⟨hf_star_strict, fun _ => Set.mem_univ _, hf_star_addClosed, hf_star_diag⟩, hle_cover, ?_⟩
  intro B' g hg i
  obtain ⟨hC_g, hev_g⟩ := hcover_all B' g hg
  exact (hle_cover B' _ hC_g i).trans_eq (hev_g i)

/-- **Carlson (2001), Theorem 5.9 & Theorem 9.1(1)**: every finite additive order-1 diagram `d`
realizable in SOME `SoundAddHierarchy B` has a realization `f_star` in `R₁⁺` that is pointwise
`≤` EVERY realization `g` of `d` in EVERY `SoundAddHierarchy B'`. -/
theorem exists_universal_least_R1_realization {B : SoundAddHierarchy} {k : ℕ}
    {d : SignedDiagram 1 k} {f : Fin k → O} (hf : RealizesAddIn B d f) :
    ∃ f_star : Fin k → O,
      RealizesAddIn SoundAddHierarchy.R1Plus d f_star ∧
      ∀ (B' : SoundAddHierarchy) (g : Fin k → O), RealizesAddIn B' d g → f_star ≤ g := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨f, ⟨hf.1, fun i => Fin.elim0 i, hf.2.2.1, ?_⟩, fun _ g _ i => Fin.elim0 i⟩
    rw [← hf.2.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext _ i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  · obtain ⟨_, _, _, _, _, _, _, f_star, _, _, _, _, _, _, _, _, _, hreal, _, hle⟩ :=
      collapseRealization_props (Nat.pos_of_ne_zero hk) hf
    exact ⟨f_star, hreal, hle⟩

/-- Uniqueness of isominimal realizations in `R₁⁺`: any `SignedMinimal Q1 1 true d` is pointwise
least among all realizations of `d` in every `SoundAddHierarchy`. -/
theorem r1_isominimal_le_all {k : ℕ} {d : SignedDiagram 1 k} {f : Fin k → O}
    (hf : SignedMinimal Q1 1 true d f) {B' : SoundAddHierarchy} {g : Fin k → O}
    (hg : RealizesAddIn B' d g) : f ≤ g := by
  have hf' : RealizesAddIn SoundAddHierarchy.R1Plus d f :=
    (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf.1
  obtain ⟨f_star, hf_star, hle⟩ := exists_universal_least_R1_realization hf'
  have hfs_eq : f_star = f :=
    hf.2 f_star ((realizesAddIn_ofPresents_iff hQ1 le_rfl).mp hf_star)
      (hle SoundAddHierarchy.R1Plus f hf')
  rw [← hfs_eq]
  exact hle B' g hg

/-- **Carlson (2001), Theorem 5.9 (uniqueness in `R₁⁺`)**: every realizable additive order-1
diagram has at most one `SignedMinimal` realization in `R₁⁺`. -/
theorem r1_isominimal_unique {k : ℕ} {d : SignedDiagram 1 k} {f₁ f₂ : Fin k → O}
    (hf₁ : SignedMinimal Q1 1 true d f₁) (hf₂ : SignedMinimal Q1 1 true d f₂) : f₁ = f₂ :=
  le_antisymm
    (r1_isominimal_le_all hf₁ ((realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf₂.1))
    (r1_isominimal_le_all hf₂ ((realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf₁.1))

/-- Helper: extend a `PatCover` starting from stage `N` of the fair reflection sequence to all
stages `N + k` (`k : ℕ`). -/
theorem patCover_fairOmega_from {B : SoundAddHierarchy} {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)}
    {m : W} (hV : ValidPat I₀ E₀ m) (N : ℕ) {h_N : ℚ → O}
    (hC : PatCover B (fairI I₀ E₀ m N) (fairE I₀ E₀ m N) m h_N) :
    ∃ h_ω : ℚ → O,
      (∀ x ∈ fairI I₀ E₀ m N, h_ω x = h_N x) ∧
      (∀ k, PatCover B (fairI I₀ E₀ m (N + k)) (fairE I₀ E₀ m (N + k)) m h_ω) := by
  let seq : ∀ k : ℕ, {h : ℚ → O // PatCover B (fairI I₀ E₀ m (N + k)) (fairE I₀ E₀ m (N + k)) m h} :=
    Nat.rec ⟨h_N, hC⟩ (fun k prev =>
      let hex := patCover_reflectStep (fairStage_valid hV (N + k)) prev.2
        (fairQuery (N + k)).1 (fairQuery (N + k)).2.1 (fairQuery (N + k)).2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩)
  have hstep : ∀ k x, x ∈ fairI I₀ E₀ m (N + k) → (seq (k + 1)).1 x = (seq k).1 x := by
    intro k x hx
    exact (Classical.choose_spec (patCover_reflectStep (fairStage_valid hV (N + k)) (seq k).2
      (fairQuery (N + k)).1 (fairQuery (N + k)).2.1 (fairQuery (N + k)).2.2)).2 x hx
  have hagree : ∀ {k₁ k₂} (_ : k₁ ≤ k₂) x, x ∈ fairI I₀ E₀ m (N + k₁) →
      (seq k₂).1 x = (seq k₁).1 x := by
    intro k₁ k₂ hle x hx
    induction hle with
    | refl => rfl
    | @step j hj ih =>
      rw [hstep j x ((fairStage_mono (Nat.add_le_add_left hj N)).1 hx), ih]
  let h_ω : ℚ → O := fun x =>
    if hx : ∃ k, x ∈ fairI I₀ E₀ m (N + k) then (seq (Classical.choose hx)).1 x else 0
  have hh_ω : ∀ k x, x ∈ fairI I₀ E₀ m (N + k) → h_ω x = (seq k).1 x := by
    intro k x hx
    have hex : ∃ j, x ∈ fairI I₀ E₀ m (N + j) := ⟨k, hx⟩
    simp only [h_ω, dif_pos hex]
    set j := Classical.choose hex
    have hj : x ∈ fairI I₀ E₀ m (N + j) := Classical.choose_spec hex
    rcases le_total j k with hjk | hkj
    · exact (hagree hjk x hj).symm
    · exact hagree hkj x hx
  refine ⟨h_ω, fun x hx => hh_ω 0 x hx, fun k => ?_⟩
  have hCk := (seq k).2
  have hVk := fairStage_valid hV (N + k)
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_, fun p hp => ?_⟩
  · rw [hh_ω k x hx]; exact hCk.1.1 x hx
  · rw [hh_ω k x hx, hh_ω k y hy]; exact hCk.1.2 x hx y hy hxy
  · rw [AddWord.evalWord_congr (fun x hx => hh_ω k x (hVk.1 x hx))]; exact hCk.2.1
  · obtain ⟨hp1, hp2, _⟩ := hVk.2 p hp
    rw [hh_ω k p.1 hp1, AddWord.evalWord_congr (fun x hx => hh_ω k x (hp2 x hx))]
    exact hCk.2.2 p hp

/-- Helper: every finite set of ordinals embeds in a finite `AddClosed` superset. -/
theorem exists_finset_addClosed_superset (F : Finset O) :
    ∃ U : Finset O, F ⊆ U ∧ AddClosed (U : Set O) := by
  have hsingle : ∀ x : O, ∃ U : Finset O, x ∈ U ∧ AddClosed (U : Set O) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases h0 : x = 0
      · subst h0
        refine ⟨{0}, Finset.mem_singleton_self 0, ?_⟩
        intro z hz ⟨a, _, ha, _, _⟩
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz; exact False.elim ((not_lt_of_ge (Ordinal.zero_le a)) ha)
      · have hx_pos : 0 < x := pos_iff_ne_zero.mpr h0
        by_cases hp : IsPrincipal (· + ·) x
        · refine ⟨{x}, Finset.mem_singleton_self x, ?_⟩
          intro z hz ⟨a, b, ha, hb, hab⟩
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          subst hz; exact False.elim ((hp ha hb).ne hab)
        · obtain ⟨a, b, ha, hb, hab⟩ := exists_add_split_of_not_principal hx_pos hp
          obtain ⟨Ua, haU, hUa⟩ := ih a ha
          obtain ⟨Ub, hbU, hUb⟩ := ih b hb
          refine ⟨insert x (Ua ∪ Ub), Finset.mem_insert_self _ _, ?_⟩
          intro z hz hsplit
          simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union] at hz
          rcases hz with rfl | hza | hzb
          · exact ⟨a, by simp [haU], b, by simp [hbU], ha, hb, hab⟩
          · obtain ⟨a', ha', b', hb', h1, h2, h3⟩ := hUa z hza hsplit
            exact ⟨a', by simp [ha'], b', by simp [hb'], h1, h2, h3⟩
          · obtain ⟨a', ha', b', hb', h1, h2, h3⟩ := hUb z hzb hsplit
            exact ⟨a', by simp [ha'], b', by simp [hb'], h1, h2, h3⟩
  induction F using Finset.induction with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ hx _ => False.elim (by simp at hx)⟩
  | @insert x s _ ih =>
    obtain ⟨Us, hsU, hUs⟩ := ih
    obtain ⟨Ux, hxU, hUx⟩ := hsingle x
    refine ⟨Ux ∪ Us, Finset.insert_subset (Finset.mem_union_left _ hxU)
      (hsU.trans Finset.subset_union_right), ?_⟩
    intro z hz hsplit
    simp only [Finset.coe_union, Set.mem_union] at hz
    rcases hz with hzx | hzs
    · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hUx z hzx hsplit
      exact ⟨a, by simp [ha], b, by simp [hb], h1, h2, h3⟩
    · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hUs z hzs hsplit
      exact ⟨a, by simp [ha], b, by simp [hb], h1, h2, h3⟩

/-- Helper: if every initial index `q ∈ I₀` satisfies `AddWord.singleton q ≤ m`, then every index
at every stage `n` of the fair reflection sequence satisfies `AddWord.singleton q ≤ m`. -/
theorem fairI_singleton_le_m {I₀ : Finset ℚ} {E₀ : Finset (ℚ × W)} {m : W}
    (hI0 : ∀ q ∈ I₀, AddWord.singleton q ≤ m) :
    ∀ n q, q ∈ fairI I₀ E₀ m n → AddWord.singleton q ≤ m := by
  intro n
  induction n with
  | zero => exact hI0
  | succ n ih =>
    intro q hq
    change q ∈ (reflectStep (fairI I₀ E₀ m n) (fairE I₀ E₀ m n) m
      (fairQuery n).1 (fairQuery n).2.1 (fairQuery n).2.2).1 at hq
    unfold reflectStep at hq
    split_ifs at hq with hact
    · rcases Finset.mem_union.mp hq with hq_old | hq_new
      · exact ih q hq_old
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq_new
        have hlt_a : gIdx (fairI I₀ E₀ m n) (fairQuery n).1 j < (fairQuery n).1 :=
          gIdx_lt_a hj
        have hsing_lt : AddWord.singleton (gIdx (fairI I₀ E₀ m n) (fairQuery n).1 j) <
            AddWord.singleton (fairQuery n).1 :=
          List.Lex.rel hlt_a
        exact le_trans hsing_lt.le (ih (fairQuery n).1 hact.1)
    · exact ih q hq

/-- **Carlson (2001), Lemma 5.10**: `sourceCore 1 true Q1` is downward-closed in `Ordinal`. -/
theorem sourceCore_R1_downward_closed {x y : O} (hy : y ∈ sourceCore 1 true Q1) (hxy : x ≤ y) :
    x ∈ sourceCore 1 true Q1 := by
  obtain ⟨k, d, f, hf_min, i₀, rfl⟩ := hy
  have hk_pos : 0 < k := Fin.pos i₀
  have hf_in : RealizesAddIn SoundAddHierarchy.R1Plus d f :=
    (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf_min.1
  obtain ⟨I₀, E₀, m, _, hV, α, φ, f_star, hI0_le_m, _, _, _, hφ0, _, hφadd, hφrel, hfs_le_α, hfs_real, _, hfs_le⟩ :=
    collapseRealization_props hk_pos hf_in
  have hf_eq : f = f_star :=
    (hf_min.2 f_star ((realizesAddIn_ofPresents_iff hQ1 le_rfl).mp hfs_real)
      (hfs_le SoundAddHierarchy.R1Plus f hf_in)).symm
  have hx_le_α : x ≤ α :=
    le_trans hxy (le_trans (congrFun hf_eq i₀).le (hfs_le_α i₀))
  let w_x : fairDom I₀ E₀ m := φ.symm ⟨x, hx_le_α⟩
  obtain ⟨_, N, hN_wx⟩ := w_x.2
  let L : ℕ := max w_x.1.val.length (max m.val.length
    (1 + (fairE I₀ E₀ m N).sup (fun p => p.2.val.length)))
  let W_N : Finset W := (wordsBounded (fairI I₀ E₀ m N) L).filter (· ≤ m)
  have hW_N_dom : ∀ w ∈ W_N, w ∈ fairDom I₀ E₀ m := by
    intro w hw
    obtain ⟨hwB, hwm⟩ := Finset.mem_filter.mp hw
    exact ⟨hwm, N, (mem_wordsBounded_iff.mp hwB).1⟩
  have hwx_in : w_x.1 ∈ W_N := Finset.mem_filter.mpr
    ⟨mem_wordsBounded_iff.mpr ⟨hN_wx, le_max_left _ _⟩, w_x.2.1⟩
  have hm_in : m ∈ W_N := Finset.mem_filter.mpr
    ⟨mem_wordsBounded_iff.mpr ⟨(fairStage_valid hV N).1, le_trans (le_max_left _ _) (le_max_right _ _)⟩, le_rfl⟩
  have hsing_in : ∀ q ∈ fairI I₀ E₀ m N, AddWord.singleton q ∈ W_N := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨inDom_singleton hq, ?_⟩,
      fairI_singleton_le_m hI0_le_m N q hq⟩
    change 1 ≤ L
    exact le_trans (Nat.le_add_right 1 _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hedge_in : ∀ p ∈ fairE I₀ E₀ m N, p.2 ∈ W_N := by
    intro p hp
    have hpV := (fairStage_valid hV N).2 p hp
    refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨hpV.2.1, ?_⟩, hpV.2.2.2⟩
    have hsup : p.2.val.length ≤ (fairE I₀ E₀ m N).sup (fun e => e.2.val.length) :=
      Finset.le_sup (f := fun e : ℚ × W => e.2.val.length) hp
    exact le_trans (le_trans hsup (Nat.le_add_left _ 1)) (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Map `W_N` to `U_N : Finset O` via `φ`
  let valW : W → O := fun w => if hw : w ∈ fairDom I₀ E₀ m then (φ ⟨w, hw⟩).1 else 0
  have hvalW_eq : ∀ w (hw : w ∈ fairDom I₀ E₀ m), valW w = (φ ⟨w, hw⟩).1 := fun w hw => dif_pos hw
  let U_N : Finset O := W_N.image valW
  let e : Fin U_N.card ≃o U_N := U_N.orderIsoOfFin rfl
  let f_N : Fin U_N.card → O := fun i => (e i).1
  have hf_N_strict : StrictMono f_N := fun i j hij => e.strictMono hij
  have hf_N_range : Set.range f_N = (U_N : Set O) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hz; exact ⟨e.symm ⟨z, hz⟩, by simp [f_N]⟩
  -- Every `w ∈ W_N` has a unique index `idxW w : Fin U_N.card` with `f_N (idxW w) = valW w`
  let idxW : ∀ w ∈ W_N, Fin U_N.card := fun w hw => e.symm ⟨valW w, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  have hf_N_idxW : ∀ w (hw : w ∈ W_N), f_N (idxW w hw) = (φ ⟨w, hW_N_dom w hw⟩).1 := by
    intro w hw
    simp only [f_N, idxW, OrderIso.apply_symm_apply]
    exact hvalW_eq w (hW_N_dom w hw)
  have hf_N_addClosed : AddClosed (Set.range f_N) := by
    rw [hf_N_range]
    intro z hz ⟨a, b, ha, hb, hab⟩
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hz
    have hwD := hW_N_dom w hwW
    rw [hvalW_eq w hwD] at ha hb hab ⊢
    rcases hwl : w.val with _ | ⟨q, qs⟩
    · have hw0 : (⟨w, hwD⟩ : fairDom I₀ E₀ m) = ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ :=
        Subtype.ext (Subtype.ext hwl)
      rw [hw0, hφ0] at ha
      exact False.elim ((not_lt_of_ge (Ordinal.zero_le a)) ha)
    · rcases qs with _ | ⟨q', qs'⟩
      · have hprin := principal_singleton_collapse φ hφadd ⟨w, hwD⟩ q (Subtype.ext hwl)
        exact False.elim ((hprin ha hb).ne hab)
      · let w1 : W := AddWord.singleton q
        let w2 : W := ⟨q' :: qs', (List.pairwise_cons.mp (hwl ▸ w.2)).2⟩
        have hwB := (Finset.mem_filter.mp hwW).1
        have hdom_w := (mem_wordsBounded_iff.mp hwB).1
        have hlen_w := (mem_wordsBounded_iff.mp hwB).2
        have hqN : q ∈ fairI I₀ E₀ m N := hdom_w q (hwl ▸ List.mem_cons_self ..)
        have hw1W : w1 ∈ W_N := hsing_in q hqN
        have hw2_lt : w2 < w := by
          have hge : q' ≤ q := (List.pairwise_cons.mp (hwl ▸ w.2)).1 q' (List.mem_cons_self ..)
          -- Compare `q' :: qs'` with `q :: q' :: qs'`: if `q' < q`, `Lex.rel`; if `q' = q`, still `<`!
          have hlex : ∀ (r : ℚ) (l : List ℚ), l.Pairwise (· ≥ ·) →
              (∀ y ∈ l, r ≥ y) → List.Lex (· < ·) l (r :: l) := by
            intro r l
            induction l with
            | nil => intro _ _; exact List.Lex.nil
            | cons x xs ih =>
              intro hpw hge_all
              have hrx : x ≤ r := hge_all x (List.mem_cons_self ..)
              rcases lt_or_eq_of_le hrx with hlt | rfl
              · exact List.Lex.rel hlt
              · exact List.Lex.cons (ih (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1)
          change List.Lex (· < ·) (q' :: qs') w.val
          rw [hwl]
          exact hlex q (q' :: qs') (List.pairwise_cons.mp (hwl ▸ w.2)).2 (List.pairwise_cons.mp (hwl ▸ w.2)).1
        have hw2W : w2 ∈ W_N := by
          refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨?_, ?_⟩, hw2_lt.le.trans (Finset.mem_filter.mp hwW).2⟩
          · intro r hr; exact hdom_w r (hwl ▸ List.mem_cons_of_mem q hr)
          · have : w2.val.length ≤ w.val.length := by simp [w2, hwl]
            exact this.trans hlen_w
        have hw1_lt : w1 < w := by
          change List.Lex (· < ·) [q] w.val
          rw [hwl]; exact List.Lex.rel_tail (by simp)
        have hadd_eq : AddWord.add w1 w2 = w := by
          have hge : q ≥ q' := (List.pairwise_cons.mp (hwl ▸ w.2)).1 q' (List.mem_cons_self ..)
          apply Subtype.ext
          change AddWord.addList [q] (q' :: qs') = w.val
          rw [hwl]; simp [AddWord.addList, not_lt.mpr hge]
        refine ⟨valW w1, Finset.mem_image.mpr ⟨w1, hw1W, rfl⟩,
          valW w2, Finset.mem_image.mpr ⟨w2, hw2W, rfl⟩, ?_, ?_, ?_⟩
        · rw [hvalW_eq w1 (hW_N_dom w1 hw1W)]; exact φ.lt_iff_lt.mpr hw1_lt
        · rw [hvalW_eq w2 (hW_N_dom w2 hw2W)]; exact φ.lt_iff_lt.mpr hw2_lt
        · rw [hvalW_eq w1 (hW_N_dom w1 hw1W), hvalW_eq w2 (hW_N_dom w2 hw2W),
            ← hφadd ⟨w1, hW_N_dom w1 hw1W⟩ ⟨w2, hW_N_dom w2 hw2W⟩ (hadd_eq ▸ (Finset.mem_filter.mp hwW).2)]
          congr 1; exact Subtype.ext hadd_eq
  let d_N : SignedDiagram 1 U_N.card := signedDiagram Q1 1 true f_N
  have hf_N_real : RealizesSigned Q1 1 true d_N f_N :=
    ⟨hf_N_strict, fun _ => hf_N_addClosed, rfl⟩
  have hf_N_min : SignedMinimal Q1 1 true d_N f_N := by
    refine ⟨hf_N_real, fun g hg hle_gf => le_antisymm hle_gf ?_⟩
    -- Build `h_N : ℚ → O` from `g` on `fairI N`, show `PatCover R1Plus (fairI N) (fairE N) m h_N`
    have hfN_in : RealizesAddIn SoundAddHierarchy.R1Plus d_N f_N :=
      (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf_N_real
    have hg_in : RealizesAddIn SoundAddHierarchy.R1Plus d_N g :=
      (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hg
    obtain ⟨hr1_iff, h0_iff, hadd_iff⟩ := realizesAddIn_atomic_iff hfN_in hg_in
    let h_N : ℚ → O := fun q => if hq : q ∈ fairI I₀ E₀ m N then g (idxW (AddWord.singleton q) (hsing_in q hq)) else 0
    have hsing_prin_g : ∀ q (hq : q ∈ fairI I₀ E₀ m N),
        0 < g (idxW (AddWord.singleton q) (hsing_in q hq)) ∧
        IsPrincipal (· + ·) (g (idxW (AddWord.singleton q) (hsing_in q hq))) := by
      intro q hq
      let i := idxW (AddWord.singleton q) (hsing_in q hq)
      have hfi_pos : 0 < f_N i := by
        rw [hf_N_idxW]
        have hlt0 : (⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ : fairDom I₀ E₀ m) <
            ⟨AddWord.singleton q, hW_N_dom _ (hsing_in q hq)⟩ := by
          change List.Lex (· < ·) [] [q]; exact List.Lex.nil
        simpa [hφ0] using φ.lt_iff_lt.mpr hlt0
      have hgi_pos : 0 < g i := pos_iff_ne_zero.mpr (fun h0 => hfi_pos.ne' ((h0_iff i).mpr h0))
      have hfi_prin : IsPrincipal (· + ·) (f_N i) := by
        rw [hf_N_idxW]
        exact principal_singleton_collapse φ hφadd ⟨AddWord.singleton q, hW_N_dom _ (hsing_in q hq)⟩ q rfl
      refine ⟨hgi_pos, ?_⟩
      by_contra hnp
      obtain ⟨a, b, ha, hb, hab⟩ := exists_add_split_of_not_principal hgi_pos hnp
      obtain ⟨a', ⟨i₁, rfl⟩, b', ⟨i₂, rfl⟩, ha', hb', hab'⟩ :=
        hg.2.1 rfl (g i) ⟨i, rfl⟩ ⟨a, b, ha, hb, hab⟩
      have h1 : f_N i₁ < f_N i := hf_N_strict (hg.1.lt_iff_lt.mp ha')
      have h2 : f_N i₂ < f_N i := hf_N_strict (hg.1.lt_iff_lt.mp hb')
      exact (hfi_prin h1 h2).ne ((hadd_iff i₁ i₂ i).mpr hab')
    have hlog_N : AddWord.IsLogStrictOn h_N (fairI I₀ E₀ m N : Set ℚ) := by
      refine ⟨fun q hq => by simp only [h_N, dif_pos hq]; exact (hsing_prin_g q hq).1, ?_⟩
      intro q₁ hq₁ q₂ hq₂ hlt
      simp only [h_N, dif_pos hq₁, dif_pos hq₂]
      have hidx_lt : idxW (AddWord.singleton q₁) (hsing_in q₁ hq₁) <
          idxW (AddWord.singleton q₂) (hsing_in q₂ hq₂) := by
        apply hf_N_strict.lt_iff_lt.mp
        rw [hf_N_idxW, hf_N_idxW]
        exact φ.lt_iff_lt.mpr (List.Lex.rel hlt)
      exact log_lt_of_lt_principal (hsing_prin_g q₁ hq₁).1 (hsing_prin_g q₂ hq₂).2 (hg.1 hidx_lt)
    -- Show `evalWord h_N w = g (idxW w hw)` for every `w ∈ W_N` by induction on `w.val.length`
    have hev_N : ∀ (len : ℕ) (w : W) (hw : w ∈ W_N), w.val.length = len →
        AddWord.evalWord h_N w = g (idxW w hw) := by
      intro len
      induction len with
      | zero =>
        intro w hw hlen
        have hw0 : w = AddWord.zero := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
        have hf0 : f_N (idxW w hw) = 0 := by
          rw [hf_N_idxW]
          have hsub : (⟨w, hW_N_dom w hw⟩ : fairDom I₀ E₀ m) =
              ⟨AddWord.zero, ⟨AddWord.zero_le m, 0, inDom_zero I₀⟩⟩ := Subtype.ext hw0
          rw [hsub, hφ0]
        rw [hw0, AddWord.evalWord_zero, ((h0_iff _).mp hf0)]
      | succ n ih =>
        intro w hw hlen
        rcases hwl : w.val with _ | ⟨q, qs⟩
        · simp [hwl] at hlen
        · have hdom_w := (mem_wordsBounded_iff.mp (Finset.mem_filter.mp hw).1).1
          have hqN : q ∈ fairI I₀ E₀ m N := hdom_w q (hwl ▸ List.mem_cons_self ..)
          rcases qs with _ | ⟨q', qs'⟩
          · have hw_eq : w = AddWord.singleton q := Subtype.ext hwl
            have hidx_eq : idxW w hw = idxW (AddWord.singleton q) (hsing_in q hqN) := by
              apply hf_N_strict.injective
              rw [hf_N_idxW, hf_N_idxW]
              congr 1; exact Subtype.ext hw_eq
            rw [hidx_eq, hw_eq, AddWord.evalWord_singleton]
            simp [h_N, dif_pos hqN]
          · let w1 : W := AddWord.singleton q
            let w2 : W := ⟨q' :: qs', (List.pairwise_cons.mp (hwl ▸ w.2)).2⟩
            have hw1W : w1 ∈ W_N := hsing_in q hqN
            have hw2_lt : w2 < w := by
              have hlex : ∀ (r : ℚ) (l : List ℚ), l.Pairwise (· ≥ ·) →
                  (∀ y ∈ l, r ≥ y) → List.Lex (· < ·) l (r :: l) := by
                intro r l
                induction l with
                | nil => intro _ _; exact List.Lex.nil
                | cons x xs ih' =>
                  intro hpw hge_all
                  rcases lt_or_eq_of_le (hge_all x (List.mem_cons_self ..)) with hlt | rfl
                  · exact List.Lex.rel hlt
                  · exact List.Lex.cons (ih' (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1)
              change List.Lex (· < ·) (q' :: qs') w.val
              rw [hwl]
              exact hlex q (q' :: qs') (List.pairwise_cons.mp (hwl ▸ w.2)).2 (List.pairwise_cons.mp (hwl ▸ w.2)).1
            have hw2W : w2 ∈ W_N := by
              refine Finset.mem_filter.mpr ⟨mem_wordsBounded_iff.mpr ⟨?_, ?_⟩, hw2_lt.le.trans (Finset.mem_filter.mp hw).2⟩
              · intro r hr; exact hdom_w r (hwl ▸ List.mem_cons_of_mem q hr)
              · have : w2.val.length ≤ w.val.length := by simp [w2, hwl]
                exact this.trans (mem_wordsBounded_iff.mp (Finset.mem_filter.mp hw).1).2
            have hadd_eq : AddWord.add w1 w2 = w := by
              have hge : q ≥ q' := (List.pairwise_cons.mp (hwl ▸ w.2)).1 q' (List.mem_cons_self ..)
              apply Subtype.ext
              change AddWord.addList [q] (q' :: qs') = w.val
              rw [hwl]; simp [AddWord.addList, not_lt.mpr hge]
            have hf_sum : f_N (idxW w1 hw1W) + f_N (idxW w2 hw2W) = f_N (idxW w hw) := by
              rw [hf_N_idxW, hf_N_idxW, hf_N_idxW,
                ← hφadd ⟨w1, hW_N_dom w1 hw1W⟩ ⟨w2, hW_N_dom w2 hw2W⟩ (hadd_eq ▸ (Finset.mem_filter.mp hw).2)]
              congr 1; exact Subtype.ext hadd_eq
            have hg_sum := (hadd_iff _ _ _).mp hf_sum
            rw [← hadd_eq, AddWord.evalWord_add hlog_N (inDom_singleton hqN)
              (mem_wordsBounded_iff.mp (Finset.mem_filter.mp hw2W).1).1,
              AddWord.evalWord_singleton, ih w2 hw2W (by simp [w2, hwl] at hlen ⊢; omega)]
            simp only [h_N, dif_pos hqN]
            exact hg_sum
    have hC_N : PatCover SoundAddHierarchy.R1Plus (fairI I₀ E₀ m N) (fairE I₀ E₀ m N) m h_N := by
      refine ⟨hlog_N, Set.mem_univ _, ?_⟩
      intro p hp
      have hp1 : p.1 ∈ fairI I₀ E₀ m N := ((fairStage_valid hV N).2 p hp).1
      have hp2W : p.2 ∈ W_N := hedge_in p hp
      rw [hev_N p.2.val.length p.2 hp2W rfl]
      simp only [h_N, dif_pos hp1]
      apply (hr1_iff _ _).mp
      rw [hf_N_idxW, hf_N_idxW, ← hφrel]
      exact ⟨N, rel_of_mem hp ((fairStage_valid hV N).2 p hp).2.2.1.le⟩
    obtain ⟨h_ω, hh_ω_init, hC_ω⟩ := patCover_fairOmega_from hV N hC_N
    let ψ : Set.Iic α → O := fun ξ => AddWord.evalWord h_ω (φ.symm ξ).1
    have hψ_strict : StrictMono ψ := by
      intro ξ₁ ξ₂ hlt
      let u₁ := φ.symm ξ₁
      let u₂ := φ.symm ξ₂
      obtain ⟨_, n₁, hn₁⟩ := u₁.2
      obtain ⟨_, n₂, hn₂⟩ := u₂.2
      let K := max n₁ n₂
      have hu₁ : InDom (fairI I₀ E₀ m (N + K)) u₁.1 :=
        inDom_mono (fairStage_mono (le_trans (le_max_left _ _) (Nat.le_add_left K N))).1 hn₁
      have hu₂ : InDom (fairI I₀ E₀ m (N + K)) u₂.1 :=
        inDom_mono (fairStage_mono (le_trans (le_max_right _ _) (Nat.le_add_left K N))).1 hn₂
      exact AddWord.evalWord_strictMono (hC_ω K).1 hu₁ hu₂ (φ.symm.lt_iff_lt.mpr hlt)
    intro i
    obtain ⟨w, hwW, hw_eq⟩ := Finset.mem_image.mp (e i).2
    have hi_eq : i = idxW w hwW := by
      apply hf_N_strict.injective
      rw [hf_N_idxW]
      change (e i).1 = (φ ⟨w, hW_N_dom w hwW⟩).1
      rw [← hw_eq, hvalW_eq w (hW_N_dom w hwW)]
    rw [hi_eq, hf_N_idxW]
    have hle_i := le_of_strictMono_Iic hψ_strict (φ ⟨w, hW_N_dom w hwW⟩)
    simp only [ψ, OrderIso.symm_apply_apply] at hle_i
    have hev_eq : AddWord.evalWord h_ω w = g (idxW w hwW) := by
      rw [AddWord.evalWord_congr (fun q hq => hh_ω_init q ((mem_wordsBounded_iff.mp (Finset.mem_filter.mp hwW).1).1 q hq))]
      exact hev_N w.val.length w hwW rfl
    exact hle_i.trans_eq hev_eq
  refine ⟨U_N.card, d_N, f_N, hf_N_min, idxW w_x.1 hwx_in, ?_⟩
  rw [hf_N_idxW]
  have hsub : (⟨w_x.1, hW_N_dom w_x.1 hwx_in⟩ : fairDom I₀ E₀ m) = w_x := Subtype.ext rfl
  rw [hsub]
  simp [w_x]

/-- Every element of `sourceCore 1 true Q1` is strictly below `μ = epsilonIntersectionMin`. -/
theorem sourceCore_R1_subset_Iio_mu : sourceCore 1 true Q1 ⊆ Set.Iio μ := by
  intro x hx
  obtain ⟨k, d, f, hf_min, i₀, rfl⟩ := hx
  have hk_pos : 0 < k := Fin.pos i₀
  let topIdx : Fin k := ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩
  have hfi_le : f i₀ ≤ f topIdx := hf_min.1.monotone (Nat.le_sub_one_of_lt i₀.isLt)
  suffices htop : f topIdx < μ from lt_of_le_of_lt hfi_le htop
  by_contra hge; push Not at hge
  have hQ_mu : Q1 1 μ (f topIdx + 1) :=
    (one_row_least_unbounded hQ1).1 (f topIdx + 1) (hge.trans (Order.le_succ _))
  have hf_in : RealizesAddIn SoundAddHierarchy.R1Plus d f :=
    (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf_min.1
  obtain ⟨I₀, E₀, m, wordOf, hV, _, hE0_spec, hword_in, ⟨hC_f, hev_f⟩, _, _, _, _, _, hfs_real, hfs_le_cov, hfs_le⟩ :=
    collapseRealization_props hk_pos hf_in
  have hf_eq : f = f_star :=
    (hf_min.2 f_star ((realizesAddIn_ofPresents_iff hQ1 le_rfl).mp hfs_real)
      (hfs_le SoundAddHierarchy.R1Plus f hf_in)).symm
  -- Reflect `F = insert 0 (Finset.univ.image f)` below `μ`
  let F : Finset O := insert 0 (Finset.univ.image f)
  have hF_lt : ∀ u ∈ F, u < f topIdx + 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact lt_of_le_of_lt (Ordinal.zero_le _) (Order.lt_succ (f topIdx))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
      exact lt_of_le_of_lt (hf_min.1.monotone (Nat.le_sub_one_of_lt i.isLt)) (Order.lt_succ _)
  obtain ⟨c, _, hc_lt, hc_mono, hc_r1, hc_add⟩ :=
    SoundAddHierarchy.R1Plus.r₁_reflect (Set.mem_univ μ) (Set.mem_univ (f topIdx + 1)) hQ_mu F hF_lt
  have h0F : (0 : O) ∈ F := Finset.mem_insert_self 0 _
  have hfF : ∀ i : Fin k, f i ∈ F := fun i => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hc0 : c 0 = 0 := by
    have h00 : c 0 + c 0 = c 0 := (hc_add 0 h0F 0 h0F 0 h0F).mp (add_zero 0)
    by_contra hne
    exact (lt_irrefl (log ω (c 0))) (log_lt_of_add_eq_right (pos_iff_ne_zero.mpr hne) h00)
  -- Define `h_0 q = ω ^ log ω (c (f i))` on `I₀`
  let h_0 : ℚ → O := fun q =>
    if h : ∃ i : Fin k, (i.val : ℚ) = q then (ω : O) ^ log ω (c (f (Classical.choose h))) else 0
  have hh0_val : ∀ i : Fin k, h_0 (i.val : ℚ) = (ω : O) ^ log ω (c (f i)) := by
    intro i
    have hex : ∃ j : Fin k, (j.val : ℚ) = (i.val : ℚ) := ⟨i, rfl⟩
    simp only [h_0, dif_pos hex]
    congr 3
    exact Fin.ext (Nat.cast_injective (Classical.choose_spec hex))
  let h_f : ℚ → O := fun q => if h : ∃ i : Fin k, (i.val : ℚ) = q then f (Classical.choose h) else 0
  have hhf_val : ∀ i : Fin k, h_f (i.val : ℚ) = f i := by
    intro i
    have hex : ∃ j : Fin k, (j.val : ℚ) = (i.val : ℚ) := ⟨i, rfl⟩
    simp only [h_f, dif_pos hex]
    congr 1
    exact Fin.ext (Nat.cast_injective (Classical.choose_spec hex))
  have hI0_ex : ∀ q ∈ I₀, ∃ i : Fin k, (i.val : ℚ) = q ∧ 0 < f i := by
    intro q hq
    have hpos_hf : 0 < h_f q := hC_f.1.1 q hq
    have hex : ∃ i : Fin k, (i.val : ℚ) = q := by
      by_contra hno; simp [h_f, hno] at hpos_hf
    obtain ⟨i, hi_eq⟩ := hex
    exact ⟨i, hi_eq, by rw [← hhf_val i, hi_eq]; exact hpos_hf⟩
  have hlog_0 : AddWord.IsLogStrictOn h_0 (I₀ : Set ℚ) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨i, rfl, _⟩ := hI0_ex q hq
      rw [hh0_val i]; exact opow_pos _ omega0_pos
    · intro q₁ hq₁ q₂ hq₂ hlt
      obtain ⟨i₁, rfl, hpos₁⟩ := hI0_ex q₁ hq₁
      obtain ⟨i₂, rfl, hpos₂⟩ := hI0_ex q₂ hq₂
      have hlog_f : log ω (f i₁) < log ω (f i₂) := by
        simpa [hhf_val] using hC_f.1.2 (i₁.val : ℚ) hq₁ (i₂.val : ℚ) hq₂ hlt
      have hf_abs : f i₁ + f i₂ = f i₂ := add_eq_right_of_log_lt hpos₂.ne' hlog_f
      have hc_abs : c (f i₁) + c (f i₂) = c (f i₂) := (hc_add _ (hfF i₁) _ (hfF i₂) _ (hfF i₂)).mp hf_abs
      have hc_pos₁ : 0 < c (f i₁) := hc0 ▸ hc_mono 0 h0F (f i₁) (hfF i₁) hpos₁
      have hlog_c : log ω (c (f i₁)) < log ω (c (f i₂)) := log_lt_of_add_eq_right hc_pos₁ hc_abs
      rw [hh0_val i₁, hh0_val i₂, Ordinal.log_opow one_lt_omega0, Ordinal.log_opow one_lt_omega0]
      exact hlog_c
  -- Prove `evalWord h_0 (wordOf i) ≤ c (f i)` by well-founded induction on `f i`
  have hev_le_c : ∀ (ξ : O) (i : Fin k), f i = ξ → AddWord.evalWord h_0 (wordOf i) ≤ c (f i) := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro i hfi
      by_cases h0 : f i = 0
      · have hw0 : wordOf i = AddWord.zero := by
          rcases eq_or_ne (wordOf i) AddWord.zero with h | hne
          · exact h
          · have hlt := AddWord.evalWord_strictMono hC_f.1 (inDom_zero I₀) (hword_in i).1
              (lt_of_le_of_ne (AddWord.zero_le _) hne.symm)
            rw [AddWord.evalWord_zero, hev_f i, h0] at hlt
            exact False.elim (lt_irrefl _ hlt)
        rw [hw0, AddWord.evalWord_zero, h0, hc0]
      · have hpos : 0 < f i := pos_iff_ne_zero.mpr h0
        by_cases hp : IsPrincipal (· + ·) (f i)
        · have hsing : ∃ q ∈ I₀, wordOf i = AddWord.singleton q := by
            rcases hwl : (wordOf i).val with _ | ⟨q, qs⟩
            · have : wordOf i = AddWord.zero := Subtype.ext hwl
              have : f i = 0 := by rw [← hev_f i, this, AddWord.evalWord_zero]
              exact False.elim (h0 this)
            · rcases qs with _ | ⟨q', qs'⟩
              · exact ⟨q, (hword_in i).1 q (hwl ▸ List.mem_cons_self ..), Subtype.ext hwl⟩
              · exfalso
                let w1 : W := AddWord.singleton q
                let w2 : W := ⟨q' :: qs', (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).2⟩
                have hadd_eq : AddWord.add w1 w2 = wordOf i := by
                  have hge : q ≥ q' := (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).1 q' (List.mem_cons_self ..)
                  apply Subtype.ext; change AddWord.addList [q] (q' :: qs') = (wordOf i).val
                  rw [hwl]; simp [AddWord.addList, not_lt.mpr hge]
                have hw1_dom : InDom I₀ w1 := inDom_singleton ((hword_in i).1 q (hwl ▸ List.mem_cons_self ..))
                have hw2_dom : InDom I₀ w2 := fun r hr => (hword_in i).1 r (hwl ▸ List.mem_cons_of_mem q hr)
                have h1 : AddWord.evalWord h_f w1 < f i := by
                  rw [← hev_f i]
                  exact AddWord.evalWord_strictMono hC_f.1 hw1_dom (hword_in i).1
                    (by change List.Lex (· < ·) [q] (wordOf i).val; rw [hwl]; exact List.Lex.rel_tail (by simp))
                have h2 : AddWord.evalWord h_f w2 < f i := by
                  rw [← hev_f i]
                  have hlex : ∀ (r : ℚ) (l : List ℚ), l.Pairwise (· ≥ ·) →
                      (∀ y ∈ l, r ≥ y) → List.Lex (· < ·) l (r :: l) := by
                    intro r l
                    induction l with
                    | nil => intro _ _; exact List.Lex.nil
                    | cons x xs ih' =>
                      intro hpw hge_all
                      rcases lt_or_eq_of_le (hge_all x (List.mem_cons_self ..)) with hlt | rfl
                      · exact List.Lex.rel hlt
                      · exact List.Lex.cons (ih' (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1)
                  exact AddWord.evalWord_strictMono hC_f.1 hw2_dom (hword_in i).1
                    (by change List.Lex (· < ·) (q' :: qs') (wordOf i).val; rw [hwl]
                        exact hlex q (q' :: qs') (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).2
                          (List.pairwise_cons.mp (hwl ▸ (wordOf i).2)).1)
                have hsum : AddWord.evalWord h_f w1 + AddWord.evalWord h_f w2 = f i := by
                  rw [← AddWord.evalWord_add hC_f.1 hw1_dom hw2_dom, hadd_eq, hev_f i]
                exact (hp h1 h2).ne hsum
          obtain ⟨q, hqI, hw_sing⟩ := hsing
          obtain ⟨j, rfl, _⟩ := hI0_ex q hqI
          have hfj_eq : f j = f i := by
            rw [← hev_f i, hw_sing, AddWord.evalWord_singleton, hhf_val j]
          have hji : j = i := hf_min.1.injective hfj_eq
          subst hji
          rw [hw_sing, AddWord.evalWord_singleton, hh0_val j]
          have hcj_pos : 0 < c (f j) := hc0 ▸ hc_mono 0 h0F (f j) (hfF j) hpos
          exact opow_log_le_self ω hcj_pos.ne'
        · obtain ⟨a, b, ha, hb, hab⟩ := exists_add_split_of_not_principal hpos hp
          obtain ⟨a', ⟨i₁, rfl⟩, b', ⟨i₂, rfl⟩, ha', hb', hab'⟩ :=
            hf_min.1.2.1 rfl (f i) ⟨i, rfl⟩ ⟨a, b, ha, hb, hab⟩
          have h1 := ih (f i₁) (hfi ▸ ha') i₁ rfl
          have h2 := ih (f i₂) (hfi ▸ hb') i₂ rfl
          have hadd_w : AddWord.add (wordOf i₁) (wordOf i₂) = wordOf i := by
            rcases lt_trichotomy (AddWord.add (wordOf i₁) (wordOf i₂)) (wordOf i) with h | h | h
            · have hlt := AddWord.evalWord_strictMono hC_f.1 (inDom_add (hword_in i₁).1 (hword_in i₂).1) (hword_in i).1 h
              rw [AddWord.evalWord_add hC_f.1 (hword_in i₁).1 (hword_in i₂).1, hev_f i₁, hev_f i₂, hev_f i, hab'] at hlt
              exact False.elim (lt_irrefl _ hlt)
            · exact h
            · have hlt := AddWord.evalWord_strictMono hC_f.1 (hword_in i).1 (inDom_add (hword_in i₁).1 (hword_in i₂).1) h
              rw [AddWord.evalWord_add hC_f.1 (hword_in i₁).1 (hword_in i₂).1, hev_f i₁, hev_f i₂, hev_f i, hab'] at hlt
              exact False.elim (lt_irrefl _ hlt)
          rw [← hadd_w, AddWord.evalWord_add hlog_0 (hword_in i₁).1 (hword_in i₂).1]
          calc AddWord.evalWord h_0 (wordOf i₁) + AddWord.evalWord h_0 (wordOf i₂)
              ≤ c (f i₁) + c (f i₂) := add_le_add h1 h2
            _ = c (f i) := (hc_add _ (hfF i₁) _ (hfF i₂) _ (hfF i)).mp hab'
  have hC_0 : PatCover SoundAddHierarchy.R1Plus I₀ E₀ m h_0 := by
    refine ⟨hlog_0, Set.mem_univ _, ?_⟩
    intro p hp
    have hpV := hV.2 p hp
    obtain ⟨i, j, hi_eq, hj_eq, hij, hr1_ij⟩ := hE0_spec p hp
    have hcfi_lt : c (f i) < c (f j) := hc_mono _ (hfF i) _ (hfF j) (hf_min.1.1 hij)
    have hcr1 : Q1 1 (c (f i)) (c (f j)) := hc_r1 _ (hfF i) _ (hfF j) hr1_ij
    have hcfi_prin : IsPrincipal (· + ·) (c (f i)) :=
      SoundAddHierarchy.R1Plus.r₁_principal (Set.mem_univ _) (Set.mem_univ _) hcfi_lt hcr1
    have hcfi_pos : 0 < c (f i) := by
      have hfi_pos : 0 < f i := by
        by_contra h0; push Not at h0
        have hfi0 : f i = 0 := nonpos_iff_eq_zero.mp h0
        have hfj0 := SoundAddHierarchy.R1Plus.r₁_zero_eq (Set.mem_univ _) (hfi0 ▸ hr1_ij)
        exact (hf_min.1.1 hij).ne (hfi0.trans hfj0.symm)
      exact hc0 ▸ hc_mono 0 h0F (f i) (hfF i) hfi_pos
    have hh0_eq_c : h_0 p.1 = c (f i) := by
      rw [← hi_eq, hh0_val i]
      rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow (c (f i))).mp hcfi_prin with h0 | ⟨γ, hγ⟩
      · exact False.elim (hcfi_pos.ne' h0)
      · rw [hγ, Ordinal.log_opow one_lt_omega0]
    have hle1 : h_0 p.1 ≤ AddWord.evalWord h_0 p.2 := by
      rw [← AddWord.evalWord_singleton (f := h_0) (x := p.1)]
      exact (AddWord.evalWord_strictMono hlog_0 (inDom_singleton hpV.1) hpV.2.1 hpV.2.2.1).le
    have hle2 : AddWord.evalWord h_0 p.2 ≤ c (f j) := by
      rw [← hj_eq]; exact hev_le_c (f j) j rfl
    exact SoundAddHierarchy.R1Plus.r₁_between (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (hh0_eq_c ▸ hcr1) hle1 hle2
  have hle_top : f topIdx ≤ AddWord.evalWord h_0 (wordOf topIdx) := by
    rw [hf_eq]; exact hfs_le_cov SoundAddHierarchy.R1Plus h_0 hC_0 topIdx
  have hlt_mu : AddWord.evalWord h_0 (wordOf topIdx) < μ :=
    lt_of_le_of_lt (hev_le_c (f topIdx) topIdx rfl) (hc_lt (f topIdx) (hfF topIdx))
  exact (lt_of_le_of_lt hle_top hlt_mu).not_ge hge

/-- **Carlson (2001), Theorem 5.12**: the exact additive order-1 core of `R₁⁺` is
`Set.Iio epsilonIntersectionMin`. -/
theorem sourceCore_R1_eq_Iio_mu : sourceCore 1 true Q1 = Set.Iio μ := by
  let S : Set O := (sourceCore 1 true Q1)ᶜ
  have hmu_mem : μ ∈ S := fun h => (lt_irrefl μ) (sourceCore_R1_subset_Iio_mu h)
  let κ : O := sInf S
  have hκ_mem : κ ∈ S := csInf_mem ⟨μ, hmu_mem⟩
  have hκ_le_mu : κ ≤ μ := csInf_le (OrderBot.bddBelow S) hmu_mem
  have hcore_eq : sourceCore 1 true Q1 = Set.Iio κ := by
    ext x
    constructor
    · intro hx
      by_contra hge; push Not at hge
      exact hκ_mem (sourceCore_R1_downward_closed hx hge)
    · intro hlt
      by_contra hnot
      exact (csInf_le (OrderBot.bddBelow S) hnot).not_gt hlt
  suffices hmu_le_κ : μ ≤ κ by
    rw [hcore_eq, le_antisymm hκ_le_mu hmu_le_κ]
  -- Show `κ ∈ unboundedRowOne Q1`, i.e., `∀ y ≥ κ, Q1 1 κ y`
  apply (one_row_least_unbounded hQ1).2 κ
  intro y hy
  rw [rowOne_iff_finiteCopy hQ1 le_rfl]
  refine ⟨hy, ?_⟩
  intro F hF
  -- For each `z ∈ F` with `z < κ`, pick a `SignedMinimal` witness `h_z` containing `z`
  have hwit : ∀ z : O, z < κ →
      ∃ (kz : ℕ) (dz : SignedDiagram 1 kz) (hz : Fin kz → O),
        SignedMinimal Q1 1 true dz hz ∧ z ∈ Set.range hz := by
    intro z hz
    have : z ∈ sourceCore 1 true Q1 := hcore_eq ▸ hz
    exact this
  let F_below : Finset O := F.filter (· < κ)
  let witnessFinset : O → Finset O := fun z =>
    if hz : z < κ then
      let kz := Classical.choose (hwit z hz)
      let dz := Classical.choose (Classical.choose_spec (hwit z hz))
      let hz_fn := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit z hz)))
      Finset.univ.image hz_fn
    else ∅
  let F' : Finset O := F ∪ F_below.biUnion witnessFinset
  obtain ⟨U, hFU, hU_addClosed⟩ := exists_finset_addClosed_superset F'
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let f_U : Fin U.card → O := fun i => (e i).1
  have hf_U_strict : StrictMono f_U := fun i j hij => e.strictMono hij
  have hf_U_range : Set.range f_U = (U : Set O) := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hu; exact ⟨e.symm ⟨u, hu⟩, by simp [f_U]⟩
  let d_U : SignedDiagram 1 U.card := signedDiagram Q1 1 true f_U
  have hf_U_real : RealizesSigned Q1 1 true d_U f_U :=
    ⟨hf_U_strict, fun _ => hf_U_range ▸ hU_addClosed, rfl⟩
  obtain ⟨g_U, hg_U_min, hg_U_le⟩ := exists_signed_minimal_below hf_U_real
  -- Define `c : O → O` via `g_U` on `U`
  let c : O → O := fun u => if hu : u ∈ U then g_U (e.symm ⟨u, hu⟩) else 0
  have hc_val : ∀ u (hu : u ∈ U), c u = g_U (e.symm ⟨u, hu⟩) := fun u hu => dif_pos hu
  have hF_sub_U : F ⊆ U := Finset.subset_union_left.trans hFU
  have hfU_in : RealizesAddIn SoundAddHierarchy.R1Plus d_U f_U :=
    (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf_U_real
  have hgU_in : RealizesAddIn SoundAddHierarchy.R1Plus d_U g_U :=
    (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hg_U_min.1
  obtain ⟨hr1_iff, h0_iff, hadd_iff⟩ := realizesAddIn_atomic_iff hfU_in hgU_in
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · -- `∀ u ∈ F, u < κ → c u = u`
    intro u hu huκ
    have huU : u ∈ U := hF_sub_U hu
    rw [hc_val u huU]
    let kz := Classical.choose (hwit u huκ)
    let dz := Classical.choose (Classical.choose_spec (hwit u huκ))
    let hz_fn := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit u huκ)))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit u huκ)))
    have hmin_z : SignedMinimal Q1 1 true dz hz_fn := hspec.1
    obtain ⟨j₀, hj₀⟩ := hspec.2
    have hrange_sub : ∀ j : Fin kz, hz_fn j ∈ U := by
      intro j
      apply hFU
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huκ⟩, ?_⟩
      simp only [witnessFinset, dif_pos huκ]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    let ι : Fin kz → Fin U.card := fun j => e.symm ⟨hz_fn j, hrange_sub j⟩
    have hfU_ι : ∀ j, f_U (ι j) = hz_fn j := fun j => by simp [f_U, ι]
    have hι_strict : StrictMono ι := fun j₁ j₂ hj =>
      hf_U_strict.lt_iff_lt.mp (by rw [hfU_ι, hfU_ι]; exact hmin_z.1.1 hj)
    let g_sub : Fin kz → O := fun j => g_U (ι j)
    have hg_sub_strict : StrictMono g_sub := fun j₁ j₂ hj => hg_U_min.1.1 (hι_strict hj)
    have hg_sub_diag : signedDiagram Q1 1 true g_sub = dz := by
      rw [← hmin_z.1.2.2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext r j₁ j₂
        have hr : r.val = 0 ∨ r.val = 1 := by omega
        rcases hr with hr0 | hr1
        · change decide (Q1 r (g_sub j₁) (g_sub j₂)) = decide (Q1 r (hz_fn j₁) (hz_fn j₂))
          have hr_eq : (r : ℕ) = 0 := hr0
          rw [hr_eq]
          simp [hQ1.1, hg_sub_strict.le_iff_le, hmin_z.1.1.le_iff_le]
        · change decide (Q1 r (g_sub j₁) (g_sub j₂)) = decide (Q1 r (hz_fn j₁) (hz_fn j₂))
          have hr_eq : (r : ℕ) = 1 := hr1
          rw [hr_eq]
          have hiff : Q1 1 (g_U (ι j₁)) (g_U (ι j₂)) ↔ Q1 1 (f_U (ι j₁)) (f_U (ι j₂)) :=
            (hr1_iff (ι j₁) (ι j₂)).symm
          simp [g_sub, ← hfU_ι, hiff]
      · funext j
        change (true && decide (g_sub j = 0)) = (true && decide (hz_fn j = 0))
        simp [g_sub, ← hfU_ι, (h0_iff (ι j)).symm]
      · funext j₁ j₂ j₃
        change (true && decide (g_sub j₁ + g_sub j₂ = g_sub j₃)) =
          (true && decide (hz_fn j₁ + hz_fn j₂ = hz_fn j₃))
        simp [g_sub, ← hfU_ι, (hadd_iff (ι j₁) (ι j₂) (ι j₃)).symm]
    have hg_sub_addClosed : AddClosed (Set.range g_sub) := by
      rintro w ⟨j, rfl⟩ ⟨a, b, ha, hb, hab⟩
      have hzj_pos : 0 < hz_fn j := by
        by_contra h0; push Not at h0
        have hz0 : hz_fn j = 0 := nonpos_iff_eq_zero.mp h0
        have hg0 : g_sub j = 0 := (h0_iff (ι j)).mp (by rw [hfU_ι]; exact hz0)
        rw [hg0] at ha; exact (not_lt_of_ge (Ordinal.zero_le a)) ha
      have hzj_np : ¬ IsPrincipal (· + ·) (hz_fn j) := by
        intro hp
        -- Wait: `g_sub j` is in `range g_U`, which is `AddClosed`!
        -- If `hz_fn j` is principal, is `g_sub j` principal?
        -- YES, because `g_U` realizes `d_U` and `f_U (ι j) = hz_fn j` is principal!
        -- Wait: if `g_sub j = g_U (ι j)` is NOT principal, then since `Set.range g_U` is `AddClosed`,
        -- there exist `i₁, i₂ : Fin U.card` with `g_U i₁ < g_U (ι j)`, `g_U i₂ < g_U (ι j)`, `g_U i₁ + g_U i₂ = g_U (ι j)`!
        -- Then `f_U i₁ < f_U (ι j) = hz_fn j`, `f_U i₂ < hz_fn j`, and `f_U i₁ + f_U i₂ = hz_fn j`,
        -- contradicting `hp`!
        obtain ⟨a', ⟨i₁, rfl⟩, b', ⟨i₂, rfl⟩, ha', hb', hab'⟩ :=
          hg_U_min.1.2.1 rfl (g_U (ι j)) ⟨ι j, rfl⟩ ⟨a, b, ha, hb, hab⟩
        have h1 : f_U i₁ < hz_fn j := by rw [← hfU_ι j]; exact hf_U_strict (hg_U_min.1.1.lt_iff_lt.mp ha')
        have h2 : f_U i₂ < hz_fn j := by rw [← hfU_ι j]; exact hf_U_strict (hg_U_min.1.1.lt_iff_lt.mp hb')
        have hsum : f_U i₁ + f_U i₂ = hz_fn j := by rw [← hfU_ι j]; exact (hadd_iff i₁ i₂ (ι j)).mpr hab'
        exact (hp h1 h2).ne hsum
      obtain ⟨a', b', ha', hb', hab'⟩ := exists_add_split_of_not_principal hzj_pos hzj_np
      obtain ⟨a'', ⟨j₁, rfl⟩, b'', ⟨j₂, rfl⟩, ha'', hb'', hab''⟩ :=
        hmin_z.1.2.1 rfl (hz_fn j) ⟨j, rfl⟩ ⟨a', b', ha', hb', hab'⟩
      refine ⟨g_sub j₁, ⟨j₁, rfl⟩, g_sub j₂, ⟨j₂, rfl⟩,
        hg_sub_strict (hmin_z.1.1.lt_iff_lt.mp ha''),
        hg_sub_strict (hmin_z.1.1.lt_iff_lt.mp hb''),
        (hadd_iff (ι j₁) (ι j₂) (ι j)).mp (by rw [hfU_ι, hfU_ι, hfU_ι]; exact hab'')⟩
    have hg_sub_le : g_sub ≤ hz_fn := fun j => (hg_U_le (ι j)).trans_eq (hfU_ι j)
    have hg_sub_eq : g_sub = hz_fn := hmin_z.2 g_sub ⟨hg_sub_strict, fun _ => hg_sub_addClosed, hg_sub_diag⟩ hg_sub_le
    have hidx_eq : e.symm ⟨u, huU⟩ = ι j₀ := by
      apply e.injective; apply Subtype.ext; simp [ι, hj₀]
    rw [hidx_eq]
    exact (congrFun hg_sub_eq j₀).trans hj₀
  · -- `∀ u ∈ F, c u < κ`
    intro u hu
    rw [hc_val u (hF_sub_U hu)]
    have hmem : g_U (e.symm ⟨u, hF_sub_U hu⟩) ∈ sourceCore 1 true Q1 :=
      ⟨U.card, d_U, g_U, hg_U_min, _, rfl⟩
    exact hcore_eq ▸ hmem
  · -- `∀ u ∈ F, ∀ v ∈ F, u < v → c u < c v`
    intro u hu v hv huv
    rw [hc_val u (hF_sub_U hu), hc_val v (hF_sub_U hv)]
    exact hg_U_min.1.1 (e.symm.lt_iff_lt.mpr huv)
  · -- `∀ u ∈ F, ∀ v ∈ F, Q1 1 u v → Q1 1 (c u) (c v)`
    intro u hu v hv huv
    rw [hc_val u (hF_sub_U hu), hc_val v (hF_sub_U hv)]
    exact (hr1_iff (e.symm ⟨u, hF_sub_U hu⟩) (e.symm ⟨v, hF_sub_U hv⟩)).mp (by simpa [f_U] using huv)
  · -- `∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, u + v = w ↔ c u + c v = c w`
    intro u hu v hv w hw
    rw [hc_val u (hF_sub_U hu), hc_val v (hF_sub_U hv), hc_val w (hF_sub_U hw)]
    simpa [f_U] using hadd_iff (e.symm ⟨u, hF_sub_U hu⟩) (e.symm ⟨v, hF_sub_U hv⟩) (e.symm ⟨w, hF_sub_U hw⟩)

end AdditiveCore

/-! ### 5. Additive Order-1 Categoricity Across Sound Additive Hierarchies (Carlson 2001, §9) -/

section AdditiveCategoricity

/-- A `SoundAddHierarchy B` agrees with `R₁⁺` below `μ = epsilonIntersectionMin`. -/
def AgreesBelowMu (B : SoundAddHierarchy) : Prop :=
  ∀ x ∈ B.dom, ∀ y ∈ B.dom, x < μ → y < μ → (B.r₁ x y ↔ Q1 1 x y)

theorem agreesBelowMu_R1Plus : AgreesBelowMu SoundAddHierarchy.R1Plus :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem agreesBelowMu_restrictIio {B : SoundAddHierarchy} (hB : AgreesBelowMu B)
    {lam : O} (hlam : 0 < lam) : AgreesBelowMu (B.restrictIio hlam) :=
  fun x hx y hy hxμ hyμ => hB x hx.1 y hy.1 hxμ hyμ

/-- **Carlson (2001), Theorem 9.1**: if `B` is any `SoundAddHierarchy` agreeing with `R₁⁺` below
`μ`, then every `B`-realizable finite additive order-1 diagram `d` has a unique `B`-isominimal
realization `f_star`, which coincides with the unique `R₁⁺`-isominimal realization of `d`, lies
strictly below `μ`, and is pointwise `≤` every realization of `d` in `B`. -/
theorem additive_categoricity_unique_isominimal {B : SoundAddHierarchy} (hB : AgreesBelowMu B)
    {k : ℕ} {d : SignedDiagram 1 k} {f : Fin k → O} (hf : RealizesAddIn B d f) :
    ∃ f_star : Fin k → O,
      IsominimalIn B d f_star ∧
      IsominimalIn SoundAddHierarchy.R1Plus d f_star ∧
      (∀ i, f_star i < μ) ∧
      (∀ g, RealizesAddIn B d g → f_star ≤ g) ∧
      (∀ g, IsominimalIn B d g → g = f_star) := by
  obtain ⟨f_star, hf_star_R1, hle_all⟩ := exists_universal_least_R1_realization hf
  have hfs_min_R1 : IsominimalIn SoundAddHierarchy.R1Plus d f_star :=
    ⟨hf_star_R1, fun g hg hgf => le_antisymm hgf (hle_all SoundAddHierarchy.R1Plus g hg)⟩
  have hfs_lt_mu : ∀ i, f_star i < μ := fun i =>
    sourceCore_R1_subset_Iio_mu ⟨k, d, f_star, (isominimalIn_ofPresents_iff hQ1 le_rfl).mp hfs_min_R1, i, rfl⟩
  have hfs_dom : ∀ i, f_star i ∈ B.dom := by
    intro i
    rcases eq_or_lt_of_le (hle_all B f hf i) with heq | hlt
    · exact heq ▸ hf.2.1 i
    · exact B.down_closed (hf.2.1 i) hlt
  have hfs_diag_B : signedDiagram B.toRows 1 true f_star = d := by
    rw [← hf_star_R1.2.2.2]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    funext j i₁ i₂
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with hj0 | hj1
    · change decide (B.toRows j (f_star i₁) (f_star i₂)) =
        decide (SoundAddHierarchy.R1Plus.toRows j (f_star i₁) (f_star i₂))
      simp [SoundAddHierarchy.toRows, hj0]
    · change decide (B.toRows j (f_star i₁) (f_star i₂)) =
        decide (SoundAddHierarchy.R1Plus.toRows j (f_star i₁) (f_star i₂))
      simp only [SoundAddHierarchy.toRows, hj1, one_ne_zero, ↓reduceIte,
        SoundAddHierarchy.R1Plus, SoundAddHierarchy.ofPresents]
      simp [hB (f_star i₁) (hfs_dom i₁) (f_star i₂) (hfs_dom i₂) (hfs_lt_mu i₁) (hfs_lt_mu i₂)]
  have hfs_real_B : RealizesAddIn B d f_star :=
    ⟨hf_star_R1.1, hfs_dom, hf_star_R1.2.2.1, hfs_diag_B⟩
  have hfs_min_B : IsominimalIn B d f_star :=
    ⟨hfs_real_B, fun g hg hgf => le_antisymm hgf (hle_all B g hg)⟩
  refine ⟨f_star, hfs_min_B, hfs_min_R1, hfs_lt_mu, fun g hg => hle_all B g hg, ?_⟩
  intro g hg
  exact (hg.2 f_star hfs_real_B (hle_all B g hg.1)).symm

/-- **Carlson (2001), Corollary 9.2 (inclusion)**: for any `SoundAddHierarchy B` agreeing with
`R₁⁺` below `μ`, `addCore B ⊆ Set.Iio μ ∩ B.dom`. -/
theorem additive_categoricity_core_subset {B : SoundAddHierarchy} (hB : AgreesBelowMu B) :
    addCore B ⊆ Set.Iio μ ∩ B.dom := by
  rintro x ⟨k, d, f, hf_min, i, rfl⟩
  obtain ⟨f_star, _, _, hlt, _, huniq⟩ := additive_categoricity_unique_isominimal hB hf_min.1
  have hfeq := huniq f hf_min
  exact ⟨hfeq ▸ hlt i, hf_min.1.2.1 i⟩

/-- **Carlson (2001), Corollary 9.2 (exact equality)**: whenever a `SoundAddHierarchy B` agrees
with `R₁⁺` below `μ` and contains `Set.Iio μ`, its additive order-1 core coincides identically
with `Set.Iio μ = sourceCore 1 true Q1`. -/
theorem additive_categoricity_core {B : SoundAddHierarchy} (hB : AgreesBelowMu B)
    (hdom : Set.Iio μ ⊆ B.dom) :
    addCore B = Set.Iio μ := by
  apply Set.Subset.antisymm
  · exact (additive_categoricity_core_subset hB).trans Set.inter_subset_left
  · intro x hx
    have hx_core : x ∈ sourceCore 1 true Q1 := sourceCore_R1_eq_Iio_mu.symm ▸ hx
    obtain ⟨k, d, f, hf_min, i, rfl⟩ := hx_core
    have hf_lt_mu : ∀ j, f j < μ := fun j =>
      sourceCore_R1_subset_Iio_mu ⟨k, d, f, hf_min, j, rfl⟩
    have hf_dom : ∀ j, f j ∈ B.dom := fun j => hdom (hf_lt_mu j)
    have hf_in_R1 : RealizesAddIn SoundAddHierarchy.R1Plus d f :=
      (realizesAddIn_ofPresents_iff hQ1 le_rfl).mpr hf_min.1
    have hf_diag_B : signedDiagram B.toRows 1 true f = d := by
      rw [← hf_in_R1.2.2.2]
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      funext r i₁ i₂
      have hr : r.val = 0 ∨ r.val = 1 := by omega
      rcases hr with hr0 | hr1
      · change decide (B.toRows r (f i₁) (f i₂)) =
          decide (SoundAddHierarchy.R1Plus.toRows r (f i₁) (f i₂))
        simp [SoundAddHierarchy.toRows, hr0]
      · change decide (B.toRows r (f i₁) (f i₂)) =
          decide (SoundAddHierarchy.R1Plus.toRows r (f i₁) (f i₂))
        simp only [SoundAddHierarchy.toRows, hr1, one_ne_zero, ↓reduceIte,
          SoundAddHierarchy.R1Plus, SoundAddHierarchy.ofPresents]
        simp [hB (f i₁) (hf_dom i₁) (f i₂) (hf_dom i₂) (hf_lt_mu i₁) (hf_lt_mu i₂)]
    have hf_real_B : RealizesAddIn B d f := ⟨hf_in_R1.1, hf_dom, hf_in_R1.2.2.1, hf_diag_B⟩
    have hf_min_B : IsominimalIn B d f :=
      ⟨hf_real_B, fun g hg hgf => le_antisymm hgf (r1_isominimal_le_all hf_min hg)⟩
    exact ⟨k, d, f, hf_min_B, i, rfl⟩

/-- General instantiation for any additive `R_k⁺` presentation (`1 ≤ k`) whose row 1 agrees with
`Q1 1` below `μ`. -/
theorem ofPresents_sourceCore_eq_Iio_mu {R : Rows} {k : ℕ} (hR : presents (· ≤ k) true R)
    (hk : 1 ≤ k) (hagree : ∀ x < μ, ∀ y < μ, R 1 x y ↔ Q1 1 x y) :
    sourceCore 1 true R = Set.Iio μ := by
  rw [← addCore_ofPresents_eq_sourceCore hR hk]
  exact additive_categoricity_core (fun x _ y _ hx hy => hagree x hx y hy)
    (fun _ _ => Set.mem_univ _)

/-- Initial-segment restriction `B.restrictIio hlam` always has `addCore ⊆ Set.Iio (min lam μ)`. -/
theorem restrictIio_core_subset {B : SoundAddHierarchy} (hB : AgreesBelowMu B)
    {lam : O} (hlam : 0 < lam) :
    addCore (B.restrictIio hlam) ⊆ Set.Iio (min lam μ) := by
  intro x hx
  have h := additive_categoricity_core_subset (agreesBelowMu_restrictIio hB hlam) hx
  exact lt_min h.2.2 h.1

/-- Initial-segment restriction `B.restrictIio hlam` with `μ ≤ lam` and `Set.Iio μ ⊆ B.dom`
retains the exact full additive order-1 core `Set.Iio μ`. -/
theorem restrictIio_core_eq_Iio_mu {B : SoundAddHierarchy} (hB : AgreesBelowMu B)
    (hdom : Set.Iio μ ⊆ B.dom) {lam : O} (hlam : 0 < lam) (hmu : μ ≤ lam) :
    addCore (B.restrictIio hlam) = Set.Iio μ :=
  additive_categoricity_core (agreesBelowMu_restrictIio hB hlam)
    (fun x hx => ⟨hdom hx, lt_of_lt_of_le hx hmu⟩)

end AdditiveCategoricity

end LogicUnity.CrossRepo.RnAdditiveCategoricity
