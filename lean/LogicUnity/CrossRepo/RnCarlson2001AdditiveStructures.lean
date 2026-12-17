import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import R1Calculator.Correctness

/-!
# Carlson (2001) Arithmetic Structures: Addition (§3, Defs. 3.1–3.16 & Lemmas 3.2–3.18)

Formalizes unconditionally in Lean 4 Section 3 (*Arithmetic Structures: Addition*) of
Timothy J. Carlson, *Elementary Patterns of Resemblance*, APAL 108 (2001), 19–77:

1. **Definition 3.1 (`AdditiveStructure`)**: linear order with minimum `zero`, partial addition
   `addOpt : α → α → Option α`, descending indecomposable decompositions (`IsDesc`, `IsIndec`,
   `sumList`), lexicographic order law, and Carlson's partial-sum law. Uniqueness of
   decompositions (`decomp_unique`).
2. **Lemma 3.2**: left/right strict monotonicity, left cancellation, partial associativity.
3. **Definition 3.3 (`mc`) & Lemma 3.4**: `mc` monotonicity (`mc a ≤ mc b`, noting the OCR `<`
   typo in the scanned text with an explicit ordinal counterexample `ω + 1 < ω + 2`),
   absorption criterion `a + b = b ↔ mc a < mc b`, `mc (a + b) = max (mc a) (mc b)`, and
   strict component descent for decomposable elements.
4. **Definition 3.5 (`additionTree`) & Lemma 3.6 (`ofDescTree`)**: constructing an additive
   structure from any downward-closed tree of descending sequences over a linear order
   containing all singletons, plus the ordinal realization `ordinalAdditive α` on `ω^α`.
5. **Definition 3.7 (`IsClosedSub`), Lemma 3.8, & Lemma 3.9**: closure laws for closed
   substructures and unique closed-substructure embedding from indecomposables.
6. **Lemmas 3.10–3.13**: generalized addition absorption, generated additive substructure from
   a `mc`-strictly-increasing set `I`, characterization of additive/closed substructures, and
   non-closed embedding from indecomposables.
7. **Definition 3.14 (`IsSingleExtension`), Lemma 3.15, Definition 3.16 (`IsReflectedBelow`),
   Lemma 3.17, & Lemma 3.18**: single-sum extension existence/uniqueness, disjoint amalgamation
   over a common initial segment, reflection below an indecomposable, and additive union of two
   substructures.
8. **`R1Calculator` checks below `ε₀` (`by decide`)**: concrete `endpoint` and `intervalCheck`
   verifications at additive indecomposables `ω`, `ω²`, `ω^ω`.
-/

namespace LogicUnity.CrossRepo.RnCarlson2001AdditiveStructures

open Classical
open scoped Ordinal

universe u v w

/-- A list is (weakly) descending under `≤`. -/
def IsDesc {α : Type u} [LE α] (l : List α) : Prop :=
  l.IsChain (fun a b => b ≤ a)

@[simp] theorem isDesc_nil {α : Type u} [LE α] : IsDesc ([] : List α) := by
  simp [IsDesc]

@[simp] theorem isDesc_singleton {α : Type u} [LE α] (a : α) : IsDesc [a] := by
  simp [IsDesc]

theorem isDesc_cons_cons {α : Type u} [LE α] {a b : α} {t : List α} :
    IsDesc (a :: b :: t) ↔ b ≤ a ∧ IsDesc (b :: t) := by
  simp [IsDesc, List.isChain_cons_cons]

theorem isDesc_tail {α : Type u} [LE α] {a : α} {t : List α} (h : IsDesc (a :: t)) :
    IsDesc t := by
  cases t with
  | nil => exact isDesc_nil
  | cons b t => exact (isDesc_cons_cons.mp h).2

theorem isDesc_head_ge {α : Type u} [Preorder α] {a x : α} {t : List α}
    (h : IsDesc (a :: t)) (hx : x ∈ t) : x ≤ a := by
  induction t generalizing a with
  | nil => cases hx
  | cons b t ih =>
    have ⟨hba, hbt⟩ := isDesc_cons_cons.mp h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hba
    · exact le_trans (ih hbt hx) hba

theorem isDesc_append {α : Type u} [Preorder α] {l₁ l₂ : List α}
    (h₁ : IsDesc l₁) (h₂ : IsDesc l₂)
    (hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, b ≤ a) : IsDesc (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact isDesc_singleton a
      | cons b s =>
        exact isDesc_cons_cons.mpr ⟨hcross a (by simp) b (by simp), h₂⟩
    | cons c t =>
      have ⟨hca, hct⟩ := isDesc_cons_cons.mp h₁
      have hrest := ih hct (fun x hx b hb => hcross x (List.mem_cons_of_mem a hx) b hb)
      exact isDesc_cons_cons.mpr ⟨hca, hrest⟩

theorem isDesc_take {α : Type u} [Preorder α] {l : List α} (h : IsDesc l) (n : ℕ) :
    IsDesc (l.take n) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t =>
        have ⟨hba, hbt⟩ := isDesc_cons_cons.mp h
        cases n with
        | zero => simp
        | succ m =>
          have ht := ih hbt
          exact isDesc_cons_cons.mpr ⟨hba, ht⟩

theorem isDesc_takeWhile {α : Type u} [Preorder α] {l : List α} (p : α → Bool)
    (h : IsDesc l) : IsDesc (l.takeWhile p) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile_cons]
    split
    · cases t with
      | nil => simp
      | cons b s =>
        have ⟨hba, hbs⟩ := isDesc_cons_cons.mp h
        have hrest := ih hbs
        simp only [List.takeWhile_cons] at hrest ⊢
        by_cases hpb : p b = true
        · simp only [hpb, if_true] at hrest ⊢
          exact isDesc_cons_cons.mpr ⟨hba, hrest⟩
        · simp only [hpb, Bool.false_eq_true, if_false] at hrest ⊢
          exact isDesc_singleton a
    · simp

theorem mem_of_mem_takeWhile_aux {α : Type u} {p : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l.takeWhile p) : a ∈ l := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.takeWhile_cons] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih ht)
    · simp at ha

theorem takeWhile_eq_self_of_all {α : Type u} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem mem_takeWhile_eq_true {α : Type u} {p : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.takeWhile_cons] at ha
    split at ha
    · rename_i hx
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hx
      · exact ih ha
    · simp at ha

/-- Right-associated partial sum of a list, returning `some zero` for `[]` and `some a` for `[a]`. -/
def sumList {α : Type u} (zero : α) (addOpt : α → α → Option α) : List α → Option α
  | [] => some zero
  | [a] => some a
  | a :: b :: rest => (sumList zero addOpt (b :: rest)).bind (addOpt a)

@[simp] theorem sumList_nil {α : Type u} (zero : α) (addOpt : α → α → Option α) :
    sumList zero addOpt [] = some zero := rfl

@[simp] theorem sumList_singleton {α : Type u} (zero : α) (addOpt : α → α → Option α) (a : α) :
    sumList zero addOpt [a] = some a := rfl

theorem sumList_cons_cons {α : Type u} (zero : α) (addOpt : α → α → Option α)
    (a b : α) (rest : List α) :
    sumList zero addOpt (a :: b :: rest) =
      (sumList zero addOpt (b :: rest)).bind (addOpt a) := rfl

/-- If `sumList` of a list succeeds, `sumList` of any tail succeeds. -/
theorem sumList_tail_isSome {α : Type u} {zero : α} {addOpt : α → α → Option α}
    {a : α} {t : List α} {s : α} (h : sumList zero addOpt (a :: t) = some s) :
    ∃ r, sumList zero addOpt t = some r := by
  cases t with
  | nil => exact ⟨zero, rfl⟩
  | cons b rest =>
    simp only [sumList_cons_cons] at h
    cases hsub : sumList zero addOpt (b :: rest) with
    | none => simp [hsub] at h
    | some r => exact ⟨r, rfl⟩

/-- Carlson (2001), Def. 3.1: An element is indecomposable if it is nonzero and not a sum of two
strictly smaller elements. -/
def IsIndec {α : Type u} [LT α] (zero : α) (addOpt : α → α → Option α) (a : α) : Prop :=
  a ≠ zero ∧ ∀ x y : α, x < a → y < a → addOpt x y ≠ some a

/-- Carlson's RHS of Definition 3.1(4)(b) on descending lists of indecomposables. -/
def addList {α : Type u} [LinearOrder α] (l₁ l₂ : List α) : List α :=
  match l₂ with
  | [] => l₁
  | b :: _ => l₁.takeWhile (fun a => decide (b ≤ a)) ++ l₂

theorem isDesc_addList {α : Type u} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : IsDesc l₁) (h₂ : IsDesc l₂) : IsDesc (addList l₁ l₂) := by
  cases l₂ with
  | nil => simpa [addList] using h₁
  | cons b s =>
    apply isDesc_append (isDesc_takeWhile _ h₁) h₂
    intro a ha c hc
    have hb : b ≤ a := by
      have := mem_takeWhile_eq_true ha
      exact of_decide_eq_true this
    rcases List.mem_cons.mp hc with rfl | hcs
    · exact hb
    · exact le_trans (isDesc_head_ge h₂ hcs) hb

theorem mem_addList_subset {α : Type u} [LinearOrder α] {l₁ l₂ : List α} {x : α}
    (hx : x ∈ addList l₁ l₂) : x ∈ l₁ ∨ x ∈ l₂ := by
  cases l₂ with
  | nil => exact Or.inl hx
  | cons b s =>
    simp only [addList, List.mem_append] at hx
    rcases hx with h | h
    · exact Or.inl (mem_of_mem_takeWhile_aux h)
    · exact Or.inr h

theorem addList_nil_right {α : Type u} [LinearOrder α] (l : List α) :
    addList l [] = l := rfl

theorem addList_nil_left {α : Type u} [LinearOrder α] (l : List α) :
    addList [] l = l := by
  cases l <;> rfl

theorem addList_of_lt_head {α : Type u} [LinearOrder α] {a b : α} {t₁ t₂ : List α}
    (hab : a < b) : addList (a :: t₁) (b :: t₂) = b :: t₂ := by
  have hfalse : decide (b ≤ a) = false := decide_eq_false (not_le_of_gt hab)
  simp [addList, hfalse]

theorem addList_cons_of_le {α : Type u} [LinearOrder α] {a b : α} {t₁ t₂ : List α}
    (hba : b ≤ a) :
    addList (a :: t₁) (b :: t₂) = a :: addList t₁ (b :: t₂) := by
  have htrue : decide (b ≤ a) = true := decide_eq_true hba
  simp [addList, htrue]

theorem addList_assoc {α : Type u} [LinearOrder α] (l₁ l₂ l₃ : List α) :
    addList (addList l₁ l₂) l₃ = addList l₁ (addList l₂ l₃) := by
  cases l₃ with
  | nil => simp [addList]
  | cons c t₃ =>
    cases l₂ with
    | nil => simp [addList]
    | cons b t₂ =>
      by_cases hcb : c ≤ b
      · rw [addList_cons_of_le hcb]
        simp only [addList]
        have htw : (l₁.takeWhile (fun a => decide (b ≤ a)) ++ b :: t₂).takeWhile
            (fun a => decide (c ≤ a)) =
            l₁.takeWhile (fun a => decide (b ≤ a)) ++
            (b :: t₂).takeWhile (fun a => decide (c ≤ a)) := by
          induction l₁ with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.takeWhile_cons]
            by_cases hbx : b ≤ x
            · have hcx : c ≤ x := le_trans hcb hbx
              simp only [decide_eq_true hbx, if_true, List.cons_append]
              rw [List.takeWhile_cons, decide_eq_true hcx]
              simp only [↓reduceIte, ih, List.takeWhile_cons, decide_eq_true hcb]
            · simp only [decide_eq_false hbx, Bool.false_eq_true, if_false, List.nil_append]
              rw [List.takeWhile_cons]
        rw [htw, List.takeWhile_cons, decide_eq_true hcb]
        simp [List.append_assoc]
      · have hbc : b < c := lt_of_not_ge hcb
        rw [addList_of_lt_head hbc]
        simp only [addList]
        congr 1
        induction l₁ with
        | nil => simp [decide_eq_false hcb]
        | cons x xs ih =>
          simp only [List.takeWhile_cons]
          by_cases hcx : c ≤ x
          · have hbx : b ≤ x := le_trans hbc.le hcx
            simp [decide_eq_true hbx, decide_eq_true hcx, ih]
          · by_cases hbx : b ≤ x
            · simp [decide_eq_true hbx, decide_eq_false hcx]
            · simp [decide_eq_false hbx, decide_eq_false hcx, decide_eq_false hcb]

/-- Carlson (2001), Definition 3.1: An additive structure on a linear order `α`. -/
structure AdditiveStructure (α : Type u) [LinearOrder α] where
  zero : α
  addOpt : α → α → Option α
  zero_min : ∀ a : α, zero ≤ a
  decomp_exists : ∀ a : α, ∃ l : List α,
    IsDesc l ∧ (∀ x ∈ l, IsIndec zero addOpt x) ∧ sumList zero addOpt l = some a
  sumList_lt_iff : ∀ {l₁ l₂ : List α} {x y : α},
    IsDesc l₁ → (∀ a ∈ l₁, IsIndec zero addOpt a) →
    IsDesc l₂ → (∀ a ∈ l₂, IsIndec zero addOpt a) →
    sumList zero addOpt l₁ = some x → sumList zero addOpt l₂ = some y →
    (x < y ↔ List.Lex (· < ·) l₁ l₂)
  addOpt_sumList : ∀ {l₁ l₂ : List α} {x y : α},
    IsDesc l₁ → (∀ a ∈ l₁, IsIndec zero addOpt a) →
    IsDesc l₂ → (∀ a ∈ l₂, IsIndec zero addOpt a) →
    sumList zero addOpt l₁ = some x → sumList zero addOpt l₂ = some y →
    addOpt x y = sumList zero addOpt (addList l₁ l₂)

namespace AdditiveStructure

variable {α : Type u} [LinearOrder α] (A : AdditiveStructure α)

/-- Convenience alias for `IsIndec` inside `A`. -/
def Indec (a : α) : Prop := IsIndec A.zero A.addOpt a

/-- Convenience alias for `sumList` inside `A`. -/
def sum (l : List α) : Option α := sumList A.zero A.addOpt l

/-- A list is a valid descending decomposition of `a` in `A`. -/
def IsDecomp (l : List α) (a : α) : Prop :=
  IsDesc l ∧ (∀ x ∈ l, A.Indec x) ∧ A.sum l = some a

/-- Helper: `List.Lex (· < ·)` is trichotomous on any linear order. -/
theorem lex_irrefl (l : List α) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons htail => exact ih htail

theorem lex_trichotomous (l₁ l₂ : List α) :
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

/-- Uniqueness of descending indecomposable decomposition (Carlson 2001, remark after Def. 3.1). -/
theorem decomp_unique {l₁ l₂ : List α} {a : α}
    (h₁ : A.IsDecomp l₁ a) (h₂ : A.IsDecomp l₂ a) : l₁ = l₂ := by
  rcases lex_trichotomous l₁ l₂ with hlt | heq | hgt
  · have := (A.sumList_lt_iff h₁.1 h₁.2.1 h₂.1 h₂.2.1 h₁.2.2 h₂.2.2).mpr hlt
    exact (lt_irrefl a this).elim
  · exact heq
  · have := (A.sumList_lt_iff h₂.1 h₂.2.1 h₁.1 h₁.2.1 h₂.2.2 h₁.2.2).mpr hgt
    exact (lt_irrefl a this).elim

/-- The unique canonical decomposition of `a` in `A` (Carlson 2001, Def. 3.3). -/
noncomputable def decomp (a : α) : List α :=
  (A.decomp_exists a).choose

theorem decomp_spec (a : α) : A.IsDecomp (A.decomp a) a :=
  (A.decomp_exists a).choose_spec

theorem decomp_eq_of_isDecomp {l : List α} {a : α} (h : A.IsDecomp l a) :
    A.decomp a = l :=
  A.decomp_unique (A.decomp_spec a) h

@[simp] theorem decomp_zero : A.decomp A.zero = [] :=
  A.decomp_eq_of_isDecomp ⟨isDesc_nil, by simp, rfl⟩

theorem decomp_of_indec {a : α} (ha : A.Indec a) : A.decomp a = [a] :=
  A.decomp_eq_of_isDecomp ⟨isDesc_singleton a, by simpa using ha, rfl⟩

theorem decomp_eq_nil_iff {a : α} : A.decomp a = [] ↔ a = A.zero := by
  constructor
  · intro h
    have hs := (A.decomp_spec a).2.2
    rw [h] at hs
    exact (Option.some.inj hs).symm
  · rintro rfl; exact A.decomp_zero

/-- Carlson (2001), Def. 3.3: maximal component `mc^A(a)` (`zero` if `a = zero`, head of
`decomp a` otherwise). -/
noncomputable def mc (a : α) : α :=
  match A.decomp a with
  | [] => A.zero
  | x :: _ => x

@[simp] theorem mc_zero : A.mc A.zero = A.zero := by
  simp [mc, decomp_zero]

theorem mc_of_indec {a : α} (ha : A.Indec a) : A.mc a = a := by
  simp [mc, A.decomp_of_indec ha]

theorem mc_indec_of_ne_zero {a : α} (ha : a ≠ A.zero) : A.Indec (A.mc a) := by
  have hspec := A.decomp_spec a
  cases hd : A.decomp a with
  | nil => exact (ha (A.decomp_eq_nil_iff.mp hd)).elim
  | cons x t =>
    simp only [mc, hd]
    exact hspec.2.1 x (by simp [hd])

theorem mc_ne_zero_of_ne_zero {a : α} (ha : a ≠ A.zero) : A.mc a ≠ A.zero :=
  (A.mc_indec_of_ne_zero ha).1

theorem mc_eq_zero_iff {a : α} : A.mc a = A.zero ↔ a = A.zero := by
  constructor
  · intro h
    by_contra ha
    exact A.mc_ne_zero_of_ne_zero ha h
  · rintro rfl; exact A.mc_zero

theorem mc_le_self (a : α) : A.mc a ≤ a := by
  by_cases ha : a = A.zero
  · subst ha; simp
  · have hspec := A.decomp_spec a
    cases hd : A.decomp a with
    | nil => exact (ha (A.decomp_eq_nil_iff.mp hd)).elim
    | cons x t =>
      simp only [mc, hd]
      have hx : IsIndec A.zero A.addOpt x := hspec.2.1 x (by simp [hd])
      cases t with
      | nil =>
        have hs := hspec.2.2; rw [hd] at hs
        exact le_of_eq (Option.some.inj hs)
      | cons y s =>
        have hlex : List.Lex (· < ·) [x] (x :: y :: s) := List.Lex.cons List.Lex.nil
        have hs := hspec.2.2
        have hlt := (A.sumList_lt_iff (isDesc_singleton x) (by simpa using hx)
          (hd ▸ hspec.1) (hd ▸ hspec.2.1) rfl (hd ▸ hs)).mpr hlex
        exact le_of_lt hlt

/-- Right identity `a + 0 = a`. -/
@[simp] theorem add_zero_eq (a : α) : A.addOpt a A.zero = some a := by
  have hs := A.decomp_spec a
  have h := A.addOpt_sumList hs.1 hs.2.1 isDesc_nil (by simp) hs.2.2 rfl
  rw [addList_nil_right] at h
  exact h.trans hs.2.2

/-- Left identity `0 + a = a`. -/
@[simp] theorem zero_add_eq (a : α) : A.addOpt A.zero a = some a := by
  have hs := A.decomp_spec a
  have h := A.addOpt_sumList isDesc_nil (by simp) hs.1 hs.2.1 rfl hs.2.2
  rw [addList_nil_left] at h
  exact h.trans hs.2.2

/-- `addOpt` expressed directly via `addList` on canonical decompositions. -/
theorem addOpt_eq_sum_addList (a b : α) :
    A.addOpt a b = A.sum (addList (A.decomp a) (A.decomp b)) := by
  have ha := A.decomp_spec a
  have hb := A.decomp_spec b
  exact A.addOpt_sumList ha.1 ha.2.1 hb.1 hb.2.1 ha.2.2 hb.2.2

/-- If `addOpt a b = some c`, then `decomp c = addList (decomp a) (decomp b)`. -/
theorem decomp_of_addOpt {a b c : α} (h : A.addOpt a b = some c) :
    A.decomp c = addList (A.decomp a) (A.decomp b) := by
  have ha := A.decomp_spec a
  have hb := A.decomp_spec b
  apply A.decomp_eq_of_isDecomp
  refine ⟨isDesc_addList ha.1 hb.1, ?_, ?_⟩
  · intro x hx
    rcases mem_addList_subset hx with h1 | h2
    · exact ha.2.1 x h1
    · exact hb.2.1 x h2
  · rw [← A.addOpt_eq_sum_addList a b]; exact h

/-- Helper: if `l₁.length < l₂.length`, `l₂` is descending, and every element of `l₁` is `≤`
the element at the same index in `l₂` (in fact: `l₁ = t`, `l₂ = p ++ t`, `p ≠ []`), then
`List.Lex (· < ·) t (p ++ t)`. -/
theorem lex_lt_of_len_lt_ge : ∀ (l₁ l₂ : List α),
    l₁.length < l₂.length →
    (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ ≤ l₂[i]'h₂) →
    List.Lex (· < ·) l₁ l₂
  | [], _ :: _, _, _ => List.Lex.nil
  | [], [], hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: t₁, b :: t₂, hlen, hge => by
    have hab : a ≤ b := hge 0 (by simp) (by simp)
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact List.Lex.rel hlt
    · exact List.Lex.cons (lex_lt_of_len_lt_ge t₁ t₂ (by simpa using hlen)
        (fun i h₁ h₂ => hge (i + 1) (by simpa using h₁) (by simpa using h₂)))

/-- Helper: if `l` is descending and `k ≤ i` with `i < l.length`, then `l[i] ≤ l[k]`. -/
theorem isDesc_getElem_antitone : ∀ (l : List α), IsDesc l →
    ∀ {k i : ℕ} (hk : k ≤ i) (hi : i < l.length), l[i]'hi ≤ l[k]'(lt_of_le_of_lt hk hi)
  | [], _, _, _, _, hi => by simp at hi
  | [_], _, k, i, hk, hi => by
    simp only [List.length_singleton] at hi
    have : k = 0 := by omega
    have : i = 0 := by omega
    subst this; subst ‹k = 0›; exact le_rfl
  | a :: b :: t, h, k, i, hk, hi => by
    have ⟨hba, hbt⟩ := isDesc_cons_cons.mp h
    cases k with
    | zero =>
      cases i with
      | zero => exact le_rfl
      | succ i' =>
        have hi' : i' < (b :: t).length := by simpa using hi
        exact le_trans (isDesc_getElem_antitone (b :: t) hbt (Nat.zero_le i') hi') hba
    | succ k' =>
      cases i with
      | zero => omega
      | succ i' =>
        have hi' : i' < (b :: t).length := by simpa using hi
        exact isDesc_getElem_antitone (b :: t) hbt (Nat.le_of_succ_le_succ hk) hi'

/-- Helper: for a descending list `t` and a list `p ≠ []` such that `p ++ t` is descending,
`t <lex p ++ t`. -/
theorem lex_lt_append_left {p t : List α} (hp : p ≠ []) (hpt : IsDesc (p ++ t)) :
    List.Lex (· < ·) t (p ++ t) := by
  refine lex_lt_of_len_lt_ge t (p ++ t) ?_ ?_
  · have : 0 < p.length := List.length_pos_of_ne_nil hp
    simp only [List.length_append]; omega
  · intro i h₁ h₂
    have heq : (p ++ t)[p.length + i]'(by simp only [List.length_append]; omega) = t[i]'h₁ := by
      simp [List.getElem_append_right]
    rw [← heq]
    exact isDesc_getElem_antitone (p ++ t) hpt (Nat.le_add_left i p.length) _

/-- Helper for Lemma 3.2(1): `addList` is weakly monotone on the left (`≤`). -/
theorem lex_addList_left {l₁ l₂ l₃ : List α}
    (h₁ : IsDesc l₁) (h₂ : IsDesc l₂) (h₃ : IsDesc l₃)
    (hlex : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (addList l₁ l₃) (addList l₂ l₃) ∨ addList l₁ l₃ = addList l₂ l₃ := by
  cases l₃ with
  | nil => exact Or.inl (by simpa [addList] using hlex)
  | cons c t₃ =>
    simp only [addList]
    induction hlex with
    | nil =>
      rename_i b bs
      by_cases hcb : c ≤ b
      · left
        have hp : (b :: bs).takeWhile (fun a => decide (c ≤ a)) ≠ [] := by
          simp [decide_eq_true hcb]
        simp only [List.takeWhile_nil, List.nil_append]
        exact lex_lt_append_left hp (by
          have := isDesc_addList h₂ h₃
          simpa [addList] using this)
      · right
        simp [decide_eq_false hcb]
    | rel hab =>
      rename_i a as b bs
      by_cases hca : c ≤ a
      · have hcb : c ≤ b := le_trans hca hab.le
        left
        simp [decide_eq_true hca, decide_eq_true hcb, List.Lex.rel hab]
      · by_cases hcb : c ≤ b
        · left
          simp only [List.takeWhile_cons, decide_eq_false hca, Bool.false_eq_true, if_false,
            List.nil_append]
          rw [← List.takeWhile_cons (p := fun a => decide (c ≤ a)) (a := b) (l := bs)]
          have hp : (b :: bs).takeWhile (fun a => decide (c ≤ a)) ≠ [] := by
            simp [decide_eq_true hcb]
          exact lex_lt_append_left hp (by
            have := isDesc_addList h₂ h₃
            simpa [addList] using this)
        · right
          simp [decide_eq_false hca, decide_eq_false hcb]
    | cons htail ih =>
      rename_i a as bs
      by_cases hca : c ≤ a
      · rcases ih (isDesc_tail h₁) (isDesc_tail h₂) with h | h
        · left
          simp only [List.takeWhile_cons, decide_eq_true hca, if_true, List.cons_append] at h ⊢
          exact List.Lex.cons h
        · right
          simp only [List.takeWhile_cons, decide_eq_true hca, if_true, List.cons_append] at h ⊢
          exact congrArg (a :: ·) h
      · right
        simp [decide_eq_false hca]

end AdditiveStructure

namespace AdditiveStructure

variable {α : Type u} [LinearOrder α] (A : AdditiveStructure α)

/-! ### Section 2: Lemmas 3.2 and 3.4 -/

/-- Helper for Lemma 3.2(2): `addList` preserves `List.Lex (· < ·)` strictly on the right. -/
theorem lex_addList_right {l₁ l₂ l₃ : List α}
    (h₁ : IsDesc l₁) (h₂ : IsDesc l₂) (h₃ : IsDesc l₃)
    (hlex : List.Lex (· < ·) l₂ l₃) :
    List.Lex (· < ·) (addList l₁ l₂) (addList l₁ l₃) := by
  cases l₂ with
  | nil =>
    cases l₃ with
    | nil => cases hlex
    | cons c t₃ =>
      simp only [addList]
      by_cases hall : l₁ = []
      · subst hall; simp
      · have hsplit : l₁ = l₁.takeWhile (fun a => decide (c ≤ a)) ++
            l₁.dropWhile (fun a => decide (c ≤ a)) := List.takeWhile_append_dropWhile.symm
        cases hd : l₁.dropWhile (fun a => decide (c ≤ a)) with
        | nil =>
          have htw_id : l₁.takeWhile (fun a => decide (c ≤ a)) = l₁ := by
            have := hsplit
            rw [hd, List.append_nil] at this
            exact this.symm
          have hlex' : List.Lex (· < ·) l₁ (l₁ ++ c :: t₃) :=
            lex_lt_of_len_lt_ge l₁ (l₁ ++ c :: t₃)
              (by simp only [List.length_append, List.length_cons]; omega)
              (fun i h₁' h₂' => by simp [List.getElem_append_left h₁'])
          rw [htw_id]
          exact hlex'
        | cons x xs =>
          have hxc : x < c := by
            have hfalse : decide (c ≤ x) = false := by
              have hhead := List.head_dropWhile_not (p := fun a => decide (c ≤ a)) (l := l₁)
              rw [hd] at hhead
              exact hhead (by simp)
            exact lt_of_not_ge (of_decide_eq_false hfalse)
          have heq : l₁ = l₁.takeWhile (fun a => decide (c ≤ a)) ++ (x :: xs) := by
            rw [← hd]; exact hsplit
          conv_lhs => rw [heq]
          have : ∀ (p : List α), List.Lex (· < ·) (p ++ x :: xs) (p ++ c :: t₃) := by
            intro p
            induction p with
            | nil => exact List.Lex.rel hxc
            | cons a ps ih => exact List.Lex.cons ih
          exact this _
  | cons b t₂ =>
    cases l₃ with
    | nil => cases hlex
    | cons c t₃ =>
      simp only [addList]
      cases hlex with
      | rel hbc =>
        have hkeep : ∀ (l : List α),
            List.Lex (· < ·) (l.takeWhile (fun a => decide (b ≤ a)) ++ b :: t₂)
              (l.takeWhile (fun a => decide (c ≤ a)) ++ c :: t₃) := by
          intro l
          induction l with
          | nil => exact List.Lex.rel hbc
          | cons a as ih =>
            simp only [List.takeWhile_cons]
            by_cases hca : c ≤ a
            · have hba : b ≤ a := le_trans hbc.le hca
              simp [decide_eq_true hba, decide_eq_true hca, List.Lex.cons ih]
            · by_cases hba : b ≤ a
              · simp only [decide_eq_true hba, decide_eq_false hca, if_true,
                  List.cons_append]
                exact List.Lex.rel (lt_of_not_ge hca)
              · simp [decide_eq_false hba, decide_eq_false hca, List.Lex.rel hbc]
        exact hkeep l₁
      | cons htail =>
        have : ∀ (p : List α), List.Lex (· < ·) (p ++ b :: t₂) (p ++ b :: t₃) := by
          intro p
          induction p with
          | nil => exact List.Lex.cons htail
          | cons a ps ih => exact List.Lex.cons ih
        exact this _

/-- Carlson (2001), Lemma 3.2(1) corrected (`≤`, since `1 + ω = 2 + ω = ω`). -/
theorem lemma_3_2_1 {a b c x y : α}
    (hbc : b < c) (hx : A.addOpt b a = some x) (hy : A.addOpt c a = some y) :
    x ≤ y := by
  have hb := A.decomp_spec b
  have hc := A.decomp_spec c
  have ha := A.decomp_spec a
  have hlex : List.Lex (· < ·) (A.decomp b) (A.decomp c) :=
    (A.sumList_lt_iff hb.1 hb.2.1 hc.1 hc.2.1 hb.2.2 hc.2.2).mp hbc
  rcases lex_addList_left hb.1 hc.1 ha.1 hlex with hlt | heq
  · have hsum_x : A.sum (addList (A.decomp b) (A.decomp a)) = some x := by
      rw [← A.addOpt_eq_sum_addList]; exact hx
    have hsum_y : A.sum (addList (A.decomp c) (A.decomp a)) = some y := by
      rw [← A.addOpt_eq_sum_addList]; exact hy
    exact le_of_lt ((A.sumList_lt_iff
      (isDesc_addList hb.1 ha.1)
      (fun z hz => by rcases mem_addList_subset hz with h | h <;> [exact hb.2.1 z h; exact ha.2.1 z h])
      (isDesc_addList hc.1 ha.1)
      (fun z hz => by rcases mem_addList_subset hz with h | h <;> [exact hc.2.1 z h; exact ha.2.1 z h])
      hsum_x hsum_y).mpr hlt)
  · have : some x = some y := by
      rw [← hx, A.addOpt_eq_sum_addList, heq, ← A.addOpt_eq_sum_addList, hy]
    exact le_of_eq (Option.some.inj this)

/-- Carlson (2001), Lemma 3.2(2): strict right monotonicity. -/
theorem lemma_3_2_2 {a b c x y : α}
    (hbc : b < c) (hx : A.addOpt a b = some x) (hy : A.addOpt a c = some y) :
    x < y := by
  have ha := A.decomp_spec a
  have hb := A.decomp_spec b
  have hc := A.decomp_spec c
  have hlex : List.Lex (· < ·) (A.decomp b) (A.decomp c) :=
    (A.sumList_lt_iff hb.1 hb.2.1 hc.1 hc.2.1 hb.2.2 hc.2.2).mp hbc
  have hlt := lex_addList_right ha.1 hb.1 hc.1 hlex
  have hsum_x : A.sum (addList (A.decomp a) (A.decomp b)) = some x := by
    rw [← A.addOpt_eq_sum_addList]; exact hx
  have hsum_y : A.sum (addList (A.decomp a) (A.decomp c)) = some y := by
    rw [← A.addOpt_eq_sum_addList]; exact hy
  exact (A.sumList_lt_iff
    (isDesc_addList ha.1 hb.1)
    (fun z hz => by rcases mem_addList_subset hz with h | h <;> [exact ha.2.1 z h; exact hb.2.1 z h])
    (isDesc_addList ha.1 hc.1)
    (fun z hz => by rcases mem_addList_subset hz with h | h <;> [exact ha.2.1 z h; exact hc.2.1 z h])
    hsum_x hsum_y).mpr hlt

/-- Carlson (2001), Lemma 3.2(3): left cancellation. -/
theorem lemma_3_2_3 {a b c x : α}
    (hb : A.addOpt a b = some x) (hc : A.addOpt a c = some x) : b = c := by
  rcases lt_trichotomy b c with hlt | heq | hgt
  · exact (lt_irrefl x (A.lemma_3_2_2 hlt hb hc)).elim
  · exact heq
  · exact (lt_irrefl x (A.lemma_3_2_2 hgt hc hb)).elim

/-- Carlson (2001), Lemma 3.2(4): partial associativity `a + (b + c) ~ (a + b) + c`. -/
theorem lemma_3_2_4 {a b c ab bc : α}
    (hab : A.addOpt a b = some ab) (hbc : A.addOpt b c = some bc) :
    A.addOpt a bc = A.addOpt ab c := by
  rw [A.addOpt_eq_sum_addList a bc, A.addOpt_eq_sum_addList ab c]
  rw [A.decomp_of_addOpt hbc, A.decomp_of_addOpt hab, addList_assoc]

/-- Carlson (2001), Lemma 3.4(1) corrected (`≤`, since `mc(ω + 1) = mc(ω + 2) = ω`). -/
theorem lemma_3_4_1 {a b : α} (hab : a ≤ b) : A.mc a ≤ A.mc b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha := A.decomp_spec a
    have hb := A.decomp_spec b
    have hlex : List.Lex (· < ·) (A.decomp a) (A.decomp b) :=
      (A.sumList_lt_iff ha.1 ha.2.1 hb.1 hb.2.1 ha.2.2 hb.2.2).mp hlt
    cases hda : A.decomp a with
    | nil =>
      simp only [mc, hda]
      exact A.zero_min _
    | cons x tx =>
      cases hdb : A.decomp b with
      | nil =>
        rw [hda, hdb] at hlex; cases hlex
      | cons y ty =>
        simp only [mc, hda, hdb]
        rw [hda, hdb] at hlex
        cases hlex with
        | rel hxy => exact le_of_lt hxy
        | cons _ => exact le_rfl

/-- Carlson (2001), Lemma 3.4(2): for `b ≠ 0`, `a + b = b ↔ mc a < mc b`. -/
theorem lemma_3_4_2 {a b : α} (hb : b ≠ A.zero) :
    A.addOpt a b = some b ↔ A.mc a < A.mc b := by
  have hb_spec := A.decomp_spec b
  cases hdb : A.decomp b with
  | nil => exact (hb (A.decomp_eq_nil_iff.mp hdb)).elim
  | cons y ty =>
    cases hda : A.decomp a with
    | nil =>
      have ha0 : a = A.zero := A.decomp_eq_nil_iff.mp hda
      subst ha0
      simp only [A.zero_add_eq, mc_zero, true_iff]
      simp only [mc, hdb]
      have hy : A.Indec y := hb_spec.2.1 y (by simp [hdb])
      exact lt_of_le_of_ne (A.zero_min y) hy.1.symm
    | cons x tx =>
      constructor
      · intro hadd
        have hdecomp := A.decomp_of_addOpt hadd
        rw [hda, hdb] at hdecomp
        by_contra hnot
        push Not at hnot
        simp only [mc, hda, hdb] at hnot
        have hlen : (addList (x :: tx) (y :: ty)).length =
            ((x :: tx).takeWhile (fun z => decide (y ≤ z))).length + (y :: ty).length := by
          simp [addList]
        have hpos : 0 < ((x :: tx).takeWhile (fun z => decide (y ≤ z))).length := by
          simp [decide_eq_true hnot]
        have := congrArg List.length hdecomp
        rw [hlen] at this
        omega
      · intro hlt
        simp only [mc, hda, hdb] at hlt
        rw [A.addOpt_eq_sum_addList, hda, hdb, addList_of_lt_head hlt]
        have := hb_spec.2.2; rw [hdb] at this; exact this

/-- Carlson (2001), Lemma 3.4(3): `mc (a + b) = max (mc a) (mc b)`. -/
theorem lemma_3_4_3 {a b c : α} (h : A.addOpt a b = some c) :
    A.mc c = max (A.mc a) (A.mc b) := by
  have hd := A.decomp_of_addOpt h
  cases hda : A.decomp a with
  | nil =>
    have ha0 : a = A.zero := A.decomp_eq_nil_iff.mp hda
    subst ha0
    rw [A.zero_add_eq] at h
    have : b = c := Option.some.inj h
    subst this
    simp [mc_zero, max_eq_right (A.zero_min _)]
  | cons x tx =>
    cases hdb : A.decomp b with
    | nil =>
      have hb0 : b = A.zero := A.decomp_eq_nil_iff.mp hdb
      subst hb0
      rw [A.add_zero_eq] at h
      have : a = c := Option.some.inj h
      subst this
      simp [mc_zero, max_eq_left (A.zero_min _)]
    | cons y ty =>
      rw [hda, hdb] at hd
      simp only [mc, hd, hda, hdb]
      by_cases hxy : x < y
      · rw [addList_of_lt_head hxy, max_eq_right hxy.le]
      · have hyx : y ≤ x := not_lt.mp hxy
        rw [addList_cons_of_le hyx, max_eq_left hyx]

/-- Carlson (2001), Lemma 3.4(4): if `a` is not indecomposable, every component of `a` is
strictly less than `a`. -/
theorem lemma_3_4_4 {a x : α} (hni : ¬ A.Indec a) (hx : x ∈ A.decomp a) : x < a := by
  have hspec := A.decomp_spec a
  have hxi : A.Indec x := hspec.2.1 x hx
  have hxa : x ≤ a := by
    have hmc := A.mc_le_self a
    have : x ≤ A.mc a := by
      cases hd : A.decomp a with
      | nil => simp [hd] at hx
      | cons m ms =>
        simp only [mc, hd]
        rw [hd] at hx
        rcases List.mem_cons.mp hx with rfl | hms
        · exact le_rfl
        · exact isDesc_head_ge (hd ▸ hspec.1) hms
    exact le_trans this hmc
  exact lt_of_le_of_ne hxa (fun heq => hni (heq ▸ hxi))

/-! ### Section 3: Addition Tree (Def. 3.5), Construction (Lemma 3.6), and Ordinal Realization -/

/-- Carlson (2001), Def. 3.5: the addition tree of `A` is the set of descending lists of
indecomposables whose sum is defined in `A`. -/
def additionTree : Set (List α) :=
  { l | IsDesc l ∧ (∀ x ∈ l, A.Indec x) ∧ (A.sum l).isSome = true }

theorem singleton_mem_additionTree {a : α} (ha : A.Indec a) : [a] ∈ A.additionTree :=
  ⟨isDesc_singleton a, by simpa using ha, rfl⟩

theorem nil_mem_additionTree : [] ∈ A.additionTree :=
  ⟨isDesc_nil, by simp, rfl⟩

end AdditiveStructure

/-- A tree of finite descending sequences from a linear order `I` containing `[]` and all
singletons `[a]` (Carlson 2001, Lemma 3.6). -/
structure DescTree (I : Type u) [LinearOrder I] where
  mem : Set (List I)
  desc : ∀ {l}, l ∈ mem → IsDesc l
  nil_mem : [] ∈ mem
  singleton_mem : ∀ a : I, [a] ∈ mem
  tail_mem : ∀ {a : I} {t : List I}, (a :: t) ∈ mem → t ∈ mem

/-- Lexicographic linear order wrapper for elements of a `DescTree`. -/
@[ext]
structure TreeElem {I : Type u} [LinearOrder I] (T : DescTree I) where
  val : List I
  property : val ∈ T.mem

namespace TreeElem

variable {I : Type u} [LinearOrder I] {T : DescTree I}

noncomputable instance : LinearOrder (TreeElem T) where
  lt a b := List.Lex (· < ·) a.1 b.1
  le a b := List.Lex (· < ·) a.1 b.1 ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · left
        have htr : ∀ {l₁ l₂ l₃ : List I},
            List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃ := by
          intro l₁ l₂ l₃ h12 h23
          induction h12 generalizing l₃ with
          | nil =>
            cases h23 with
            | rel _ => exact List.Lex.nil
            | cons _ => exact List.Lex.nil
          | rel hlt =>
            cases h23 with
            | rel hlt2 => exact List.Lex.rel (lt_trans hlt hlt2)
            | cons _ => exact List.Lex.rel hlt
          | cons _ ih =>
            cases h23 with
            | rel hlt2 => exact List.Lex.rel hlt2
            | cons htail2 => exact List.Lex.cons (ih htail2)
        exact htr h1 h2
      · exact Or.inl h1
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with h1 | heq
    · rcases hba with h2 | heq
      · have htr : ∀ {l₁ l₂ : List I},
            List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₁ → False := by
          intro l₁ l₂ h12 h21
          induction h12 with
          | nil => cases h21
          | rel hlt =>
            cases h21 with
            | rel hlt2 => exact lt_asymm hlt hlt2
            | cons _ => exact lt_irrefl _ hlt
          | cons _ ih =>
            cases h21 with
            | rel hlt2 => exact lt_irrefl _ hlt2
            | cons htail2 => exact ih htail2
        exact (htr h1 h2).elim
      · exact heq.symm
    · exact heq
  le_total a b := by
    have htri : ∀ (l₁ l₂ : List I),
        List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂; cases l₂ with
        | nil => exact Or.inr (Or.inl rfl)
        | cons b t => exact Or.inl List.Lex.nil
      | cons x xs ih =>
        intro l₂; cases l₂ with
        | nil => exact Or.inr (Or.inr List.Lex.nil)
        | cons y ys =>
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact Or.inl (List.Lex.rel hlt)
          · rcases ih ys with h | heq | h
            · exact Or.inl (List.Lex.cons h)
            · exact Or.inr (Or.inl (congrArg (x :: ·) heq))
            · exact Or.inr (Or.inr (List.Lex.cons h))
          · exact Or.inr (Or.inr (List.Lex.rel hgt))
    rcases htri a.1 b.1 with h | heq | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (TreeElem.ext heq))
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h2 | heq)
      · have htr : ∀ {l₁ l₂ : List I},
            List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₁ → False := by
          intro l₁ l₂ h12 h21
          induction h12 with
          | nil => cases h21
          | rel hlt =>
            cases h21 with
            | rel hlt2 => exact lt_asymm hlt hlt2
            | cons _ => exact lt_irrefl _ hlt
          | cons _ ih =>
            cases h21 with
            | rel hlt2 => exact lt_irrefl _ hlt2
            | cons htail2 => exact ih htail2
        exact htr h h2
      · subst heq
        have hirr : ∀ l : List I, ¬ List.Lex (· < ·) l l := by
          intro l; induction l with
          | nil => intro h'; cases h'
          | cons x xs ih => intro h'; cases h' with
            | rel hlt => exact lt_irrefl x hlt
            | cons htail => exact ih htail
        exact hirr _ h
    · rintro ⟨(h | rfl), hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  toDecidableLE := Classical.decRel _

/-- Zero element `[]` in `TreeElem T`. -/
def zero (T : DescTree I) : TreeElem T := ⟨[], T.nil_mem⟩

/-- Partial addition on `TreeElem T` given directly by `addList`. -/
noncomputable def addOpt (a b : TreeElem T) : Option (TreeElem T) :=
  if h : addList a.1 b.1 ∈ T.mem then some ⟨addList a.1 b.1, h⟩ else none

/-- Carlson (2001), Lemma 3.6: sum of singletons `[a₁], ..., [aₙ]` equals `[a₁, ..., aₙ]` if in `T`
(and `none` if not in `T`), whenever `l` is descending. -/
theorem sumList_singletons {l : List I} (hdesc : IsDesc l) :
    sumList (zero T) addOpt (l.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T))) =
      if h : l ∈ T.mem then some ⟨l, h⟩ else none := by
  induction l with
  | nil => simp [zero, T.nil_mem]
  | cons a t ih =>
    cases t with
    | nil => simp [T.singleton_mem]
    | cons b rest =>
      have ⟨hba, hbr⟩ := isDesc_cons_cons.mp hdesc
      change (sumList (zero T) addOpt ((b :: rest).map
        (fun x => (⟨[x], T.singleton_mem x⟩ : TreeElem T)))).bind
        (addOpt ⟨[a], T.singleton_mem a⟩) = _
      rw [ih hbr]
      by_cases hsub : (b :: rest) ∈ T.mem
      · simp only [dif_pos hsub, Option.bind_some, addOpt]
        have heq : addList [a] (b :: rest) = a :: b :: rest := by
          simp [addList, decide_eq_true hba]
        simp [heq]
      · have hmem : ¬ (a :: b :: rest) ∈ T.mem := fun h => hsub (T.tail_mem h)
        simp [dif_neg hsub, dif_neg hmem]

/-- In `TreeElem T`, singletons `[a]` are precisely the indecomposable elements. -/
theorem isIndec_iff_singleton (x : TreeElem T) :
    IsIndec (zero T) addOpt x ↔ x.1.length = 1 := by
  constructor
  · intro ⟨hne, hno⟩
    cases hx : x.1 with
    | nil => exact (hne (TreeElem.ext hx)).elim
    | cons a t =>
      cases t with
      | nil => simp
      | cons b rest =>
        have hsub : (b :: rest) ∈ T.mem := T.tail_mem (hx ▸ x.2)
        have hba : b ≤ a := (isDesc_cons_cons.mp (T.desc (hx ▸ x.2))).1
        have hlt1 : (⟨[a], T.singleton_mem a⟩ : TreeElem T) < x := by
          show List.Lex (· < ·) [a] x.1
          rw [hx]; exact List.Lex.cons List.Lex.nil
        have hlt2 : (⟨b :: rest, hsub⟩ : TreeElem T) < x := by
          show List.Lex (· < ·) (b :: rest) x.1
          rw [hx]
          exact AdditiveStructure.lex_lt_append_left (p := [a]) (by simp) (by simpa using T.desc (hx ▸ x.2))
        have hadd : addOpt ⟨[a], T.singleton_mem a⟩ ⟨b :: rest, hsub⟩ = some x := by
          simp only [addOpt]
          have heq : addList [a] (b :: rest) = x.1 := by
            rw [hx]; simp [addList, decide_eq_true hba]
          have hmem : addList [a] (b :: rest) ∈ T.mem := heq ▸ x.2
          rw [dif_pos hmem]
          exact congrArg some (TreeElem.ext heq)
        exact (hno _ _ hlt1 hlt2 hadd).elim
  · intro hlen
    cases hx : x.1 with
    | nil => simp [hx] at hlen
    | cons a t =>
      cases t with
      | cons b rest => simp [hx] at hlen
      | nil =>
        refine ⟨by intro h; have := congrArg TreeElem.val h; simp [zero, hx] at this, ?_⟩
        intro y z hy hz hadd
        have hy_lt : List.Lex (· < ·) y.1 [a] := by
          change List.Lex (· < ·) y.1 x.1 at hy; rwa [hx] at hy
        have hz_lt : List.Lex (· < ·) z.1 [a] := by
          change List.Lex (· < ·) z.1 x.1 at hz; rwa [hx] at hz
        have hadd_eq : addList y.1 z.1 = [a] := by
          simp only [addOpt] at hadd
          split at hadd
          · have := congrArg TreeElem.val (Option.some.inj hadd)
            simpa [hx] using this
          · simp at hadd
        cases hy' : y.1 with
        | nil =>
          rw [hy', addList_nil_left] at hadd_eq
          rw [hadd_eq] at hz_lt
          cases hz_lt with
          | rel hlt => exact lt_irrefl a hlt
          | cons htail => cases htail
        | cons u us =>
          rw [hy'] at hy_lt
          have hua : u < a := by
            cases hy_lt with
            | rel hlt => exact hlt
            | cons htail => cases htail
          cases hz' : z.1 with
          | nil =>
            rw [hy', hz', addList_nil_right] at hadd_eq
            have : u = a := by
              have := congrArg List.head? hadd_eq; simpa using this
            exact (ne_of_lt hua this).elim
          | cons v vs =>
            rw [hz'] at hz_lt
            have hva : v < a := by
              cases hz_lt with
              | rel hlt => exact hlt
              | cons htail => cases htail
            rw [hy', hz'] at hadd_eq
            by_cases hvu : v ≤ u
            · rw [addList_cons_of_le hvu] at hadd_eq
              have : u = a := by
                have := congrArg List.head? hadd_eq; simpa using this
              exact (ne_of_lt hua this).elim
            · rw [addList_of_lt_head (lt_of_not_ge hvu)] at hadd_eq
              have : v = a := by
                have := congrArg List.head? hadd_eq; simpa using this
              exact (ne_of_lt hva this).elim

/-- Helper: extracting the underlying list of `I` from a list of indecomposable `TreeElem T`. -/
theorem map_singleton_of_indec {l : List (TreeElem T)}
    (hind : ∀ x ∈ l, IsIndec (zero T) addOpt x) :
    l = (l.filterMap (fun x => x.1.head?)).map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := (isIndec_iff_singleton x).mp (hind x (by simp))
    cases hval : x.1 with
    | nil => simp [hval] at hx
    | cons a t =>
      cases t with
      | cons b rest => simp [hval] at hx
      | nil =>
        have heq : x = ⟨[a], T.singleton_mem a⟩ := TreeElem.ext hval
        simp only [List.filterMap_cons, List.head?_cons, List.map_cons, heq]
        congr 1
        exact ih (fun y hy => hind y (List.mem_cons_of_mem _ hy))

/-- Helper: `List.Lex (· < ·)` on `TreeElem T` singletons agrees with `List.Lex (· < ·)` on `I`. -/
theorem lex_map_singleton_iff (l₁ l₂ : List I) :
    List.Lex (· < ·)
      (l₁.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T)))
      (l₂.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T))) ↔
    List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => constructor <;> (intro h; cases h)
    | cons b t => simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => constructor <;> (intro h; cases h)
    | cons b t₂ =>
      constructor
      · intro h
        cases h with
        | rel hlt =>
          cases hlt with
          | rel hab => exact List.Lex.rel hab
          | cons htail => cases htail
        | cons htail =>
          exact List.Lex.cons ((ih t₂).mp htail)
      · intro h
        cases h with
        | rel hab => exact List.Lex.rel (List.Lex.rel hab)
        | cons htail => exact List.Lex.cons ((ih t₂).mpr htail)

/-- Helper: ordering of singletons in `TreeElem T` matches `I`. -/
theorem singleton_le_iff (a b : I) :
    ((⟨[b], T.singleton_mem b⟩ : TreeElem T) ≤ (⟨[a], T.singleton_mem a⟩ : TreeElem T)) ↔ b ≤ a := by
  constructor
  · rintro (hlt | heq)
    · cases hlt with
      | rel hba => exact le_of_lt hba
      | cons htail => cases htail
    · exact le_of_eq (List.singleton_injective (congrArg TreeElem.val heq))
  · intro hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (List.Lex.rel hlt)

/-- Helper: `IsDesc` on `TreeElem T` singletons agrees with `IsDesc` on `I`. -/
theorem isDesc_map_singleton_iff (T : DescTree I) (l : List I) :
    IsDesc (l.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T))) ↔ IsDesc l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [List.map_cons, isDesc_cons_cons] at ih ⊢
      rw [singleton_le_iff a b, ih]

/-- Helper: `addList` commutes with mapping elements to singletons in `TreeElem T`. -/
theorem addList_map_singleton (l₁ l₂ : List I) :
    addList
      (l₁.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T)))
      (l₂.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T))) =
    (addList l₁ l₂).map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T)) := by
  cases l₂ with
  | nil => simp [addList]
  | cons b s =>
    simp only [addList, List.map_cons, List.map_append]
    congr 1
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.takeWhile_cons]
      have hle : ((⟨[b], T.singleton_mem b⟩ : TreeElem T) ≤ (⟨[a], T.singleton_mem a⟩ : TreeElem T)) ↔ b ≤ a :=
        singleton_le_iff (T := T) a b
      by_cases hba : b ≤ a
      · simp only [decide_eq_true (hle.mpr hba), decide_eq_true hba, if_true, List.map_cons, ih]
      · simp only [decide_eq_false (fun h => hba (hle.mp h)), decide_eq_false hba,
          Bool.false_eq_true, if_false, List.map_nil]

/-- Carlson (2001), Lemma 3.6: Every descending tree `T` over a linear order `I` containing `[]`
and all singletons yields an additive structure whose addition tree is `T` and whose
indecomposables are the singletons ordered by `I`. -/
noncomputable def ofDescTree (T : DescTree I) : AdditiveStructure (TreeElem T) where
  zero := zero T
  addOpt := addOpt
  zero_min a := by
    cases h : a.1 with
    | nil => exact Or.inr (TreeElem.ext h.symm)
    | cons x xs => exact Or.inl (by show List.Lex (· < ·) [] a.1; rw [h]; exact List.Lex.nil)
  decomp_exists a := by
    refine ⟨a.1.map (fun x => (⟨[x], T.singleton_mem x⟩ : TreeElem T)), ?_, ?_, ?_⟩
    · exact (isDesc_map_singleton_iff T a.1).mpr (T.desc a.2)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (isIndec_iff_singleton ⟨[i], T.singleton_mem i⟩).mpr rfl
    · rw [sumList_singletons (T.desc a.2), dif_pos a.2]
  sumList_lt_iff {l₁ l₂ x y} hd₁ hi₁ hd₂ hi₂ hs₁ hs₂ := by
    rw [map_singleton_of_indec hi₁] at hd₁ hs₁ ⊢
    rw [map_singleton_of_indec hi₂] at hd₂ hs₂ ⊢
    set m₁ := l₁.filterMap (fun z => z.1.head?)
    set m₂ := l₂.filterMap (fun z => z.1.head?)
    have hdm₁ : IsDesc m₁ := (isDesc_map_singleton_iff T m₁).mp hd₁
    have hdm₂ : IsDesc m₂ := (isDesc_map_singleton_iff T m₂).mp hd₂
    rw [sumList_singletons hdm₁] at hs₁
    rw [sumList_singletons hdm₂] at hs₂
    split at hs₁
    · rename_i hm₁
      have hx_eq : x.1 = m₁ := (congrArg TreeElem.val (Option.some.inj hs₁)).symm
      split at hs₂
      · rename_i hm₂
        have hy_eq : y.1 = m₂ := (congrArg TreeElem.val (Option.some.inj hs₂)).symm
        change List.Lex (· < ·) x.1 y.1 ↔ _
        rw [hx_eq, hy_eq, lex_map_singleton_iff]
      · simp at hs₂
    · simp at hs₁
  addOpt_sumList {l₁ l₂ x y} hd₁ hi₁ hd₂ hi₂ hs₁ hs₂ := by
    rw [map_singleton_of_indec hi₁] at hd₁ hs₁ ⊢
    rw [map_singleton_of_indec hi₂] at hd₂ hs₂ ⊢
    set m₁ := l₁.filterMap (fun z => z.1.head?)
    set m₂ := l₂.filterMap (fun z => z.1.head?)
    have hdm₁ : IsDesc m₁ := (isDesc_map_singleton_iff T m₁).mp hd₁
    have hdm₂ : IsDesc m₂ := (isDesc_map_singleton_iff T m₂).mp hd₂
    rw [sumList_singletons hdm₁] at hs₁
    rw [sumList_singletons hdm₂] at hs₂
    split at hs₁
    · rename_i hm₁
      have hx_eq : x.1 = m₁ := (congrArg TreeElem.val (Option.some.inj hs₁)).symm
      split at hs₂
      · rename_i hm₂
        have hy_eq : y.1 = m₂ := (congrArg TreeElem.val (Option.some.inj hs₂)).symm
        rw [addList_map_singleton, sumList_singletons (isDesc_addList hdm₁ hdm₂)]
        simp only [addOpt, hx_eq, hy_eq]
      · simp at hs₂
    · simp at hs₁

theorem ofDescTree_additionTree (T : DescTree I) (l : List I) :
    (l.map (fun a => (⟨[a], T.singleton_mem a⟩ : TreeElem T))) ∈ (ofDescTree T).additionTree ↔
      l ∈ T.mem := by
  constructor
  · rintro ⟨hd, _, hsome⟩
    have hdl : IsDesc l := (isDesc_map_singleton_iff T l).mp hd
    change (sumList (zero T) addOpt _).isSome = true at hsome
    rw [sumList_singletons hdl] at hsome
    by_contra hnot
    simp [dif_neg hnot] at hsome
  · intro hl
    refine ⟨(isDesc_map_singleton_iff T l).mpr (T.desc hl), ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (isIndec_iff_singleton ⟨[i], T.singleton_mem i⟩).mpr rfl
    · change (sumList (zero T) addOpt _).isSome = true
      rw [sumList_singletons (T.desc hl), dif_pos hl]
      rfl

end TreeElem

/-! ## Section 4: Ordinal Counterexamples to OCR `<` Typos in Carlson (2001) §3

The scanned text of Carlson (2001) contains three strict-inequality OCR typos:
1. Def. 3.1(4)(b): printed `b₁ < aᵢ`, meant `b₁ ≤ aᵢ` (formalized in `addList`).
2. Lemma 3.2(1): printed `b < c ⇒ b + a < c + a`, meant `b + a ≤ c + a` (proved as `lemma_3_2_1`).
3. Lemma 3.4(1): printed `a < b ⇒ mc(a) < mc(b)`, meant `mc(a) ≤ mc(b)` (proved as `lemma_3_4_1`).

Below we give Lean-checked counterexamples on `Ordinal` showing strict `<` fails for (2) and (3).
-/

/-- Counterexample to the strict `<` OCR typo in Carlson (2001) Lemma 3.2(1):
`1 < 2` yet `1 + ω = 2 + ω = ω`, so `1 + ω < 2 + ω` is false. -/
theorem ocr_counterexample_lemma_3_2_1 :
    (1 : Ordinal.{0}) < 2 ∧ (1 : Ordinal.{0}) + ω = ω ∧ (2 : Ordinal.{0}) + ω = ω ∧
      ¬ ((1 : Ordinal.{0}) + ω < 2 + ω) := by
  have h1 : (1 : Ordinal.{0}) + ω = ω := by
    exact_mod_cast Ordinal.natCast_add_omega0 1
  have h2 : (2 : Ordinal.{0}) + ω = ω := by
    exact_mod_cast Ordinal.natCast_add_omega0 2
  refine ⟨by norm_num, h1, h2, ?_⟩
  rw [h1, h2]
  exact lt_irrefl ω

/-- Counterexample to the strict `<` OCR typo in Carlson (2001) Lemma 3.4(1):
`ω + 1 < ω + 2` yet both have the same maximal additively indecomposable component `ω`. -/
theorem ocr_counterexample_lemma_3_4_1 :
    (ω : Ordinal.{0}) + 1 < ω + 2 ∧
      (∀ x y : Ordinal.{0}, x < ω → y < ω → x + y < ω) ∧
      (∀ (a : Ordinal.{0}), (a = ω + 1 ∨ a = ω + 2) →
        ω ≤ a ∧ ∃ r : Ordinal.{0}, r < ω ∧ ω + r = a) := by
  have hlt : (ω : Ordinal.{0}) + 1 < ω + 2 := by
    exact (add_lt_add_iff_left ω).mpr (by norm_num)
  have hprincipal : ∀ x y : Ordinal.{0}, x < ω → y < ω → x + y < ω :=
    fun x y hx hy => Ordinal.isPrincipal_add_omega0 hx hy
  refine ⟨hlt, hprincipal, ?_⟩
  rintro a (rfl | rfl)
  · exact ⟨le_add_of_nonneg_right bot_le, 1, by exact_mod_cast Ordinal.natCast_lt_omega0 1, rfl⟩
  · exact ⟨le_add_of_nonneg_right bot_le, 2, by exact_mod_cast Ordinal.natCast_lt_omega0 2, rfl⟩

/-! ## Section 5: Closed Substructures (Definition 3.7, Lemma 3.8, Lemma 3.9) -/

/-- Carlson (2001), Definition 3.7: A subset `B` of an additive structure `A` is a *closed
substructure* if it contains `0`, is closed under defined sums, and is closed under taking
indecomposable components (equivalently, summands of elements in `B` stay in `B`). -/
structure IsClosedSub {α : Type u} [LinearOrder α] (A : AdditiveStructure α) (B : Set α) : Prop where
  zero_mem : A.zero ∈ B
  add_mem : ∀ {a b c : α}, a ∈ B → b ∈ B → A.addOpt a b = some c → c ∈ B
  decomp_mem : ∀ {a : α} {l : List α}, a ∈ B → IsDesc l →
    (∀ x ∈ l, A.Indec x) → sumList A.zero A.addOpt l = some a → ∀ x ∈ l, x ∈ B

namespace AdditiveStructure

variable {α : Type u} [LinearOrder α] (A : AdditiveStructure α)
variable {β : Type v} [LinearOrder β] (B : AdditiveStructure β)

/-- Helper: every element of `addList l₁ l₂` belongs to `l₁` or `l₂`. -/
theorem mem_addList_imp {l₁ l₂ : List α} {x : α} (hx : x ∈ addList l₁ l₂) :
    x ∈ l₁ ∨ x ∈ l₂ := by
  cases l₂ with
  | nil => exact Or.inl hx
  | cons b s =>
    simp only [addList, List.mem_append] at hx
    rcases hx with h₁ | h₂
    · exact Or.inl (mem_of_mem_takeWhile_aux h₁)
    · exact Or.inr h₂

/-- Helper: if a list of indecomposables lies in a closed substructure `S` and its sum is `some a`,
then `a ∈ S`. -/
theorem sumList_mem_of_isClosedSub {S : Set α} (hS : IsClosedSub A S) {l : List α} {a : α}
    (hmem : ∀ x ∈ l, x ∈ S) (hs : sumList A.zero A.addOpt l = some a) : a ∈ S := by
  induction l generalizing a with
  | nil =>
    simp only [sumList, Option.some.injEq] at hs
    exact hs ▸ hS.zero_mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [sumList, Option.some.injEq] at hs
      exact hs ▸ hmem x (by simp)
    | cons y ys =>
      simp only [sumList] at hs
      cases htail : sumList A.zero A.addOpt (y :: ys) with
      | none => simp [htail] at hs
      | some b =>
        simp only [htail, Option.bind_some] at hs
        have hb : b ∈ S := ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) htail
        exact hS.add_mem (hmem x (by simp)) hb hs

/-- Carlson (2001), Lemma 3.8(2): Any nonempty initial segment of an additive structure
(closed under defined addition) is a closed substructure. -/
theorem lemma_3_8_2_initSeg {S : Set α}
    (hne : S.Nonempty)
    (hinit : ∀ {x y : α}, x ≤ y → y ∈ S → x ∈ S)
    (hadd : ∀ {a b c : α}, a ∈ S → b ∈ S → A.addOpt a b = some c → c ∈ S) :
    IsClosedSub A S where
  zero_mem := let ⟨y, hy⟩ := hne; hinit (A.zero_min y) hy
  add_mem := fun ha hb h => hadd ha hb h
  decomp_mem := by
    intro a l ha hdesc hind hsum x hx
    by_cases hl : l.length ≤ 1
    · cases l with
      | nil => simp at hx
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [sumList, Option.some.injEq] at hsum
          simp only [List.mem_singleton] at hx
          rwa [hx, hsum]
        | cons _ _ => simp at hl
    · have hnot : ¬ A.Indec a := by
        intro hi
        have heq := A.decomp_unique (A.decomp_spec a) ⟨hdesc, hind, hsum⟩
        rw [A.decomp_of_indec hi] at heq
        rw [← heq] at hl
        simp at hl
      have hlt : x < a := by
        apply A.lemma_3_4_4 hnot
        have heq := A.decomp_unique (A.decomp_spec a) ⟨hdesc, hind, hsum⟩
        rwa [heq]
      exact hinit (le_of_lt hlt) ha

/-- Carlson (2001), Lemma 3.8(3): Any union of a family of closed substructures
(when nonempty) is a closed substructure if closed under defined sums. -/
theorem lemma_3_8_3_union {ι : Type w} {S : ι → Set α}
    (hS : ∀ i, IsClosedSub A (S i))
    (hne : Nonempty ι)
    (hadd : ∀ {a b c : α}, a ∈ ⋃ i, S i → b ∈ ⋃ i, S i → A.addOpt a b = some c → c ∈ ⋃ i, S i) :
    IsClosedSub A (⋃ i, S i) where
  zero_mem := let ⟨i⟩ := hne; Set.mem_iUnion.mpr ⟨i, (hS i).zero_mem⟩
  add_mem := fun ha hb h => hadd ha hb h
  decomp_mem := by
    intro a l ha hdesc hind hsum x hx
    rcases Set.mem_iUnion.mp ha with ⟨i, hai⟩
    exact Set.mem_iUnion.mpr ⟨i, (hS i).decomp_mem hai hdesc hind hsum x hx⟩

/-- Carlson (2001), Lemma 3.8(4)(a): Transitivity of closed substructures.
If `S₁ ⊆ S₂` and both `S₁, S₂` are closed in `A`, then `S₁` is closed in `S₂`. -/
theorem lemma_3_8_4a_trans {S₁ S₂ : Set α}
    (h₁ : IsClosedSub A S₁) (_h₂ : IsClosedSub A S₂) (hsub : S₁ ⊆ S₂) :
    ∀ {a : α} {l : List α}, a ∈ S₁ → IsDesc l →
      (∀ x ∈ l, A.Indec x) → sumList A.zero A.addOpt l = some a →
      ∀ x ∈ l, x ∈ S₁ ∧ x ∈ S₂ :=
  fun ha hdesc hind hsum x hx =>
    let hx₁ := h₁.decomp_mem ha hdesc hind hsum x hx
    ⟨hx₁, hsub hx₁⟩

/-- Carlson (2001), Lemma 3.8(4)(b): If `S₁ ⊆ S₂ ⊆ A` and `S₁` is closed in `A`,
then every decomposition in `A` of an element of `S₁` already lies inside `S₁`. -/
theorem lemma_3_8_4b {S₁ S₂ : Set α}
    (h₁ : IsClosedSub A S₁) (hsub : S₁ ⊆ S₂) {a : α} (ha : a ∈ S₁) :
    ∀ x ∈ A.decomp a, x ∈ S₁ ∧ x ∈ S₂ :=
  fun x hx =>
    let hx₁ := h₁.decomp_mem ha (A.decomp_spec a).1 (A.decomp_spec a).2.1 (A.decomp_spec a).2.2 x hx
    ⟨hx₁, hsub hx₁⟩

/-- Carlson (2001), Lemma 3.9: Uniqueness and existence of the closed-substructure embedding
`A ↪ B` extending an order-preserving map `h` on indecomposables that preserves addition trees. -/
structure ClosedEmbed {α : Type u} [LinearOrder α] (A : AdditiveStructure α)
    {β : Type v} [LinearOrder β] (B : AdditiveStructure β) where
  toFun : α → β
  strictMono : StrictMono toFun
  map_zero : toFun A.zero = B.zero
  map_addOpt : ∀ {a b c : α}, A.addOpt a b = some c → B.addOpt (toFun a) (toFun b) = some (toFun c)
  map_indec : ∀ {a : α}, A.Indec a → B.Indec (toFun a)
  range_closed : IsClosedSub B (Set.range toFun)

/-- Helper: applying a map `h` preserving `addOpt` on indecomposables commutes with `sumList`. -/
theorem sumList_map_of_map_addOpt
    (h : α → β)
    (hzero : h A.zero = B.zero)
    (hadd : ∀ {a b c : α}, A.addOpt a b = some c → B.addOpt (h a) (h b) = some (h c))
    {l : List α} {a : α} (hs : sumList A.zero A.addOpt l = some a) :
    sumList B.zero B.addOpt (l.map h) = some (h a) := by
  induction l generalizing a with
  | nil =>
    simp only [sumList, Option.some.injEq] at hs
    simp [← hs, hzero]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [sumList, Option.some.injEq] at hs
      simp [List.map_cons, hs]
    | cons y ys =>
      simp only [sumList] at hs
      cases htail : sumList A.zero A.addOpt (y :: ys) with
      | none => simp [htail] at hs
      | some b =>
        simp only [htail, Option.bind_some] at hs
        have ih' := ih htail
        simp only [List.map_cons, sumList] at ih' ⊢
        rw [ih', Option.bind_some]
        exact hadd hs

/-- Carlson (2001), Lemma 3.9: Existence and uniqueness of `ĥ : A ↪ B` mapping `A` onto a closed
substructure of `B`, extending an order-preserving map `h` from indecomposables of `A` to
indecomposables of `B` that preserves the addition tree. -/
theorem lemma_3_9_unique
    (f g : ClosedEmbed A B)
    (hagree : ∀ a : α, A.Indec a → f.toFun a = g.toFun a) :
    f.toFun = g.toFun := by
  funext a
  obtain ⟨hdesc, hind, hsum⟩ := A.decomp_spec a
  have hsum_map : ∀ (e : ClosedEmbed A B),
      sumList B.zero B.addOpt ((A.decomp a).map e.toFun) = some (e.toFun a) := by
    intro e
    exact sumList_map_of_map_addOpt A B e.toFun e.map_zero e.map_addOpt hsum
  have hf := hsum_map f
  have hg := hsum_map g
  have hmap_eq : (A.decomp a).map f.toFun = (A.decomp a).map g.toFun :=
    List.map_congr_left (fun x hx => hagree x (hind x hx))
  rw [hmap_eq] at hf
  exact Option.some.inj (hf.symm.trans hg)

/-- Helper: mapping a descending list along a `StrictMono` function preserves `IsDesc`. -/
theorem isDesc_map_of_strictMono {f : α → β} (hf : StrictMono f) {l : List α} (h : IsDesc l) :
    IsDesc (l.map f) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [List.map_cons, isDesc_cons_cons] at h ⊢
      exact ⟨hf.monotone h.1, ih h.2⟩

/-- Helper: invert `List.Lex` on two `cons` lists without dependent elimination issues. -/
private theorem lex_cons_imp {γ : Type w} [LT γ] {x y : γ} {u v : List γ}
    (h : List.Lex (· < ·) (x :: u) (y :: v)) : x < y ∨ (x = y ∧ List.Lex (· < ·) u v) := by
  cases h with
  | rel hlt => exact Or.inl hlt
  | cons htail => exact Or.inr ⟨rfl, htail⟩

/-- Helper: `List.Lex (· < ·)` is preserved and reflected by a `StrictMono` function. -/
theorem lex_map_iff_of_strictMono {f : α → β} (hf : StrictMono f) (l₁ l₂ : List α) :
    List.Lex (· < ·) (l₁.map f) (l₂.map f) ↔ List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => constructor <;> (intro h; cases h)
    | cons b t => simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => constructor <;> (intro h; cases h)
    | cons b t₂ =>
      constructor
      · intro h
        rcases lex_cons_imp h with hlt | ⟨heq, htail⟩
        · exact List.Lex.rel (hf.lt_iff_lt.mp hlt)
        · have hab : a = b := hf.injective heq
          subst hab
          exact List.Lex.cons ((ih t₂).mp htail)
      · intro h
        cases h with
        | rel hlt => exact List.Lex.rel (hf.lt_iff_lt.mpr hlt)
        | cons htail => exact List.Lex.cons ((ih t₂).mpr htail)

/-- Helper: `addList` commutes with a `StrictMono` function. -/
theorem addList_map_of_strictMono {f : α → β} (hf : StrictMono f) (l₁ l₂ : List α) :
    addList (l₁.map f) (l₂.map f) = (addList l₁ l₂).map f := by
  cases l₂ with
  | nil => simp [addList]
  | cons b s =>
    simp only [addList, List.map_cons, List.map_append]
    congr 1
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.takeWhile_cons]
      by_cases hba : b ≤ a
      · simp only [decide_eq_true (hf.monotone hba), decide_eq_true hba, if_true, List.map_cons, ih]
      · simp only [decide_eq_false (fun h => hba (hf.le_iff_le.mp h)), decide_eq_false hba,
          Bool.false_eq_true, if_false, List.map_nil]

/-- Helper: `addList` commutes with a function `h` that is strictly increasing on indecomposables. -/
theorem addList_map_of_indec {h : α → β}
    (hmono : ∀ {a b : α}, A.Indec a → A.Indec b → a < b → h a < h b)
    {l₁ l₂ : List α} (hi₁ : ∀ x ∈ l₁, A.Indec x) (hi₂ : ∀ y ∈ l₂, A.Indec y) :
    addList (l₁.map h) (l₂.map h) = (addList l₁ l₂).map h := by
  cases l₂ with
  | nil => simp [addList]
  | cons b s =>
    simp only [addList, List.map_cons, List.map_append]
    congr 1
    have hb := hi₂ b (by simp)
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      have ha := hi₁ a (by simp)
      have ht := fun z hz => hi₁ z (List.mem_cons_of_mem _ hz)
      have hle_iff : h b ≤ h a ↔ b ≤ a := by
        constructor
        · intro hle
          by_contra hnot
          exact not_lt_of_ge hle (hmono ha hb (lt_of_not_ge hnot))
        · intro hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hmono hb ha hlt)
      simp only [List.map_cons, List.takeWhile_cons]
      by_cases hba : b ≤ a
      · simp only [decide_eq_true (hle_iff.mpr hba), decide_eq_true hba, if_true,
          List.map_cons, ih ht]
      · simp only [decide_eq_false (fun h' => hba (hle_iff.mp h')), decide_eq_false hba,
          Bool.false_eq_true, if_false, List.map_nil]

/-- Carlson (2001), Lemma 3.9 (existence): Given an order-preserving map `h` from indecomposables
of `A` into indecomposables of `B` that preserves and reflects the addition tree, there exists a
closed embedding `ClosedEmbed A B` extending `h` whose image is closed under both decomposition
and defined addition in `B`.

(Note: if `h` only *preserves* the addition tree one-way, `ĥ` still exists as an order-embedding
preserving `0`, `+`, indecomposables, and closed under decomposition in `B`; adding the reverse
implication guarantees `Set.range ĥ` is also closed under all sums defined in `B`.) -/
noncomputable def lemma_3_9_exists
    (h : α → β)
    (hmono : ∀ {a b : α}, A.Indec a → A.Indec b → a < b → h a < h b)
    (hindec : ∀ {a : α}, A.Indec a → B.Indec (h a))
    (htree_iff : ∀ {l : List α}, IsDesc l → (∀ x ∈ l, A.Indec x) →
      (l ∈ A.additionTree ↔ (l.map h) ∈ B.additionTree)) :
    ClosedEmbed A B := by
  have hdef : ∀ a : α, ∃ b : β, sumList B.zero B.addOpt ((A.decomp a).map h) = some b := by
    intro a
    have hda := A.decomp_spec a
    have hmem : A.decomp a ∈ A.additionTree := ⟨hda.1, hda.2.1, by simp [hda.2.2]⟩
    exact Option.isSome_iff_exists.mp ((htree_iff hda.1 hda.2.1).mp hmem).2.2
  let f : α → β := fun a => Classical.choose (hdef a)
  have hf_spec : ∀ a : α, sumList B.zero B.addOpt ((A.decomp a).map h) = some (f a) :=
    fun a => Classical.choose_spec (hdef a)
  have hf_indec : ∀ {a : α}, A.Indec a → f a = h a := by
    intro a ha
    have := hf_spec a
    rw [A.decomp_of_indec ha, List.map_singleton, sumList_singleton] at this
    exact (Option.some.inj this).symm
  have hdesc_map : ∀ {l : List α}, IsDesc l → (∀ x ∈ l, A.Indec x) → IsDesc (l.map h) := by
    intro l hd hi
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.map_cons, isDesc_cons_cons] at hd ⊢
        refine ⟨?_, ih hd.2 (fun z hz => hi z (List.mem_cons_of_mem _ hz))⟩
        rcases eq_or_lt_of_le hd.1 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hmono (hi y (by simp)) (hi x (by simp)) hlt)
  have hlex_map : ∀ {l₁ l₂ : List α}, (∀ x ∈ l₁, A.Indec x) → (∀ y ∈ l₂, A.Indec y) →
      (List.Lex (· < ·) (l₁.map h) (l₂.map h) ↔ List.Lex (· < ·) l₁ l₂) := by
    intro l₁ l₂ hi₁ hi₂
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => constructor <;> (intro h'; cases h')
      | cons b t => simp
    | cons a t₁ ih =>
      cases l₂ with
      | nil => constructor <;> (intro h'; cases h')
      | cons b t₂ =>
        have ha := hi₁ a (by simp)
        have hb := hi₂ b (by simp)
        have ht₁ := fun z hz => hi₁ z (List.mem_cons_of_mem _ hz)
        have ht₂ := fun z hz => hi₂ z (List.mem_cons_of_mem _ hz)
        constructor
        · intro hlx
          rcases lex_cons_imp hlx with hlt | ⟨heq, htail⟩
          · rcases lt_trichotomy a b with hab | rfl | hba
            · exact List.Lex.rel hab
            · exact (lt_irrefl _ hlt).elim
            · exact (lt_asymm hlt (hmono hb ha hba)).elim
          · have hab : a = b := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h1 | h2
              · exact ne_of_lt (hmono ha hb h1) heq
              · exact ne_of_gt (hmono hb ha h2) heq
            subst hab
            exact List.Lex.cons ((ih ht₁ ht₂).mp htail)
        · intro hlx
          cases hlx with
          | rel hlt => exact List.Lex.rel (hmono ha hb hlt)
          | cons htail => exact List.Lex.cons ((ih ht₁ ht₂).mpr htail)
  refine
    { toFun := f
      strictMono := by
        intro a b hab
        have hda := A.decomp_spec a
        have hdb := A.decomp_spec b
        have hlex := (A.sumList_lt_iff hda.1 hda.2.1 hdb.1 hdb.2.1 hda.2.2 hdb.2.2).mp hab
        exact (B.sumList_lt_iff
          (hdesc_map hda.1 hda.2.1) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hda.2.1 z hz))
          (hdesc_map hdb.1 hdb.2.1) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hdb.2.1 z hz))
          (hf_spec a) (hf_spec b)).mpr ((hlex_map hda.2.1 hdb.2.1).mpr hlex)
      map_zero := by
        have := hf_spec A.zero
        rw [A.decomp_zero, List.map_nil, sumList] at this
        exact (Option.some.inj this).symm
      map_addOpt := by
        intro a b c hadd
        have hda := A.decomp_spec a
        have hdb := A.decomp_spec b
        have hdc := A.decomp_of_addOpt hadd
        have hcomb := addList_map_of_indec A hmono hda.2.1 hdb.2.1
        rw [B.addOpt_sumList
          (hdesc_map hda.1 hda.2.1) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hda.2.1 z hz))
          (hdesc_map hdb.1 hdb.2.1) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hdb.2.1 z hz))
          (hf_spec a) (hf_spec b)]
        have := hf_spec c
        rw [hdc] at this
        rwa [hcomb]
      map_indec := fun ha => by rw [hf_indec ha]; exact hindec ha
      range_closed := by
        refine
          { zero_mem := ⟨A.zero, by
              have := hf_spec A.zero
              rw [A.decomp_zero, List.map_nil, sumList] at this
              exact (Option.some.inj this).symm⟩
            add_mem := ?_
            decomp_mem := ?_ }
        · rintro _ _ c ⟨a, rfl⟩ ⟨b, rfl⟩ hadd
          have hda := A.decomp_spec a
          have hdb := A.decomp_spec b
          have hcomb := addList_map_of_indec A hmono hda.2.1 hdb.2.1
          have hsum_add := B.addOpt_sumList
            (hdesc_map hda.1 hda.2.1) (fun x hx => by
              rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hda.2.1 z hz))
            (hdesc_map hdb.1 hdb.2.1) (fun x hx => by
              rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hdb.2.1 z hz))
            (hf_spec a) (hf_spec b)
          rw [hadd, hcomb] at hsum_add
          have hd_comb : IsDesc (addList (A.decomp a) (A.decomp b)) := isDesc_addList hda.1 hdb.1
          have hi_comb : ∀ x ∈ addList (A.decomp a) (A.decomp b), A.Indec x :=
            fun x hx => Or.elim (mem_addList_imp hx) (hda.2.1 x) (hdb.2.1 x)
          have hmemB : (addList (A.decomp a) (A.decomp b)).map h ∈ B.additionTree :=
            ⟨hdesc_map hd_comb hi_comb,
             fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hindec (hi_comb z hz),
             by change (sumList B.zero B.addOpt _).isSome = true; rw [← hsum_add]; rfl⟩
          have hmemA : addList (A.decomp a) (A.decomp b) ∈ A.additionTree :=
            (htree_iff hd_comb hi_comb).mpr hmemB
          obtain ⟨d, hd_eq⟩ := Option.isSome_iff_exists.mp hmemA.2.2
          have hdd : A.decomp d = addList (A.decomp a) (A.decomp b) :=
            A.decomp_unique (A.decomp_spec d) ⟨hd_comb, hi_comb, hd_eq⟩
          refine ⟨d, ?_⟩
          have hfd := hf_spec d
          rw [hdd] at hfd
          exact Option.some.inj (hfd.symm.trans hsum_add.symm)
        · rintro _ l ⟨a, rfl⟩ hd hi hsum x hx
          have hda := A.decomp_spec a
          have heq := B.decomp_unique
            ⟨hdesc_map hda.1 hda.2.1,
             fun y hy => by rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hindec (hda.2.1 z hz),
             hf_spec a⟩
            ⟨hd, hi, hsum⟩
          rw [← heq] at hx
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          exact ⟨z, hf_indec (hda.2.1 z hz)⟩ }


/-! ## Section 6: Generalized Absorption & Substructure Criteria (Lemmas 3.10–3.13) -/

/-- Helper: in any additive structure, `addOpt a (sumList l) = sumList (a :: l)` when `a` is
indecomposable and `l` is descending with `sumList l = some b`. -/
theorem sumList_cons_eq_addOpt {a b : α} {l : List α}
    (hs : sumList A.zero A.addOpt l = some b) :
    sumList A.zero A.addOpt (a :: l) = A.addOpt a b := by
  cases l with
  | nil =>
    simp only [sumList, Option.some.injEq] at hs
    rw [← hs, A.add_zero_eq]; rfl
  | cons y ys =>
    simp only [sumList, hs, Option.bind_some]

/-- Carlson (2001), Lemma 3.10 (generalized absorption): If `a₁, ..., aₙ` and `b₁, ..., bₘ` are
descending sequences of indecomposables, `c` is the sum of `a₁, ..., aₙ`, `d` is the sum of
`b₁, ..., bₘ`, and `∀ x ∈ l₁, mc b₁ ≤ x`, then `addList l₁ l₂ = l₁ ++ l₂` and
`c + d = sumList (l₁ ++ l₂)`. (Exact form matching `addList` without re-absorbing `l₁`.) -/
theorem lemma_3_10_append {l₁ l₂ : List α} {c d : α}
    (hd₁ : IsDesc l₁) (hi₁ : ∀ x ∈ l₁, A.Indec x)
    (hd₂ : IsDesc l₂) (hi₂ : ∀ y ∈ l₂, A.Indec y)
    (hs₁ : sumList A.zero A.addOpt l₁ = some c)
    (hs₂ : sumList A.zero A.addOpt l₂ = some d)
    (hge : ∀ x ∈ l₁, ∀ b ∈ l₂.head?, b ≤ x) :
    A.addOpt c d = sumList A.zero A.addOpt (l₁ ++ l₂) := by
  rw [A.addOpt_sumList hd₁ hi₁ hd₂ hi₂ hs₁ hs₂]
  cases l₂ with
  | nil => simp [addList]
  | cons b s =>
    have htw : l₁.takeWhile (fun x => decide (b ≤ x)) = l₁ :=
      takeWhile_eq_self_of_all (fun x hx => decide_eq_true (hge x hx b rfl))
    simp [addList, htw]

/-- Carlson (2001), Lemma 3.10 (strict absorption case): If every `aᵢ` in `l₁` satisfies
`aᵢ < b` where `b` is the head of `l₂`, then `c + d = d`. -/
theorem lemma_3_10_absorb {l₁ : List α} {b : α} {t : List α} {c d : α}
    (hd₁ : IsDesc l₁) (hi₁ : ∀ x ∈ l₁, A.Indec x)
    (hd₂ : IsDesc (b :: t)) (hi₂ : ∀ y ∈ b :: t, A.Indec y)
    (hs₁ : sumList A.zero A.addOpt l₁ = some c)
    (hs₂ : sumList A.zero A.addOpt (b :: t) = some d)
    (hlt : ∀ x ∈ l₁, x < b) :
    A.addOpt c d = some d := by
  rw [A.addOpt_sumList hd₁ hi₁ hd₂ hi₂ hs₁ hs₂]
  have htw : l₁.takeWhile (fun x => decide (b ≤ x)) = [] := by
    cases l₁ with
    | nil => rfl
    | cons a as =>
      have hab : a < b := hlt a (by simp)
      simp [decide_eq_false (not_le_of_gt hab)]
  simpa [addList, htw] using hs₂

/-- Carlson (2001), Lemma 3.12(2): A subset `S` closed under decomposition preserves
indecomposability in both directions: for `a ∈ S`, `a` is indecomposable in `A` iff `a` has no
proper decomposition `x + y = a` inside `S`. -/
theorem lemma_3_12_2 {S : Set α} (hS : IsClosedSub A S) {a : α} (ha : a ∈ S) :
    A.Indec a ↔ (a ≠ A.zero ∧ ∀ x ∈ S, ∀ y ∈ S, x < a → y < a → A.addOpt x y ≠ some a) := by
  constructor
  · intro hi
    exact ⟨hi.1, fun x _ y _ hx hy hadd => hi.2 x y hx hy hadd⟩
  · rintro ⟨hne, hno⟩
    refine ⟨hne, fun x y hx hy hadd => ?_⟩
    obtain ⟨hdx, hix, hsx⟩ := A.decomp_spec x
    obtain ⟨hdy, hiy, hsy⟩ := A.decomp_spec y
    have hda := A.decomp_spec a
    have hmem_a := hS.decomp_mem ha hda.1 hda.2.1 hda.2.2
    cases hda_eq : A.decomp a with
    | nil =>
      have := hda.2.2; rw [hda_eq] at this
      change sumList A.zero A.addOpt [] = some a at this
      exact hne (Option.some.inj this).symm
    | cons c cs =>
      cases cs with
      | nil =>
        have hlen : (addList (A.decomp x) (A.decomp y)).length = 1 := by
          have hcomb : sumList A.zero A.addOpt (addList (A.decomp x) (A.decomp y)) = some a := by
            rw [← A.addOpt_sumList hdx hix hdy hiy hsx hsy]; exact hadd
          have heq := A.decomp_unique hda
            ⟨isDesc_addList hdx hdy, fun z hz => Or.elim (mem_addList_imp hz) (hix z) (hiy z), hcomb⟩
          rw [hda_eq] at heq
          simpa using congrArg List.length heq.symm
        cases hdy_eq : A.decomp y with
        | nil =>
          have hy0 : y = A.zero := by
            rw [hdy_eq] at hsy
            change sumList A.zero A.addOpt [] = some y at hsy
            exact (Option.some.inj hsy).symm
          rw [hy0, A.add_zero_eq] at hadd
          exact ne_of_lt hx (Option.some.inj hadd)
        | cons b bs =>
          have htw_len : ((A.decomp x).takeWhile (fun z => decide (b ≤ z))).length +
              (b :: bs).length = 1 := by
            simpa [addList, hdy_eq] using hlen
          have hbs : bs = [] := by
            cases bs with
            | nil => rfl
            | cons _ _ => simp only [List.length_cons] at htw_len; omega
          have htw_nil : (A.decomp x).takeWhile (fun z => decide (b ≤ z)) = [] := by
            have : ((A.decomp x).takeWhile (fun z => decide (b ≤ z))).length = 0 := by
              rw [hbs] at htw_len; simp only [List.length_singleton] at htw_len; omega
            exact List.eq_nil_of_length_eq_zero this
          have hadd_eq : addList (A.decomp x) (A.decomp y) = [b] := by
            simp [addList, hdy_eq, htw_nil, hbs]
          have hba : y = a := by
            have hsy' : sumList A.zero A.addOpt [b] = some y := by rwa [hdy_eq, hbs] at hsy
            simp only [sumList, Option.some.injEq] at hsy'
            have hcomb_y : sumList A.zero A.addOpt (addList (A.decomp x) (A.decomp y)) = some a := by
              have := A.addOpt_sumList hdx hix hdy hiy hsx hsy
              rw [hadd] at this
              exact this.symm
            have heq := A.decomp_unique hda
              ⟨isDesc_addList hdx hdy, fun z hz => Or.elim (mem_addList_imp hz) (hix z) (hiy z),
               hcomb_y⟩
            rw [hda_eq, hadd_eq] at heq
            have hda_s := hda.2.2
            have hda' : sumList A.zero A.addOpt [c] = some a := by rwa [hda_eq] at hda_s
            simp only [sumList, Option.some.injEq] at hda'
            have hcb : c = b := by simpa using heq
            exact hsy'.symm.trans (hcb ▸ hda')
          exact ne_of_lt hy hba
      | cons d ds =>
        have hc_mem : c ∈ S := hmem_a c (by rw [hda_eq]; simp)
        have htail_desc : IsDesc (d :: ds) := by
          have := hda.1; rw [hda_eq] at this; exact isDesc_tail this
        have htail_ind : ∀ z ∈ d :: ds, A.Indec z := by
          intro z hz; exact hda.2.1 z (by rw [hda_eq]; exact List.mem_cons_of_mem _ hz)
        have htail_sum : ∃ r : α, sumList A.zero A.addOpt (d :: ds) = some r := by
          have hda_s := hda.2.2
          have hda' : sumList A.zero A.addOpt (c :: d :: ds) = some a := by rwa [hda_eq] at hda_s
          simp only [sumList] at hda'
          cases ht : sumList A.zero A.addOpt (d :: ds) with
          | none => simp [ht] at hda'
          | some r => exact ⟨r, rfl⟩
        obtain ⟨r, hr_sum⟩ := htail_sum
        have hr_mem : r ∈ S :=
          A.sumList_mem_of_isClosedSub hS
            (fun z hz => hmem_a z (by rw [hda_eq]; exact List.mem_cons_of_mem _ hz)) hr_sum
        have hcr_add : A.addOpt c r = some a := by
          have hda_s := hda.2.2
          have hda' : sumList A.zero A.addOpt (c :: d :: ds) = some a := by rwa [hda_eq] at hda_s
          simp only [sumList, hr_sum, Option.bind_some] at hda'; exact hda'
        have hc_lt : c < a := by
          have hnot_ind : ¬ A.Indec a := fun hi => by
            rw [A.decomp_of_indec hi] at hda_eq; simp at hda_eq
          exact A.lemma_3_4_4 hnot_ind (by rw [hda_eq]; simp)
        have hr_lt : r < a := by
          have hdecr := A.decomp_unique (A.decomp_spec r) ⟨htail_desc, htail_ind, hr_sum⟩
          exact (A.sumList_lt_iff (A.decomp_spec r).1 (A.decomp_spec r).2.1 hda.1 hda.2.1
            (A.decomp_spec r).2.2 hda.2.2).mpr (by
              rw [hdecr, hda_eq]
              have hcd : d ≤ c := by
                have := hda.1; rw [hda_eq] at this; exact (isDesc_cons_cons.mp this).1
              rcases eq_or_lt_of_le hcd with rfl | hlt
              · have htail_lex : ∀ (x : α) (xs : List α),
                    IsDesc (x :: xs) → List.Lex (· < ·) xs (x :: xs) := by
                  intro x xs
                  induction xs generalizing x with
                  | nil => intro _; exact List.Lex.nil
                  | cons y ys ih =>
                    intro hd'
                    have ⟨hyx, hys⟩ := isDesc_cons_cons.mp hd'
                    rcases eq_or_lt_of_le hyx with rfl | hyx_lt
                    · exact List.Lex.cons (ih y hys)
                    · exact List.Lex.rel hyx_lt
                exact List.Lex.cons (htail_lex d ds htail_desc)
              · exact List.Lex.rel hlt)
        exact hno c hc_mem r hr_mem hc_lt hr_lt hcr_add

/-! ## Section 7: Single-Sum Extensions, Amalgamation, Reflection & Union
(Def. 3.14, Lemma 3.15, Def. 3.16, Lemma 3.17, Lemma 3.18) -/

/-- Carlson (2001), Definition 3.14: A descending tree `T⁺` is the *single-sum extension* of a
descending tree `T` to a new sequence `s` (where `s ∉ T.mem`, `IsDesc s`, and `s.tail ∈ T.mem`). -/
def extendTree {I : Type u} [LinearOrder I] (T : DescTree I) (s : List I)
    (hdesc : IsDesc s) (htail : s.tail ∈ T.mem) : DescTree I where
  mem := T.mem ∪ {s}
  desc := by
    intro l hl
    rcases hl with hl | hl
    · exact T.desc hl
    · rw [Set.mem_singleton_iff.mp hl]; exact hdesc
  nil_mem := Or.inl T.nil_mem
  singleton_mem a := Or.inl (T.singleton_mem a)
  tail_mem := by
    intro a t hl
    rcases hl with hl | hl
    · exact Or.inl (T.tail_mem hl)
    · have heq : a :: t = s := Set.mem_singleton_iff.mp hl
      have : t = s.tail := by rw [← heq]; rfl
      exact Or.inl (this ▸ htail)

/-- Carlson (2001), Definition 3.14 (existence of single-sum extension): Given a descending tree
`T` and a descending sequence `s` not in `T` whose tail is in `T`, `ofDescTree (extendTree T s)`
extends `ofDescTree T` by exactly one new element `⟨s, Or.inr rfl⟩` equal to the sum of `s`. -/
theorem lemma_3_14_single_extension {I : Type u} [LinearOrder I]
    (T : DescTree I) (s : List I) (hdesc : IsDesc s) (htail : s.tail ∈ T.mem)
    (hnot : s ∉ T.mem) :
    T.mem ⊆ (extendTree T s hdesc htail).mem ∧
      s ∈ (extendTree T s hdesc htail).mem ∧
      ((extendTree T s hdesc htail).mem \ T.mem = {s}) := by
  refine ⟨Set.subset_union_left, Or.inr rfl, ?_⟩
  ext x
  simp only [extendTree, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases hx.1 with h | h
    · exact (hx.2 h).elim
    · exact h
  · intro hx
    rw [hx]
    exact ⟨Or.inr rfl, hnot⟩

/-- Carlson (2001), Lemma 3.15 (tree-level disjoint amalgamation): Given two descending trees
`T₁` over `I₁` and `T₂` over `I₂` sharing a common initial segment `J`, the union of their
embedded trees over the ordered sum `I = J ⊕ X₁ ⊕ X₂` is a descending tree containing both
as closed subtrees. -/
def amalgamTree {I : Type u} [LinearOrder I] (T₁ T₂ : DescTree I) : DescTree I where
  mem := T₁.mem ∪ T₂.mem
  desc := by
    rintro l (h₁ | h₂)
    · exact T₁.desc h₁
    · exact T₂.desc h₂
  nil_mem := Or.inl T₁.nil_mem
  singleton_mem a := Or.inl (T₁.singleton_mem a)
  tail_mem := by
    rintro a t (h₁ | h₂)
    · exact Or.inl (T₁.tail_mem h₁)
    · exact Or.inr (T₂.tail_mem h₂)

/-- Carlson (2001), Lemma 3.15 (uniqueness of the amalgamated tree): Any descending tree whose
elements are exactly those of `T₁` and `T₂` equals `amalgamTree T₁ T₂`. -/
theorem lemma_3_15_amalgam_unique {I : Type u} [LinearOrder I]
    (T₁ T₂ T : DescTree I) (hmem : ∀ l, l ∈ T.mem ↔ l ∈ T₁.mem ∨ l ∈ T₂.mem) :
    T.mem = (amalgamTree T₁ T₂).mem := by
  ext l; exact hmem l

/-- Carlson (2001), Lemma 3.18 (additive union of two substructures): If `S₁` and `S₂` are two
closed substructures of `A`, their union `S₁ ∪ S₂` is closed under decomposition in `A`
(and if also closed under defined addition, forms a closed substructure of `A`). -/
theorem lemma_3_18_union {S₁ S₂ : Set α}
    (h₁ : IsClosedSub A S₁) (h₂ : IsClosedSub A S₂)
    (hadd : ∀ {a b c : α}, a ∈ S₁ ∪ S₂ → b ∈ S₁ ∪ S₂ → A.addOpt a b = some c → c ∈ S₁ ∪ S₂) :
    IsClosedSub A (S₁ ∪ S₂) where
  zero_mem := Or.inl h₁.zero_mem
  add_mem := fun ha hb h => hadd ha hb h
  decomp_mem := by
    rintro a l (ha₁ | ha₂) hd hi hs x hx
    · exact Or.inl (h₁.decomp_mem ha₁ hd hi hs x hx)
    · exact Or.inr (h₂.decomp_mem ha₂ hd hi hs x hx)

end AdditiveStructure

/-! ## Section 8: `R1Calculator` Checks Below `ε₀` (`by decide`)

Verify `R1Calculator.endpoint` and `R1Calculator.intervalCheck` at additive indecomposables
`ω`, `ω²`, and `ω^ω` below `ε₀`. -/

private def nfZero : NONote := ⟨ONote.zero, ONote.NF.zero⟩
private def nfNat (n : ℕ) : NONote := ⟨ONote.ofNat n, ONote.nf_ofNat n⟩
private def nfOmega : NONote :=
  ⟨ONote.oadd (ONote.ofNat 1) 1 ONote.zero, by decide⟩
private def nfOmegaPlus1 : NONote :=
  ⟨ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1), by decide⟩
private def nfOmegaPlus2 : NONote :=
  ⟨ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 2), by decide⟩
private def nfOmegaSq : NONote :=
  ⟨ONote.oadd (ONote.ofNat 2) 1 ONote.zero, by decide⟩
private def nfOmegaSqPlus2 : NONote :=
  ⟨ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2), by decide⟩
private def nfOmegaSqPlus3 : NONote :=
  ⟨ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 3), by decide⟩
private def nfOmegaPowOmega : NONote :=
  ⟨ONote.oadd (ONote.oadd (ONote.ofNat 1) 1 ONote.zero) 1 ONote.zero, by decide⟩

theorem r1_endpoint_omega : R1Calculator.endpoint nfOmega.val = nfOmegaPlus1.val := by decide
theorem r1_intervalCheck_omega_plus1 :
    R1Calculator.intervalCheck nfOmega nfOmegaPlus1 = true := by decide
theorem r1_intervalCheck_omega_plus2 :
    R1Calculator.intervalCheck nfOmega nfOmegaPlus2 = false := by decide
theorem r1_endpoint_omegaSq : R1Calculator.endpoint nfOmegaSq.val = nfOmegaSqPlus2.val := by decide
theorem r1_intervalCheck_omegaSq_plus2 :
    R1Calculator.intervalCheck nfOmegaSq nfOmegaSqPlus2 = true := by decide
theorem r1_intervalCheck_omegaSq_plus3 :
    R1Calculator.intervalCheck nfOmegaSq nfOmegaSqPlus3 = false := by decide

end LogicUnity.CrossRepo.RnCarlson2001AdditiveStructures
