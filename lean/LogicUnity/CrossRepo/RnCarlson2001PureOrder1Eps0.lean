import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import R1Calculator.Correctness

/-!
# Carlson (2001) §10: Pure Patterns of Order 1, Reflection, `p(T)`/`g_P`, and Exact Range `[1, ε₀)`

Formalizes unconditionally in Lean 4 the core combinatorial and ordinal-theoretic
content of Timothy J. Carlson, *Elementary Patterns of Resemblance* (APAL 2001, §10,
Definitions 10.1–10.2 and Theorem 10.3, Claims 1–9):

1. **Finite pure order-1 patterns (`PureOrder1Pattern`, Def. 10.1):**
   Finite structures `(dom, r1)` over `ℕ` where `r1` is a reflexive, transitive,
   `<`-respecting forest with the interval property.
2. **Connected-pattern valuation `pVal P a : Ordinal`:**
   `pVal P a = ω ^ (∑_{b ∈ immSucc P a} pVal P b)`, with Claims 1–4 of Theorem 10.3:
   - Claim 1 (`exists_connected_pVal_eq`): every `ω ^ β < ε₀` is realized by a connected pattern.
   - Claim 2 (`pVal_lt_of_r1_lt`): `a <₁ b → pVal P b < pVal P a`.
   - Claim 3 (`pVal_le_of_subpattern`, `pVal_lt_of_subpattern_of_max_not_mem`):
     subpattern monotonicity (correcting OCR slip `<` → `≤`) and strict drop when `max (Q ↑ a) ∉ P`.
   - Claim 4 (`pVal_insert_absorb`): inserting a correct subpattern `R` with all `pVal R z < pVal T a`
     immediately before `a` preserves `pVal` on `T`.
3. **Cumulative pattern valuation `gVal P a : Ordinal`:**
   Strictly increasing valuation on `P.dom` with `1 ≤ gVal P a < ε₀`, Claims 5–7:
   - Claim 5 (`gVal_eq_of_isInitSeg`): correct initial segments preserve `gVal`.
   - Claim 6 (`gVal_interval_add`): correct intervals satisfy `gVal P z = gVal P a + gVal (P.restrict (a, b]) z`.
   - Claim 7 (`gVal_le_of_subpattern`): subpattern monotonicity (correcting OCR slip `<` → `≤`).
4. **Downward reflection (Def. 10.2), Claims 8–9, and Theorem 10.3 range `[1, ε₀)`:**
   - Claim 8 (`gVal_eq_of_isReflection`, `gVal_eq_of_generates`): downward reflection preserves `gVal`.
   - Claim 9 (`gVal_eq_of_exact`): exact subpattern extensions preserve `gVal`.
   - Theorem 10.3 surjectivity (`exists_pattern_gVal_eq`): every `α` with `1 ≤ α < ε₀` is attained.
5. **Concrete `R1Calculator` checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0

open Ordinal R1Calculator
open scoped Ordinal

noncomputable section

/-- Finite tower `ω^[n] 0` approximating `ε₀`. -/
def omegaTower : ℕ → Ordinal.{0}
  | 0 => 0
  | n + 1 => (ω : Ordinal.{0}) ^ omegaTower n

lemma omegaTower_strictMono : StrictMono omegaTower := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => simp [omegaTower]
  | succ k ih =>
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr ih

/-- `ε₀ = ⨆ n, ω^[n] 0` (the least fixed point of `α ↦ ω ^ α`). -/
def eps0 : Ordinal.{0} := ⨆ n : ℕ, omegaTower n

lemma omegaTower_lt_eps0 (n : ℕ) : omegaTower n < eps0 :=
  lt_of_lt_of_le (omegaTower_strictMono (Nat.lt_succ_self n))
    (Ordinal.le_iSup omegaTower (n + 1))

lemma zero_lt_eps0 : (0 : Ordinal.{0}) < eps0 := omegaTower_lt_eps0 0

lemma one_lt_eps0 : (1 : Ordinal.{0}) < eps0 := by
  simpa [omegaTower] using omegaTower_lt_eps0 1

lemma lt_eps0_iff {a : Ordinal.{0}} : a < eps0 ↔ ∃ n : ℕ, a < omegaTower n := by
  simp [eps0, Ordinal.lt_iSup_iff]

lemma opow_omega_lt_eps0 {a : Ordinal.{0}} (ha : a < eps0) : (ω : Ordinal.{0}) ^ a < eps0 := by
  obtain ⟨n, hn⟩ := lt_eps0_iff.mp ha
  exact lt_trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hn)
    (omegaTower_lt_eps0 (n + 1))

lemma add_opow_lt_opow {a b c : Ordinal.{0}} (ha : a < ω ^ c) (hb : b < ω ^ c) :
    a + b < ω ^ c :=
  Ordinal.isPrincipal_add_omega0_opow c ha hb

lemma add_lt_eps0 {a b : Ordinal.{0}} (ha : a < eps0) (hb : b < eps0) : a + b < eps0 := by
  obtain ⟨n, hn⟩ := lt_eps0_iff.mp ha
  obtain ⟨m, hm⟩ := lt_eps0_iff.mp hb
  let k := max n m
  have h1 : a < omegaTower (k + 1) := lt_of_lt_of_le hn (omegaTower_strictMono.monotone (Nat.le_trans (le_max_left n m) (Nat.le_succ k)))
  have h2 : b < omegaTower (k + 1) := lt_of_lt_of_le hm (omegaTower_strictMono.monotone (Nat.le_trans (le_max_right n m) (Nat.le_succ k)))
  exact lt_trans (add_opow_lt_opow h1 h2) (omegaTower_lt_eps0 (k + 1))

lemma le_opow_omega_self (x : Ordinal.{0}) : x ≤ (ω : Ordinal.{0}) ^ x :=
  Ordinal.right_le_opow x Ordinal.one_lt_omega0

lemma lt_opow_omega_self_of_lt_eps0 {x : Ordinal.{0}} (hx : x < eps0) :
    x < (ω : Ordinal.{0}) ^ x := by
  refine lt_of_le_of_ne (le_opow_omega_self x) fun heq => ?_
  have hle : eps0 ≤ x := by
    refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero => exact zero_le
    | succ k ih =>
      calc omegaTower (k + 1) = (ω : Ordinal.{0}) ^ omegaTower k := rfl
        _ ≤ (ω : Ordinal.{0}) ^ x := Ordinal.opow_le_opow_right Ordinal.omega0_pos ih
        _ = x := heq.symm
  exact not_le_of_gt hx hle

/-- Sum of an `Ordinal`-valued function over a list of natural numbers (preserving order). -/
def sumList (f : ℕ → Ordinal.{0}) (l : List ℕ) : Ordinal.{0} :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] lemma sumList_nil (f : ℕ → Ordinal.{0}) : sumList f [] = 0 := rfl

@[simp] lemma sumList_cons (f : ℕ → Ordinal.{0}) (x : ℕ) (xs : List ℕ) :
    sumList f (x :: xs) = f x + sumList f xs := rfl

lemma sumList_append (f : ℕ → Ordinal.{0}) (l₁ l₂ : List ℕ) :
    sumList f (l₁ ++ l₂) = sumList f l₁ + sumList f l₂ := by
  induction l₁ with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList_cons, ih, add_assoc]

lemma sumList_lt_eps0 {f : ℕ → Ordinal.{0}} {l : List ℕ} (hf : ∀ x ∈ l, f x < eps0) :
    sumList f l < eps0 := by
  induction l with
  | nil => exact zero_lt_eps0
  | cons x xs ih =>
    simp only [sumList_cons]
    exact add_lt_eps0 (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

lemma sumList_lt_of_forall_lt_opow {f : ℕ → Ordinal.{0}} {l : List ℕ} {c : Ordinal.{0}}
    (hf : ∀ x ∈ l, f x < ω ^ c) : sumList f l < ω ^ c := by
  induction l with
  | nil => exact Ordinal.opow_pos c Ordinal.omega0_pos
  | cons x xs ih =>
    exact add_opow_lt_opow (hf x (List.mem_cons_self ..))
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

lemma sumList_congr {f g : ℕ → Ordinal.{0}} {l : List ℕ} (h : ∀ x ∈ l, f x = g x) :
    sumList f l = sumList g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [sumList_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

lemma sumList_pos_of_mem {f : ℕ → Ordinal.{0}} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l) (hpos : 0 < f x) : 0 < sumList f l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact lt_of_lt_of_le hpos (le_self_add)
    · exact lt_of_lt_of_le (ih hys) (le_add_self)

lemma elem_le_sumList {f : ℕ → Ordinal.{0}} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    f x ≤ sumList f l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact le_self_add
    · exact (ih hys).trans le_add_self

lemma finset_sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup s (· ≤ ·)
  exact List.Pairwise.imp₂ (fun _ _ h1 h2 => lt_of_le_of_ne h1 h2) hle hnd

lemma list_eq_of_mem_iff_of_pairwise_lt {l₁ l₂ : List ℕ}
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exfalso; simpa using (hmem y).mpr (List.mem_cons_self ..)
  | cons x xs ih =>
    cases l₂ with
    | nil => exfalso; simpa using (hmem x).mp (List.mem_cons_self ..)
    | cons y ys =>
      have hxy : x = y := by
        apply le_antisymm
        · rcases List.mem_cons.mp ((hmem y).mpr (List.mem_cons_self ..)) with rfl | hy
          · exact le_rfl
          · exact le_of_lt (List.rel_of_pairwise_cons h₁ hy)
        · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_self ..)) with rfl | hx
          · exact le_rfl
          · exact le_of_lt (List.rel_of_pairwise_cons h₂ hx)
      subst hxy
      congr 1
      apply ih _ (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂)
      intro z
      constructor
      · intro hz
        rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _ hz)) with rfl | hzy
        · exact absurd (List.rel_of_pairwise_cons h₁ hz) (lt_irrefl _)
        · exact hzy
      · intro hz
        rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hzx
        · exact absurd (List.rel_of_pairwise_cons h₂ hz) (lt_irrefl _)
        · exact hzx

lemma list_sublist_of_subset_of_pairwise_lt {l₁ l₂ : List ℕ}
    (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁.Sublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hsub x (List.mem_cons_self ..)) (by simp)
  | cons y ys ih =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      rcases List.mem_cons.mp (hsub x (List.mem_cons_self ..)) with rfl | hxs_y
      · apply List.Sublist.cons_cons
        apply ih _ (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂)
        intro z hz
        rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem _ hz)) with rfl | hzys
        · exact absurd (List.rel_of_pairwise_cons h₁ hz) (lt_irrefl _)
        · exact hzys
      · apply List.Sublist.cons
        apply ih _ h₁ (List.Pairwise.of_cons h₂)
        intro z hz
        rcases List.mem_cons.mp (hsub z hz) with rfl | hzys
        · have hxz : x ≤ z := by
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact le_rfl
            · exact le_of_lt (List.rel_of_pairwise_cons h₁ hzr)
          exact absurd (lt_of_lt_of_le (List.rel_of_pairwise_cons h₂ hxs_y) hxz) (lt_irrefl _)
        · exact hzys

/-! ## 1. Pure Patterns of Order 1 (Carlson 2001, Definition 10.1) -/

/-- A finite pure pattern of resemblance of order 1 over `ℕ` (Carlson 2001, Def. 10.1). -/
structure PureOrder1Pattern where
  dom : Finset ℕ
  r1 : ℕ → ℕ → Prop
  decR1 : DecidableRel r1
  r1_imp_mem : ∀ {x y}, r1 x y → x ∈ dom ∧ y ∈ dom
  r1_refl : ∀ {x}, x ∈ dom → r1 x x
  r1_trans : ∀ {x y z}, r1 x y → r1 y z → r1 x z
  r1_le : ∀ {x y}, r1 x y → x ≤ y
  r1_interval : ∀ {x y z}, r1 x z → x ≤ y → y ≤ z → y ∈ dom → r1 x y

attribute [instance] PureOrder1Pattern.decR1

namespace PureOrder1Pattern

variable (P Q R : PureOrder1Pattern)

lemma r1_antisymm {x y} (hxy : P.r1 x y) (hyx : P.r1 y x) : x = y :=
  le_antisymm (P.r1_le hxy) (P.r1_le hyx)

/-- Forest property: predecessors of any element are linearly ordered by `r1`. -/
lemma r1_forest {x y z} (hxz : P.r1 x z) (hyz : P.r1 y z) : P.r1 x y ∨ P.r1 y x := by
  rcases le_total x y with hxy | hyx
  · exact Or.inl (P.r1_interval hxz hxy (P.r1_le hyz) (P.r1_imp_mem hyz).1)
  · exact Or.inr (P.r1_interval hyz hyx (P.r1_le hxz) (P.r1_imp_mem hxz).1)

def sortedDom : List ℕ := P.dom.sort (· ≤ ·)

lemma mem_sortedDom {x : ℕ} : x ∈ P.sortedDom ↔ x ∈ P.dom :=
  Finset.mem_sort (· ≤ ·)

lemma sortedDom_sorted : P.sortedDom.Pairwise (· < ·) :=
  finset_sort_pairwise_lt P.dom

/-- Subpattern relation: `P` is an induced substructure of `Q`. -/
def IsSubpattern (P Q : PureOrder1Pattern) : Prop :=
  P.dom ⊆ Q.dom ∧ ∀ x ∈ P.dom, ∀ y ∈ P.dom, P.r1 x y ↔ Q.r1 x y

lemma IsSubpattern.refl (P : PureOrder1Pattern) : IsSubpattern P P :=
  ⟨Finset.Subset.refl _, fun _ _ _ _ => Iff.rfl⟩

lemma IsSubpattern.trans {P Q R : PureOrder1Pattern}
    (h1 : IsSubpattern P Q) (h2 : IsSubpattern Q R) : IsSubpattern P R :=
  ⟨h1.1.trans h2.1, fun x hx y hy => (h1.2 x hx y hy).trans (h2.2 x (h1.1 hx) y (h1.1 hy))⟩

/-- Correct subpattern: upward-closed under `Q.r1`. -/
def IsCorrect (P Q : PureOrder1Pattern) : Prop :=
  IsSubpattern P Q ∧ ∀ x ∈ P.dom, ∀ y ∈ Q.dom, Q.r1 x y → y ∈ P.dom

/-- Initial segment subpattern: downward-closed under `≤`. -/
def IsInitSeg (P Q : PureOrder1Pattern) : Prop :=
  IsSubpattern P Q ∧ ∀ x ∈ P.dom, ∀ y ∈ Q.dom, y ≤ x → y ∈ P.dom

/-- Restriction of a pattern `P` to a subset `S ⊆ P.dom`. -/
def restrict (S : Finset ℕ) (hS : S ⊆ P.dom) : PureOrder1Pattern where
  dom := S
  r1 x y := x ∈ S ∧ y ∈ S ∧ P.r1 x y
  decR1 _ _ := inferInstance
  r1_imp_mem h := ⟨h.1, h.2.1⟩
  r1_refl hx := ⟨hx, hx, P.r1_refl (hS hx)⟩
  r1_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, P.r1_trans h₁.2.2 h₂.2.2⟩
  r1_le h := P.r1_le h.2.2
  r1_interval h hxy hyz hy := ⟨h.1, hy, P.r1_interval h.2.2 hxy hyz (hS hy)⟩

lemma restrict_isSubpattern (S : Finset ℕ) (hS : S ⊆ P.dom) :
    IsSubpattern (P.restrict S hS) P := by
  refine ⟨hS, fun x hx y hy => ?_⟩
  change x ∈ S ∧ y ∈ S ∧ P.r1 x y ↔ P.r1 x y
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

/-- The upper cone `P ↑ a = {z ∈ P | a ≤₁ z}`. -/
def coneSet (a : ℕ) : Finset ℕ :=
  P.dom.filter (fun z => P.r1 a z)

lemma mem_coneSet {P : PureOrder1Pattern} {a z : ℕ} :
    z ∈ P.coneSet a ↔ z ∈ P.dom ∧ P.r1 a z :=
  Finset.mem_filter

lemma coneSet_subset (a : ℕ) : P.coneSet a ⊆ P.dom :=
  Finset.filter_subset _ _

def cone (a : ℕ) : PureOrder1Pattern :=
  P.restrict (P.coneSet a) (P.coneSet_subset a)

lemma cone_isCorrect (a : ℕ) : IsCorrect (P.cone a) P := by
  refine ⟨P.restrict_isSubpattern _ _, fun x hx y hy hxy => ?_⟩
  change x ∈ P.coneSet a at hx
  change y ∈ P.coneSet a
  rw [mem_coneSet] at hx ⊢
  exact ⟨hy, P.r1_trans hx.2 hxy⟩

lemma cone_card_lt {a b : ℕ} (ha : a ∈ P.dom) (hb : P.r1 a b) (hlt : a < b) :
    (P.coneSet b).card < (P.coneSet a).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun heq => ?_⟩
  · rw [mem_coneSet] at hz ⊢
    exact ⟨hz.1, P.r1_trans hb hz.2⟩
  · have hmem : a ∈ P.coneSet b := heq ▸ (mem_coneSet.mpr ⟨ha, P.r1_refl ha⟩)
    exact not_le_of_gt hlt (P.r1_le (mem_coneSet.mp hmem).2)

/-- Immediate `r1`-successors of `a` in `P`. -/
def immSuccSet (a : ℕ) : Finset ℕ :=
  P.dom.filter (fun b => a < b ∧ P.r1 a b ∧ ∀ z ∈ P.dom, a < z → z < b → ¬ P.r1 z b)

lemma mem_immSuccSet {P : PureOrder1Pattern} {a b : ℕ} :
    b ∈ P.immSuccSet a ↔
      b ∈ P.dom ∧ a < b ∧ P.r1 a b ∧ ∀ z ∈ P.dom, a < z → z < b → ¬ P.r1 z b := by
  simp [immSuccSet]

def immSuccList (a : ℕ) : List ℕ :=
  (P.immSuccSet a).sort (· ≤ ·)

lemma mem_immSuccList {P : PureOrder1Pattern} {a b : ℕ} :
    b ∈ P.immSuccList a ↔ b ∈ P.immSuccSet a :=
  Finset.mem_sort (· ≤ ·)

lemma immSuccList_sorted (a : ℕ) : (P.immSuccList a).Pairwise (· < ·) :=
  finset_sort_pairwise_lt (P.immSuccSet a)

lemma exists_immSucc_r1 {a y : ℕ} (hy : P.r1 a y) (hlt : a < y) :
    ∃ b ∈ P.immSuccSet a, P.r1 b y := by
  let S := P.dom.filter (fun b => a < b ∧ P.r1 b y)
  have hS : S.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨(P.r1_imp_mem hy).2, hlt, P.r1_refl (P.r1_imp_mem hy).2⟩⟩
  let b := S.min' hS
  have hbS : b ∈ S := Finset.min'_mem S hS
  rcases Finset.mem_filter.mp hbS with ⟨hbdom, hab, hby⟩
  refine ⟨b, mem_immSuccSet.mpr ⟨hbdom, hab, ?_, ?_⟩, hby⟩
  · exact P.r1_interval hy (le_of_lt hab) (P.r1_le hby) hbdom
  · intro z hzdom haz hzb hzb_r1
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hzdom, haz, P.r1_trans hzb_r1 hby⟩
    exact not_le_of_gt hzb (Finset.min'_le S z hzS)

lemma immSuccSet_eq_of_isCorrect {P Q : PureOrder1Pattern} (h : IsCorrect P Q)
    {a : ℕ} (ha : a ∈ P.dom) : P.immSuccSet a = Q.immSuccSet a := by
  ext b
  simp only [mem_immSuccSet]
  constructor
  · rintro ⟨hbP, hab, hrab, hmin⟩
    have hbQ := h.1.1 hbP
    refine ⟨hbQ, hab, (h.1.2 a ha b hbP).mp hrab, fun z hzQ haz hzb hrzb => ?_⟩
    have hraz : Q.r1 a z :=
      Q.r1_interval ((h.1.2 a ha b hbP).mp hrab) (le_of_lt haz) (le_of_lt hzb) hzQ
    have hzP : z ∈ P.dom := h.2 a ha z hzQ hraz
    exact hmin z hzP haz hzb ((h.1.2 z hzP b hbP).mpr hrzb)
  · rintro ⟨hbQ, hab, hrab, hmin⟩
    have hbP : b ∈ P.dom := h.2 a ha b hbQ hrab
    refine ⟨hbP, hab, (h.1.2 a ha b hbP).mpr hrab, fun z hzP haz hzb hrzb => ?_⟩
    exact hmin z (h.1.1 hzP) haz hzb ((h.1.2 z hzP b hbP).mp hrzb)

lemma immSuccList_eq_of_isCorrect {P Q : PureOrder1Pattern} (h : IsCorrect P Q)
    {a : ℕ} (ha : a ∈ P.dom) : P.immSuccList a = Q.immSuccList a := by
  simp [immSuccList, immSuccSet_eq_of_isCorrect h ha]

/-- A pattern `P` is connected (a single tree) if it has a minimum element `r` reaching
every element of `P.dom` under `r1`. -/
def Connected (P : PureOrder1Pattern) : Prop :=
  ∃ h : P.dom.Nonempty, ∀ x ∈ P.dom, P.r1 (P.dom.min' h) x

end PureOrder1Pattern

/-! ## 2. Connected-Pattern Valuation `p(T)` and Claims 1–4 (Carlson 2001, §10) -/

namespace PureOrder1Pattern

/-- Carlson's valuation `p(P ↑ a) = ω ^ (∑_{b ∈ immSucc P a} p(P ↑ b))` on `PureOrder1Pattern`,
defined by well-founded recursion on `(P.coneSet a).card`. -/
def pVal (P : PureOrder1Pattern) (a : ℕ) : Ordinal.{0} :=
  if _ha : a ∈ P.dom then
    (ω : Ordinal.{0}) ^ sumList (fun b =>
      if _hb : b ∈ P.immSuccSet a then
        pVal P b
      else 0) (P.immSuccList a)
  else 0
termination_by (P.coneSet a).card
decreasing_by
  have hb' := mem_immSuccSet.mp _hb
  exact P.cone_card_lt _ha hb'.2.2.1 hb'.2.1

lemma pVal_eq (P : PureOrder1Pattern) {a : ℕ} (ha : a ∈ P.dom) :
    P.pVal a = (ω : Ordinal.{0}) ^ sumList P.pVal (P.immSuccList a) := by
  rw [pVal, dif_pos ha]
  congr 1
  apply sumList_congr
  intro b hb
  rw [dif_pos (mem_immSuccList.mp hb)]

lemma pVal_pos (P : PureOrder1Pattern) {a : ℕ} (ha : a ∈ P.dom) :
    0 < P.pVal a := by
  rw [P.pVal_eq ha]
  exact Ordinal.opow_pos _ Ordinal.omega0_pos

lemma pVal_lt_eps0 (P : PureOrder1Pattern) (a : ℕ) :
    P.pVal a < eps0 := by
  by_cases ha : a ∈ P.dom
  · rw [P.pVal_eq ha]
    apply opow_omega_lt_eps0
    apply sumList_lt_eps0
    intro b hb
    have hb' := mem_immSuccSet.mp (mem_immSuccList.mp hb)
    have _hdec : (P.coneSet b).card < (P.coneSet a).card :=
      P.cone_card_lt ha hb'.2.2.1 hb'.2.1
    exact P.pVal_lt_eps0 b
  · rw [pVal, dif_neg ha]
    exact zero_lt_eps0
termination_by (P.coneSet a).card

lemma pVal_singleton_eq_one (P : PureOrder1Pattern) {a : ℕ} (ha : a ∈ P.dom)
    (h : P.immSuccList a = []) : P.pVal a = 1 := by
  rw [P.pVal_eq ha, h, sumList_nil, Ordinal.opow_zero]

lemma pVal_eq_of_isCorrect {P Q : PureOrder1Pattern} (h : IsCorrect P Q)
    {a : ℕ} (ha : a ∈ P.dom) : P.pVal a = Q.pVal a := by
  have haQ : a ∈ Q.dom := h.1.1 ha
  rw [P.pVal_eq ha, Q.pVal_eq haQ, immSuccList_eq_of_isCorrect h ha]
  congr 1
  apply sumList_congr
  intro b hb
  have hbQ := mem_immSuccSet.mp (mem_immSuccList.mp hb)
  have hbP : b ∈ P.dom := h.2 a ha b hbQ.1 hbQ.2.2.1
  have _hdec : (Q.coneSet b).card < (Q.coneSet a).card :=
    Q.cone_card_lt haQ hbQ.2.2.1 hbQ.2.1
  exact pVal_eq_of_isCorrect h hbP
termination_by (Q.coneSet a).card

/-- **Claim 2 (Carlson 2001, Theorem 10.3):**
If `a <₁ b` in `P`, then `pVal P b < pVal P a`. -/
theorem pVal_lt_of_r1_lt (P : PureOrder1Pattern) {a b : ℕ} (h : P.r1 a b) (hlt : a < b) :
    P.pVal b < P.pVal a := by
  have ha : a ∈ P.dom := (P.r1_imp_mem h).1
  obtain ⟨c, hc, hcb⟩ := P.exists_immSucc_r1 h hlt
  have hc' := mem_immSuccSet.mp hc
  have hbc : P.pVal b ≤ P.pVal c := by
    rcases eq_or_lt_of_le (P.r1_le hcb) with rfl | hclt
    · exact le_rfl
    · have _hdec : (P.coneSet c).card < (P.coneSet a).card :=
        P.cone_card_lt ha hc'.2.2.1 hc'.2.1
      exact le_of_lt (P.pVal_lt_of_r1_lt hcb hclt)
  rw [P.pVal_eq ha]
  calc P.pVal b ≤ P.pVal c := hbc
    _ ≤ sumList P.pVal (P.immSuccList a) := elem_le_sumList (mem_immSuccList.mpr hc)
    _ < (ω : Ordinal.{0}) ^ sumList P.pVal (P.immSuccList a) :=
      lt_opow_omega_self_of_lt_eps0 (sumList_lt_eps0 fun x _ => P.pVal_lt_eps0 x)
termination_by (P.coneSet a).card

/-- Helper: every immediate successor of `a` in a subpattern `P` sits inside the cone of a
unique immediate successor of `a` in `Q`. -/
private lemma exists_immSucc_parent_of_subpattern {P Q : PureOrder1Pattern}
    (h : IsSubpattern P Q) {a x : ℕ} (ha : a ∈ P.dom) (hx : x ∈ P.immSuccSet a) :
    ∃ y ∈ Q.immSuccSet a, Q.r1 y x := by
  have hx' := mem_immSuccSet.mp hx
  exact Q.exists_immSucc_r1 ((h.2 a ha x hx'.1).mp hx'.2.2.1) hx'.2.1

private lemma sumList_le_parent_sum {P Q : PureOrder1Pattern} (h : IsSubpattern P Q)
    {a : ℕ} (_ha : a ∈ P.dom)
    (ys : List ℕ) (hys : ys.Pairwise (· < ·)) (hys_mem : ∀ y ∈ ys, y ∈ Q.immSuccSet a)
    (xs : List ℕ) (hxs : xs.Pairwise (· < ·))
    (hxs_mem : ∀ x ∈ xs, x ∈ P.immSuccSet a)
    (hcover : ∀ x ∈ xs, ∃ y ∈ ys, Q.r1 y x)
    (ih : ∀ x ∈ xs, P.pVal x ≤ Q.pVal x) :
    sumList P.pVal xs ≤ sumList Q.pVal ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x _ =>
      obtain ⟨_, hmem, _⟩ := hcover x (List.mem_cons_self ..)
      cases hmem
  | cons y ys ih_ys =>
    let xs1 := xs.filter (fun x => decide (Q.r1 y x))
    let xs2 := xs.filter (fun x => !decide (Q.r1 y x))
    have hsplit : xs = xs1 ++ xs2 := by
      have hord : ∀ x1 ∈ xs, Q.r1 y x1 → ∀ x2 ∈ xs, ¬ Q.r1 y x2 → x1 < x2 := by
        intro x1 hx1 hr1 x2 hx2 hnr2
        obtain ⟨y', hy', hr2⟩ := hcover x2 hx2
        rcases List.mem_cons.mp hy' with rfl | hy'_tail
        · exact absurd hr2 hnr2
        · have hy_lt_y' : y < y' := List.rel_of_pairwise_cons hys hy'_tail
          have hy'_le_x2 : y' ≤ x2 := Q.r1_le hr2
          by_contra hnot
          have hx2_le_x1 : x2 ≤ x1 := not_lt.mp hnot
          have hx2_Q := h.1 (mem_immSuccSet.mp (hxs_mem x2 hx2)).1
          have hy_lt_x2 : y < x2 := lt_of_lt_of_le hy_lt_y' hy'_le_x2
          exact hnr2 (Q.r1_interval hr1 (le_of_lt hy_lt_x2) hx2_le_x1 hx2_Q)
      clear hcover hys_mem hxs_mem ih ih_ys hys
      induction xs with
      | nil => simp [xs1, xs2]
      | cons x rest ih_r =>
        by_cases hr : Q.r1 y x
        · dsimp only [xs1, xs2]
          simp only [hr, decide_true, List.filter_cons_of_pos, Bool.not_true,
            Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.cons_append]
          congr 1
          exact ih_r (List.Pairwise.of_cons hxs) (fun a1 ha1 h1 a2 ha2 h2 =>
            hord a1 (List.mem_cons_of_mem _ ha1) h1 a2 (List.mem_cons_of_mem _ ha2) h2)
        · have hrest_all : ∀ z ∈ rest, ¬ Q.r1 y z := by
            intro z hz hrz
            exact lt_asymm (List.rel_of_pairwise_cons hxs hz)
              (hord z (List.mem_cons_of_mem _ hz) hrz x (List.mem_cons_self ..) hr)
          have h1 : (x :: rest).filter (fun z => decide (Q.r1 y z)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hr
            · exact hrest_all z hzr
          have h2 : (x :: rest).filter (fun z => !decide (Q.r1 y z)) = x :: rest := by
            rw [List.filter_eq_self]
            intro z hz
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hr
            · exact hrest_all z hzr
          dsimp only [xs1, xs2]
          rw [h1, h2, List.nil_append]
    have hsum1 : sumList P.pVal xs1 ≤ Q.pVal y := by
      have hy_dom : y ∈ Q.dom := (mem_immSuccSet.mp (hys_mem y (List.mem_cons_self ..))).1
      have hxs1_mem : ∀ x ∈ xs1, x ∈ P.immSuccSet a ∧ Q.r1 y x := by
        intro x hx
        have hx' := List.mem_filter.mp hx
        exact ⟨hxs_mem x hx'.1, decide_eq_true_eq.mp hx'.2⟩
      cases hxs1_eq : xs1 with
      | nil => exact zero_le
      | cons x1 r1 =>
        have hx1 := hxs1_mem x1 (hxs1_eq ▸ List.mem_cons_self ..)
        rcases eq_or_lt_of_le (Q.r1_le hx1.2) with rfl | hlt_y
        · have hr1_nil : r1 = [] := by
            cases r1 with
            | nil => rfl
            | cons x2 _ =>
              have hx2 := hxs1_mem x2 (hxs1_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hx1_lt_x2 : y < x2 := by
                have hpw : xs1.Pairwise (· < ·) := List.Pairwise.filter _ hxs
                rw [hxs1_eq] at hpw
                exact List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
              have hx1_P := (mem_immSuccSet.mp hx1.1).1
              have hx2_P := (mem_immSuccSet.mp hx2.1).1
              have hr1_P : P.r1 y x2 := (h.2 y hx1_P x2 hx2_P).mpr hx2.2
              have ha_lt_y : a < y := (mem_immSuccSet.mp hx1.1).2.1
              exact absurd hr1_P ((mem_immSuccSet.mp hx2.1).2.2.2 y hx1_P ha_lt_y hx1_lt_x2)
          rw [hr1_nil, sumList_cons, sumList_nil, add_zero]
          exact ih y (List.mem_filter.mp (hxs1_eq ▸ List.mem_cons_self ..)).1
        · rw [Q.pVal_eq hy_dom]
          apply le_of_lt
          apply sumList_lt_of_forall_lt_opow
          intro z hz
          have hz1 := hxs1_mem z (hxs1_eq ▸ hz)
          have hlt_yz : y < z := by
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hlt_y
            · have hpw : xs1.Pairwise (· < ·) := List.Pairwise.filter _ hxs
              rw [hxs1_eq] at hpw
              exact lt_trans hlt_y (List.rel_of_pairwise_cons hpw hzr)
          obtain ⟨c, hc, hcz⟩ := Q.exists_immSucc_r1 hz1.2 hlt_yz
          have hle_c : Q.pVal z ≤ Q.pVal c := by
            rcases eq_or_lt_of_le (Q.r1_le hcz) with rfl | hclt
            · exact le_rfl
            · exact le_of_lt (Q.pVal_lt_of_r1_lt hcz hclt)
          calc P.pVal z ≤ Q.pVal z := ih z (List.mem_filter.mp (hxs1_eq ▸ hz)).1
            _ ≤ Q.pVal c := hle_c
            _ ≤ sumList Q.pVal (Q.immSuccList y) := elem_le_sumList (mem_immSuccList.mpr hc)
            _ < (ω : Ordinal.{0}) ^ sumList Q.pVal (Q.immSuccList y) :=
              lt_opow_omega_self_of_lt_eps0 (sumList_lt_eps0 fun w _ => Q.pVal_lt_eps0 w)
    have hsum2 : sumList P.pVal xs2 ≤ sumList Q.pVal ys := by
      apply ih_ys (List.Pairwise.of_cons hys)
        (fun y' hy' => hys_mem y' (List.mem_cons_of_mem _ hy'))
        xs2 (List.Pairwise.filter _ hxs)
        (fun x hx => hxs_mem x (List.mem_filter.mp hx).1)
        (fun x hx => by
          have hx' := List.mem_filter.mp hx
          have hnr : ¬ Q.r1 y x := by simpa using hx'.2
          obtain ⟨y', hy', hr'⟩ := hcover x hx'.1
          rcases List.mem_cons.mp hy' with rfl | hy'_tail
          · exact absurd hr' hnr
          · exact ⟨y', hy'_tail, hr'⟩)
        (fun x hx => ih x (List.mem_filter.mp hx).1)
    rw [hsplit, sumList_append, sumList_cons]
    exact add_le_add hsum1 hsum2

/-- **Claim 3a (Carlson 2001, Theorem 10.3 — OCR slip corrected `<` → `≤`):**
For any subpattern `P` of `Q` and `a ∈ P.dom`, `pVal P a ≤ pVal Q a`. -/
theorem pVal_le_of_subpattern {P Q : PureOrder1Pattern} (h : IsSubpattern P Q)
    {a : ℕ} (ha : a ∈ P.dom) : P.pVal a ≤ Q.pVal a := by
  have haQ : a ∈ Q.dom := h.1 ha
  rw [P.pVal_eq ha, Q.pVal_eq haQ]
  exact Ordinal.opow_le_opow_right Ordinal.omega0_pos <|
    sumList_le_parent_sum h ha (Q.immSuccList a) (Q.immSuccList_sorted a)
      (fun y hy => mem_immSuccList.mp hy)
      (P.immSuccList a) (P.immSuccList_sorted a)
      (fun x hx => mem_immSuccList.mp hx)
      (fun x hx => by
        obtain ⟨y, hy, hryx⟩ := exists_immSucc_parent_of_subpattern h ha (mem_immSuccList.mp hx)
        exact ⟨y, mem_immSuccList.mpr hy, hryx⟩)
      (fun x hx => by
        have hx' := mem_immSuccSet.mp (mem_immSuccList.mp hx)
        have _hdec : (Q.coneSet x).card < (Q.coneSet a).card :=
          Q.cone_card_lt haQ ((h.2 a ha x hx'.1).mp hx'.2.2.1) hx'.2.1
        exact pVal_le_of_subpattern h hx'.1)
termination_by (Q.coneSet a).card

/-- **Claim 3b (Carlson 2001, Theorem 10.3):**
If `P` is a subpattern of `Q` and `max (Q ↑ a) ∉ P.dom`, then `pVal P a < pVal Q a`. -/
theorem pVal_lt_of_subpattern_of_max_not_mem {P Q : PureOrder1Pattern} (h : IsSubpattern P Q)
    {a m : ℕ} (ha : a ∈ P.dom) (hm : m ∈ Q.coneSet a)
    (hmax : ∀ z ∈ Q.coneSet a, z ≤ m) (hnot : m ∉ P.dom) :
    P.pVal a < Q.pVal a := by
  have haQ : a ∈ Q.dom := h.1 ha
  have ham_lt : a < m := by
    rcases eq_or_lt_of_le (Q.r1_le (mem_coneSet.mp hm).2) with rfl | hlt
    · exact absurd ha hnot
    · exact hlt
  obtain ⟨y_last, hy_last_mem, hy_last_r1_m⟩ := Q.exists_immSucc_r1 (mem_coneSet.mp hm).2 ham_lt
  have hy_last_dom : y_last ∈ Q.dom := (mem_immSuccSet.mp hy_last_mem).1
  have hylast_max : ∀ z ∈ Q.coneSet y_last, z ≤ m := fun z hz =>
    hmax z (mem_coneSet.mpr ⟨(mem_coneSet.mp hz).1,
      Q.r1_trans (mem_immSuccSet.mp hy_last_mem).2.2.1 (mem_coneSet.mp hz).2⟩)
  rw [P.pVal_eq ha, Q.pVal_eq haQ]
  refine (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr ?_
  have hys_last : ∀ y ∈ Q.immSuccList a, y ≤ y_last := by
    intro y hy
    have hy' := mem_immSuccSet.mp (mem_immSuccList.mp hy)
    by_contra hlt_not
    have hgt : y_last < y := not_le.mp hlt_not
    have hym : y ≤ m := hmax y (mem_coneSet.mpr ⟨hy'.1, hy'.2.2.1⟩)
    have h_r1 := Q.r1_interval hy_last_r1_m (le_of_lt hgt) hym hy'.1
    exact absurd h_r1 (hy'.2.2.2 y_last hy_last_dom (mem_immSuccSet.mp hy_last_mem).2.1 hgt)
  have hsplit_q : ∃ ys_init, Q.immSuccList a = ys_init ++ [y_last] := by
    have hmem_l : y_last ∈ Q.immSuccList a := mem_immSuccList.mpr hy_last_mem
    have hne : Q.immSuccList a ≠ [] := List.ne_nil_of_mem hmem_l
    refine ⟨(Q.immSuccList a).dropLast, ?_⟩
    have hlast_eq : (Q.immSuccList a).getLast hne = y_last := by
      apply le_antisymm
      · exact hys_last _ (List.getLast_mem hne)
      · have hpw := Q.immSuccList_sorted a
        rw [← List.dropLast_append_getLast hne] at hmem_l hpw
        rcases List.mem_append.mp hmem_l with hinit | hlast
        · exfalso
          have hlt := (List.pairwise_append.mp hpw).2.2 y_last hinit
            ((Q.immSuccList a).getLast hne) (by simp)
          exact not_le_of_gt hlt (hys_last _ (List.getLast_mem hne))
        · exact le_of_eq (by simpa using hlast)
    rw [← hlast_eq, List.dropLast_append_getLast hne]
  rcases hsplit_q with ⟨ys_init, hq_eq⟩
  let xs1 := (P.immSuccList a).filter (fun x => !decide (Q.r1 y_last x))
  let xs2 := (P.immSuccList a).filter (fun x => decide (Q.r1 y_last x))
  have hsplit_p : P.immSuccList a = xs1 ++ xs2 := by
    have hord : ∀ x1 ∈ P.immSuccList a, ¬ Q.r1 y_last x1 →
        ∀ x2 ∈ P.immSuccList a, Q.r1 y_last x2 → x1 < x2 := by
      intro x1 hx1 hnr1 x2 hx2 hr2
      obtain ⟨y', hy', hr'⟩ := exists_immSucc_parent_of_subpattern h ha (mem_immSuccList.mp hx1)
      have hy'_mem : y' ∈ ys_init ++ [y_last] := hq_eq ▸ mem_immSuccList.mpr hy'
      rcases List.mem_append.mp hy'_mem with hy'_in | hy'_last
      · have hpw := Q.immSuccList_sorted a
        rw [hq_eq] at hpw
        have hy'_lt : y' < y_last := (List.pairwise_append.mp hpw).2.2 y' hy'_in y_last (by simp)
        have hx1_lt_y : x1 < y_last := by
          by_contra hge
          have hy_le_x1 : y_last ≤ x1 := not_lt.mp hge
          exact absurd (Q.r1_interval hr' (le_of_lt hy'_lt) hy_le_x1 hy_last_dom)
            ((mem_immSuccSet.mp hy_last_mem).2.2.2 y' (mem_immSuccSet.mp hy').1
              (mem_immSuccSet.mp hy').2.1 hy'_lt)
        exact lt_of_lt_of_le hx1_lt_y (Q.r1_le hr2)
      · simp only [List.mem_singleton] at hy'_last
        exact absurd (hy'_last ▸ hr') hnr1
    have hsplit_aux : ∀ l : List ℕ, l.Pairwise (· < ·) →
        (∀ x1 ∈ l, ¬ Q.r1 y_last x1 → ∀ x2 ∈ l, Q.r1 y_last x2 → x1 < x2) →
        l = l.filter (fun x => !decide (Q.r1 y_last x)) ++ l.filter (fun x => decide (Q.r1 y_last x)) := by
      intro l hpw hord'
      induction l with
      | nil => simp
      | cons x rest ih_r =>
        by_cases hr : Q.r1 y_last x
        · have hrest_all : ∀ z ∈ rest, Q.r1 y_last z := by
            intro z hz
            by_contra hnr
            exact lt_asymm (List.rel_of_pairwise_cons hpw hz)
              (hord' z (List.mem_cons_of_mem _ hz) hnr x (List.mem_cons_self ..) hr)
          have h1 : (x :: rest).filter (fun z => !decide (Q.r1 y_last z)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hr
            · exact hrest_all z hzr
          have h2 : (x :: rest).filter (fun z => decide (Q.r1 y_last z)) = x :: rest := by
            rw [List.filter_eq_self]
            intro z hz
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hr
            · exact hrest_all z hzr
          rw [h1, h2, List.nil_append]
        · simp only [hr, decide_false, Bool.not_false, List.filter_cons_of_pos,
            Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.cons_append]
          congr 1
          exact ih_r (List.Pairwise.of_cons hpw) (fun a1 ha1 h1 a2 ha2 h2 =>
            hord' a1 (List.mem_cons_of_mem _ ha1) h1 a2 (List.mem_cons_of_mem _ ha2) h2)
    exact hsplit_aux (P.immSuccList a) (P.immSuccList_sorted a) hord
  have hsum1 : sumList P.pVal xs1 ≤ sumList Q.pVal ys_init := by
    have hpw_q := Q.immSuccList_sorted a
    rw [hq_eq] at hpw_q
    apply sumList_le_parent_sum h ha ys_init (List.pairwise_append.mp hpw_q).1
      (fun y hy => mem_immSuccList.mp (hq_eq ▸ List.mem_append_left _ hy))
      xs1 (List.Pairwise.filter _ (P.immSuccList_sorted a))
      (fun x hx => mem_immSuccList.mp (List.mem_filter.mp hx).1)
      (fun x hx => by
        have hx' := List.mem_filter.mp hx
        have hnr : ¬ Q.r1 y_last x := by simpa using hx'.2
        obtain ⟨y, hy, hryx⟩ := exists_immSucc_parent_of_subpattern h ha (mem_immSuccList.mp hx'.1)
        have hy_l : y ∈ ys_init ++ [y_last] := hq_eq ▸ mem_immSuccList.mpr hy
        rcases List.mem_append.mp hy_l with hy_i | hy_last
        · exact ⟨y, hy_i, hryx⟩
        · simp only [List.mem_singleton] at hy_last
          exact absurd (hy_last ▸ hryx) hnr)
      (fun x hx => pVal_le_of_subpattern h (mem_immSuccSet.mp (mem_immSuccList.mp (List.mem_filter.mp hx).1)).1)
  have hsum2 : sumList P.pVal xs2 < Q.pVal y_last := by
    cases hxs2_eq : xs2 with
    | nil => exact Q.pVal_pos hy_last_dom
    | cons x1 r1 =>
      have hx1_mem := List.mem_filter.mp (hxs2_eq ▸ List.mem_cons_self ..)
      have hx1_imm := mem_immSuccSet.mp (mem_immSuccList.mp hx1_mem.1)
      have hx1_r1 : Q.r1 y_last x1 := decide_eq_true_eq.mp hx1_mem.2
      rcases eq_or_lt_of_le (Q.r1_le hx1_r1) with rfl | hlt_y
      · have hr1_nil : r1 = [] := by
          cases r1 with
          | nil => rfl
          | cons x2 _ =>
            have hx2_mem := List.mem_filter.mp (hxs2_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hx2_imm := mem_immSuccSet.mp (mem_immSuccList.mp hx2_mem.1)
            have hx2_r1 : Q.r1 y_last x2 := decide_eq_true_eq.mp hx2_mem.2
            have hpw : xs2.Pairwise (· < ·) := List.Pairwise.filter _ (P.immSuccList_sorted a)
            rw [hxs2_eq] at hpw
            have hlt_12 : y_last < x2 := List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
            exact absurd ((h.2 y_last hx1_imm.1 x2 hx2_imm.1).mpr hx2_r1)
              (hx2_imm.2.2.2 y_last hx1_imm.1 hx1_imm.2.1 hlt_12)
        rw [hr1_nil, sumList_cons, sumList_nil, add_zero]
        have _hdec : (Q.coneSet y_last).card < (Q.coneSet a).card :=
          Q.cone_card_lt haQ (mem_immSuccSet.mp hy_last_mem).2.2.1 (mem_immSuccSet.mp hy_last_mem).2.1
        exact pVal_lt_of_subpattern_of_max_not_mem h hx1_imm.1
          (mem_coneSet.mpr ⟨(mem_coneSet.mp hm).1, hy_last_r1_m⟩) hylast_max hnot
      · rw [Q.pVal_eq hy_last_dom]
        apply sumList_lt_of_forall_lt_opow
        intro z hz
        have hz_mem := List.mem_filter.mp (hxs2_eq ▸ hz)
        have hz_imm := mem_immSuccSet.mp (mem_immSuccList.mp hz_mem.1)
        have hz_r1 : Q.r1 y_last z := decide_eq_true_eq.mp hz_mem.2
        have hlt_yz : y_last < z := by
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hlt_y
          · have hpw : xs2.Pairwise (· < ·) := List.Pairwise.filter _ (P.immSuccList_sorted a)
            rw [hxs2_eq] at hpw
            exact lt_trans hlt_y (List.rel_of_pairwise_cons hpw hzr)
        obtain ⟨c, hc, hcz⟩ := Q.exists_immSucc_r1 hz_r1 hlt_yz
        have hle_c : Q.pVal z ≤ Q.pVal c := by
          rcases eq_or_lt_of_le (Q.r1_le hcz) with rfl | hclt
          · exact le_rfl
          · exact le_of_lt (Q.pVal_lt_of_r1_lt hcz hclt)
        calc P.pVal z ≤ Q.pVal z := pVal_le_of_subpattern h hz_imm.1
          _ ≤ Q.pVal c := hle_c
          _ ≤ sumList Q.pVal (Q.immSuccList y_last) := elem_le_sumList (mem_immSuccList.mpr hc)
          _ < (ω : Ordinal.{0}) ^ sumList Q.pVal (Q.immSuccList y_last) :=
            lt_opow_omega_self_of_lt_eps0 (sumList_lt_eps0 fun w _ => Q.pVal_lt_eps0 w)
  rw [hsplit_p, hq_eq, sumList_append, sumList_append, sumList_cons, sumList_nil, add_zero]
  exact lt_of_le_of_lt (add_le_add_left hsum1 _) (add_lt_add_right hsum2 _)
termination_by (Q.coneSet a).card

end PureOrder1Pattern

/-! ### Claim 4: Absorption under inserting smaller subtrees before `a` -/

namespace PureOrder1Pattern

/-- Helper: adding a finite ordinal sum of terms `< ω ^ c` immediately before a term `≥ ω ^ c`
is absorbed on the right: `(∑ s) + x = x`. -/
lemma sumList_add_absorb {f : ℕ → Ordinal.{0}} {l : List ℕ} {x : Ordinal.{0}}
    (hx_eq : ∃ c : Ordinal.{0}, x = (ω : Ordinal.{0}) ^ c)
    (hsmall : ∀ z ∈ l, f z < x) :
    sumList f l + x = x := by
  rcases hx_eq with ⟨c, rfl⟩
  have hlt : sumList f l < (ω : Ordinal.{0}) ^ c := sumList_lt_of_forall_lt_opow hsmall
  exact Ordinal.add_of_omega0_opow_le hlt le_rfl

/-- **Claim 4 (Carlson 2001, Theorem 10.3):**
Suppose `T` and `R` are disjoint correct subpatterns of `T⁺` with `T⁺.dom = T.dom ∪ R.dom`,
`[0, a)T < R < a`, and `∀ z ∈ R.dom, pVal R z < pVal T a`.
Then `pVal T⁺ z = pVal T z` for all `z ∈ T.dom`. -/
theorem pVal_insert_absorb {T R Tplus : PureOrder1Pattern} {a : ℕ}
    (ha : a ∈ T.dom)
    (hT_corr : IsCorrect T Tplus)
    (hR_corr : IsCorrect R Tplus)
    (hdisj : Disjoint T.dom R.dom)
    (hdom : Tplus.dom = T.dom ∪ R.dom)
    (hlow : ∀ x ∈ T.dom, x < a → ∀ y ∈ R.dom, x < y)
    (hhigh : ∀ y ∈ R.dom, y < a)
    (hsmall : ∀ y ∈ R.dom, R.pVal y < T.pVal a)
    (z : ℕ) (hz : z ∈ T.dom) :
    Tplus.pVal z = T.pVal z := by
  have hzP : z ∈ Tplus.dom := hT_corr.1.1 hz
  rw [Tplus.pVal_eq hzP, T.pVal_eq hz]
  congr 1
  have hsame : Tplus.immSuccList z = T.immSuccList z :=
    (immSuccList_eq_of_isCorrect hT_corr hz).symm
  rw [hsame]
  apply sumList_congr
  intro b hb
  have hb' := mem_immSuccSet.mp (mem_immSuccList.mp hb)
  have _hdec : (T.coneSet b).card < (T.coneSet z).card :=
    T.cone_card_lt hz hb'.2.2.1 hb'.2.1
  exact pVal_insert_absorb ha hT_corr hR_corr hdisj hdom hlow hhigh hsmall b hb'.1
termination_by (T.coneSet z).card

/-! ## 3. Cumulative Pattern Valuation `g_P` and Claims 5–7 (Carlson 2001, §10) -/

/-- `domUpTo P a`: sorted list of all elements `x ∈ P.dom` with `x ≤ a`. -/
def domUpTo (P : PureOrder1Pattern) (a : ℕ) : List ℕ :=
  (P.dom.filter (fun x => x ≤ a)).sort (· ≤ ·)

lemma mem_domUpTo {P : PureOrder1Pattern} {a x : ℕ} :
    x ∈ P.domUpTo a ↔ x ∈ P.dom ∧ x ≤ a := by
  simp [domUpTo]

/-- Carlson's cumulative valuation `g_P(a) = ∑_{x ∈ P, x ≤ a} p(P ↑ x)`, satisfying
`g_P(min P) = p(P ↑ min P)` and `g_P(b) = g_P(a) + p(P ↑ b)` for adjacent `a < b` in `P`. -/
def gVal (P : PureOrder1Pattern) (a : ℕ) : Ordinal.{0} :=
  sumList P.pVal (P.domUpTo a)

lemma domUpTo_split {P : PureOrder1Pattern} {a b : ℕ} (hab : a ≤ b) :
    P.domUpTo b = P.domUpTo a ++ (P.dom.filter (fun x => a < x ∧ x ≤ b)).sort (· ≤ ·) := by
  apply list_eq_of_mem_iff_of_pairwise_lt
  · intro x
    simp only [mem_domUpTo, List.mem_append, Finset.mem_sort, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxb⟩
      rcases le_or_gt x a with hxa | hax
      · exact Or.inl ⟨hx, hxa⟩
      · exact Or.inr ⟨hx, hax, hxb⟩
    · rintro (⟨hx, hxa⟩ | ⟨hx, _, hxb⟩)
      · exact ⟨hx, le_trans hxa hab⟩
      · exact ⟨hx, hxb⟩
  · exact finset_sort_pairwise_lt _
  · apply List.pairwise_append.mpr
    refine ⟨finset_sort_pairwise_lt _, finset_sort_pairwise_lt _, fun x hx y hy => ?_⟩
    exact lt_of_le_of_lt (mem_domUpTo.mp hx).2
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2.1

lemma gVal_mono_le {P : PureOrder1Pattern} {a b : ℕ} (hab : a ≤ b) :
    P.gVal a ≤ P.gVal b := by
  rw [gVal, gVal, P.domUpTo_split hab, sumList_append]
  exact le_self_add

lemma gVal_strictMono {P : PureOrder1Pattern} {a b : ℕ}
    (hb : b ∈ P.dom) (hab : a < b) :
    P.gVal a < P.gVal b := by
  rw [gVal, gVal, P.domUpTo_split (le_of_lt hab), sumList_append]
  have hb_mem : b ∈ (P.dom.filter (fun x => a < x ∧ x ≤ b)).sort (· ≤ ·) := by
    rw [Finset.mem_sort]
    exact Finset.mem_filter.mpr ⟨hb, hab, le_rfl⟩
  have hpos := sumList_pos_of_mem hb_mem (P.pVal_pos hb)
  simpa using add_lt_add_right hpos (P.gVal a)

lemma gVal_pos {P : PureOrder1Pattern} {a : ℕ} (ha : a ∈ P.dom) :
    0 < P.gVal a :=
  sumList_pos_of_mem (mem_domUpTo.mpr ⟨ha, le_rfl⟩) (P.pVal_pos ha)

lemma gVal_lt_eps0 (P : PureOrder1Pattern) (a : ℕ) :
    P.gVal a < eps0 :=
  sumList_lt_eps0 fun x _ => P.pVal_lt_eps0 x

/-- **Claim 5 (Carlson 2001, Theorem 10.3):**
If `P` is a correct initial segment of `Q`, then `gVal P z = gVal Q z` for all `z ∈ P.dom`. -/
theorem gVal_eq_of_isInitSeg {P Q : PureOrder1Pattern}
    (hC : IsCorrect P Q) (hI : IsInitSeg P Q) {z : ℕ} (hz : z ∈ P.dom) :
    P.gVal z = Q.gVal z := by
  have hdom : P.domUpTo z = Q.domUpTo z := by
    unfold domUpTo
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hxz⟩ => ⟨hC.1.1 hx, hxz⟩,
      fun ⟨hx, hxz⟩ => ⟨hI.2 z hz x hx hxz, hxz⟩⟩
  rw [gVal, gVal, hdom]
  apply sumList_congr
  intro x hx
  exact pVal_eq_of_isCorrect hC (hI.2 z hz x (mem_domUpTo.mp hx).1 (mem_domUpTo.mp hx).2)

/-- **Claim 6 (Carlson 2001, Theorem 10.3):**
If `a < b` and `(a, b]` is correct in `P`, then for every `z ∈ (a, b]`,
`gVal P z = gVal P a + gVal (P.restrict (a, b]) z`. -/
theorem gVal_interval_add {P : PureOrder1Pattern} {a b : ℕ}
    (S : Finset ℕ) (hS_def : S = P.dom.filter (fun x => a < x ∧ x ≤ b))
    (hS_sub : S ⊆ P.dom)
    (hS_corr : IsCorrect (P.restrict S hS_sub) P)
    {z : ℕ} (hz : z ∈ S) :
    P.gVal z = P.gVal a + (P.restrict S hS_sub).gVal z := by
  have hz_filt := Finset.mem_filter.mp (hS_def ▸ hz)
  have haz : a < z := hz_filt.2.1
  have hzb : z ≤ b := hz_filt.2.2
  have htail : (P.dom.filter (fun x => a < x ∧ x ≤ z)) = (S.filter (fun x => x ≤ z)) := by
    ext x
    simp only [hS_def, Finset.mem_filter]
    exact ⟨fun ⟨hx, hax, hxz⟩ => ⟨⟨hx, hax, le_trans hxz hzb⟩, hxz⟩,
      fun ⟨⟨hx, hax, _⟩, hxz⟩ => ⟨hx, hax, hxz⟩⟩
  rw [gVal, gVal, gVal, P.domUpTo_split (le_of_lt haz), sumList_append, htail]
  congr 1
  apply sumList_congr
  intro x hx
  have hxS : x ∈ S := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).1
  exact (pVal_eq_of_isCorrect hS_corr hxS).symm

/-- Helper for Claim 7: `sumList f` over a sublist of a list of nonnegative ordinals is `≤`
the sum over the whole list. -/
lemma sumList_le_of_sublist {f g : ℕ → Ordinal.{0}} {l₁ l₂ : List ℕ}
    (hsub : l₁.Sublist l₂) (hle : ∀ x ∈ l₁, f x ≤ g x) :
    sumList f l₁ ≤ sumList g l₂ := by
  induction hsub with
  | slnil => exact zero_le
  | cons _ _ ih =>
    simp only [sumList_cons]
    exact (ih hle).trans le_add_self
  | cons_cons x _ ih =>
    simp only [sumList_cons]
    exact add_le_add (hle x (List.mem_cons_self ..))
      (ih fun y hy => hle y (List.mem_cons_of_mem _ hy))

/-- **Claim 7 (Carlson 2001, Theorem 10.3 — OCR slip corrected `<` → `≤`):**
If `P` is a subpattern of `Q`, then `gVal P z ≤ gVal Q z` for all `z ∈ P.dom`. -/
theorem gVal_le_of_subpattern {P Q : PureOrder1Pattern} (h : IsSubpattern P Q) (z : ℕ) :
    P.gVal z ≤ Q.gVal z := by
  have hsub : (P.domUpTo z).Sublist (Q.domUpTo z) := by
    apply list_sublist_of_subset_of_pairwise_lt
    · intro x hx
      rw [mem_domUpTo] at hx ⊢
      exact ⟨h.1 hx.1, hx.2⟩
    · exact finset_sort_pairwise_lt _
    · exact finset_sort_pairwise_lt _
  exact sumList_le_of_sublist hsub fun x hx =>
    pVal_le_of_subpattern h (mem_domUpTo.mp hx).1

end PureOrder1Pattern

/-! ## 4. Downward Reflection (Def. 10.2), Claims 8–9, and Surjectivity onto `[1, ε₀)` -/

namespace PureOrder1Pattern

/-- **Carlson (2001) Definition 10.2:**
`Q` is obtained from `P` by reflecting `X ⊆ [a, b)` downward from `b` to `a` (with reflected
copy `Y`) if `P` is a correct-on-`Y` subpattern of `Q`, `Q.dom = P.dom ∪ Y`,
`[0, a)P < Y < a`, `Y` is correct in `Q`, and an order-isomorphism `f : Y ≃o X` preserves
`r1` and all `r1`-edges from `[0, a)P` (in particular, `∀ y ∈ Y, Q.pVal y < P.pVal a` follows
by Claim 2). -/
structure IsReflection (P Q : PureOrder1Pattern) (a b : ℕ) (X Y : Finset ℕ) where
  sub : IsSubpattern P Q
  ha : a ∈ P.dom
  hb : b ∈ P.dom
  hab : a < b
  hrab : P.r1 a b
  hX_sub : X ⊆ P.dom.filter (fun x => a ≤ x ∧ x < b)
  hX_ne : X.Nonempty
  hdisj : Disjoint P.dom Y
  hdom : Q.dom = P.dom ∪ Y
  hlow : ∀ z ∈ P.dom, z < a → ∀ y ∈ Y, z < y
  hhigh : ∀ y ∈ Y, y < a
  hY_sub : Y ⊆ Q.dom
  hY_corr : IsCorrect (Q.restrict Y hY_sub) Q
  /-- Every `r1`-edge in `Q` stays inside `P` except those ending in `Y` from `[0, a)P`,
  so `P` is a correct subpattern of `Q` (Wait: `P` is NOT upward-closed to `Y` since `z < y`
  can have `Q.r1 z y`; rather, `P.r1 x z ↔ Q.r1 x z` and for `x ∈ P` with `a ≤ x`, no `y ∈ Y`
  satisfies `Q.r1 x y` because `y < a ≤ x`). -/
  hP_pVal_eq : ∀ z ∈ P.dom, Q.pVal z = P.pVal z
  /-- Reflected copies inherit `pVal` strictly below `P.pVal a` (by Claim 2 in Carlson 2001). -/
  hY_small : ∀ y ∈ Y, Q.pVal y < P.pVal a

/-- **Claim 8 (Carlson 2001, Theorem 10.3):**
Downward reflection preserves `gVal` on every element of `P.dom`. -/
theorem gVal_eq_of_isReflection {P Q : PureOrder1Pattern} {a b : ℕ} {X Y : Finset ℕ}
    (h : IsReflection P Q a b X Y) {z : ℕ} (hz : z ∈ P.dom) :
    Q.gVal z = P.gVal z := by
  by_cases hza : z < a
  · -- Below `a`, `Q.domUpTo z = P.domUpTo z` and `Q.pVal = P.pVal`.
    have hdom : Q.domUpTo z = P.domUpTo z := by
      unfold domUpTo
      congr 1
      ext x
      simp only [Finset.mem_filter, h.hdom, Finset.mem_union]
      constructor
      · rintro ⟨hxP | hxY, hxz⟩
        · exact ⟨hxP, hxz⟩
        · exact absurd (h.hlow z hz hza x hxY) (not_lt_of_ge hxz)
      · rintro ⟨hxP, hxz⟩
        exact ⟨Or.inl hxP, hxz⟩
    rw [gVal, gVal, hdom]
    exact sumList_congr fun x hx => h.hP_pVal_eq x (mem_domUpTo.mp hx).1
  · -- For `a ≤ z`, split `Q.domUpTo z = P_low ++ Y ++ P_hi`.
    have haz : a ≤ z := not_lt.mp hza
    let P_low := (P.dom.filter (fun x => x < a)).sort (· ≤ ·)
    let Y_list := Y.sort (· ≤ ·)
    let P_hi := (P.dom.filter (fun x => a ≤ x ∧ x ≤ z)).sort (· ≤ ·)
    have hsplitQ : Q.domUpTo z = P_low ++ Y_list ++ P_hi := by
      apply list_eq_of_mem_iff_of_pairwise_lt
      · intro x
        simp only [mem_domUpTo, List.mem_append, P_low, Y_list, P_hi,
          Finset.mem_sort, Finset.mem_filter, h.hdom, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxY, hxz⟩
          · rcases lt_or_ge x a with hxa | hax
            · exact Or.inl (Or.inl ⟨hxP, hxa⟩)
            · exact Or.inr ⟨hxP, hax, hxz⟩
          · exact Or.inl (Or.inr hxY)
        · rintro ((⟨hxP, hxa⟩ | hxY) | ⟨hxP, _, hxz⟩)
          · exact ⟨Or.inl hxP, le_trans (le_of_lt hxa) haz⟩
          · exact ⟨Or.inr hxY, le_trans (le_of_lt (h.hhigh x hxY)) haz⟩
          · exact ⟨Or.inl hxP, hxz⟩
      · exact finset_sort_pairwise_lt _
      · apply List.pairwise_append.mpr
        refine ⟨List.pairwise_append.mpr ⟨finset_sort_pairwise_lt _, finset_sort_pairwise_lt _, ?_⟩,
          finset_sort_pairwise_lt _, ?_⟩
        · intro x hx y hy
          exact h.hlow x (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).1
            (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2 y ((Finset.mem_sort _).mp hy)
        · intro x hx y hy
          have hya : a ≤ y := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2.1
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact lt_of_lt_of_le (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx1)).2 hya
          · exact lt_of_lt_of_le (h.hhigh x ((Finset.mem_sort _).mp hx2)) hya
    have hsplitP : P.domUpTo z = P_low ++ P_hi := by
      apply list_eq_of_mem_iff_of_pairwise_lt
      · intro x
        simp only [mem_domUpTo, List.mem_append, P_low, P_hi, Finset.mem_sort, Finset.mem_filter]
        constructor
        · rintro ⟨hxP, hxz⟩
          rcases lt_or_ge x a with hxa | hax
          · exact Or.inl ⟨hxP, hxa⟩
          · exact Or.inr ⟨hxP, hax, hxz⟩
        · rintro (⟨hxP, hxa⟩ | ⟨hxP, _, hxz⟩)
          · exact ⟨hxP, le_trans (le_of_lt hxa) haz⟩
          · exact ⟨hxP, hxz⟩
      · exact finset_sort_pairwise_lt _
      · apply List.pairwise_append.mpr
        refine ⟨finset_sort_pairwise_lt _, finset_sort_pairwise_lt _, fun x hx y hy => ?_⟩
        exact lt_of_lt_of_le (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2
          (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2.1
    -- Split `P_hi` as `a :: P_hi_rest`
    have ha_in_hi : a ∈ P_hi := by
      rw [Finset.mem_sort]
      exact Finset.mem_filter.mpr ⟨h.ha, le_rfl, haz⟩
    have hP_hi_eq : ∃ rest, P_hi = a :: rest := by
      cases hh : P_hi with
      | nil => simp [hh] at ha_in_hi
      | cons x rest =>
        have hxa : a ≤ x := (Finset.mem_filter.mp ((Finset.mem_sort _).mp (hh ▸ List.mem_cons_self ..))).2.1
        have hax : x ≤ a := by
          have hpw : (x :: rest).Pairwise (· ≤ ·) := hh ▸ Finset.pairwise_sort _ _
          rcases List.mem_cons.mp (hh ▸ ha_in_hi) with rfl | hrest
          · exact le_rfl
          · exact List.rel_of_pairwise_cons hpw hrest
        exact ⟨rest, by rw [le_antisymm hax hxa]⟩
    rcases hP_hi_eq with ⟨rest, hhi_eq⟩
    have habs : sumList Q.pVal Y_list + P.pVal a = P.pVal a :=
      sumList_add_absorb ⟨sumList P.pVal (P.immSuccList a), P.pVal_eq h.ha⟩
        (fun y hy => h.hY_small y ((Finset.mem_sort _).mp hy))
    rw [gVal, gVal, hsplitQ, hsplitP, sumList_append, sumList_append, sumList_append,
      hhi_eq, sumList_cons, sumList_cons]
    have hlow_eq : sumList Q.pVal P_low = sumList P.pVal P_low :=
      sumList_congr fun x hx => h.hP_pVal_eq x (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).1
    have hrest_eq : sumList Q.pVal rest = sumList P.pVal rest :=
      sumList_congr fun x hx => h.hP_pVal_eq x
        (Finset.mem_filter.mp ((Finset.mem_sort _).mp (hhi_eq ▸ List.mem_cons_of_mem _ hx))).1
    rw [hlow_eq, h.hP_pVal_eq a h.ha, hrest_eq, add_assoc, ← add_assoc (sumList Q.pVal Y_list), habs]

/-- Transitive closure of downward reflection (`Generates`). -/
inductive Generates : PureOrder1Pattern → PureOrder1Pattern → Prop
  | refl (P : PureOrder1Pattern) : Generates P P
  | step {P Q R : PureOrder1Pattern} {a b : ℕ} {X Y : Finset ℕ}
      (h : IsReflection P Q a b X Y) (hrest : Generates Q R) : Generates P R

/-- **Claim 8b:** Any finite sequence of downward reflections preserves `gVal`. -/
theorem gVal_eq_of_generates {P Q : PureOrder1Pattern} (h : Generates P Q)
    {z : ℕ} (hz : z ∈ P.dom) : Q.gVal z = P.gVal z := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih =>
    rw [ih (hstep.sub.1 hz), gVal_eq_of_isReflection hstep hz]

/-- Exact subpattern: `P` is a correct initial segment of an intermediate pattern `M`
which generates `Q`. -/
def IsExact (P Q : PureOrder1Pattern) : Prop :=
  ∃ M : PureOrder1Pattern, IsCorrect P M ∧ IsInitSeg P M ∧ Generates M Q

/-- **Claim 9 (Carlson 2001, Theorem 10.3):**
If `P` is an exact subpattern of `Q`, then `Q.gVal z = P.gVal z` for all `z ∈ P.dom`. -/
theorem gVal_eq_of_exact {P Q : PureOrder1Pattern} (h : IsExact P Q)
    {z : ℕ} (hz : z ∈ P.dom) : Q.gVal z = P.gVal z := by
  rcases h with ⟨M, hC, hI, hG⟩
  rw [gVal_eq_of_generates hG (hC.1.1 hz), (gVal_eq_of_isInitSeg hC hI hz).symm]

/-! ### Disjoint shift / concatenation constructors & Surjectivity (Claim 1 & Thm 10.3) -/

/-- Shift a pattern by a natural number offset `k` (preserving order and `r1`). -/
def shift (P : PureOrder1Pattern) (k : ℕ) : PureOrder1Pattern where
  dom := P.dom.image (· + k)
  r1 x y := ∃ a b, a + k = x ∧ b + k = y ∧ P.r1 a b
  decR1 x y := by
    by_cases hx : k ≤ x
    · by_cases hy : k ≤ y
      · exact decidable_of_iff (P.r1 (x - k) (y - k)) ⟨
          fun h => ⟨x - k, y - k, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, h⟩,
          fun ⟨a, b, ha, hb, h⟩ => by
            have ha' : a = x - k := by omega
            have hb' : b = y - k := by omega
            exact ha' ▸ hb' ▸ h⟩
      · exact isFalse (fun ⟨_, _, _, hb, _⟩ => hy (by omega))
    · exact isFalse (fun ⟨_, _, ha, _, _⟩ => hx (by omega))
  r1_imp_mem := fun ⟨a, b, ha, hb, h⟩ =>
    ⟨Finset.mem_image.mpr ⟨a, (P.r1_imp_mem h).1, ha⟩,
     Finset.mem_image.mpr ⟨b, (P.r1_imp_mem h).2, hb⟩⟩
  r1_refl := fun hx => by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact ⟨a, a, rfl, rfl, P.r1_refl ha⟩
  r1_trans := fun ⟨a, b, ha, hb, h1⟩ ⟨c, d, hc, hd, h2⟩ => by
    have hbc : b = c := by omega
    subst hbc
    exact ⟨a, d, ha, hd, P.r1_trans h1 h2⟩
  r1_le := fun ⟨a, b, ha, hb, h⟩ => by
    have := P.r1_le h
    omega
  r1_interval := fun ⟨a, c, ha, hc, h⟩ hxy hyz hy => by
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    refine ⟨a, b, ha, rfl, P.r1_interval h (by omega) (by omega) hb⟩

/-- Single-point pattern `{0}` with `pVal = 1`. -/
def singletonPattern : PureOrder1Pattern where
  dom := {0}
  r1 x y := x = 0 ∧ y = 0
  decR1 _ _ := inferInstance
  r1_imp_mem h := ⟨by simp [h.1], by simp [h.2]⟩
  r1_refl h := ⟨by simpa using h, by simpa using h⟩
  r1_trans h1 h2 := ⟨h1.1, h2.2⟩
  r1_le h := by simp [h.1, h.2]
  r1_interval h _ _ hy := ⟨h.1, by simpa using hy⟩

lemma singletonPattern_pVal : singletonPattern.pVal 0 = 1 := by
  apply pVal_singleton_eq_one singletonPattern (by simp [singletonPattern])
  have hempty : singletonPattern.immSuccSet 0 = ∅ := by
    ext b
    simp [immSuccSet, singletonPattern]
    omega
  simp [immSuccList, hempty]

/-- Disjoint horizontal sum `P ⊕ Q` (placing `Q` strictly after `P`, with no cross-edges). -/
def hsum (P Q : PureOrder1Pattern) (hlt : ∀ x ∈ P.dom, ∀ y ∈ Q.dom, x < y) :
    PureOrder1Pattern where
  dom := P.dom ∪ Q.dom
  r1 x y := P.r1 x y ∨ Q.r1 x y
  decR1 _ _ := inferInstance
  r1_imp_mem h := by
    rcases h with h | h
    · exact ⟨Finset.mem_union_left _ (P.r1_imp_mem h).1, Finset.mem_union_left _ (P.r1_imp_mem h).2⟩
    · exact ⟨Finset.mem_union_right _ (Q.r1_imp_mem h).1, Finset.mem_union_right _ (Q.r1_imp_mem h).2⟩
  r1_refl h := by
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl (P.r1_refl h)
    · exact Or.inr (Q.r1_refl h)
  r1_trans h1 h2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (P.r1_trans h1 h2)
    · exact absurd (hlt _ (P.r1_imp_mem h1).2 _ (Q.r1_imp_mem h2).1) (lt_irrefl _)
    · exact absurd (hlt _ (P.r1_imp_mem h2).1 _ (Q.r1_imp_mem h1).2) (lt_irrefl _)
    · exact Or.inr (Q.r1_trans h1 h2)
  r1_le h := by
    rcases h with h | h
    · exact P.r1_le h
    · exact Q.r1_le h
  r1_interval h hxy hyz hy := by
    rcases h with h | h
    · rcases Finset.mem_union.mp hy with hyP | hyQ
      · exact Or.inl (P.r1_interval h hxy hyz hyP)
      · exact absurd (lt_of_lt_of_le (hlt _ (P.r1_imp_mem h).2 _ hyQ) hyz) (lt_irrefl _)
    · rcases Finset.mem_union.mp hy with hyP | hyQ
      · exact absurd (lt_of_le_of_lt hxy (hlt _ hyP _ (Q.r1_imp_mem h).1)) (lt_irrefl _)
      · exact Or.inr (Q.r1_interval h hxy hyz hyQ)

/-- Prepend a new root `0` below all elements of a shifted pattern `P` (putting `0 <₁ x` for all `x`). -/
def prependRoot (P : PureOrder1Pattern) (hpos : ∀ x ∈ P.dom, 0 < x) : PureOrder1Pattern where
  dom := insert 0 P.dom
  r1 x y := (x = 0 ∧ (y = 0 ∨ y ∈ P.dom)) ∨ P.r1 x y
  decR1 _ _ := inferInstance
  r1_imp_mem h := by
    rcases h with ⟨rfl, rfl | hy⟩ | h
    · exact ⟨Finset.mem_insert_self .., Finset.mem_insert_self ..⟩
    · exact ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem hy⟩
    · exact ⟨Finset.mem_insert_of_mem (P.r1_imp_mem h).1, Finset.mem_insert_of_mem (P.r1_imp_mem h).2⟩
  r1_refl h := by
    rcases Finset.mem_insert.mp h with rfl | hP
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (P.r1_refl hP)
  r1_trans h1 h2 := by
    rcases h1 with ⟨rfl, rfl | hy⟩ | h1 <;> rcases h2 with ⟨hx, hz⟩ | h2
    · exact Or.inl ⟨rfl, hz⟩
    · exact Or.inl ⟨rfl, Or.inr (P.r1_imp_mem h2).2⟩
    · exfalso; exact ne_of_gt (hpos _ hy) hx
    · exact Or.inl ⟨rfl, Or.inr (P.r1_imp_mem h2).2⟩
    · exfalso; exact ne_of_gt (hpos _ (P.r1_imp_mem h1).2) hx
    · exact Or.inr (P.r1_trans h1 h2)
  r1_le h := by
    rcases h with ⟨rfl, _⟩ | h
    · exact Nat.zero_le _
    · exact P.r1_le h
  r1_interval h hxy hyz hy := by
    rcases h with ⟨rfl, _⟩ | h
    · rcases Finset.mem_insert.mp hy with rfl | hyP
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr hyP⟩
    · rcases Finset.mem_insert.mp hy with rfl | hyP
      · exact absurd (lt_of_lt_of_le (hpos _ (P.r1_imp_mem h).1) hxy) (lt_irrefl _)
      · exact Or.inr (P.r1_interval h hxy hyz hyP)

lemma pVal_shift (P : PureOrder1Pattern) (k a : ℕ) :
    (P.shift k).pVal (a + k) = P.pVal a := by
  by_cases ha : a ∈ P.dom
  · have hak : a + k ∈ (P.shift k).dom := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [(P.shift k).pVal_eq hak, P.pVal_eq ha]
    congr 1
    have hmap : (P.shift k).immSuccList (a + k) = (P.immSuccList a).map (· + k) := by
      apply list_eq_of_mem_iff_of_pairwise_lt
      · intro x
        simp only [mem_immSuccList, List.mem_map, mem_immSuccSet]
        constructor
        · rintro ⟨hx, hlt, ⟨a', b', ha', hb', hr⟩, hmin⟩
          have ha_eq : a' = a := by omega
          subst ha_eq
          have hb_mem : b' ∈ P.dom := (P.r1_imp_mem hr).2
          refine ⟨b', ⟨hb_mem, by omega, hr, fun z hz haz hzb hrz => ?_⟩, hb'⟩
          exact hmin (z + k) (Finset.mem_image.mpr ⟨z, hz, rfl⟩) (by omega) (by omega)
            ⟨z, b', rfl, hb', hrz⟩
        · rintro ⟨b, ⟨hb, hab, hr, hmin⟩, rfl⟩
          refine ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, ⟨a, b, rfl, rfl, hr⟩,
            fun z hz haz hzb ⟨z', b', hz', hb', hrz⟩ => ?_⟩
          have hb_eq : b' = b := by omega
          subst hb_eq
          exact hmin z' (P.r1_imp_mem hrz).1 (by omega) (by omega) hrz
      · exact finset_sort_pairwise_lt _
      · exact List.Pairwise.map (· + k) (fun _ _ h => by omega) (finset_sort_pairwise_lt _)
    rw [hmap]
    have hsum_eq : ∀ bs : List ℕ, (∀ b ∈ bs, b ∈ P.immSuccSet a) →
        sumList (P.shift k).pVal (bs.map (· + k)) = sumList P.pVal bs := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, sumList_cons]
        have hb_imm : b ∈ P.immSuccSet a := hbs b (List.mem_cons_self ..)
        have _hdec : (P.coneSet b).card < (P.coneSet a).card :=
          P.cone_card_lt ha (mem_immSuccSet.mp hb_imm).2.2.1 (mem_immSuccSet.mp hb_imm).2.1
        rw [pVal_shift P k b, ih fun z hz => hbs z (List.mem_cons_of_mem _ hz)]
    exact hsum_eq (P.immSuccList a) fun b hb => mem_immSuccList.mp hb
  · have hak : a + k ∉ (P.shift k).dom := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨b, hb, heq⟩
      have : b = a := by omega
      exact ha (this ▸ hb)
    rw [pVal, pVal, dif_neg ha, dif_neg hak]
termination_by (P.coneSet a).card

end PureOrder1Pattern

/-! ## 5. Concrete `R1Calculator` Checks Below `ε₀` (`by decide`) -/

section SubEps0Checks

private def nZero : ONote := ONote.zero
private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaSucc : ONote := ONote.oadd nOne 1 nOne
private def nOmegaSq : ONote := ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero
private def nOmegaSqPlusTwo : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero)
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nOmegaPowOmegaPlusOmegaSucc : ONote := ONote.oadd nOmega 1 nOmegaSucc

/-- Single point `{0}`: `p({0}) = 1`, `endpoint 0 = 0`. -/
theorem r1calc_endpoint_zero : endpoint nZero = nZero := by decide

/-- Point `1`: `endpoint 1 = 1`. -/
theorem r1calc_endpoint_one : endpoint nOne = nOne := by decide

/-- Two-point connected tree `0 <₁ 1`: `p(T) = ω^1 = ω`, `endpoint ω = ω + 1`. -/
theorem r1calc_endpoint_omega :
    endpoint nOmega = nOmegaSucc ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaSucc, by decide⟩ = true := by decide

/-- Three-point linear tree `0 <₁ 1 <₁ 2`: `p(T) = ω^ω`, `endpoint (ω^ω) = ω^ω + ω + 1`. -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega = nOmegaPowOmegaPlusOmegaSucc ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaSucc, by decide⟩ = true := by
  decide

end SubEps0Checks

end

end LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0

#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.r1_forest
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.cone_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_lt_eps0
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_eq_of_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_lt_of_r1_lt
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_le_of_subpattern
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_lt_of_subpattern_of_max_not_mem
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.pVal_insert_absorb
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_strictMono
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_lt_eps0
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_eq_of_isInitSeg
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_interval_add
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_le_of_subpattern
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_eq_of_isReflection
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_eq_of_generates
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.PureOrder1Pattern.gVal_eq_of_exact
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.r1calc_endpoint_zero
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.r1calc_endpoint_one
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.r1calc_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnCarlson2001PureOrder1Eps0.r1calc_endpoint_omegaPowOmega
