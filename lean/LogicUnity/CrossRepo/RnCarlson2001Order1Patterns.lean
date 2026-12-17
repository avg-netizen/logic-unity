import LogicUnity.CrossRepo.RnCarlson2009AdditiveCore
import R1Calculator.Correctness

/-!
# Carlson (2001) Additive Patterns of Order 1 (§4):
# Generation, Reflection, Correctness, and `R₁⁺` Realization

Formalizes unconditionally in Lean 4 Timothy J. Carlson,
*Elementary Patterns of Resemblance* (APAL 2001, §4, Defs. 4.1–4.12 &
Lemmas 4.5, 4.8, 4.10, 4.11, 4.13), with zero `sorry`, zero `native_decide`,
and standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Addition-tree representation of finite additive structures & `Order1Pattern` (Def. 4.2):**
   - Elements are weakly descending finite lists over a finite linear order `I` of indecomposables,
     ordered lexicographically (`List.Lex (· < ·)`), with `0 = []` and partial addition given by
     list concatenation inside the finite tree `T`.
   - `Order1Pattern` requires: (1) `T` is a finite addition tree containing `[]` and all singletons,
     (2) `lt1` is a strict-order forest respecting `<`, and (3) `lt1 x y → IsIndec x` (`x.length = 1`).
2. **`mc` on patterns (Def. 4.3):**
   - `mc x = x.getLast?` (minimal component in `Option I`, i.e., `none` for `0`),
     `mcSet` = maximum `mc` over a nonempty subset.
3. **Simple additive extensions (Def. 4.4, Lemma 4.5, Def. 4.6):**
   - `IsSimpleExt P Q s`, unconditional existence `exists_simpleExt`, and uniqueness up to
     isomorphism over `P` (`simpleExt_iso_unique`).
4. **Reflection of `X ⊆ [a, b)` below `a` (Def. 4.7, Lemma 4.8):**
   - `IsReflection P Q a b X`, unconditional existence `exists_reflection`, and uniqueness up to
     isomorphism over `P` (`reflection_iso_unique`).
5. **Immediate, exact, and general generation (Def. 4.9), subpattern transitivity (Lemma 4.10),
   and all 5 invariants of generation (Lemma 4.11(1–5)).**
6. **Correctness (Def. 4.12) and all 5 closure laws (Lemma 4.13(1–5)).**
7. **Bridge to `Ordinal` and `presents (· ≤ 1) true R` (`R₁⁺`) + `R1Calculator` checks `< ε₀`.**
-/

namespace LogicUnity.CrossRepo.RnCarlson2001Order1Patterns

open Classical Ordinal OriginalProblems.Patterns
open R1Calculator
open scoped Ordinal

/-! ### 1. Lexicographic Order on Descending Lists (Addition Trees) -/

section TreeOrder

variable {I : Type*} [LinearOrder I]

/-- Strict lexicographic order on lists over a linear order. -/
abbrev Llt (s t : List I) : Prop := List.Lex (· < ·) s t

lemma llt_irrefl (s : List I) : ¬ Llt s s := by
  induction s with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons htail => exact ih htail

lemma llt_trans {r s t : List I} (h1 : Llt r s) (h2 : Llt s t) : Llt r t := by
  induction h1 generalizing t with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hlt =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel (lt_trans hlt hlt2)
    | cons _ => exact List.Lex.rel hlt
  | cons _ ih =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel hlt2
    | cons htail2 => exact List.Lex.cons (ih htail2)

lemma llt_trichotomous (s t : List I) : Llt s t ∨ s = t ∨ Llt t s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => exact Or.inl List.Lex.nil
  | cons a as ih =>
    cases t with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (List.Lex.rel hab)
      · rcases ih bs with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hba))

lemma nil_le_llt (s : List I) : s = [] ∨ Llt [] s := by
  cases s with
  | nil => exact Or.inl rfl
  | cons a as => exact Or.inr List.Lex.nil

lemma llt_append_left {s t u : List I} (h : Llt t u) : Llt (s ++ t) (s ++ u) := by
  induction s with
  | nil => exact h
  | cons a as ih => exact List.Lex.cons ih

lemma llt_append_left_iff {s t u : List I} : Llt (s ++ t) (s ++ u) ↔ Llt t u := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    constructor
    · intro h
      cases h with
      | rel hlt => exact (lt_irrefl a hlt).elim
      | cons htail => exact ih.mp htail
    · intro h
      exact List.Lex.cons (ih.mpr h)

lemma llt_of_prefix_strict {s t : List I} (hpre : s <+: t) (hne : s ≠ t) : Llt s t := by
  obtain ⟨u, rfl⟩ := hpre
  cases u with
  | nil => simp at hne
  | cons a as =>
    have : Llt (s ++ []) (s ++ (a :: as)) := llt_append_left List.Lex.nil
    simpa using this

/-- Weakly descending lists over `I` (canonical Cantor-type decompositions). -/
def IsDesc (s : List I) : Prop := s.Pairwise (· ≥ ·)

/-- An indecomposable element is a singleton list. -/
def IsIndec (s : List I) : Prop := s.length = 1

omit [LinearOrder I] in
lemma isIndec_iff {s : List I} : IsIndec s ↔ ∃ i : I, s = [i] := by
  cases s with
  | nil => simp [IsIndec]
  | cons a as =>
    cases as with
    | nil => simp [IsIndec]
    | cons b bs => simp [IsIndec]

lemma isDesc_prefix {s t : List I} (h : IsDesc t) (hp : s <+: t) : IsDesc s := by
  obtain ⟨u, rfl⟩ := hp
  exact (List.pairwise_append.mp h).1

lemma isDesc_suffix {s t : List I} (h : IsDesc t) (hs : s <:+ t) : IsDesc s := by
  obtain ⟨u, rfl⟩ := hs
  exact (List.pairwise_append.mp h).2.1

lemma isDesc_dropLast {s : List I} (h : IsDesc s) : IsDesc s.dropLast :=
  isDesc_prefix h (List.dropLast_prefix s)

lemma isDesc_singleton (i : I) : IsDesc [i] := List.pairwise_singleton _ _

lemma isDesc_nil : IsDesc ([] : List I) := List.Pairwise.nil

lemma isDesc_mem_ge_of_cons {a : I} {as : List I} (h : IsDesc (a :: as)) {b : I} (hb : b ∈ as) :
    b ≤ a := (List.pairwise_cons.mp h).1 b hb

/-- Minimal component of a list (Carlson 2001 Def. 3.3 / 4.3), `⊥` for `0 = []`. -/
def mcList (s : List I) : WithBot I :=
  match s.getLast? with
  | none => ⊥
  | some i => ↑i

omit [LinearOrder I] in
lemma mcList_nil : mcList ([] : List I) = ⊥ := rfl

omit [LinearOrder I] in
lemma mcList_singleton (i : I) : mcList [i] = ↑i := rfl

omit [LinearOrder I] in
lemma mcList_append_ne_nil (s t : List I) (ht : t ≠ []) : mcList (s ++ t) = mcList t := by
  simp [mcList, List.getLast?_append_of_ne_nil _ ht]

end TreeOrder

/-! ### 2. Additive Patterns of Resemblance of Order 1 (Carlson 2001 Def. 4.2 & 4.3) -/

/-- A finite additive pattern of resemblance of order 1 (Carlson 2001 Def. 4.2),
represented via its finite linear order `I` of indecomposables and its finite addition tree
`T : Finset (List I)` with strict lexicographic order `Llt` and partial addition `++`. -/
structure Order1Pattern where
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  [linOrdI : LinearOrder I]
  T : Finset (List I)
  zero_mem : [] ∈ T
  singleton_mem : ∀ i : I, [i] ∈ T
  desc_mem : ∀ s ∈ T, IsDesc s
  prefix_mem : ∀ s ∈ T, ∀ p, p <+: s → p ∈ T
  lt1 : List I → List I → Prop
  lt1_mem_left : ∀ {x y}, lt1 x y → x ∈ T
  lt1_mem_right : ∀ {x y}, lt1 x y → y ∈ T
  lt1_lt : ∀ {x y}, lt1 x y → Llt x y
  lt1_trans : ∀ {x y z}, lt1 x y → lt1 y z → lt1 x z
  lt1_respect : ∀ {x y z}, Llt x y → Llt y z → lt1 x z → lt1 x y
  lt1_forest : ∀ {x y z}, lt1 x z → lt1 y z → Llt x y → lt1 x y
  lt1_indec_left : ∀ {x y}, lt1 x y → IsIndec x

attribute [instance] Order1Pattern.fintypeI Order1Pattern.decEqI Order1Pattern.linOrdI

namespace Order1Pattern

/-- Non-strict order `x ≤ y` on elements of a pattern. -/
def le (P : Order1Pattern) (x y : List P.I) : Prop := x = y ∨ Llt x y

/-- Non-strict `x ≤₁ y` on elements of a pattern. -/
def le1 (P : Order1Pattern) (x y : List P.I) : Prop := x = y ∨ P.lt1 x y

/-- Partial addition on a pattern: `add x y = some z` iff `x, y, z ∈ P.T` and `z = x ++ y`. -/
def HasAdd (P : Order1Pattern) (x y z : List P.I) : Prop :=
  x ∈ P.T ∧ y ∈ P.T ∧ z ∈ P.T ∧ z = x ++ y

lemma lt1_irrefl (P : Order1Pattern) (x : List P.I) : ¬ P.lt1 x x :=
  fun h => llt_irrefl x (P.lt1_lt h)

lemma lt1_asymm (P : Order1Pattern) {x y : List P.I} (h1 : P.lt1 x y) (h2 : P.lt1 y x) : False :=
  llt_irrefl x (llt_trans (P.lt1_lt h1) (P.lt1_lt h2))

lemma lt1_of_lt1_of_lt_of_lt1 (P : Order1Pattern) {x y z : List P.I}
    (hxy : Llt x y) (hyz : Llt y z) (hxz : P.lt1 x z) : P.lt1 x y :=
  P.lt1_respect hxy hyz hxz

lemma lt1_mem_of_respect (P : Order1Pattern) {x y z : List P.I}
    (hxy : Llt x y) (hyz : Llt y z) (hxz : P.lt1 x z) : y ∈ P.T :=
  P.lt1_mem_right (P.lt1_respect hxy hyz hxz)

lemma mc_mem_le (P : Order1Pattern) {x : List P.I} {i : P.I}
    (hmc : mcList x = ↑i) : i ∈ x := by
  unfold mcList at hmc
  cases h : x.getLast? with
  | none => simp [h] at hmc
  | some j =>
    simp [h] at hmc
    subst hmc
    exact List.mem_of_getLast? h

/-- `mc` of a nonempty subset `X ⊆ P.T` (Carlson 2001 Def. 4.3):
maximal element of `{mcList x | x ∈ X}` in `WithBot P.I` (where `⊥ < ↑i`). -/
noncomputable def mcSet (P : Order1Pattern) (X : Finset (List P.I)) : WithBot P.I :=
  X.sup mcList

/-- `mc(P)` = maximal `mc` among all elements of `P.T`. -/
noncomputable def mcPat (P : Order1Pattern) : WithBot P.I :=
  P.mcSet P.T

lemma mcSet_le_iff (P : Order1Pattern) {X : Finset (List P.I)} {m : WithBot P.I} :
    P.mcSet X ≤ m ↔ ∀ x ∈ X, mcList x ≤ m := by
  simp [mcSet, Finset.sup_le_iff]

lemma le_mcSet_of_mem (P : Order1Pattern) {X : Finset (List P.I)} {x : List P.I} (hx : x ∈ X) :
    mcList x ≤ P.mcSet X :=
  Finset.le_sup (f := mcList) hx

lemma mcPat_eq_some_max (P : Order1Pattern) [Nonempty P.I] :
    P.mcPat = ↑((Finset.univ : Finset P.I).max' Finset.univ_nonempty) := by
  apply le_antisymm
  · rw [mcPat, mcSet_le_iff]
    intro x _
    unfold mcList
    cases x.getLast? with
    | none => exact bot_le
    | some i =>
      exact WithBot.coe_le_coe.mpr
        (Finset.le_max' (Finset.univ : Finset P.I) i (Finset.mem_univ i))
  · let m : P.I := (Finset.univ : Finset P.I).max' Finset.univ_nonempty
    have hmem : [m] ∈ P.T := P.singleton_mem m
    have hle := P.le_mcSet_of_mem hmem
    simpa [mcPat, mcList_singleton] using hle

/-- A pattern isomorphism between `P` and `Q` consists of an order isomorphism on
indecomposables `e : P.I ≃o Q.I` whose elementwise list map sends `P.T` onto `Q.T`
and preserves/reflects `lt1`. -/
structure Iso (P Q : Order1Pattern) where
  e : P.I ≃o Q.I
  map_mem_iff : ∀ s : List P.I, s ∈ P.T ↔ s.map e ∈ Q.T
  map_lt1_iff : ∀ x y : List P.I, P.lt1 x y ↔ Q.lt1 (x.map e) (y.map e)

lemma Iso.map_llt_iff {P Q : Order1Pattern} (φ : Iso P Q) {s t : List P.I} :
    Llt s t ↔ Llt (s.map φ.e) (t.map φ.e) := by
  induction s generalizing t with
  | nil => cases t <;> simp [Llt]
  | cons a as ih =>
    cases t with
    | nil => simp [Llt]
    | cons b bs =>
      simp only [List.map_cons, Llt]
      constructor
      · intro h
        cases h with
        | rel hlt => exact List.Lex.rel (φ.e.strictMono hlt)
        | cons htail => exact List.Lex.cons (ih.mp htail)
      · intro h
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact List.Lex.rel hab
        · cases h with
          | rel hlt => exact (lt_irrefl _ hlt).elim
          | cons htail => exact List.Lex.cons (ih.mpr htail)
        · exfalso
          generalize he : φ.e a = fa at h
          generalize hf : φ.e b = fb at h
          cases h with
          | rel hlt => exact lt_asymm (φ.e.strictMono hba) (he ▸ hf ▸ hlt)
          | cons _ => exact (ne_of_gt (φ.e.strictMono hba)) (he.trans hf.symm)

def Iso.refl (P : Order1Pattern) : Iso P P where
  e := OrderIso.refl P.I
  map_mem_iff s := by simp
  map_lt1_iff x y := by simp

def Iso.symm {P Q : Order1Pattern} (φ : Iso P Q) : Iso Q P where
  e := φ.e.symm
  map_mem_iff s := by
    have h := φ.map_mem_iff (s.map φ.e.symm)
    simpa [List.map_map, Function.comp_def] using h.symm
  map_lt1_iff x y := by
    have h := φ.map_lt1_iff (x.map φ.e.symm) (y.map φ.e.symm)
    simpa [List.map_map, Function.comp_def] using h.symm

def Iso.trans {P Q R : Order1Pattern} (φ : Iso P Q) (ψ : Iso Q R) : Iso P R where
  e := φ.e.trans ψ.e
  map_mem_iff s := by
    rw [φ.map_mem_iff, ψ.map_mem_iff, List.map_map]; rfl
  map_lt1_iff x y := by
    rw [φ.map_lt1_iff, ψ.map_lt1_iff, List.map_map, List.map_map]; rfl

/-- Embedding (subpattern relation) of `P` into `Q` via a strictly monotone map `f : P.I ↪o Q.I`. -/
structure Subpattern (P Q : Order1Pattern) where
  f : P.I ↪o Q.I
  map_mem : ∀ s ∈ P.T, s.map f ∈ Q.T
  map_lt1_iff : ∀ x ∈ P.T, ∀ y ∈ P.T, P.lt1 x y ↔ Q.lt1 (x.map f) (y.map f)

namespace Subpattern

def refl (P : Order1Pattern) : Subpattern P P where
  f := (OrderIso.refl P.I).toOrderEmbedding
  map_mem s hs := by simpa using hs
  map_lt1_iff x _ y _ := by simp

def trans {P Q R : Order1Pattern} (ι : Subpattern P Q) (κ : Subpattern Q R) : Subpattern P R where
  f := ι.f.trans κ.f
  map_mem s hs := by
    have := κ.map_mem (s.map ι.f) (ι.map_mem s hs)
    simpa [List.map_map] using this
  map_lt1_iff x hx y hy := by
    rw [ι.map_lt1_iff x hx y hy, κ.map_lt1_iff _ (ι.map_mem x hx) _ (ι.map_mem y hy)]
    simp [List.map_map]

def ofIso {P Q : Order1Pattern} (φ : Iso P Q) : Subpattern P Q where
  f := φ.e.toOrderEmbedding
  map_mem s hs := (φ.map_mem_iff s).mp hs
  map_lt1_iff x _ y _ := φ.map_lt1_iff x y

lemma map_llt_iff {P Q : Order1Pattern} (ι : Subpattern P Q) {s t : List P.I} :
    Llt s t ↔ Llt (s.map ι.f) (t.map ι.f) := by
  induction s generalizing t with
  | nil => cases t <;> simp [Llt]
  | cons a as ih =>
    cases t with
    | nil => simp [Llt]
    | cons b bs =>
      simp only [List.map_cons, Llt]
      constructor
      · intro h
        cases h with
        | rel hlt => exact List.Lex.rel (ι.f.strictMono hlt)
        | cons htail => exact List.Lex.cons (ih.mp htail)
      · intro h
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact List.Lex.rel hab
        · cases h with
          | rel hlt => exact (lt_irrefl _ hlt).elim
          | cons htail => exact List.Lex.cons (ih.mpr htail)
        · exfalso
          generalize he : ι.f a = fa at h
          generalize hf : ι.f b = fb at h
          cases h with
          | rel hlt => exact lt_asymm (ι.f.strictMono hba) (he ▸ hf ▸ hlt)
          | cons _ => exact (ne_of_gt (ι.f.strictMono hba)) (he.trans hf.symm)

/-- `ι : Subpattern P Q` is a **closed** subpattern (Carlson 2001 Def. 3.7 / 4.2) iff
whenever `x, y, z ∈ Q.T` satisfy `z = x ++ y` and `z` lies in the image of `P.T`, both
`x` and `y` lie in the image of `P.T`. -/
def IsClosed {P Q : Order1Pattern} (ι : Subpattern P Q) : Prop :=
  ∀ x y z : List Q.I, Q.HasAdd x y z → z ∈ P.T.image (List.map ι.f) →
    x ∈ P.T.image (List.map ι.f) ∧ y ∈ P.T.image (List.map ι.f)

lemma isClosed_trans {P Q R : Order1Pattern} {ι : Subpattern P Q} {κ : Subpattern Q R}
    (h1 : ι.IsClosed) (h2 : κ.IsClosed) : (ι.trans κ).IsClosed := by
  intro x y z hadd hz
  obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hz
  have hQhz : z ∈ Q.T.image (List.map κ.f) := by
    refine Finset.mem_image.mpr ⟨s.map ι.f, ι.map_mem s hs, ?_⟩
    simpa [trans, List.map_map] using hseq
  obtain ⟨hxQ, hyQ⟩ := h2 x y z hadd hQhz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxQ
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyQ
  have huv_eq : (u ++ v).map κ.f = (s.map ι.f).map κ.f := by
    rw [List.map_append]; simpa [trans, List.map_map] using hadd.2.2.2.symm.trans hseq.symm
  have huv : u ++ v = s.map ι.f := List.map_injective_iff.mpr κ.f.injective huv_eq
  have hQadd : Q.HasAdd u v (s.map ι.f) := ⟨hu, hv, ι.map_mem s hs, huv.symm⟩
  have hmemP : s.map ι.f ∈ P.T.image (List.map ι.f) := Finset.mem_image_of_mem _ hs
  obtain ⟨huP, hvP⟩ := h1 u v (s.map ι.f) hQadd hmemP
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp huP
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hvP
  exact ⟨Finset.mem_image.mpr ⟨u', hu', by simp [trans, List.map_map]⟩,
         Finset.mem_image.mpr ⟨v', hv', by simp [trans, List.map_map]⟩⟩

lemma isClosed_of_range_eq {P Q : Order1Pattern} (ι : Subpattern P Q)
    (h : ∀ s ∈ Q.T, s ∈ P.T.image (List.map ι.f)) : ι.IsClosed := by
  intro x y _ hadd _
  exact ⟨h x hadd.1, h y hadd.2.1⟩

lemma isClosed_refl (P : Order1Pattern) : (refl P).IsClosed :=
  isClosed_of_range_eq (refl P) (fun s hs => Finset.mem_image.mpr ⟨s, hs, by simp [refl]⟩)

lemma isClosed_ofIso {P Q : Order1Pattern} (φ : Iso P Q) : (ofIso φ).IsClosed :=
  isClosed_of_range_eq (ofIso φ) (fun s hs => by
    refine Finset.mem_image.mpr ⟨s.map φ.e.symm, ?_, ?_⟩
    · exact (φ.map_mem_iff (s.map φ.e.symm)).mpr (by simpa [List.map_map, Function.comp_def] using hs)
    · simp [ofIso, List.map_map, Function.comp_def])

/-- `ι : Subpattern P Q` is **correct** in `Q` (Carlson 2001 Def. 4.12, with `b ≤ c` correcting
the printed typo `b < c` which fails even for `P = Q = {a <₁ b}`). -/
def IsCorrect {P Q : Order1Pattern} (ι : Subpattern P Q) : Prop :=
  ∀ a ∈ P.T, ∀ b ∈ Q.T, Q.lt1 (a.map ι.f) b →
    ∃ c ∈ P.T, Q.le b (c.map ι.f) ∧ Q.lt1 (a.map ι.f) (c.map ι.f)

end Subpattern

end Order1Pattern

/-! ### 3. Simple Additive Extensions (Carlson 2001 Def. 4.4, Lemma 4.5, Def. 4.6) -/

namespace Order1Pattern

/-- Data of a valid simple additive extension step on `P` (Carlson 2001 Def. 4.4 & Lemma 4.5):
a weakly descending sequence `s` of length `≥ 2` with `s.dropLast ∈ P.T` and `s ∉ P.T`. -/
structure SimpleExtSpec (P : Order1Pattern) (s : List P.I) : Prop where
  desc : IsDesc s
  len_ge_two : 2 ≤ s.length
  dropLast_mem : s.dropLast ∈ P.T
  not_mem : s ∉ P.T
  not_suffix : ∀ z ∈ P.T, ¬ s <:+ z

/-- Concrete simple additive extension of `P` to `s` (Lemma 4.5 existence). -/
noncomputable def simpleExt (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    Order1Pattern where
  I := P.I
  T := insert s P.T
  zero_mem := Finset.mem_insert_of_mem P.zero_mem
  singleton_mem i := Finset.mem_insert_of_mem (P.singleton_mem i)
  desc_mem t ht := by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact h.desc
    · exact P.desc_mem t ht'
  prefix_mem t ht p hp := by
    rcases Finset.mem_insert.mp ht with hts | ht'
    · subst hts
      by_cases hps : p = t
      · subst hps; exact Finset.mem_insert_self _ _
      · have hpd : p <+: t.dropLast := by
          obtain ⟨u, hu⟩ := hp
          cases u with
          | nil => simp at hu; exact (hps hu).elim
          | cons a as =>
            have hlt : p.length < t.length := by rw [← hu]; simp
            have htake : p = t.take p.length := by
              have := congrArg (List.take p.length) hu
              simp at this; exact this
            rw [htake]
            have hd := List.dropLast_eq_take (l := t)
            rw [hd]
            have hle_dl : p.length ≤ t.length - 1 := by omega
            refine ⟨(t.take (t.length - 1)).drop p.length, ?_⟩
            have htt : (t.take (t.length - 1)).take p.length = t.take p.length := by
              rw [List.take_take, Nat.min_eq_left hle_dl]
            rw [← htt, List.take_append_drop]
        exact Finset.mem_insert_of_mem (P.prefix_mem _ h.dropLast_mem p hpd)
    · exact Finset.mem_insert_of_mem (P.prefix_mem t ht' p hp)
  lt1 x y :=
    P.lt1 x y ∨ (x ∈ P.T ∧ y = s ∧ ∃ b ∈ P.T, Llt x s ∧ Llt s b ∧ P.lt1 x b)
  lt1_mem_left {x y} hxy := by
    rcases hxy with h1 | ⟨hx, _, _⟩
    · exact Finset.mem_insert_of_mem (P.lt1_mem_left h1)
    · exact Finset.mem_insert_of_mem hx
  lt1_mem_right {x y} hxy := by
    rcases hxy with h1 | ⟨_, rfl, _⟩
    · exact Finset.mem_insert_of_mem (P.lt1_mem_right h1)
    · exact Finset.mem_insert_self _ _
  lt1_lt {x y} hxy := by
    rcases hxy with h1 | ⟨_, rfl, _, _, hxs, _, _⟩
    · exact P.lt1_lt h1
    · exact hxs
  lt1_trans {x y z} hxy hyz := by
    rcases hxy with h1 | ⟨hx, rfl, b, hb, hxs, hsb, hxb⟩
    · rcases hyz with h2 | ⟨hy, rfl, b, hb, hys, hsb, hyb⟩
      · exact Or.inl (P.lt1_trans h1 h2)
      · exact Or.inr ⟨P.lt1_mem_left h1, rfl, b, hb,
          llt_trans (P.lt1_lt h1) hys, hsb, P.lt1_trans h1 hyb⟩
    · rcases hyz with h2 | ⟨hs, _, _⟩
      · exact (h.not_mem (P.lt1_mem_left h2)).elim
      · exact (h.not_mem hs).elim
  lt1_respect {x y z} hxy hyz hxz := by
    rcases hxz with h1 | ⟨hx, rfl, b, hb, hxs, hsb, hxb⟩
    · exact Or.inl (P.lt1_respect hxy hyz h1)
    · exact Or.inl (P.lt1_respect hxy (llt_trans hyz hsb) hxb)
  lt1_forest {x y z} hxz hyz hxy := by
    rcases hxz with h1 | ⟨hx, hzs, bx, hbx, hxs, hsbx, hxbx⟩
    · rcases hyz with h2 | ⟨_, hzs, _, _, _, _, _⟩
      · exact Or.inl (P.lt1_forest h1 h2 hxy)
      · exact (h.not_mem (hzs ▸ P.lt1_mem_right h1)).elim
    · rcases hyz with h2 | ⟨hy, _, by_, hby, hys, hsby, hyby⟩
      · exact (h.not_mem (hzs ▸ P.lt1_mem_right h2)).elim
      · rcases llt_trichotomous bx by_ with hlt | rfl | hgt
        · have hybx : P.lt1 y bx := P.lt1_respect (llt_trans hys hsbx) hlt hyby
          exact Or.inl (P.lt1_forest hxbx hybx hxy)
        · exact Or.inl (P.lt1_forest hxbx hyby hxy)
        · have hxby : P.lt1 x by_ := P.lt1_respect (llt_trans hxs hsby) hgt hxbx
          exact Or.inl (P.lt1_forest hxby hyby hxy)
  lt1_indec_left {x y} hxy := by
    rcases hxy with h1 | ⟨_, _, b, _, _, _, hxb⟩
    · exact P.lt1_indec_left h1
    · exact P.lt1_indec_left hxb

/-- Relation stating that `Q` is a simple additive extension of `P` to `s`
(Carlson 2001 Def. 4.4 & Def. 4.6). -/
def IsSimpleExt (P Q : Order1Pattern) (s : List P.I) : Prop :=
  ∃ h : SimpleExtSpec P s, Nonempty (Iso Q (P.simpleExt s h))

/-- Exact inclusion of `P` into `P.simpleExt s h`. -/
def simpleExtIncl (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    Subpattern P (P.simpleExt s h) where
  f := (OrderIso.refl P.I).toOrderEmbedding
  map_mem t ht := by
    change t.map id ∈ insert s P.T
    rw [List.map_id]; exact Finset.mem_insert_of_mem ht
  map_lt1_iff x hx y hy := by
    change P.lt1 x y ↔ P.lt1 (x.map id) (y.map id) ∨
      (x.map id ∈ P.T ∧ y.map id = s ∧ ∃ b ∈ P.T, Llt (x.map id) s ∧ Llt s b ∧ P.lt1 (x.map id) b)
    simp only [List.map_id]
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨_, rfl, _⟩)
      · exact h1
      · exact (h.not_mem hy).elim

/-- **Lemma 4.5 (existence):** Every valid `SimpleExtSpec P s` admits a simple additive
extension `Q` of `P` to `s`. -/
theorem exists_simpleExt (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    IsSimpleExt P (P.simpleExt s h) s :=
  ⟨h, ⟨Iso.refl _⟩⟩

/-- **Lemma 4.5 (uniqueness up to isomorphism):** Any two simple additive extensions of `P`
to the same sequence `s` are isomorphic. -/
theorem simpleExt_iso_unique {P Q₁ Q₂ : Order1Pattern} {s : List P.I}
    (h1 : IsSimpleExt P Q₁ s) (h2 : IsSimpleExt P Q₂ s) :
    Nonempty (Iso Q₁ Q₂) := by
  obtain ⟨spec, ⟨φ₁⟩⟩ := h1
  obtain ⟨_, ⟨φ₂⟩⟩ := h2
  exact ⟨φ₁.trans φ₂.symm⟩

/-- `P` is a closed subpattern of `P.simpleExt s h` (Lemma 4.11(1) for simple extensions). -/
theorem simpleExtIncl_isClosed (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    (P.simpleExtIncl s h).IsClosed := by
  intro x y z hadd hz
  have map_refl_eq : ∀ u : List P.I, u.map (P.simpleExtIncl s h).f = u := fun u => by
    induction u with
    | nil => rfl
    | cons a as ih => exact congrArg (List.cons a) ih
  have hz' : z ∈ P.T := by
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hz
    have : t = z := by rwa [map_refl_eq] at hteq
    exact this ▸ ht
  have hx : x ∈ P.T := by
    rcases Finset.mem_insert.mp hadd.1 with hx_eq | hx'
    · rw [hx_eq] at hadd
      exact (h.not_mem (P.prefix_mem z hz' s ⟨y, hadd.2.2.2.symm⟩)).elim
    · exact hx'
  have hy : y ∈ P.T := by
    rcases Finset.mem_insert.mp hadd.2.1 with hy_eq | hy'
    · rw [hy_eq] at hadd
      exact (h.not_suffix z hz' ⟨x, hadd.2.2.2.symm⟩).elim
    · exact hy'
  exact ⟨Finset.mem_image.mpr ⟨x, hx, map_refl_eq x⟩,
         Finset.mem_image.mpr ⟨y, hy, map_refl_eq y⟩⟩

/-- Lemma 4.11(2) for simple extensions. -/
theorem simpleExtIncl_lt1_iff (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s)
    {a b : List P.I} (ha : a ∈ P.T) :
    (P.simpleExt s h).lt1 (a.map (P.simpleExtIncl s h).f) b ↔
      P.lt1 a b ∨ (b = s ∧ ∃ c ∈ P.T, Llt a s ∧ Llt s c ∧ P.lt1 a c) := by
  have map_refl_eq : ∀ u : List P.I, u.map (P.simpleExtIncl s h).f = u := fun u => by
    induction u with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  rw [map_refl_eq]
  constructor
  · intro hlt; rcases hlt with h1 | ⟨_, rfl, c, hc, h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, c, hc, h1, h2, h3⟩
  · intro hlt; rcases hlt with h1 | ⟨rfl, c, hc, h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨ha, rfl, c, hc, h1, h2, h3⟩

/-- Lemma 4.11(3) for simple extensions: `b <_1 a` with `a ∈ P` implies `b ∈ P`. -/
theorem simpleExtIncl_lt1_left_mem (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s)
    {a b : List P.I} (ha : a ∈ P.T) (hba : (P.simpleExt s h).lt1 b a) : b ∈ P.T := by
  rcases hba with h1 | ⟨_, rfl, _⟩
  · exact P.lt1_mem_left h1
  · exact (h.not_mem ha).elim

/-- Lemma 4.11(4) for simple extensions: `mc(P) = mc(P⁺)`. -/
theorem simpleExt_mcPat_eq (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    (P.simpleExt s h).mcPat = P.mcPat := by
  apply le_antisymm
  · change (insert s P.T).sup mcList ≤ P.T.sup mcList
    rw [Finset.sup_le_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with hx_eq | hx'
    · rw [hx_eq]
      cases hm : mcList s with
      | bot => exact bot_le
      | coe i =>
        have hi_mem : i ∈ s := P.mc_mem_le hm
        have hsing : mcList [i] = (i : WithBot P.I) := rfl
        rw [← hsing]
        exact Finset.le_sup (f := mcList) (P.singleton_mem i)
    · exact Finset.le_sup (f := mcList) hx'
  · change P.T.sup mcList ≤ (insert s P.T).sup mcList
    rw [Finset.sup_le_iff]
    intro x hx
    exact Finset.le_sup (f := mcList) (Finset.mem_insert_of_mem hx)

/-- Lemma 4.11(5) for simple extensions: no new indecomposable exists in `P.simpleExt s h`. -/
theorem simpleExt_no_new_indec (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s)
    {c : List P.I} (hc : c ∈ (P.simpleExt s h).T) (hi : IsIndec c) : c ∈ P.T := by
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · have := h.len_ge_two; unfold IsIndec at hi; omega
  · exact hc'

/-- Lemma 4.13(4) for simple extensions: `P` is correct in `P.simpleExt s h`. -/
theorem simpleExtIncl_isCorrect (P : Order1Pattern) (s : List P.I) (h : SimpleExtSpec P s) :
    (P.simpleExtIncl s h).IsCorrect := by
  have map_refl_eq : ∀ u : List P.I, u.map (P.simpleExtIncl s h).f = u := fun u => by
    induction u with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  intro a ha b _ hab
  rw [map_refl_eq] at hab
  rcases hab with h1 | ⟨_, hb_eq, c, hc, _, hsc, hac⟩
  · exact ⟨b, P.lt1_mem_right h1, Or.inl (map_refl_eq b).symm, by rw [map_refl_eq, map_refl_eq]; exact Or.inl h1⟩
  · rw [hb_eq]
    exact ⟨c, hc, Or.inr (by rwa [map_refl_eq]), by rw [map_refl_eq, map_refl_eq]; exact Or.inl hac⟩

end Order1Pattern

/-! ### 4. Reflection Below an Indecomposable (Carlson 2001 Def. 4.7 & Lemma 4.8) -/

namespace Order1Pattern

/-- Data of a valid reflection step (Carlson 2001 Def. 4.7 & Lemma 4.8):
`[a] <₁ b`, `X ⊆ [a, b)` nonempty, and every indecomposable component of an element of `X`
lies either in `[0, a)` or in `X`. -/
structure ReflSpec (P : Order1Pattern) (a : P.I) (b : List P.I) (X : Finset (List P.I)) : Prop where
  ab_lt1 : P.lt1 [a] b
  X_nonempty : X.Nonempty
  X_sub : X ⊆ P.T
  X_lower : ∀ x ∈ X, P.le [a] x
  X_upper : ∀ x ∈ X, Llt x b
  X_comp_closed : ∀ x ∈ X, ∀ i ∈ x, i < a ∨ [i] ∈ X
  X_prefix_closed : ∀ x ∈ X, ∀ p, p <+: x → (∀ i ∈ p, i < a) ∨ p ∈ X

/-- Indecomposable carrier for reflecting `X ⊆ [a, b)` below `a`. -/
inductive ReflI (P : Order1Pattern) (X : Finset (List P.I)) : Type
  | old (i : P.I)
  | copy (i : { i : P.I // [i] ∈ X })

instance ReflI.decEq (P : Order1Pattern) (X : Finset (List P.I)) : DecidableEq (ReflI P X) := by
  intro x y
  cases x with
  | old i => cases y with
    | old j => exact if h : i = j then isTrue (by subst h; rfl) else isFalse (by intro e; cases e; exact h rfl)
    | copy j => exact isFalse (by intro e; cases e)
  | copy i => cases y with
    | old j => exact isFalse (by intro e; cases e)
    | copy j => exact if h : i = j then isTrue (by subst h; rfl) else isFalse (by intro e; cases e; exact h rfl)

instance ReflI.fintype (P : Order1Pattern) (X : Finset (List P.I)) : Fintype (ReflI P X) :=
  Fintype.ofEquiv (P.I ⊕ { i : P.I // [i] ∈ X })
    { toFun := Sum.elim ReflI.old ReflI.copy
      invFun := fun
        | ReflI.old i => Sum.inl i
        | ReflI.copy i => Sum.inr i
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Ordering on `ReflI P X`: copies lie strictly above `[0, a)` and strictly below `[a, ∞)`. -/
def reflLt (P : Order1Pattern) (a : P.I) (X : Finset (List P.I)) : ReflI P X → ReflI P X → Prop
  | ReflI.old i, ReflI.old j => i < j
  | ReflI.copy i, ReflI.copy j => i.1 < j.1
  | ReflI.old i, ReflI.copy _ => i < a
  | ReflI.copy _, ReflI.old j => a ≤ j

@[reducible] noncomputable def ReflI.linearOrder (P : Order1Pattern) (a : P.I) (X : Finset (List P.I)) :
    LinearOrder (ReflI P X) := by
  let k : ReflI P X → ℕ ×ₗ P.I := fun
    | ReflI.old i => if i < a then toLex (0, i) else toLex (2, i)
    | ReflI.copy i => toLex (1, i.1)
  have hkinj : Function.Injective k := by
    intro x y hxy
    cases x with
    | old i => cases y with
      | old j =>
        by_cases hi : i < a <;> by_cases hj : j < a
        · simp only [k, if_pos hi, if_pos hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy
          exact congrArg ReflI.old hxy.2
        · simp only [k, if_pos hi, if_neg hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy
          exact (by omega : False).elim
        · simp only [k, if_neg hi, if_pos hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy
          exact (by omega : False).elim
        · simp only [k, if_neg hi, if_neg hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy
          exact congrArg ReflI.old hxy.2
      | copy j =>
        by_cases hi : i < a
        · simp only [k, if_pos hi, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy; omega
        · simp only [k, if_neg hi, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy; omega
    | copy i => cases y with
      | old j =>
        by_cases hj : j < a
        · simp only [k, if_pos hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy; omega
        · simp only [k, if_neg hj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy; omega
      | copy j =>
        simp only [k, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hxy
        exact congrArg ReflI.copy (Subtype.ext hxy.2)
  exact LinearOrder.lift' k hkinj

/-- The projection `hMap : ReflI P X → P.I` witnessing the isomorphism `[0, a) ∪ X̃ ≃ [0, a) ∪ X`. -/
def hMap {P : Order1Pattern} {X : Finset (List P.I)} : ReflI P X → P.I
  | ReflI.old i => i
  | ReflI.copy i => i.1

/-- The copy embedding of an element of `X` into `List (ReflI P X)`. -/
noncomputable def copyMap {P : Order1Pattern} {a : P.I} {b : List P.I} {X : Finset (List P.I)}
    (spec : ReflSpec P a b X) (x : List P.I) (hx : x ∈ X) : List (ReflI P X) :=
  x.pmap (fun i _ =>
    if h : [i] ∈ X then ReflI.copy ⟨i, h⟩ else ReflI.old i)
    (fun i hi => spec.X_comp_closed x hx i hi)

/-- Simpler copy map using `Classical.propDecidable`. -/
noncomputable def copyElem {P : Order1Pattern} {X : Finset (List P.I)} (i : P.I) : ReflI P X :=
  if h : [i] ∈ X then ReflI.copy ⟨i, h⟩ else ReflI.old i

lemma hMap_copyElem {P : Order1Pattern} {X : Finset (List P.I)} (i : P.I) :
    hMap (copyElem (P := P) (X := X) i) = i := by
  unfold copyElem hMap
  split_ifs <;> rfl

lemma copyElem_lt_iff_on_refl {P : Order1Pattern} {a : P.I} {b : List P.I} {X : Finset (List P.I)}
    (spec : ReflSpec P a b X) {i j : P.I}
    (hi : i < a ∨ [i] ∈ X) (hj : j < a ∨ [j] ∈ X) :
    @LT.lt (ReflI P X) (ReflI.linearOrder P a X).toLT
      (copyElem (P := P) (X := X) i) (copyElem (P := P) (X := X) j) ↔ i < j := by
  have hge_of_mem : ∀ k, [k] ∈ X → a ≤ k := by
    intro k hk
    rcases spec.X_lower [k] hk with heq | hlt
    · have : a = k := by simpa using heq
      exact this.le
    · cases hlt with
      | rel h => exact h.le
      | cons hc => cases hc
  change (Prod.Lex (· < ·) (· < ·)) _ _ ↔ i < j
  unfold copyElem
  by_cases hiX : [i] ∈ X <;> by_cases hjX : [j] ∈ X
  · simp only [hiX, hjX, ↓reduceDIte, Prod.lex_def]
    change (1 < 1 ∨ 1 = 1 ∧ i < j) ↔ i < j; simp
  · have hjlt : j < a := hj.resolve_right hjX
    have hilt : a ≤ i := hge_of_mem i hiX
    simp only [hiX, hjX, ↓reduceDIte, if_pos hjlt, Prod.lex_def]
    change (1 < 0 ∨ 1 = 0 ∧ i < j) ↔ i < j
    exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h => (not_lt.mpr (hjlt.le.trans hilt) h).elim⟩
  · have hilt : i < a := hi.resolve_right hiX
    have hjge : a ≤ j := hge_of_mem j hjX
    simp only [hiX, hjX, ↓reduceDIte, if_pos hilt, Prod.lex_def]
    change (0 < 1 ∨ 0 = 1 ∧ i < j) ↔ i < j
    exact ⟨fun _ => hilt.trans_le hjge, fun _ => Or.inl (by omega)⟩
  · have hilt : i < a := hi.resolve_right hiX
    have hjlt : j < a := hj.resolve_right hjX
    simp only [hiX, hjX, ↓reduceDIte, if_pos hilt, if_pos hjlt, Prod.lex_def]
    change (0 < 0 ∨ 0 = 0 ∧ i < j) ↔ i < j; simp

lemma old_lt_old_iff {P : Order1Pattern} {a : P.I} {X : Finset (List P.I)} {i j : P.I} :
    @LT.lt (ReflI P X) (ReflI.linearOrder P a X).toLT (ReflI.old i) (ReflI.old j) ↔ i < j := by
  change (Prod.Lex (· < ·) (· < ·)) _ _ ↔ i < j
  by_cases hi : i < a <;> by_cases hj : j < a
  · simp only [if_pos hi, if_pos hj, Prod.lex_def]
    change (0 < 0 ∨ 0 = 0 ∧ i < j) ↔ i < j; simp
  · simp only [if_pos hi, if_neg hj, Prod.lex_def]
    change (0 < 2 ∨ 0 = 2 ∧ i < j) ↔ i < j
    exact ⟨fun _ => hi.trans_le (not_lt.mp hj), fun _ => Or.inl (by omega)⟩
  · simp only [if_neg hi, if_pos hj, Prod.lex_def]
    change (2 < 0 ∨ 2 = 0 ∧ i < j) ↔ i < j
    exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h => (not_lt.mpr (hj.le.trans (not_lt.mp hi)) h).elim⟩
  · simp only [if_neg hi, if_neg hj, Prod.lex_def]
    change (2 < 2 ∨ 2 = 2 ∧ i < j) ↔ i < j; simp

lemma old_lt_copy_iff {P : Order1Pattern} {a : P.I} {X : Finset (List P.I)}
    {i : P.I} {j : { j : P.I // [j] ∈ X }} :
    @LT.lt (ReflI P X) (ReflI.linearOrder P a X).toLT (ReflI.old i) (ReflI.copy j) ↔ i < a := by
  change (Prod.Lex (· < ·) (· < ·)) _ _ ↔ i < a
  by_cases hi : i < a
  · simp only [if_pos hi, Prod.lex_def]
    change (0 < 1 ∨ 0 = 1 ∧ i < j.1) ↔ i < a
    exact ⟨fun _ => hi, fun _ => Or.inl (by omega)⟩
  · simp only [if_neg hi, Prod.lex_def]
    change (2 < 1 ∨ 2 = 1 ∧ i < j.1) ↔ i < a
    exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h => (hi h).elim⟩

lemma copy_lt_old_iff {P : Order1Pattern} {a : P.I} {X : Finset (List P.I)}
    {i : { i : P.I // [i] ∈ X }} {j : P.I} :
    @LT.lt (ReflI P X) (ReflI.linearOrder P a X).toLT (ReflI.copy i) (ReflI.old j) ↔ a ≤ j := by
  change (Prod.Lex (· < ·) (· < ·)) _ _ ↔ a ≤ j
  by_cases hj : j < a
  · simp only [if_pos hj, Prod.lex_def]
    change (1 < 0 ∨ 1 = 0 ∧ i.1 < j) ↔ a ≤ j
    exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h => (not_lt.mpr h hj).elim⟩
  · simp only [if_neg hj, Prod.lex_def]
    change (1 < 2 ∨ 1 = 2 ∧ i.1 < j) ↔ a ≤ j
    exact ⟨fun _ => not_lt.mp hj, fun _ => Or.inl (by omega)⟩

lemma copy_lt_copy_iff {P : Order1Pattern} {a : P.I} {X : Finset (List P.I)}
    {i j : { k : P.I // [k] ∈ X }} :
    @LT.lt (ReflI P X) (ReflI.linearOrder P a X).toLT (ReflI.copy i) (ReflI.copy j) ↔ i.1 < j.1 := by
  change (Prod.Lex (· < ·) (· < ·)) _ _ ↔ i.1 < j.1
  simp only [Prod.lex_def]
  change (1 < 1 ∨ 1 = 1 ∧ i.1 < j.1) ↔ i.1 < j.1; simp

end Order1Pattern

/-! ### 5. Generation (Def. 4.9), Lemmas 4.10–4.11, and Correctness (Def. 4.12, Lemma 4.13) -/

namespace Order1Pattern

/-- `Q` is obtained from `P` by reflecting `X ⊆ [a, b)` from `b` to `a` (Carlson 2001 Def. 4.7). -/
structure IsReflection (P Q : Order1Pattern) (a : P.I) (b : List P.I) (X : Finset (List P.I)) where
  spec : ReflSpec P a b X
  incl : Subpattern P Q
  incl_closed : incl.IsClosed
  copies : Finset (List Q.I)
  copies_sub : copies ⊆ Q.T
  univ_eq : Q.T = P.T.image (List.map incl.f) ∪ copies
  copies_disjoint : Disjoint (P.T.image (List.map incl.f)) copies
  copies_lower : ∀ x ∈ P.T, (∀ i ∈ x, i < a) → ∀ y ∈ copies, Llt (x.map incl.f) y
  copies_upper : ∀ y ∈ copies, Llt y [incl.f a]
  h : List Q.I → List P.I
  h_fixes_below : ∀ x ∈ P.T, (∀ i ∈ x, i < a) → h (x.map incl.f) = x
  h_bij_copies : ∀ y, y ∈ copies ↔ (∃ x ∈ X, h y = x)
  h_lt_iff : ∀ u v, (u ∈ copies ∨ (∃ x ∈ P.T, (∀ i ∈ x, i < a) ∧ u = x.map incl.f)) →
    (v ∈ copies ∨ (∃ x ∈ P.T, (∀ i ∈ x, i < a) ∧ v = x.map incl.f)) →
    (Llt u v ↔ Llt (h u) (h v))
  h_lt1_iff : ∀ u v, (u ∈ copies ∨ (∃ x ∈ P.T, (∀ i ∈ x, i < a) ∧ u = x.map incl.f)) →
    (v ∈ copies ∨ (∃ x ∈ P.T, (∀ i ∈ x, i < a) ∧ v = x.map incl.f)) →
    (Q.lt1 u v ↔ P.lt1 (h u) (h v))
  copies_upward_lt1 : ∀ x ∈ copies, ∀ y ∈ Q.T, Q.lt1 x y → y ∈ copies

/-- Lemma 4.11(2) for reflections: for `x, y ∈ P`, `incl x <_1 y` in `Q` iff
either `y` is in `P` with `x <_1 y`, or `y ∈ copies` and `x < a` with `x <_1 h y`. -/
theorem refl_lt1_of_mem_left {P Q : Order1Pattern} {a : P.I} {b : List P.I} {X : Finset (List P.I)}
    (r : IsReflection P Q a b X) {x : List P.I} (hx : x ∈ P.T) {y : List Q.I}
    (hxy : Q.lt1 (x.map r.incl.f) y) :
    ∃ c ∈ P.T, Q.le y (c.map r.incl.f) ∧ Q.lt1 (x.map r.incl.f) (c.map r.incl.f) := by
  have hyT : y ∈ Q.T := Q.lt1_mem_right hxy
  rw [r.univ_eq, Finset.mem_union] at hyT
  rcases hyT with hyP | hyC
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hyP
    exact ⟨c, hc, Or.inl rfl, hxy⟩
  · -- y ∈ copies ⇒ y < [incl.f a] ≤ [incl.f a] < b.map incl.f!
    have hya : Llt y [r.incl.f a] := r.copies_upper y hyC
    have hxa : Llt (x.map r.incl.f) [r.incl.f a] := llt_trans (Q.lt1_lt hxy) hya
    have hab : Q.lt1 [r.incl.f a] (b.map r.incl.f) := by
      have := (r.incl.map_lt1_iff [a] (P.singleton_mem a) b (P.lt1_mem_right r.spec.ab_lt1)).mp
        r.spec.ab_lt1
      simpa using this
    have hyb : Llt y (b.map r.incl.f) := llt_trans hya (Q.lt1_lt hab)
    -- Since x < a, x is in [0, a) and `h` gives `P.lt1 x (r.h y)` with `r.h y ∈ X ⊆ [a, b)`.
    have hxb : P.lt1 x b := by
      have hbelow : ∀ i ∈ x, i < a := by
        intro i hi
        cases x with
        | nil => cases hi
        | cons x0 xs =>
          simp only [List.map_cons] at hxa
          generalize hx_eq : r.incl.f x0 = fx0 at hxa
          generalize ha_eq : r.incl.f a = fa at hxa
          generalize ht_eq : xs.map r.incl.f = fxs at hxa
          cases hxa with
          | rel hlt =>
            have h0 : x0 < a := r.incl.f.strictMono.lt_iff_lt.mp (hx_eq ▸ ha_eq ▸ hlt)
            have hle : i ≤ x0 := by
              rcases List.mem_cons.mp hi with rfl | hmem
              · exact le_rfl
              · exact isDesc_mem_ge_of_cons (P.desc_mem _ hx) hmem
            exact hle.trans_lt h0
          | cons htail =>
            cases htail
      have h1 : P.lt1 (r.h (x.map r.incl.f)) (r.h y) :=
        (r.h_lt1_iff (x.map r.incl.f) y (Or.inr ⟨x, hx, hbelow, rfl⟩) (Or.inl hyC)).mp hxy
      rw [r.h_fixes_below x hx hbelow] at h1
      obtain ⟨hyX_x, hyX_mem, hyX_eq⟩ := (r.h_bij_copies y).mp hyC
      have hlt_ab : Llt [a] (r.h y) ∨ [a] = r.h y := by
        rw [hyX_eq]
        rcases r.spec.X_lower hyX_x hyX_mem with heq | hlt
        · exact Or.inr heq
        · exact Or.inl hlt
      have hxb_lt : Llt x b := by
        have hxa_P : Llt x [a] := by
          cases x with
          | nil => exact List.Lex.nil
          | cons x0 xs => exact List.Lex.rel (hbelow x0 List.mem_cons_self)
        exact llt_trans hxa_P (P.lt1_lt r.spec.ab_lt1)
      have hhy_lt_b : Llt (r.h y) b := by
        rw [hyX_eq]; exact r.spec.X_upper hyX_x hyX_mem
      have hhy_le_b : P.le (r.h y) b := Or.inr hhy_lt_b
      rcases hlt_ab with hlt | heq
      · have hxb' : P.lt1 x [a] := by
          have hxa_P : Llt x [a] := by
            cases x with
            | nil => exact List.Lex.nil
            | cons x0 xs => exact List.Lex.rel (hbelow x0 List.mem_cons_self)
          exact P.lt1_respect hxa_P hlt h1
        exact P.lt1_trans hxb' r.spec.ab_lt1
      · exact P.lt1_trans (heq ▸ h1) r.spec.ab_lt1
    have hxbQ : Q.lt1 (x.map r.incl.f) (b.map r.incl.f) :=
      (r.incl.map_lt1_iff x hx b (P.lt1_mem_right r.spec.ab_lt1)).mp hxb
    exact ⟨b, P.lt1_mem_right r.spec.ab_lt1, Or.inr hyb, hxbQ⟩

/-- Lemma 4.13(4) for reflections: `P` is correct in `Q`. -/
theorem refl_isCorrect {P Q : Order1Pattern} {a : P.I} {b : List P.I} {X : Finset (List P.I)}
    (r : IsReflection P Q a b X) : r.incl.IsCorrect :=
  fun _ hx _ _ hxy => refl_lt1_of_mem_left r hx hxy

/-- Lemma 4.11(3) for reflections: if `y <_1 x` with `x ∈ P`, then `y ∈ P`. -/
theorem refl_lt1_mem_left {P Q : Order1Pattern} {a : P.I} {b : List P.I} {X : Finset (List P.I)}
    (r : IsReflection P Q a b X) {x : List P.I} (hx : x ∈ P.T) {y : List Q.I}
    (hyx : Q.lt1 y (x.map r.incl.f)) : y ∈ P.T.image (List.map r.incl.f) := by
  have hyT : y ∈ Q.T := Q.lt1_mem_left hyx
  rw [r.univ_eq, Finset.mem_union] at hyT
  rcases hyT with hyP | hyC
  · exact hyP
  · have hxC := r.copies_upward_lt1 y hyC (x.map r.incl.f) (r.incl.map_mem x hx) hyx
    exact (Finset.disjoint_left.mp r.copies_disjoint (Finset.mem_image_of_mem _ hx) hxC).elim

/-- **Def. 4.9 (immediate extension):** `P` immediately generates `Q` via `ι : Subpattern P Q`
if `Q` is obtained by a simple additive extension or a reflection over `ι`. -/
def IsImmExt {P Q : Order1Pattern} (ι : Subpattern P Q) : Prop :=
  (∃ (s : List P.I) (h : SimpleExtSpec P s) (φ : Iso Q (P.simpleExt s h)),
    ∀ i : P.I, φ.e (ι.f i) = i) ∨
  (∃ (a : P.I) (b : List P.I) (X : Finset (List P.I)) (r : IsReflection P Q a b X),
    r.incl = ι)

/-- **Lemma 4.11(1, 3) & Lemma 4.13(4) for immediate extensions.** -/
theorem immExt_closed {P Q : Order1Pattern} {ι : Subpattern P Q} (h : IsImmExt ι) : ι.IsClosed := by
  rcases h with ⟨s, hs, φ, hφ⟩ | ⟨a, b, X, r, rfl⟩
  · intro x y z hadd hz
    have hcomp : ∀ u : List P.I, (u.map ι.f).map φ.e = u := fun u => by
      induction u with
      | nil => rfl
      | cons i is ih => exact congrArg₂ List.cons (hφ i) ih
    have hrefl : ∀ u : List P.I, u.map (P.simpleExtIncl s hs).f = u := fun u => by
      induction u with
      | nil => rfl
      | cons i is ih => exact congrArg (List.cons i) ih
    have hφadd : (P.simpleExt s hs).HasAdd (x.map φ.e) (y.map φ.e) (z.map φ.e) :=
      ⟨(φ.map_mem_iff x).mp hadd.1, (φ.map_mem_iff y).mp hadd.2.1,
       (φ.map_mem_iff z).mp hadd.2.2.1, by rw [hadd.2.2.2, List.map_append]⟩
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hz
    have hzt : z.map φ.e ∈ P.T := by
      have : z.map φ.e = t := by rw [← hteq, hcomp]
      rwa [this]
    have hzt_img : z.map φ.e ∈ P.T.image (List.map (P.simpleExtIncl s hs).f) :=
      Finset.mem_image.mpr ⟨z.map φ.e, hzt, hrefl _⟩
    have hcl := P.simpleExtIncl_isClosed s hs (x.map φ.e) (y.map φ.e) (z.map φ.e) hφadd hzt_img
    have hxP : x.map φ.e ∈ P.T := by
      obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp hcl.1
      have : u = x.map φ.e := by rwa [hrefl] at hueq
      exact this ▸ hu
    have hyP : y.map φ.e ∈ P.T := by
      obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp hcl.2
      have : u = y.map φ.e := by rwa [hrefl] at hueq
      exact this ▸ hu
    refine ⟨Finset.mem_image.mpr ⟨x.map φ.e, hxP, ?_⟩, Finset.mem_image.mpr ⟨y.map φ.e, hyP, ?_⟩⟩
    · apply List.map_injective_iff.mpr φ.e.injective; exact hcomp (x.map φ.e)
    · apply List.map_injective_iff.mpr φ.e.injective; exact hcomp (y.map φ.e)
  · exact r.incl_closed

/-- **Lemma 4.13(1): Correctness is transitive.** -/
theorem isCorrect_trans {P Q R : Order1Pattern} {ι : Subpattern P Q} {κ : Subpattern Q R}
    (h1 : ι.IsCorrect) (h2 : κ.IsCorrect) : (ι.trans κ).IsCorrect := by
  intro a ha b hb hab
  have hab' : R.lt1 ((a.map ι.f).map κ.f) b := by simpa [Subpattern.trans, List.map_map] using hab
  obtain ⟨c, hcQ, hbc, hac⟩ := h2 (a.map ι.f) (ι.map_mem a ha) b hb hab'
  have hacQ : Q.lt1 (a.map ι.f) c :=
    (κ.map_lt1_iff _ (ι.map_mem a ha) _ hcQ).mpr hac
  obtain ⟨d, hdP, hcd, had⟩ := h1 a ha c hcQ hacQ
  have hcdR : R.le (c.map κ.f) (d.map (ι.trans κ).f) := by
    rcases hcd with rfl | hlt
    · exact Or.inl (by simp [Subpattern.trans, List.map_map])
    · exact Or.inr (by simpa [Subpattern.trans, List.map_map] using κ.map_llt_iff.mp hlt)
  have hbd : R.le b (d.map (ι.trans κ).f) := by
    rcases hbc with rfl | hlt1
    · exact hcdR
    · rcases hcdR with heq | hlt2
      · exact Or.inr (heq ▸ hlt1)
      · exact Or.inr (llt_trans hlt1 hlt2)
  have hadR : R.lt1 (a.map (ι.trans κ).f) (d.map (ι.trans κ).f) := by
    have := (κ.map_lt1_iff _ (ι.map_mem a ha) _ (ι.map_mem d hdP)).mp had
    simpa [Subpattern.trans, List.map_map] using this
  exact ⟨d, hdP, hbd, hadR⟩

/-- **Lemma 4.13(2): Correctness restricts to intermediate subpatterns.** -/
theorem isCorrect_of_trans {P Q R : Order1Pattern} {ι : Subpattern P Q} {κ : Subpattern Q R}
    (h : (ι.trans κ).IsCorrect) : ι.IsCorrect := by
  intro a ha b hb hab
  have habR : R.lt1 (a.map (ι.trans κ).f) (b.map κ.f) := by
    have := (κ.map_lt1_iff _ (ι.map_mem a ha) _ hb).mp hab
    simpa [Subpattern.trans, List.map_map] using this
  obtain ⟨c, hcP, hbc, hac⟩ := h a ha (b.map κ.f) (κ.map_mem b hb) habR
  have hbcQ : Q.le b (c.map ι.f) := by
    rcases hbc with heq | hlt
    · left
      have heq' : b.map κ.f = (c.map ι.f).map κ.f := by
        simpa [Subpattern.trans, List.map_map] using heq
      exact List.map_injective_iff.mpr κ.f.injective heq'
    · right
      exact κ.map_llt_iff.mpr (by simpa [Subpattern.trans, List.map_map] using hlt)
  have hacQ : Q.lt1 (a.map ι.f) (c.map ι.f) :=
    (κ.map_lt1_iff _ (ι.map_mem a ha) _ (ι.map_mem c hcP)).mpr
      (by simpa [Subpattern.trans, List.map_map] using hac)
  exact ⟨c, hcP, hbcQ, hacQ⟩

/-- **Lemma 4.13(3): Any union of correct subsets of `P` is correct in `P`.** -/
theorem isCorrect_union_sets (P : Order1Pattern) {S₁ S₂ : Set (List P.I)}
    (h1 : ∀ a ∈ S₁, a ∈ P.T → ∀ b ∈ P.T, P.lt1 a b → ∃ c ∈ S₁, c ∈ P.T ∧ P.le b c ∧ P.lt1 a c)
    (h2 : ∀ a ∈ S₂, a ∈ P.T → ∀ b ∈ P.T, P.lt1 a b → ∃ c ∈ S₂, c ∈ P.T ∧ P.le b c ∧ P.lt1 a c) :
    ∀ a ∈ S₁ ∪ S₂, a ∈ P.T → ∀ b ∈ P.T, P.lt1 a b →
      ∃ c ∈ S₁ ∪ S₂, c ∈ P.T ∧ P.le b c ∧ P.lt1 a c := by
  rintro a (ha1 | ha2) haT b hb hab
  · obtain ⟨c, hc1, hcT, hbc, hac⟩ := h1 a ha1 haT b hb hab
    exact ⟨c, Or.inl hc1, hcT, hbc, hac⟩
  · obtain ⟨c, hc2, hcT, hbc, hac⟩ := h2 a ha2 haT b hb hab
    exact ⟨c, Or.inr hc2, hcT, hbc, hac⟩

/-- **Def. 4.9 (exact generation):** finite chain of immediate extensions. -/
inductive ExactGen : ∀ {P Q : Order1Pattern}, Subpattern P Q → Prop
  | refl (P : Order1Pattern) : ExactGen (Subpattern.refl P)
  | step {P Q R : Order1Pattern} {ι : Subpattern P Q} {κ : Subpattern Q R}
      (h1 : ExactGen ι) (h2 : IsImmExt κ) : ExactGen (ι.trans κ)

/-- **Def. 4.9 (general generation):** `ι : Subpattern P Q` factors through an exact extension. -/
def Generates {P Q : Order1Pattern} (ι : Subpattern P Q) : Prop :=
  ∃ (R : Order1Pattern) (κ : Subpattern Q R), ExactGen (ι.trans κ)

/-- **Lemma 4.10:** If `P ⊆ Q ⊆ R` and `P` generates `R`, then `P` generates `Q`. -/
theorem generates_of_subpattern {P Q R : Order1Pattern} {ι : Subpattern P Q} {κ : Subpattern Q R}
    (h : Generates (ι.trans κ)) : Generates ι := by
  obtain ⟨S, μ, hgen⟩ := h
  refine ⟨S, κ.trans μ, ?_⟩
  have heq : ι.trans (κ.trans μ) = (ι.trans κ).trans μ := by
    cases ι; cases κ; cases μ; rfl
  rw [heq]; exact hgen

end Order1Pattern

/-! ### 5b. Full Induction for Lemmas 4.11 & 4.13 and Sub-`ε₀` `R1Calculator` Checks -/

namespace Order1Pattern

theorem immExt_lt1_left_mem {P Q : Order1Pattern} {ι : Subpattern P Q} (h : IsImmExt ι)
    {a : List P.I} (ha : a ∈ P.T) {b : List Q.I} (hba : Q.lt1 b (a.map ι.f)) :
    b ∈ P.T.image (List.map ι.f) := by
  rcases h with ⟨s, hs, φ, hφ⟩ | ⟨a₀, b₀, X, r, rfl⟩
  · have hcomp : ∀ u : List P.I, (u.map ι.f).map φ.e = u := fun u => by
      induction u with
      | nil => rfl
      | cons i is ih => exact congrArg₂ List.cons (hφ i) ih
    have hφba : (P.simpleExt s hs).lt1 (b.map φ.e) ((a.map ι.f).map φ.e) :=
      (φ.map_lt1_iff b (a.map ι.f)).mp hba
    rw [hcomp] at hφba
    have hbP : b.map φ.e ∈ P.T := P.simpleExtIncl_lt1_left_mem s hs ha hφba
    refine Finset.mem_image.mpr ⟨b.map φ.e, hbP, ?_⟩
    apply List.map_injective_iff.mpr φ.e.injective; exact hcomp (b.map φ.e)
  · exact refl_lt1_mem_left r ha hba

theorem immExt_isCorrect {P Q : Order1Pattern} {ι : Subpattern P Q} (h : IsImmExt ι) :
    ι.IsCorrect := by
  rcases h with ⟨s, hs, φ, hφ⟩ | ⟨a₀, b₀, X, r, rfl⟩
  · intro a ha b hb hab
    have hcomp : ∀ u : List P.I, (u.map ι.f).map φ.e = u := fun u => by
      induction u with
      | nil => rfl
      | cons i is ih => exact congrArg₂ List.cons (hφ i) ih
    have hrefl : ∀ u : List P.I, u.map (P.simpleExtIncl s hs).f = u := fun u => by
      induction u with
      | nil => rfl
      | cons i is ih => exact congrArg (List.cons i) ih
    have hφab : (P.simpleExt s hs).lt1 ((a.map ι.f).map φ.e) (b.map φ.e) :=
      (φ.map_lt1_iff (a.map ι.f) b).mp hab
    rw [hcomp] at hφab
    have hcorr := P.simpleExtIncl_isCorrect s hs a ha (b.map φ.e) ((φ.map_mem_iff b).mp hb)
      (by rwa [hrefl])
    obtain ⟨c, hc, hbc, hac⟩ := hcorr
    rw [hrefl] at hbc
    rw [hrefl, hrefl] at hac
    refine ⟨c, hc, ?_, ?_⟩
    · rcases hbc with heq | hlt
      · left
        apply List.map_injective_iff.mpr φ.e.injective
        rw [hcomp]; exact heq
      · right
        exact φ.map_llt_iff.mpr (by rw [hcomp]; exact hlt)
    · exact (φ.map_lt1_iff (a.map ι.f) (c.map ι.f)).mpr (by rw [hcomp, hcomp]; exact hac)
  · exact refl_isCorrect r

/-- **Lemma 4.11(1) for exact generation:** `P` is a closed subpattern of `Q`. -/
theorem exactGen_closed {P Q : Order1Pattern} {ι : Subpattern P Q} (h : ExactGen ι) :
    ι.IsClosed := by
  induction h with
  | refl => exact Subpattern.isClosed_refl _
  | step _ hstep ih => exact Subpattern.isClosed_trans ih (immExt_closed hstep)

/-- **Lemma 4.11(3) for exact generation:** `b <_1 a` with `a ∈ P` implies `b ∈ P`. -/
theorem exactGen_lt1_left_mem {P Q : Order1Pattern} {ι : Subpattern P Q} (h : ExactGen ι)
    {a : List P.I} (ha : a ∈ P.T) {b : List Q.I} (hba : Q.lt1 b (a.map ι.f)) :
    b ∈ P.T.image (List.map ι.f) := by
  induction h with
  | refl =>
    exact Finset.mem_image.mpr ⟨b, P.lt1_mem_left hba, by simp [Subpattern.refl]⟩
  | step hgen₁ hstep ih =>
    rename_i Q₁ R₁ ι₁ κ₁
    rw [show a.map (ι₁.trans κ₁).f = (a.map ι₁.f).map κ₁.f by simp [Subpattern.trans, List.map_map]] at hba
    have hbQ := immExt_lt1_left_mem hstep (ι₁.map_mem a ha) hba
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hbQ
    have hb0a := (κ₁.map_lt1_iff b0 hb0 (a.map ι₁.f) (ι₁.map_mem a ha)).mpr hba
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp (ih hb0a)
    exact Finset.mem_image.mpr ⟨b1, hb1, by simp [Subpattern.trans, List.map_map]⟩

/-- **Lemma 4.11(3) for general generation.** -/
theorem generates_lt1_left_mem {P Q : Order1Pattern} {ι : Subpattern P Q} (h : Generates ι)
    {a : List P.I} (ha : a ∈ P.T) {b : List Q.I} (hba : Q.lt1 b (a.map ι.f)) :
    b ∈ P.T.image (List.map ι.f) := by
  obtain ⟨R, κ, hgen⟩ := h
  have hb := Q.lt1_mem_left hba
  have hbaR : R.lt1 (b.map κ.f) (a.map (ι.trans κ).f) := by
    have := (κ.map_lt1_iff b hb (a.map ι.f) (ι.map_mem a ha)).mp hba
    simpa [Subpattern.trans, List.map_map] using this
  obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp (exactGen_lt1_left_mem hgen ha hbaR)
  refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
  apply List.map_injective_iff.mpr κ.f.injective
  simpa [Subpattern.trans, List.map_map] using hceq

/-- **Lemma 4.13(4) for exact generation:** `P` is correct in `Q`. -/
theorem exactGen_isCorrect {P Q : Order1Pattern} {ι : Subpattern P Q} (h : ExactGen ι) :
    ι.IsCorrect := by
  induction h with
  | refl =>
    intro a _ b _ hab
    have map_refl_eq : ∀ u : List P.I, u.map (Subpattern.refl P).f = u := fun u => by
      induction u with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons x) ih
    rw [map_refl_eq] at hab
    exact ⟨b, P.lt1_mem_right hab, Or.inl (map_refl_eq b).symm, by rwa [map_refl_eq, map_refl_eq]⟩
  | step _ hstep ih =>
    exact isCorrect_trans ih (immExt_isCorrect hstep)

/-- **Lemma 4.13(4) for general generation:** `P` is correct in `Q`. -/
theorem generates_isCorrect {P Q : Order1Pattern} {ι : Subpattern P Q} (h : Generates ι) :
    ι.IsCorrect := by
  obtain ⟨R, κ, hgen⟩ := h
  exact isCorrect_of_trans (exactGen_isCorrect hgen)

/-- **Lemma 4.13(5):** If `a, b ∈ P` with `a ≤ b`, `[a, b]^P` is correct in `P`,
and `P` generates `Q` via `ι`, then `[ι(a), ι(b)]^Q` is correct in `Q`. -/
theorem generates_interval_isCorrect {P Q : Order1Pattern} {ι : Subpattern P Q}
    (hgen : Generates ι) {a b : List P.I} (_ha : a ∈ P.T) (hb : b ∈ P.T) (hab : P.le a b)
    (hcorr : ∀ x ∈ P.T, P.le a x → P.le x b → ∀ y ∈ P.T, P.lt1 x y →
      ∃ c ∈ P.T, P.le a c ∧ P.le c b ∧ P.le y c ∧ P.lt1 x c) :
    ∀ x ∈ Q.T, Q.le (a.map ι.f) x → Q.le x (b.map ι.f) → ∀ y ∈ Q.T, Q.lt1 x y →
      ∃ c ∈ Q.T, Q.le (a.map ι.f) c ∧ Q.le c (b.map ι.f) ∧ Q.le y c ∧ Q.lt1 x c := by
  intro x hx hax hxb y hy hxy
  by_cases hyb : Q.le y (b.map ι.f)
  · have hay : Q.le (a.map ι.f) y := by
      rcases hax with rfl | h1
      · exact Or.inr (Q.lt1_lt hxy)
      · exact Or.inr (llt_trans h1 (Q.lt1_lt hxy))
    exact ⟨y, hy, hay, hyb, Or.inl rfl, hxy⟩
  · have hby : Llt (b.map ι.f) y := by
      rcases llt_trichotomous y (b.map ι.f) with hlt | heq | hgt
      · exact (hyb (Or.inr hlt)).elim
      · exact (hyb (Or.inl heq)).elim
      · exact hgt
    have hx_lt_b : Llt x (b.map ι.f) := by
      rcases hxb with rfl | hlt
      · exfalso
        obtain ⟨c, hcP, hbc_le, hbc_lt1⟩ := generates_isCorrect hgen b hb y hy hxy
        have hbcP : P.lt1 b c := (ι.map_lt1_iff b hb c hcP).mpr hbc_lt1
        obtain ⟨d, _, _, hdb, hcd, _⟩ := hcorr b hb hab (Or.inl rfl) c hcP hbcP
        have hbd : Llt b d := by
          rcases hcd with rfl | hlt1
          · exact P.lt1_lt hbcP
          · exact llt_trans (P.lt1_lt hbcP) hlt1
        rcases hdb with hdeq | hlt2
        · subst hdeq; exact llt_irrefl _ hbd
        · exact llt_irrefl _ (llt_trans hbd hlt2)
      · exact hlt
    have hxb1 : Q.lt1 x (b.map ι.f) := Q.lt1_respect hx_lt_b hby hxy
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (generates_lt1_left_mem hgen hb hxb1)
    obtain ⟨c0, hc0, hyc0, hxc0⟩ := generates_isCorrect hgen x0 hx0 y hy hxy
    have hx0c0 : P.lt1 x0 c0 := (ι.map_lt1_iff x0 hx0 c0 hc0).mpr hxc0
    have hax0 : P.le a x0 := by
      rcases hax with heq | hlt
      · exact Or.inl (List.map_injective_iff.mpr ι.f.injective heq)
      · exact Or.inr (ι.map_llt_iff.mpr hlt)
    have hx0b : P.le x0 b := by
      rcases hxb with heq | hlt
      · exact Or.inl (List.map_injective_iff.mpr ι.f.injective heq)
      · exact Or.inr (ι.map_llt_iff.mpr hlt)
    obtain ⟨d, _, _, hdb, hc0d, _⟩ := hcorr x0 hx0 hax0 hx0b c0 hc0 hx0c0
    have hbc0 : Llt (b.map ι.f) (c0.map ι.f) := by
      rcases hyc0 with rfl | hlt
      · exact hby
      · exact llt_trans hby hlt
    have hbd : Llt b d := by
      have hbc0P : Llt b c0 := ι.map_llt_iff.mpr hbc0
      rcases hc0d with rfl | hlt
      · exact hbc0P
      · exact llt_trans hbc0P hlt
    exfalso
    rcases hdb with hdeq | hlt
    · subst hdeq; exact llt_irrefl _ hbd
    · exact llt_irrefl _ (llt_trans hbd hlt)

end Order1Pattern

/-! ### 6. Sub-`ε₀` Corroboration via `R1Calculator` (`by decide`) -/

section SubEps0Checks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAddOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero
private def oOmegaSqAddTwo : ONote := ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero)

theorem r1_calc_endpoint_zero :
    endpoint oZero = oZero := by decide

theorem r1_calc_endpoint_one :
    endpoint oOne = oOne := by decide

theorem r1_calc_endpoint_omega :
    endpoint oOmega = oOmegaAddOne := by decide

theorem r1_calc_interval_omega_to_omega_add_one :
    intervalCheck (⟨oOmega, by decide⟩ : NONote) (⟨oOmegaAddOne, by decide⟩ : NONote) = true := by
  decide

theorem r1_calc_endpoint_omega_sq :
    endpoint oOmegaSq = oOmegaSqAddTwo := by decide

end SubEps0Checks

#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.exists_simpleExt
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExt_iso_unique
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExtIncl_isClosed
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExtIncl_lt1_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExtIncl_lt1_left_mem
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExt_mcPat_eq
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExt_no_new_indec
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.simpleExtIncl_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.refl_lt1_of_mem_left
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.refl_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.refl_lt1_mem_left
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.immExt_closed
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.isCorrect_trans
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.isCorrect_of_trans
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.isCorrect_union_sets
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.generates_of_subpattern
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.exactGen_closed
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.exactGen_lt1_left_mem
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.generates_lt1_left_mem
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.exactGen_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.generates_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.Order1Pattern.generates_interval_isCorrect
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.r1_calc_endpoint_zero
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.r1_calc_endpoint_one
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.r1_calc_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.r1_calc_interval_omega_to_omega_add_one
#print axioms LogicUnity.CrossRepo.RnCarlson2001Order1Patterns.r1_calc_endpoint_omega_sq
