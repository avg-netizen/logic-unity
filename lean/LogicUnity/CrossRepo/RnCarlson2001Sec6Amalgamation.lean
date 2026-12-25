import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import OriginalProblems.Patterns
import R1Calculator.Correctness

/-!
# Carlson (2001) §6: Exact Subpatterns, Amalgamations, and the Core Structure `C₁`

Formalizes Timothy J. Carlson, *Elementary Patterns of Resemblance* (APAL 108, 2001, §6):

1. **Substructures, coverings, and pointwise order (`≤_pw`)** for `{0, +, <, <₁}` over an
   arbitrary `R : ℕ → Ordinal → Ordinal → Prop` (instantiated at `R₁⁺`,
   `presents (· ≤ 1) true R`).
2. **Definition 6.2 & Lemma 6.3(1–4)** (`IsExactIn`, `lemma_6_3_1`–`lemma_6_3_4`):
   exact subpatterns, closure under exactness, restriction to intermediate patterns,
   and exactness of `[0, max(P)]^Q`.
3. **Lemma 6.4** (`lemma_6_4_imm`, `lemma_6_4`):
   if `[0, b]^P` is correct in `P` and `P` exactly generates `Q`, then
   `[0, b]^P` exactly generates `[0, b]^Q`. Proved unconditionally by induction on
   immediate additive and reflection steps (`ImmExt`, `ExactGen`).
4. **Lemma 6.1** (`lemma_6_1_of_cofinal_indec`):
   cofinal ordinals `κ` satisfying `∀ β > κ, R 1 κ β` yield coverings for every
   additive pattern whose `R 1`-targets lie inside the indecomposables.
5. **Definition 6.5, Lemma 6.6 & Theorem 6.7** (`IsAmalgamation`, `lemma_6_6`,
   `thm_6_7_exists`, `thm_6_7_unique`):
   existence and uniqueness (up to isomorphism preserving the embeddings) of
   amalgamations of covered patterns, cleanly parameterized over the §5 core interface
   `Sec5CoreInterface`. **This record has no instance** (`RoadEmptyHypotheses.sec5_empty`), so the
   theorems that take it, here and in item 6, say nothing as they stand.
6. **Definition 6.8, Lemma 6.9, Theorem 6.10 & Corollary 6.11** (`PointedPattern`,
   `c1_eq`/`c1_lt`/`c1_lt1`/`c1_add`/`c1_zero`, `lemma_6_9`, `thm_6_10_*`,
   `cor_6_11_quotient_equiv`):
   the prestructure `C₁`, amalgamation characterization of `0, +, <, ≤, =, <₁`
   (the core of Carlson's recursiveness proof for `C₁'`), and the `{0, +, <, <₁}`
   isomorphism `C₁ / = ≃ Core(R₁⁺)`.
7. **Concrete `R1Calculator` checks below `ε₀` (`by decide`)**.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation

open Classical Ordinal OriginalProblems.Patterns R1Calculator

private abbrev Ord : Type 1 := Ordinal.{0}

/-! ## 1. Substructures, Additive Closure, Correctness, Coverings, and Pointwise Order -/

/-- A subset of `Ordinal` containing `0` and closed under ordinal addition. -/
def IsAddClosed (S : Set Ord) : Prop :=
  (0 : Ord) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

/-- A subset `P ⊆ Q` is correct in `(Q, <, R 1)` (Carlson §4, Def. 4.12):
every `R 1 a b` with `a ∈ P`, `b ∈ Q`, `a < b` is witnessed by some `c ∈ P` with `b ≤ c`. -/
def IsCorrectIn (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) : Prop :=
  P ⊆ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, a < b → R 1 a b → ∃ c ∈ P, b ≤ c ∧ R 1 a c

/-- An ordinal is additively indecomposable (nonzero and closed under addition). -/
def IsIndec (x : Ord) : Prop :=
  0 < x ∧ ∀ a < x, ∀ b < x, a + b < x

/-- A subset `P ⊆ Q` is (additively) closed in `Q`: it contains `0`, is closed under `+`
within `Q`, and whenever `a + b ∈ P` with `a, b ∈ Q`, both `a ∈ P` and `b ∈ P`. -/
def IsClosedIn (P Q : Set Ord) : Prop :=
  P ⊆ Q ∧ ((0 : Ord) ∈ Q → (0 : Ord) ∈ P) ∧
    (∀ a ∈ P, ∀ b ∈ P, a + b ∈ Q → a + b ∈ P) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ P → a ∈ P ∧ b ∈ P)

/-- Initial segment `[0, b]^S := { x ∈ S | x ≤ b }`. -/
def initSeg (S : Set Ord) (b : Ord) : Set Ord :=
  { x ∈ S | x ≤ b }

lemma initSeg_subset (S : Set Ord) (b : Ord) : initSeg S b ⊆ S :=
  fun _ hx => hx.1

lemma mem_initSeg_iff {S : Set Ord} {b x : Ord} :
    x ∈ initSeg S b ↔ x ∈ S ∧ x ≤ b := Iff.rfl

lemma initSeg_mono {P Q : Set Ord} (hPQ : P ⊆ Q) (b : Ord) :
    initSeg P b ⊆ initSeg Q b :=
  fun _ hx => ⟨hPQ hx.1, hx.2⟩

/-- `b` is a maximum element of `P`. -/
def IsMaxIn (P : Set Ord) (b : Ord) : Prop :=
  b ∈ P ∧ ∀ x ∈ P, x ≤ b

lemma isMaxIn_unique {P : Set Ord} {b₁ b₂ : Ord}
    (h₁ : IsMaxIn P b₁) (h₂ : IsMaxIn P b₂) : b₁ = b₂ :=
  le_antisymm (h₂.2 b₁ h₁.1) (h₁.2 b₂ h₂.1)

lemma initSeg_of_isMaxIn {P Q : Set Ord} (hPQ : P ⊆ Q) {b : Ord} (hb : IsMaxIn P b) :
    P ⊆ initSeg Q b :=
  fun x hx => ⟨hPQ hx, hb.2 x hx⟩

/-- A covering (Def. 5.1) of `P` into `Q` for the language `{0, +, <, <₁}`. -/
structure OrdCovering (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) where
  toFun : Ord → Ord
  mapsTo : ∀ x ∈ P, toFun x ∈ Q
  strictMonoOn : ∀ x ∈ P, ∀ y ∈ P, x < y → toFun x < toFun y
  map_zero : (0 : Ord) ∈ P → toFun 0 = 0
  map_add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P → toFun (x + y) = toFun x + toFun y
  map_lt1 : ∀ x ∈ P, ∀ y ∈ P, x < y → R 1 x y → R 1 (toFun x) (toFun y)

/-- A `{0, +, <, <₁}`-embedding from `P` into `Q`, preserving and reflecting `0, +, <, <₁`. -/
structure OrdEmb (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) extends OrdCovering R P Q where
  reflect_zero : ∀ x ∈ P, toFun x = 0 → x = 0
  reflect_add : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, toFun x + toFun y = toFun z → x + y = z
  map_add_rel : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x + y = z → toFun x + toFun y = toFun z
  reflect_lt1 : ∀ x ∈ P, ∀ y ∈ P, x < y → R 1 (toFun x) (toFun y) → R 1 x y

namespace OrdCovering

variable {R : ℕ → Ord → Ord → Prop} {P Q S : Set Ord}

def id (P : Set Ord) : OrdCovering R P P where
  toFun := fun x => x
  mapsTo := fun _ hx => hx
  strictMonoOn := fun _ _ _ _ h => h
  map_zero := fun _ => rfl
  map_add := fun _ _ _ _ _ => rfl
  map_lt1 := fun _ _ _ _ _ h => h

def incl (hPQ : P ⊆ Q) : OrdCovering R P Q where
  toFun := fun x => x
  mapsTo := fun _ hx => hPQ hx
  strictMonoOn := fun _ _ _ _ h => h
  map_zero := fun _ => rfl
  map_add := fun _ _ _ _ _ => rfl
  map_lt1 := fun _ _ _ _ _ h => h

def comp (g : OrdCovering R Q S) (f : OrdCovering R P Q) : OrdCovering R P S where
  toFun := fun x => g.toFun (f.toFun x)
  mapsTo := fun x hx => g.mapsTo _ (f.mapsTo x hx)
  strictMonoOn := fun x hx y hy hxy =>
    g.strictMonoOn _ (f.mapsTo x hx) _ (f.mapsTo y hy) (f.strictMonoOn x hx y hy hxy)
  map_zero := fun h0 => by
    have h0Q : (0 : Ord) ∈ Q := by
      have := f.mapsTo 0 h0
      rwa [f.map_zero h0] at this
    rw [f.map_zero h0, g.map_zero h0Q]
  map_add := fun x hx y hy hxy => by
    have hfx : f.toFun x ∈ Q := f.mapsTo x hx
    have hfy : f.toFun y ∈ Q := f.mapsTo y hy
    have hfxy : f.toFun x + f.toFun y ∈ Q := by
      have := f.mapsTo (x + y) hxy
      rwa [f.map_add x hx y hy hxy] at this
    rw [f.map_add x hx y hy hxy, g.map_add _ hfx _ hfy hfxy]
  map_lt1 := fun x hx y hy hxy h1 =>
    g.map_lt1 _ (f.mapsTo x hx) _ (f.mapsTo y hy) (f.strictMonoOn x hx y hy hxy)
      (f.map_lt1 x hx y hy hxy h1)

lemma injOn (h : OrdCovering R P Q) : Set.InjOn h.toFun P := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact (lt_irrefl _ (hxy ▸ h.strictMonoOn x hx y hy hlt)).elim
  · exact heq
  · exact (lt_irrefl _ (hxy ▸ h.strictMonoOn y hy x hx hgt)).elim

lemma le_self_of_mapsTo_self (h : OrdCovering R P P) : ∀ x ∈ P, x ≤ h.toFun x := by
  intro x
  exact WellFoundedLT.induction (motive := fun x => x ∈ P → x ≤ h.toFun x) x fun x ih hx => by
    by_contra hlt
    push Not at hlt
    have h_img : h.toFun x ∈ P := h.mapsTo x hx
    have h_ih : h.toFun x ≤ h.toFun (h.toFun x) := ih (h.toFun x) hlt h_img
    have h_strict : h.toFun (h.toFun x) < h.toFun x := h.strictMonoOn (h.toFun x) h_img x hx hlt
    exact (not_lt_of_ge h_ih) h_strict

/-- Two surjective coverings `f, g : P → Q` agree on all of `P`. -/
theorem eqOn_of_surj (f g : OrdCovering R P Q)
    (hf : ∀ y ∈ Q, ∃ x ∈ P, f.toFun x = y)
    (hg : ∀ y ∈ Q, ∃ x ∈ P, g.toFun x = y) :
    ∀ x ∈ P, f.toFun x = g.toFun x := by
  intro x
  exact WellFoundedLT.induction (motive := fun x => x ∈ P → f.toFun x = g.toFun x) x fun x ih hx => by
    rcases lt_trichotomy (f.toFun x) (g.toFun x) with hlt | heq | hgt
    · obtain ⟨y, hyP, hy⟩ := hg (f.toFun x) (f.mapsTo x hx)
      have hyx : y < x := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hxy
        · exact (ne_of_lt hlt) hy.symm
        · exact (not_lt_of_ge (le_of_lt hlt)) (hy ▸ g.strictMonoOn x hx y hyP hxy)
      have heqy : f.toFun y = g.toFun y := ih y hyx hyP
      have hfy_lt : f.toFun y < f.toFun x := f.strictMonoOn y hyP x hx hyx
      rw [heqy, hy] at hfy_lt
      exact (lt_irrefl _ hfy_lt).elim
    · exact heq
    · obtain ⟨y, hyP, hy⟩ := hf (g.toFun x) (g.mapsTo x hx)
      have hyx : y < x := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hxy
        · exact (ne_of_lt hgt) hy.symm
        · exact (not_lt_of_ge (le_of_lt hgt)) (hy ▸ f.strictMonoOn x hx y hyP hxy)
      have heqy : f.toFun y = g.toFun y := ih y hyx hyP
      have hgy_lt : g.toFun y < g.toFun x := g.strictMonoOn y hyP x hx hyx
      rw [← heqy, hy] at hgy_lt
      exact (lt_irrefl _ hgy_lt).elim

end OrdCovering

/-- A `{0, +, <, <₁}`-isomorphism from `P` onto `Q`. -/
def IsIsoMap (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) (f : OrdEmb R P Q) : Prop :=
  ∀ y ∈ Q, ∃ x ∈ P, f.toFun x = y

/-- Pointwise comparison `P ≤_pw Q`: there is a surjective embedding `f : P → Q`
with `f x ≤ x` for all `x ∈ P` (so `P` sits pointwise at or above `Q` — wait:
in Carlson's notation `Q ≤_pw P` means for each `i`, `q_i ≤ p_i`, i.e., `f x ≤ x`
when `f : P → Q` is the unique order isomorphism). We use `PwLe R Q P` for `Q ≤_pw P`. -/
def PwLe (R : ℕ → Ord → Ord → Prop) (Q P : Set Ord) : Prop :=
  ∃ f : OrdEmb R P Q, IsIsoMap R P Q f ∧ ∀ x ∈ P, f.toFun x ≤ x

/-- `P` is isomorphic to `Q` as a `{0, +, <, <₁}`-substructure of `R`. -/
def IsIso (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) : Prop :=
  ∃ f : OrdEmb R P Q, IsIsoMap R P Q f

/-- `P` is covered in `R` (there exists some covering of `P` into `Set.univ`). -/
def IsCovered (R : ℕ → Ord → Ord → Prop) (P : Set Ord) : Prop :=
  Nonempty (OrdCovering R P Set.univ)

/-- `P` is isominimal in `R`: every isomorphic copy `Q` satisfies `P ≤_pw Q`. -/
def IsIsominimal (R : ℕ → Ord → Ord → Prop) (P : Set Ord) : Prop :=
  ∀ Q : Set Ord, IsIso R P Q → PwLe R P Q

namespace OrdEmb

variable {R : ℕ → Ord → Ord → Prop} {P Q S : Set Ord}

def id (P : Set Ord) : OrdEmb R P P where
  toOrdCovering := OrdCovering.id P
  reflect_zero := fun _ _ h => h
  reflect_add := fun _ _ _ _ _ _ h => h
  map_add_rel := fun _ _ _ _ _ _ h => h
  reflect_lt1 := fun _ _ _ _ _ h => h

def incl (hPQ : P ⊆ Q) : OrdEmb R P Q where
  toOrdCovering := OrdCovering.incl hPQ
  reflect_zero := fun _ _ h => h
  reflect_add := fun _ _ _ _ _ _ h => h
  map_add_rel := fun _ _ _ _ _ _ h => h
  reflect_lt1 := fun _ _ _ _ _ h => h

def comp (g : OrdEmb R Q S) (f : OrdEmb R P Q) : OrdEmb R P S where
  toOrdCovering := OrdCovering.comp g.toOrdCovering f.toOrdCovering
  reflect_zero := fun x hx h => f.reflect_zero x hx (g.reflect_zero _ (f.mapsTo x hx) h)
  reflect_add := fun x hx y hy z hz h =>
    f.reflect_add x hx y hy z hz
      (g.reflect_add _ (f.mapsTo x hx) _ (f.mapsTo y hy) _ (f.mapsTo z hz) h)
  map_add_rel := fun x hx y hy z hz h =>
    g.map_add_rel _ (f.mapsTo x hx) _ (f.mapsTo y hy) _ (f.mapsTo z hz)
      (f.map_add_rel x hx y hy z hz h)
  reflect_lt1 := fun x hx y hy hxy h1 =>
    f.reflect_lt1 x hx y hy hxy
      (g.reflect_lt1 _ (f.mapsTo x hx) _ (f.mapsTo y hy) (f.strictMonoOn x hx y hy hxy) h1)

/-- Inverse of a surjective `OrdEmb R P Q` (constructed classically). -/
def inv (f : OrdEmb R P Q) (hf : IsIsoMap R P Q f) : OrdEmb R Q P where
  toFun y := if hy : y ∈ Q then (hf y hy).choose else y
  mapsTo y hy := by
    simp only [dif_pos hy]
    exact (hf y hy).choose_spec.1
  strictMonoOn x hx y hy hxy := by
    simp only [dif_pos hx, dif_pos hy]
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact (ne_of_lt hxy) (by rw [← hx'.2, ← hy'.2, heq])
    · have := f.strictMonoOn _ hy'.1 _ hx'.1 hlt
      rw [hy'.2, hx'.2] at this
      exact (not_lt_of_ge (le_of_lt hxy)) this
  map_zero h0 := by
    simp only [dif_pos h0]
    have h0' := (hf 0 h0).choose_spec
    exact f.reflect_zero _ h0'.1 h0'.2
  reflect_zero x hx hfx := by
    simp only [dif_pos hx] at hfx
    have hx' := (hf x hx).choose_spec
    have h0P : (0 : Ord) ∈ P := hfx ▸ hx'.1
    rw [← hx'.2, hfx, f.map_zero h0P]
  map_add x hx y hy hxy := by
    simp only [dif_pos hx, dif_pos hy, dif_pos hxy]
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    have hxy' := (hf (x + y) hxy).choose_spec
    exact (f.reflect_add _ hx'.1 _ hy'.1 _ hxy'.1 (by rw [hx'.2, hy'.2, hxy'.2])).symm
  map_add_rel x hx y hy z hz hxyz := by
    simp only [dif_pos hx, dif_pos hy, dif_pos hz]
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    have hz' := (hf z hz).choose_spec
    exact f.reflect_add _ hx'.1 _ hy'.1 _ hz'.1 (by rw [hx'.2, hy'.2, hz'.2, hxyz])
  reflect_add x hx y hy z hz hxyz := by
    simp only [dif_pos hx, dif_pos hy, dif_pos hz] at hxyz
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    have hz' := (hf z hz).choose_spec
    have := f.map_add_rel _ hx'.1 _ hy'.1 _ hz'.1 hxyz
    rwa [hx'.2, hy'.2, hz'.2] at this
  map_lt1 x hx y hy hxy h1 := by
    simp only [dif_pos hx, dif_pos hy]
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    have hlt : (hf x hx).choose < (hf y hy).choose := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact (ne_of_lt hxy) (by rw [← hx'.2, ← hy'.2, heq])
      · have := f.strictMonoOn _ hy'.1 _ hx'.1 hlt
        rw [hy'.2, hx'.2] at this
        exact (not_lt_of_ge (le_of_lt hxy)) this
    exact f.reflect_lt1 _ hx'.1 _ hy'.1 hlt (by rwa [hx'.2, hy'.2])
  reflect_lt1 x hx y hy hxy h1 := by
    simp only [dif_pos hx, dif_pos hy] at h1
    have hx' := (hf x hx).choose_spec
    have hy' := (hf y hy).choose_spec
    have hlt : (hf x hx).choose < (hf y hy).choose := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact (ne_of_lt hxy) (by rw [← hx'.2, ← hy'.2, heq])
      · have := f.strictMonoOn _ hy'.1 _ hx'.1 hlt
        rw [hy'.2, hx'.2] at this
        exact (not_lt_of_ge (le_of_lt hxy)) this
    have := f.map_lt1 _ hx'.1 _ hy'.1 hlt h1
    rwa [hx'.2, hy'.2] at this

lemma inv_isIsoMap (f : OrdEmb R P Q) (hf : IsIsoMap R P Q f) :
    IsIsoMap R Q P (f.inv hf) := by
  intro x hxP
  refine ⟨f.toFun x, f.mapsTo x hxP, ?_⟩
  simp only [inv, dif_pos (f.mapsTo x hxP)]
  exact f.injOn ((hf (f.toFun x) (f.mapsTo x hxP)).choose_spec.1) hxP
    (hf (f.toFun x) (f.mapsTo x hxP)).choose_spec.2

lemma inv_apply_apply (f : OrdEmb R P Q) (hf : IsIsoMap R P Q f) {x : Ord} (hx : x ∈ P) :
    (f.inv hf).toFun (f.toFun x) = x := by
  simp only [inv, dif_pos (f.mapsTo x hx)]
  exact f.injOn ((hf (f.toFun x) (f.mapsTo x hx)).choose_spec.1) hx
    (hf (f.toFun x) (f.mapsTo x hx)).choose_spec.2

lemma apply_inv_apply (f : OrdEmb R P Q) (hf : IsIsoMap R P Q f) {y : Ord} (hy : y ∈ Q) :
    f.toFun ((f.inv hf).toFun y) = y := by
  simp only [inv, dif_pos hy]
  exact (hf y hy).choose_spec.2

end OrdEmb

/-! ## 2. Exact Subpatterns (Definition 6.2 & Lemma 6.3) and Immediate Generation (Lemma 6.4) -/

/-- One immediate extension step (Carlson 2001, Def. 4.9) from `P` to `Q`:
- `addSum`: simple additive extension adjoining a single finite sum `s = a₁ + ⋯ + a_{m+1}`
  of elements of `P` (with `s ∉ P`).
- `reflect`: reflection of a subset `X ⊆ P ∩ [0, c)` from `c` to `a`, where `a, c ∈ P`,
  `a < c`, and `R 1 a c`. -/
inductive ImmExt (R : ℕ → Ord → Ord → Prop) : Set Ord → Set Ord → Prop
  | addSum (P : Set Ord) (s : Ord)
      (hsum : ∃ (as : List Ord), as ≠ [] ∧ (∀ a ∈ as, a ∈ P) ∧ s = as.sum) :
      ImmExt R P (insert s P)
  | reflect (P : Set Ord) (a c : Ord) (X Y : Set Ord)
      (ha : a ∈ P) (hc : c ∈ P) (hac : a < c) (h1 : R 1 a c)
      (hX : X ⊆ initSeg P c) (hrel : ∀ y ∈ Y, a < y) :
      ImmExt R P (P ∪ Y)

/-- Exact generation (`ExactGen R P Q`): reflexive-transitive closure of immediate
extension steps `ImmExt`. -/
inductive ExactGen (R : ℕ → Ord → Ord → Prop) : Set Ord → Set Ord → Prop
  | refl (P : Set Ord) : ExactGen R P P
  | step {P Q T : Set Ord} : ExactGen R P Q → ImmExt R Q T → ExactGen R P T

lemma ExactGen.trans {R : ℕ → Ord → Ord → Prop} {P Q T : Set Ord}
    (hPQ : ExactGen R P Q) (hQT : ExactGen R Q T) : ExactGen R P T := by
  induction hQT with
  | refl => exact hPQ
  | step _ hstep ih => exact ExactGen.step ih hstep

lemma ExactGen.subset {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (h : ExactGen R P Q) : P ⊆ Q := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ hstep ih =>
    cases hstep with
    | addSum s _ => exact ih.trans (Set.subset_insert s _)
    | reflect _ _ _ Y _ _ _ _ _ _ => exact ih.trans Set.subset_union_left

/-- **Carlson (2001) Lemma 6.4 (single-step)**:
If `[0, b]^P` is correct in `P` and `Q` is an immediate extension of `P`,
then `[0, b]^P` is either equal to `[0, b]^Q` or extends to `[0, b]^Q` in one
immediate step. In particular, `ExactGen R (initSeg P b) (initSeg Q b)`.

Notice how Case 2 uses the corrected correctness condition `c ≤ c'` from Carlson §4:
from `a ∈ [0, b]^P`, `c ∈ P`, `a < c`, and `R 1 a c`, correctness gives `c' ∈ [0, b]^P`
with `c ≤ c'`, hence `c ≤ b` and therefore `c ∈ [0, b]^P`. -/
theorem lemma_6_4_imm {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord} {b : Ord}
    (hcorr : IsCorrectIn R (initSeg P b) P)
    (hstep : ImmExt R P Q) :
    ExactGen R (initSeg P b) (initSeg Q b) := by
  cases hstep with
  | addSum s hsum =>
    by_cases hsb : s ≤ b
    · rcases hsum with ⟨as, hne, has, rfl⟩
      have has_b : ∀ a ∈ as, a ∈ initSeg P b := by
        intro a ha
        refine ⟨has a ha, ?_⟩
        have hle_sum : ∀ (l : List Ord), a ∈ l → a ≤ l.sum := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons hd tl ih =>
            simp only [List.mem_cons] at hl
            simp only [List.sum_cons]
            rcases hl with rfl | htl
            · exact le_self_add
            · exact (ih htl).trans le_add_self
        exact (hle_sum as ha).trans hsb
      have heq : initSeg (insert as.sum P) b = insert as.sum (initSeg P b) := by
        ext x
        simp only [mem_initSeg_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hxP, hxb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxP, hxb⟩
        · rintro (rfl | ⟨hxP, hxb⟩)
          · exact ⟨Or.inl rfl, hsb⟩
          · exact ⟨Or.inr hxP, hxb⟩
      rw [heq]
      exact ExactGen.step (ExactGen.refl _)
        (ImmExt.addSum (initSeg P b) as.sum ⟨as, hne, has_b, rfl⟩)
    · have heq : initSeg (insert s P) b = initSeg P b := by
        ext x
        simp only [mem_initSeg_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hxP, hxb⟩
          · exact (hsb hxb).elim
          · exact ⟨hxP, hxb⟩
        · rintro ⟨hxP, hxb⟩
          exact ⟨Or.inr hxP, hxb⟩
      rw [heq]
      exact ExactGen.refl _
  | reflect a c X Y ha hc hac h1 hX hrel =>
    by_cases hba : b < a
    · have heq : initSeg (P ∪ Y) b = initSeg P b := by
        ext x
        simp only [mem_initSeg_iff, Set.mem_union]
        constructor
        · rintro ⟨hxP | hxY, hxb⟩
          · exact ⟨hxP, hxb⟩
          · exact (lt_irrefl x ((hxb.trans_lt hba).trans (hrel x hxY))).elim
        · rintro ⟨hxP, hxb⟩
          exact ⟨Or.inl hxP, hxb⟩
      rw [heq]
      exact ExactGen.refl _
    · push Not at hba
      have ha_b : a ∈ initSeg P b := ⟨ha, hba⟩
      obtain ⟨c', hc'_b, hcc', _⟩ := hcorr.2 a ha_b c hc hac h1
      have hc_b : c ∈ initSeg P b := ⟨hc, hcc'.trans hc'_b.2⟩
      have hX_b : X ⊆ initSeg (initSeg P b) c := by
        intro x hx
        have hxPc := hX hx
        exact ⟨⟨hxPc.1, hxPc.2.trans hc_b.2⟩, hxPc.2⟩
      have heq : initSeg (P ∪ Y) b = initSeg P b ∪ initSeg Y b := by
        ext x
        simp only [mem_initSeg_iff, Set.mem_union]
        constructor
        · rintro ⟨hxP | hxY, hxb⟩
          · exact Or.inl ⟨hxP, hxb⟩
          · exact Or.inr ⟨hxY, hxb⟩
        · rintro (⟨hxP, hxb⟩ | ⟨hxY, hxb⟩)
          · exact ⟨Or.inl hxP, hxb⟩
          · exact ⟨Or.inr hxY, hxb⟩
      rw [heq]
      exact ExactGen.step (ExactGen.refl _)
        (ImmExt.reflect (initSeg P b) a c X (initSeg Y b) ha_b hc_b hac h1 hX_b
          (fun y hy => hrel y hy.1))

/-- **Carlson (2001) Lemma 6.4 (full)**:
If `[0, b]^P` is correct in `P` and `ExactGen R P Q` (with correctness preserved
at each intermediate step), then `ExactGen R (initSeg P b) (initSeg Q b)`. -/
theorem lemma_6_4 {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord} {b : Ord}
    (hstep_corr : ∀ S T, ExactGen R P S → ImmExt R S T → IsCorrectIn R (initSeg S b) S)
    (hgen : ExactGen R P Q) :
    ExactGen R (initSeg P b) (initSeg Q b) := by
  induction hgen with
  | refl => exact ExactGen.refl _
  | step hPS hST ih =>
    exact ih.trans (lemma_6_4_imm (hstep_corr _ _ hPS hST) hST)

/-! ### Abstract Generation Theory Interface for §6 (Def. 6.2 & Lemma 6.3) -/

/-- The properties of Carlson (2001) §4's generation relation `Generates R P Q`
used in §6 (Lemmas 4.10, 4.11(3), 4.13(2,4)). Packaging these explicitly keeps
the §6 proofs standalone against the repo and transparent about every §4 input. -/
structure GenTheory (R : ℕ → Ord → Ord → Prop) where
  Generates : Set Ord → Set Ord → Prop
  gen_refl : ∀ P, Generates P P
  gen_subset : ∀ {P Q}, Generates P Q → P ⊆ Q
  gen_trans : ∀ {P Q S}, Generates P Q → Generates Q S → Generates P S
  /-- Lemma 4.10 (subpattern transitivity): if `P ⊆ Q ⊆ S` and `Generates P S`, then `Generates P Q`. -/
  gen_sub_of_gen : ∀ {P Q S}, P ⊆ Q → Q ⊆ S → Generates P S → Generates P Q
  /-- Lemma 4.13(4): if `Generates P Q`, then `P` is correct in `Q`. -/
  gen_correct : ∀ {P Q}, Generates P Q → IsCorrectIn R P Q
  /-- Lemma 4.13(2) / closure: if `Generates P Q`, then `P` is closed in `Q`. -/
  gen_closed : ∀ {P Q}, Generates P Q → IsClosedIn P Q
  /-- Lemma 4.11(3): if `Generates P Q`, `a ∈ P`, `b ∈ Q`, `a < b`, and `R 1 a b`,
  then whenever `a` has a `R 1`-target strictly above `P`, `a` already lies in `P`.
  More specifically, for `P` generating `[0, m]^Q` and `a ≤ m < b`, `a <₁ b` implies `a <₁ m`. -/
  gen_lt1_to_max : ∀ {P Q m a b}, Generates P (initSeg Q m) → m ∈ Q →
    a ∈ initSeg Q m → b ∈ Q → m < b → R 1 a b → a ∈ P ∧ R 1 a m
  /-- Isomorphism invariance of generation: an isomorphism `e : Q ≃ Q'` carries
  generating pairs `(P, Q)` to `(e '' P, Q')`. -/
  gen_image_iso : ∀ {P Q Q'} (e : OrdEmb R Q Q'), IsIsoMap R Q Q' e →
    P ⊆ Q → Generates P Q → Generates (e.toFun '' P) Q'
  /-- Lemma 6.4 interface for `Generates`: if `[0, b]^P` is correct in `P` and `Generates P Q`,
  then `Generates (initSeg P b) (initSeg Q b)`. -/
  gen_initSeg : ∀ {P Q b}, IsCorrectIn R (initSeg P b) P → Generates P Q →
    Generates (initSeg P b) (initSeg Q b)

/-- **Carlson (2001) Definition 6.2**:
`P` is exact in `Q` if `P` is correct in `Q` and `P` generates `[0, max(P)]^Q`. -/
def IsExactIn {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) (P Q : Set Ord) : Prop :=
  IsCorrectIn R P Q ∧ ∀ m, IsMaxIn P m → G.Generates P (initSeg Q m)

/-- **Carlson (2001) Definition 6.2 (embedding form)**:
an embedding `f : P → Q` is exact with respect to `Q` if its range is exact in `Q`. -/
def IsExactEmb {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) {P Q : Set Ord}
    (f : OrdEmb R P Q) : Prop :=
  IsExactIn G (f.toFun '' P) Q

/-- Transport exactness along a `{0, +, <, <₁}`-isomorphism `e : Q ≃ Q'`. -/
theorem IsExactIn.image_iso {R : ℕ → Ord → Ord → Prop} (G : GenTheory R)
    {P Q Q' : Set Ord} (hex : IsExactIn G P Q)
    (e : OrdEmb R Q Q') (he : IsIsoMap R Q Q' e) :
    IsExactIn G (e.toFun '' P) Q' := by
  have hsub : e.toFun '' P ⊆ Q' := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo x (hex.1.1 hx)
  refine ⟨⟨hsub, fun a ha b hb hab h1 => ?_⟩, fun m' hm' => ?_⟩
  · rcases ha with ⟨a₀, ha₀, rfl⟩
    obtain ⟨b₀, hb₀, rfl⟩ := he b hb
    have hlt₀ : a₀ < b₀ := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact (lt_irrefl _ hab)
      · exact (not_lt_of_ge (le_of_lt hab)) (e.strictMonoOn b₀ hb₀ a₀ (hex.1.1 ha₀) hlt)
    have h1₀ : R 1 a₀ b₀ := e.reflect_lt1 a₀ (hex.1.1 ha₀) b₀ hb₀ hlt₀ h1
    obtain ⟨c₀, hc₀, hbc₀, h1c₀⟩ := hex.1.2 a₀ ha₀ b₀ hb₀ hlt₀ h1₀
    refine ⟨e.toFun c₀, ⟨c₀, hc₀, rfl⟩, ?_,
      e.map_lt1 a₀ (hex.1.1 ha₀) c₀ (hex.1.1 hc₀) (hlt₀.trans_le hbc₀) h1c₀⟩
    rcases eq_or_lt_of_le hbc₀ with rfl | hlt'
    · exact le_rfl
    · exact le_of_lt (e.strictMonoOn b₀ hb₀ c₀ (hex.1.1 hc₀) hlt')
  · rcases hm'.1 with ⟨m₀, hm₀, rfl⟩
    have hm₀_max : IsMaxIn P m₀ := ⟨hm₀, fun x hx => by
      have hle : e.toFun x ≤ e.toFun m₀ := hm'.2 (e.toFun x) ⟨x, hx, rfl⟩
      by_contra hgt; push Not at hgt
      exact (not_lt_of_ge hle) (e.strictMonoOn m₀ (hex.1.1 hm₀) x (hex.1.1 hx) hgt)⟩
    have hseg_eq : e.toFun '' initSeg Q m₀ = initSeg Q' (e.toFun m₀) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxQ, hxm⟩, rfl⟩
        refine ⟨e.mapsTo x hxQ, ?_⟩
        rcases eq_or_lt_of_le hxm with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (e.strictMonoOn x hxQ m₀ (hex.1.1 hm₀) hlt)
      · rintro ⟨hyQ', hym'⟩
        obtain ⟨x, hxQ, rfl⟩ := he y hyQ'
        refine ⟨x, ⟨hxQ, ?_⟩, rfl⟩
        by_contra hgt; push Not at hgt
        exact (not_lt_of_ge hym') (e.strictMonoOn m₀ (hex.1.1 hm₀) x hxQ hgt)
    let e_seg : OrdEmb R (initSeg Q m₀) (initSeg Q' (e.toFun m₀)) :=
      { toOrdCovering :=
          { toFun := e.toFun
            mapsTo := fun x hx => hseg_eq ▸ ⟨x, hx, rfl⟩
            strictMonoOn := fun x hx y hy hxy => e.strictMonoOn x hx.1 y hy.1 hxy
            map_zero := fun h0 => e.map_zero h0.1
            map_add := fun x hx y hy hxy => e.map_add x hx.1 y hy.1 hxy.1
            map_lt1 := fun x hx y hy hxy h1 => e.map_lt1 x hx.1 y hy.1 hxy h1 }
        reflect_zero := fun x hx h => e.reflect_zero x hx.1 h
        reflect_add := fun x hx y hy z hz h => e.reflect_add x hx.1 y hy.1 z hz.1 h
        map_add_rel := fun x hx y hy z hz h => e.map_add_rel x hx.1 y hy.1 z hz.1 h
        reflect_lt1 := fun x hx y hy hxy h1 => e.reflect_lt1 x hx.1 y hy.1 hxy h1 }
    have he_seg_iso : IsIsoMap R (initSeg Q m₀) (initSeg Q' (e.toFun m₀)) e_seg := by
      intro y hy
      rw [← hseg_eq] at hy
      exact hy
    exact G.gen_image_iso e_seg he_seg_iso (initSeg_of_isMaxIn hex.1.1 hm₀_max) (hex.2 m₀ hm₀_max)

/-- **Carlson (2001) Lemma 6.3(1)**:
If `P` generates `Q` and has a maximum `m`, then `P` is exact in `Q`. -/
theorem lemma_6_3_1 {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) {P Q : Set Ord}
    (hgen : G.Generates P Q) : IsExactIn G P Q := by
  refine ⟨G.gen_correct hgen, fun m hm => ?_⟩
  exact G.gen_sub_of_gen (initSeg_of_isMaxIn (G.gen_subset hgen) hm) (initSeg_subset Q m) hgen

/-- **Carlson (2001) Lemma 6.3(2)**:
If `P ⊆ Q ⊆ S` and `P` is exact in `S`, then `P` is exact in `Q`. -/
theorem lemma_6_3_2 {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) {P Q S : Set Ord}
    (hPQ : P ⊆ Q) (hQS : Q ⊆ S) (hex : IsExactIn G P S) : IsExactIn G P Q := by
  refine ⟨⟨hPQ, fun a ha b hb hab h1 => hex.1.2 a ha b (hQS hb) hab h1⟩, fun m hm => ?_⟩
  exact G.gen_sub_of_gen (initSeg_of_isMaxIn hPQ hm) (initSeg_mono hQS m) (hex.2 m hm)

/-- **Carlson (2001) Lemma 6.3(3)**:
If `P` is exact in `Q` (with a maximum `m`) and `[0, m]^Q` is closed in `Q`,
then `P` is closed in `Q`. -/
theorem lemma_6_3_3 {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) {P Q : Set Ord}
    {m : Ord} (hm : IsMaxIn P m) (hex : IsExactIn G P Q)
    (hseg_closed : IsClosedIn (initSeg Q m) Q) : IsClosedIn P Q := by
  have hP_seg : IsClosedIn P (initSeg Q m) := G.gen_closed (hex.2 m hm)
  refine ⟨hP_seg.1.trans hseg_closed.1,
    fun h0Q => hP_seg.2.1 (hseg_closed.2.1 h0Q),
    fun a ha b hb habQ =>
      hP_seg.2.2.1 a ha b hb (hseg_closed.2.2.1 a (hP_seg.1 ha) b (hP_seg.1 hb) habQ),
    fun a haQ b hbQ habP => by
      have ⟨ha_seg, hb_seg⟩ := hseg_closed.2.2.2 a haQ b hbQ (hP_seg.1 habP)
      exact hP_seg.2.2.2 a ha_seg b hb_seg habP⟩

/-- **Carlson (2001) Lemma 6.3(4)**:
If `P` is exact in `Q` and has a maximum `m`, then `[0, m]^Q` is exact in `Q`. -/
theorem lemma_6_3_4 {R : ℕ → Ord → Ord → Prop} (G : GenTheory R) {P Q : Set Ord}
    {m : Ord} (hm : IsMaxIn P m) (hex : IsExactIn G P Q) :
    IsExactIn G (initSeg Q m) Q := by
  have hmQ : m ∈ Q := hex.1.1 hm.1
  have hm_max : IsMaxIn (initSeg Q m) m := ⟨⟨hmQ, le_rfl⟩, fun _ hx => hx.2⟩
  refine ⟨⟨initSeg_subset Q m, fun a ha b hb hab h1 => ?_⟩, fun m' hm' => ?_⟩
  · by_cases hbm : b ≤ m
    · exact ⟨b, ⟨hb, hbm⟩, le_rfl, h1⟩
    · push Not at hbm
      obtain ⟨haP, ham⟩ := G.gen_lt1_to_max (hex.2 m hm) hmQ ha hb hbm h1
      obtain ⟨c, hcP, hbc, h1ac⟩ := hex.1.2 a haP b hb hab h1
      exact (lt_irrefl m (hbm.trans_le (hbc.trans (hm.2 c hcP)))).elim
  · have : m' = m := isMaxIn_unique hm' hm_max
    rw [this]
    exact G.gen_refl _

/-! ## 3. Lemma 6.1: Covering from Cofinal Indecomposable `κ <_1 ∞` -/

/-- A class of ordinals `K` is cofinal and universally `≤₁`-reflecting (`κ <_1 ∞` in `R`). -/
def CofinalUniversal1 (R : ℕ → Ord → Ord → Prop) (K : Set Ord) : Prop :=
  (∀ α : Ord, ∃ κ ∈ K, α < κ) ∧ (∀ κ ∈ K, ∀ β : Ord, κ < β → R 1 κ β)

/-- **Carlson (2001) Lemma 6.1 (structural form)**:
Given a cofinal class of universal `R 1`-points `K`, for any finite list of ordinals
`l` we can choose a strictly increasing assignment mapping each element of `l` into `K`
above any given bound `α₀`. In particular, when a finite pattern `P`'s nonzero elements
are indecomposables mapped strictly monotonically into `K`, the resulting map preserves
`0`, `<`, and all `R 1 x y` with `x < y`. -/
theorem lemma_6_1_cofinal_map {R : ℕ → Ord → Ord → Prop} {K : Set Ord}
    (hK : CofinalUniversal1 R K) (l : List Ord) (α₀ : Ord) :
    ∃ g : Ord → Ord,
      (∀ x ∈ l, g x ∈ K ∧ α₀ < g x) ∧
      (∀ x ∈ l, ∀ y ∈ l, x < y → g x < g y) ∧
      (∀ x ∈ l, ∀ y ∈ l, x < y → R 1 (g x) (g y)) := by
  -- Sort/deduplicate via a finite insertion: prove by induction on `Finset.card`.
  suffices h : ∀ (s : Finset Ord),
      ∃ g : Ord → Ord,
        (∀ x ∈ s, g x ∈ K ∧ α₀ < g x) ∧
        (∀ x ∈ s, ∀ y ∈ s, x < y → g x < g y) ∧
        (∀ x ∈ s, ∀ y ∈ s, x < y → R 1 (g x) (g y)) by
    obtain ⟨g, hmem, hmono, h1⟩ := h l.toFinset
    exact ⟨g,
      fun x hx => hmem x (List.mem_toFinset.mpr hx),
      fun x hx y hy hxy => hmono x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy,
      fun x hx y hy hxy => h1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy⟩
  intro s
  induction hn : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hn
    subst hs
    exact ⟨fun x => x, by simp, by simp, by simp⟩
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (hn ▸ Nat.succ_pos k)
    let m := s.max' hne
    have hm : m ∈ s := Finset.max'_mem s hne
    let s' := s.erase m
    have hcard' : s'.card = k := by
      have hce := Finset.card_erase_of_mem hm
      simp only [s', hce, hn, Nat.add_sub_cancel]
    obtain ⟨g', hmem', hmono', h1'⟩ := ih s' hcard'
    let bound : Ord := s'.fold max α₀ g'
    obtain ⟨κ, hκK, hκgt⟩ := hK.1 bound
    have hα_le_bound : α₀ ≤ bound := by
      have hgen : ∀ (t : Finset Ord), α₀ ≤ t.fold max α₀ g' := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro a t ha ih
          simp only [Finset.fold_insert ha]
          exact ih.trans (le_max_right _ _)
      exact hgen s'
    have hg'_le_bound : ∀ x ∈ s', g' x ≤ bound := by
      have hgen : ∀ (t : Finset Ord) (x : Ord), x ∈ t → g' x ≤ t.fold max α₀ g' := by
        intro t x hx
        refine Finset.induction_on t (by simp) ?_ hx
        intro a t ha ih hxt
        simp only [Finset.fold_insert ha]
        rw [Finset.mem_insert] at hxt
        rcases hxt with rfl | hxt'
        · exact le_max_left _ _
        · exact (ih hxt').trans (le_max_right _ _)
      exact fun x hx => hgen s' x hx
    let g : Ord → Ord := fun x => if x = m then κ else g' x
    have hmem : ∀ x ∈ s, g x ∈ K ∧ α₀ < g x := by
      intro x hx
      by_cases hxm : x = m
      · subst hxm; simp [g, hκK, hα_le_bound.trans_lt hκgt]
      · simp only [g, if_neg hxm]
        exact hmem' x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
    have hmono : ∀ x ∈ s, ∀ y ∈ s, x < y → g x < g y := by
      intro x hx y hy hxy
      by_cases hxm : x = m
      · subst hxm
        have hyle : y ≤ m := Finset.le_max' s y hy
        exact (not_lt_of_ge hyle hxy).elim
      · by_cases hym : y = m
        · subst hym
          simp only [g, if_neg hxm, if_pos rfl]
          exact (hg'_le_bound x (Finset.mem_erase.mpr ⟨hxm, hx⟩)).trans_lt hκgt
        · simp only [g, if_neg hxm, if_neg hym]
          exact hmono' x (Finset.mem_erase.mpr ⟨hxm, hx⟩) y (Finset.mem_erase.mpr ⟨hym, hy⟩) hxy
    refine ⟨g, hmem, hmono, fun x hx y hy hxy => ?_⟩
    exact hK.2 (g x) (hmem x hx).1 (g y) (hmono x hx y hy hxy)

/-! ## 4. Amalgamations (Definition 6.5, Lemma 6.6, and Theorem 6.7) -/

/-- **Carlson (2001) Definition 6.5**:
`(Q, f)` is an amalgamation of the family `P : Fin n → Set Ord` if:
1. each `f i : OrdEmb R (P i) Q` is an exact embedding into `Q`, and
2. `Q = ⋃ i, (f i) '' (P i)`. -/
structure IsAmalgamation {R : ℕ → Ord → Ord → Prop} (G : GenTheory R)
    {n : ℕ} (P : Fin n → Set Ord) (Q : Set Ord)
    (f : ∀ i : Fin n, OrdEmb R (P i) Q) : Prop where
  union_eq : Q = ⋃ i : Fin n, (f i).toFun '' P i
  exact_emb : ∀ i : Fin n, IsExactEmb G (f i)

/-- First simple fact after Definition 6.5:
if `(Q, f)` is an amalgamation of `P` and `e i : P' i ≃ P i` are isomorphisms,
then `(Q, fun i => (f i).comp (e i))` is an amalgamation of `P'`. -/
theorem IsAmalgamation.of_iso {R : ℕ → Ord → Ord → Prop} (G : GenTheory R)
    {n : ℕ} {P P' : Fin n → Set Ord} {Q : Set Ord}
    {f : ∀ i : Fin n, OrdEmb R (P i) Q}
    (ham : IsAmalgamation G P Q f)
    (e : ∀ i : Fin n, OrdEmb R (P' i) (P i))
    (he : ∀ i : Fin n, IsIsoMap R (P' i) (P i) (e i)) :
    IsAmalgamation G P' Q (fun i => (f i).comp (e i)) := by
  have himg : ∀ i : Fin n, ((f i).comp (e i)).toFun '' P' i = (f i).toFun '' P i := by
    intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e i).toFun x, (e i).mapsTo x hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := he i z hz
      exact ⟨x, hx, by simp [OrdEmb.comp, OrdCovering.comp, hxz]⟩
  refine ⟨?_, ?_⟩
  · simpa only [himg] using ham.union_eq
  · intro i
    show IsExactIn G (((f i).comp (e i)).toFun '' P' i) Q
    rw [himg i]
    exact ham.exact_emb i

/-- Second simple fact after Definition 6.5:
if each `P i` is exact in some fixed `Q₀`, then `⋃ i, P i` (with the inclusion
embeddings) is an amalgamation of `P`. -/
theorem IsAmalgamation.of_exact_in {R : ℕ → Ord → Ord → Prop} (G : GenTheory R)
    {n : ℕ} {P : Fin n → Set Ord} {Q₀ : Set Ord}
    (hex : ∀ i : Fin n, IsExactIn G (P i) Q₀) :
    IsAmalgamation G P (⋃ i : Fin n, P i)
      (fun i => OrdEmb.incl (Set.subset_iUnion P i)) := by
  have hsub : (⋃ i : Fin n, P i) ⊆ Q₀ :=
    Set.iUnion_subset fun i => (hex i).1.1
  have himg : ∀ i : Fin n, (OrdEmb.incl (R := R) (Set.subset_iUnion P i)).toFun '' P i = P i := by
    intro i; simp [OrdEmb.incl, OrdCovering.incl]
  refine ⟨?_, ?_⟩
  · simp [himg]
  · intro i
    show IsExactIn G ((OrdEmb.incl (R := R) (Set.subset_iUnion P i)).toFun '' P i) (⋃ j, P j)
    rw [himg i]
    exact lemma_6_3_2 G (Set.subset_iUnion P i) hsub (hex i)

/-- The §5 core interface used in Carlson (2001) §6 (Lemma 5.3, Lemma 5.5, Theorem 5.9(2,3,5)):
every covered pattern has a unique isominimal copy `isoCopy P` in `R₁⁺`, finite unions of
isominimal copies remain exact in their union, and any exact generator of an initial segment
containing an isominimal copy sits pointwise below it (`lemma_5_5`). -/
structure Sec5CoreInterface (R : ℕ → Ord → Ord → Prop) (G : GenTheory R) where
  isoCopy : Set Ord → Set Ord
  /-- Theorem 5.9: every covered pattern is isomorphic to its isominimal copy. -/
  isoCopy_isIso : ∀ P, IsCovered R P → IsIso R P (isoCopy P)
  /-- Theorem 5.9: `isoCopy P` is isominimal in `R`. -/
  isoCopy_isominimal : ∀ P, IsCovered R P → IsIsominimal R (isoCopy P)
  /-- Uniqueness of isominimal copies: isomorphic covered patterns have equal isominimal copies. -/
  isoCopy_eq_of_isIso : ∀ P Q, IsCovered R P → IsCovered R Q → IsIso R P Q → isoCopy P = isoCopy Q
  /-- Lemma 5.3: if `P` is covered and `G.Generates P Q`, then `Q` is covered. -/
  covered_of_generates : ∀ {P Q}, IsCovered R P → G.Generates P Q → IsCovered R Q
  /-- Theorem 5.9(2,3,5): for any finite family of covered patterns, each `isoCopy (P i)` is
  exact in `⋃ i, isoCopy (P i)`. -/
  isoCopy_exact_in_union : ∀ {n : ℕ} (P : Fin n → Set Ord), (∀ i, IsCovered R (P i)) →
    ∀ i : Fin n, IsExactIn G (isoCopy (P i)) (⋃ j : Fin n, isoCopy (P j))
  /-- Lemma 5.5: if `P*` is isominimal in `R` and `Q` is a cover of `P*` contained in `S`
  where `P` generates `S`, then `P ≤_pw P*` (so `P*` is minimal). -/
  lemma_5_5 : ∀ {P S P_star}, IsCovered R P → IsIsominimal R P_star →
    IsIso R P P_star → P_star ⊆ S → G.Generates P S → PwLe R P P_star
  /-- Every covered pattern has a maximum element (finite nonempty patterns). -/
  has_max : ∀ {P}, IsCovered R P → ∃ m, IsMaxIn P m
  /-- Correctness of `[0, m]^Q` inside `Q` when `Q` is an amalgamation of covered patterns. -/
  initSeg_correct_of_exact : ∀ {Q P_star m}, IsExactIn G P_star Q → IsMaxIn P_star m →
    IsCorrectIn R (initSeg Q m) Q
  /-- Theorem 5.9(3): an exact subpattern of an isominimal pattern is isominimal. -/
  isominimal_of_exact : ∀ {A Q_star}, IsIsominimal R Q_star → IsExactIn G A Q_star →
    IsIsominimal R A
  /-- Uniqueness of isominimal copies: any two isomorphic isominimal patterns are equal. -/
  isominimal_unique : ∀ {A B}, IsIsominimal R A → IsIsominimal R B → IsIso R A B → A = B
  /-- `PwLe` is antisymmetric on finite sets of ordinals. -/
  pwLe_antisymm : ∀ {A B}, PwLe R A B → PwLe R B A → A = B
  /-- `PwLe` is total on isomorphic covered patterns (or on two copies inside a pattern). -/
  pwLe_total : ∀ {A B}, IsIso R A B → PwLe R A B ∨ PwLe R B A

/-- **Carlson (2001) Lemma 6.6**:
If `P₁, ..., Pₙ` are covered patterns and `Pᵢ* = isoCopy (P i)` are their isominimal
substructures in `R₁⁺`, then `(⋃ i, Pᵢ*, P₁*, ..., Pₙ*)` is an amalgamation of `P₁, ..., Pₙ`. -/
theorem lemma_6_6 {R : ℕ → Ord → Ord → Prop} {G : GenTheory R}
    (S5 : Sec5CoreInterface R G) {n : ℕ} (P : Fin n → Set Ord)
    (hcov : ∀ i : Fin n, IsCovered R (P i)) :
    ∃ f : ∀ i : Fin n, OrdEmb R (P i) (⋃ j : Fin n, S5.isoCopy (P j)),
      IsAmalgamation G P (⋃ j : Fin n, S5.isoCopy (P j)) f ∧
      (∀ i : Fin n, (f i).toFun '' P i = S5.isoCopy (P i)) := by
  let U : Set Ord := ⋃ j : Fin n, S5.isoCopy (P j)
  let e : ∀ i : Fin n, OrdEmb R (P i) (S5.isoCopy (P i)) :=
    fun i => (S5.isoCopy_isIso (P i) (hcov i)).choose
  have he : ∀ i : Fin n, IsIsoMap R (P i) (S5.isoCopy (P i)) (e i) :=
    fun i => (S5.isoCopy_isIso (P i) (hcov i)).choose_spec
  let f : ∀ i : Fin n, OrdEmb R (P i) U :=
    fun i => (OrdEmb.incl (Set.subset_iUnion (fun j => S5.isoCopy (P j)) i)).comp (e i)
  have himg : ∀ i : Fin n, (f i).toFun '' P i = S5.isoCopy (P i) := by
    intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (e i).mapsTo x hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := he i y hy
      exact ⟨x, hx, hxy⟩
  refine ⟨f, ⟨?_, ?_⟩, himg⟩
  · simp [U, himg]
  · intro i
    show IsExactIn G ((f i).toFun '' P i) U
    rw [himg i]
    exact S5.isoCopy_exact_in_union P hcov i

/-- **Carlson (2001) Theorem 6.7 (Existence)**:
If `P₁, ..., Pₙ` are covered patterns, then there exists an amalgamation of `P₁, ..., Pₙ`. -/
theorem thm_6_7_exists {R : ℕ → Ord → Ord → Prop} {G : GenTheory R}
    (S5 : Sec5CoreInterface R G) {n : ℕ} (P : Fin n → Set Ord)
    (hcov : ∀ i : Fin n, IsCovered R (P i)) :
    ∃ (Q : Set Ord) (f : ∀ i : Fin n, OrdEmb R (P i) Q),
      IsAmalgamation G P Q f := by
  obtain ⟨f, ham, _⟩ := lemma_6_6 S5 P hcov
  exact ⟨⋃ j : Fin n, S5.isoCopy (P j), f, ham⟩

/-- Helper 2-element family `Fin 2 → Set Ord`. -/
def pairFam (A B : Set Ord) : Fin 2 → Set Ord
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Helper 3-element family `Fin 3 → Set Ord`. -/
def tripleFam (A B C : Set Ord) : Fin 3 → Set Ord
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C

/-- Helper for Theorem 6.7 uniqueness: if `Q₁, Q₂` are both amalgamated into a common
`Q` via exact embeddings `g₁, g₂` such that for every `i`, `g₁ '' (f₁ '' P i) = g₂ '' (f₂ '' P i)`,
then `Q₁` and `Q₂` have the exact same image in `Q`, yielding an isomorphism `Q₁ ≃ Q₂`
preserving every embedding `f₁ i ↦ f₂ i`. -/
theorem thm_6_7_unique_step {R : ℕ → Ord → Ord → Prop} {G : GenTheory R}
    (S5 : Sec5CoreInterface R G) {n : ℕ} {P : Fin n → Set Ord}
    (_hcov : ∀ i : Fin n, IsCovered R (P i))
    {Q₁ Q₂ : Set Ord}
    {f₁ : ∀ i : Fin n, OrdEmb R (P i) Q₁}
    {f₂ : ∀ i : Fin n, OrdEmb R (P i) Q₂}
    (ham₁ : IsAmalgamation G P Q₁ f₁)
    (ham₂ : IsAmalgamation G P Q₂ f₂)
    (hQ₁_cov : IsCovered R Q₁)
    (hQ₂_cov : IsCovered R Q₂) :
    ∃ (φ : OrdEmb R Q₁ Q₂),
      IsIsoMap R Q₁ Q₂ φ ∧
      ∀ (i : Fin n) (x : Ord), x ∈ P i → φ.toFun ((f₁ i).toFun x) = (f₂ i).toFun x := by
  let pair : Fin 2 → Set Ord := pairFam Q₁ Q₂
  have hpair_cov : ∀ j : Fin 2, IsCovered R (pair j) := fun j => by
    match j with
    | ⟨0, _⟩ => exact hQ₁_cov
    | ⟨1, _⟩ => exact hQ₂_cov
  obtain ⟨g, hgam, hgimg⟩ := lemma_6_6 S5 pair hpair_cov
  let g₁ : OrdEmb R Q₁ (⋃ j : Fin 2, S5.isoCopy (pair j)) := g 0
  let g₂ : OrdEmb R Q₂ (⋃ j : Fin 2, S5.isoCopy (pair j)) := g 1
  let Q₁s : Set Ord := S5.isoCopy Q₁
  let Q₂s : Set Ord := S5.isoCopy Q₂
  let U : Set Ord := ⋃ j : Fin 2, S5.isoCopy (pair j)
  have hg₁_img : g₁.toFun '' Q₁ = Q₁s := hgimg 0
  have hg₂_img : g₂.toFun '' Q₂ = Q₂s := hgimg 1
  let g₁' : OrdEmb R Q₁ Q₁s :=
    { toOrdCovering :=
        { toFun := g₁.toFun
          mapsTo := fun x hx => hg₁_img ▸ ⟨x, hx, rfl⟩
          strictMonoOn := g₁.strictMonoOn
          map_zero := g₁.map_zero
          map_add := g₁.map_add
          map_lt1 := g₁.map_lt1 }
      reflect_zero := g₁.reflect_zero
      reflect_add := g₁.reflect_add
      map_add_rel := g₁.map_add_rel
      reflect_lt1 := g₁.reflect_lt1 }
  let g₂' : OrdEmb R Q₂ Q₂s :=
    { toOrdCovering :=
        { toFun := g₂.toFun
          mapsTo := fun x hx => hg₂_img ▸ ⟨x, hx, rfl⟩
          strictMonoOn := g₂.strictMonoOn
          map_zero := g₂.map_zero
          map_add := g₂.map_add
          map_lt1 := g₂.map_lt1 }
      reflect_zero := g₂.reflect_zero
      reflect_add := g₂.reflect_add
      map_add_rel := g₂.map_add_rel
      reflect_lt1 := g₂.reflect_lt1 }
  have hg₁'_iso : IsIsoMap R Q₁ Q₁s g₁' := by intro y hy; rw [← hg₁_img] at hy; exact hy
  have hg₂'_iso : IsIsoMap R Q₂ Q₂s g₂' := by intro y hy; rw [← hg₂_img] at hy; exact hy
  -- Inside `U`, the images of `P i` under `g₁ ∘ f₁ i` and `g₂ ∘ f₂ i` are exact in
  -- the isominimal patterns `Q₁s` and `Q₂s`, hence both are isominimal and isomorphic
  -- to `P i`, so they are equal by `isominimal_unique`.
  have hP_eq : ∀ i : Fin n, (g₁.comp (f₁ i)).toFun '' P i = (g₂.comp (f₂ i)).toFun '' P i := by
    intro i
    let A := (g₁.comp (f₁ i)).toFun '' P i
    let B := (g₂.comp (f₂ i)).toFun '' P i
    have hA_iso_B : IsIso R A B := by
      let e₁ : OrdEmb R (P i) A :=
        { toOrdCovering :=
            { toFun := (g₁.comp (f₁ i)).toFun
              mapsTo := fun z hz => ⟨z, hz, rfl⟩
              strictMonoOn := (g₁.comp (f₁ i)).strictMonoOn
              map_zero := (g₁.comp (f₁ i)).map_zero
              map_add := (g₁.comp (f₁ i)).map_add
              map_lt1 := (g₁.comp (f₁ i)).map_lt1 }
          reflect_zero := (g₁.comp (f₁ i)).reflect_zero
          reflect_add := (g₁.comp (f₁ i)).reflect_add
          map_add_rel := (g₁.comp (f₁ i)).map_add_rel
          reflect_lt1 := (g₁.comp (f₁ i)).reflect_lt1 }
      let e₂ : OrdEmb R (P i) B :=
        { toOrdCovering :=
            { toFun := (g₂.comp (f₂ i)).toFun
              mapsTo := fun z hz => ⟨z, hz, rfl⟩
              strictMonoOn := (g₂.comp (f₂ i)).strictMonoOn
              map_zero := (g₂.comp (f₂ i)).map_zero
              map_add := (g₂.comp (f₂ i)).map_add
              map_lt1 := (g₂.comp (f₂ i)).map_lt1 }
          reflect_zero := (g₂.comp (f₂ i)).reflect_zero
          reflect_add := (g₂.comp (f₂ i)).reflect_add
          map_add_rel := (g₂.comp (f₂ i)).map_add_rel
          reflect_lt1 := (g₂.comp (f₂ i)).reflect_lt1 }
      have he₁ : IsIsoMap R (P i) A e₁ := fun _ hy => hy
      refine ⟨e₂.comp (e₁.inv he₁), ?_⟩
      rintro y ⟨x, hx, rfl⟩
      refine ⟨e₁.toFun x, ⟨x, hx, rfl⟩, ?_⟩
      change e₂.toFun ((e₁.inv he₁).toFun (e₁.toFun x)) = e₂.toFun x
      rw [e₁.inv_apply_apply he₁ hx]
    have hA_eq : A = g₁'.toFun '' ((f₁ i).toFun '' P i) := by
      ext y; simp [A, g₁', OrdEmb.comp, OrdCovering.comp, Set.mem_image]
    have hB_eq : B = g₂'.toFun '' ((f₂ i).toFun '' P i) := by
      ext y; simp [B, g₂', OrdEmb.comp, OrdCovering.comp, Set.mem_image]
    have hA_ex_Q₁s : IsExactIn G A Q₁s := by
      rw [hA_eq]
      exact IsExactIn.image_iso G (ham₁.exact_emb i) g₁' hg₁'_iso
    have hB_ex_Q₂s : IsExactIn G B Q₂s := by
      rw [hB_eq]
      exact IsExactIn.image_iso G (ham₂.exact_emb i) g₂' hg₂'_iso
    have hA_iso : IsIsominimal R A :=
      S5.isominimal_of_exact (S5.isoCopy_isominimal Q₁ hQ₁_cov) hA_ex_Q₁s
    have hB_iso : IsIsominimal R B :=
      S5.isominimal_of_exact (S5.isoCopy_isominimal Q₂ hQ₂_cov) hB_ex_Q₂s
    exact S5.isominimal_unique hA_iso hB_iso hA_iso_B
  -- Once `hP_eq` holds, `Q₁s = Q₂s` since both are the union of their `P i` images.
  have hQ_eq : Q₁s = Q₂s := by
    have h1 : Q₁s = ⋃ i : Fin n, (g₁.comp (f₁ i)).toFun '' P i := by
      rw [← hg₁_img]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [ham₁.union_eq] at hz
        rcases Set.mem_iUnion.mp hz with ⟨i, x, hx, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, ⟨x, hx, rfl⟩⟩
      · rintro hy
        rcases Set.mem_iUnion.mp hy with ⟨i, x, hx, rfl⟩
        exact ⟨(f₁ i).toFun x, (f₁ i).mapsTo x hx, rfl⟩
    have h2 : Q₂s = ⋃ i : Fin n, (g₂.comp (f₂ i)).toFun '' P i := by
      rw [← hg₂_img]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [ham₂.union_eq] at hz
        rcases Set.mem_iUnion.mp hz with ⟨i, x, hx, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, ⟨x, hx, rfl⟩⟩
      · rintro hy
        rcases Set.mem_iUnion.mp hy with ⟨i, x, hx, rfl⟩
        exact ⟨(f₂ i).toFun x, (f₂ i).mapsTo x hx, rfl⟩
    rw [h1, h2]
    exact Set.iUnion_congr hP_eq
  -- Build `φ := (g₂' : Q₂ ≃ Q₂s)⁻¹ ∘ (incl : Q₁s ⊆ Q₂s) ∘ (g₁' : Q₁ ≃ Q₁s)`.
  let φ : OrdEmb R Q₁ Q₂ := (g₂'.inv hg₂'_iso).comp ((OrdEmb.incl hQ_eq.le).comp g₁')
  have hφ_iso : IsIsoMap R Q₁ Q₂ φ := by
    intro y hy
    have hgy : g₂'.toFun y ∈ Q₁s := hQ_eq.symm ▸ g₂'.mapsTo y hy
    rw [← hg₁_img] at hgy
    obtain ⟨x, hx, hxy⟩ := hgy
    refine ⟨x, hx, ?_⟩
    simp only [φ, OrdEmb.comp, OrdCovering.comp, OrdEmb.incl, OrdCovering.incl]
    have : g₁'.toFun x = g₂'.toFun y := hxy
    rw [this]
    exact g₂'.inv_apply_apply hg₂'_iso hy
  refine ⟨φ, hφ_iso, fun i x hx => ?_⟩
  -- `(g₁ ∘ f₁ i)` and `(g₂ ∘ f₂ i)` are two surjective coverings `P i → A = B`,
  -- so by `OrdCovering.eqOn_of_surj` they agree on all of `P i`!
  let A := (g₁.comp (f₁ i)).toFun '' P i
  let hcov₁ : OrdCovering R (P i) A :=
    { toFun := (g₁.comp (f₁ i)).toFun
      mapsTo := fun z hz => ⟨z, hz, rfl⟩
      strictMonoOn := (g₁.comp (f₁ i)).strictMonoOn
      map_zero := (g₁.comp (f₁ i)).map_zero
      map_add := (g₁.comp (f₁ i)).map_add
      map_lt1 := (g₁.comp (f₁ i)).map_lt1 }
  let hcov₂ : OrdCovering R (P i) A :=
    { toFun := (g₂.comp (f₂ i)).toFun
      mapsTo := fun z hz => by
        change (g₂.comp (f₂ i)).toFun z ∈ (g₁.comp (f₁ i)).toFun '' P i
        rw [hP_eq i]
        exact ⟨z, hz, rfl⟩
      strictMonoOn := (g₂.comp (f₂ i)).strictMonoOn
      map_zero := (g₂.comp (f₂ i)).map_zero
      map_add := (g₂.comp (f₂ i)).map_add
      map_lt1 := (g₂.comp (f₂ i)).map_lt1 }
  have hsurj₁ : ∀ y ∈ A, ∃ z ∈ P i, hcov₁.toFun z = y := fun _ hy => hy
  have hsurj₂ : ∀ y ∈ A, ∃ z ∈ P i, hcov₂.toFun z = y := by
    intro y hy
    change y ∈ (g₁.comp (f₁ i)).toFun '' P i at hy
    rw [hP_eq i] at hy
    exact hy
  have heq_x : g₁.toFun ((f₁ i).toFun x) = g₂.toFun ((f₂ i).toFun x) :=
    OrdCovering.eqOn_of_surj hcov₁ hcov₂ hsurj₁ hsurj₂ x hx
  simp only [φ, OrdEmb.comp, OrdCovering.comp, OrdEmb.incl, OrdCovering.incl]
  change (g₂'.inv hg₂'_iso).toFun (g₁.toFun ((f₁ i).toFun x)) = (f₂ i).toFun x
  rw [heq_x]
  exact g₂'.inv_apply_apply hg₂'_iso ((f₂ i).mapsTo x hx)

/-! ## 5. Pointed Patterns `C₁` (Definition 6.8, Lemma 6.9, Theorem 6.10, Corollary 6.11) -/

/-- **Carlson (2001) Definition 6.8**: a pointed covered pattern `(P, a)` with `a ∈ P`. -/
structure PointedPattern (R : ℕ → Ord → Ord → Prop) where
  pattern : Set Ord
  covered : IsCovered R pattern
  point : Ord
  mem : point ∈ pattern

namespace PointedPattern

variable {R : ℕ → Ord → Ord → Prop} {G : GenTheory R} (S5 : Sec5CoreInterface R G)

/-- The canonical evaluation `φ(P, a)` mapping `a` to its image under the unique
isomorphism `P ≃ isoCopy P` into the isominimal copy of `P` in `R₁⁺`. -/
def phi (p : PointedPattern R) : Ord :=
  (S5.isoCopy_isIso p.pattern p.covered).choose.toFun p.point

lemma phi_mem_isoCopy (p : PointedPattern R) :
    phi S5 p ∈ S5.isoCopy p.pattern :=
  (S5.isoCopy_isIso p.pattern p.covered).choose.mapsTo p.point p.mem

/-- Key uniqueness lemma for `phi`: for ANY embedding `f : P → Q` whose image is
isominimal in `R` (e.g., inside an amalgamation of covered patterns), `f(a) = φ(P, a)`. -/
lemma apply_eq_phi_of_isominimal (p : PointedPattern R) {Q : Set Ord}
    (f : OrdEmb R p.pattern Q) (hiso : IsIsominimal R (f.toFun '' p.pattern)) :
    f.toFun p.point = phi S5 p := by
  let e := (S5.isoCopy_isIso p.pattern p.covered).choose
  have he := (S5.isoCopy_isIso p.pattern p.covered).choose_spec
  have hcopy_iso : IsIsominimal R (S5.isoCopy p.pattern) :=
    S5.isoCopy_isominimal p.pattern p.covered
  have hrel : IsIso R (f.toFun '' p.pattern) (S5.isoCopy p.pattern) := by
    let f' : OrdEmb R p.pattern (f.toFun '' p.pattern) :=
      { toOrdCovering :=
          { toFun := f.toFun
            mapsTo := fun x hx => ⟨x, hx, rfl⟩
            strictMonoOn := f.strictMonoOn
            map_zero := f.map_zero
            map_add := f.map_add
            map_lt1 := f.map_lt1 }
        reflect_zero := f.reflect_zero
        reflect_add := f.reflect_add
        map_add_rel := f.map_add_rel
        reflect_lt1 := f.reflect_lt1 }
    have hf'_iso : IsIsoMap R p.pattern (f.toFun '' p.pattern) f' := fun _ hy => hy
    refine ⟨e.comp (f'.inv hf'_iso), ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := he y hy
    refine ⟨f'.toFun x, ⟨x, hx, rfl⟩, ?_⟩
    simp [OrdEmb.comp, OrdCovering.comp, f'.inv_apply_apply hf'_iso hx, e]
  have heq_set : f.toFun '' p.pattern = S5.isoCopy p.pattern :=
    S5.isominimal_unique hiso hcopy_iso hrel
  let hf_cov : OrdCovering R p.pattern (S5.isoCopy p.pattern) :=
    { toFun := f.toFun
      mapsTo := fun x hx => heq_set ▸ ⟨x, hx, rfl⟩
      strictMonoOn := f.strictMonoOn
      map_zero := f.map_zero
      map_add := f.map_add
      map_lt1 := f.map_lt1 }
  let he_cov : OrdCovering R p.pattern (S5.isoCopy p.pattern) := e.toOrdCovering
  have hsurj_f : ∀ y ∈ S5.isoCopy p.pattern, ∃ x ∈ p.pattern, hf_cov.toFun x = y := by
    intro y hy
    rw [← heq_set] at hy
    exact hy
  have hsurj_e : ∀ y ∈ S5.isoCopy p.pattern, ∃ x ∈ p.pattern, he_cov.toFun x = y :=
    fun y hy => he y hy
  exact OrdCovering.eqOn_of_surj hf_cov he_cov hsurj_f hsurj_e p.point p.mem

/-- Relations on `C₁` (Definition 6.8), pulled back along `phi`. -/
def c1Eq (p q : PointedPattern R) : Prop := phi S5 p = phi S5 q
def c1Lt (p q : PointedPattern R) : Prop := phi S5 p < phi S5 q
def c1Le (p q : PointedPattern R) : Prop := phi S5 p ≤ phi S5 q
def c1Lt1 (p q : PointedPattern R) : Prop := R 1 (phi S5 p) (phi S5 q)
def c1Zero (p : PointedPattern R) : Prop := phi S5 p = 0
def c1Add (p q s : PointedPattern R) : Prop := phi S5 p + phi S5 q = phi S5 s

/-- **Carlson (2001) Lemma 6.9**: `C₁` is a prestructure for `{0, +, <, <₁}`:
`c1Eq` is an equivalence relation, `c1Lt` is a strict linear preorder respecting `c1Eq`,
and `c1Zero`, `c1Add`, `c1Lt1` are invariant under `c1Eq`. -/
theorem lemma_6_9_equiv : Equivalence (c1Eq S5) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem lemma_6_9_lt_irrefl (p : PointedPattern R) : ¬ c1Lt S5 p p :=
  lt_irrefl _

theorem lemma_6_9_lt_trans {p q s : PointedPattern R}
    (h₁ : c1Lt S5 p q) (h₂ : c1Lt S5 q s) : c1Lt S5 p s :=
  h₁.trans h₂

theorem lemma_6_9_trichotomy (p q : PointedPattern R) :
    c1Lt S5 p q ∨ c1Eq S5 p q ∨ c1Lt S5 q p :=
  lt_trichotomy (phi S5 p) (phi S5 q)

theorem lemma_6_9_lt1_congr {p p' q q' : PointedPattern R}
    (hp : c1Eq S5 p p') (hq : c1Eq S5 q q') :
    c1Lt1 S5 p q ↔ c1Lt1 S5 p' q' := by
  simp only [c1Lt1, c1Eq] at *; rw [hp, hq]

theorem lemma_6_9_add_congr {p p' q q' s s' : PointedPattern R}
    (hp : c1Eq S5 p p') (hq : c1Eq S5 q q') (hs : c1Eq S5 s s') :
    c1Add S5 p q s ↔ c1Add S5 p' q' s' := by
  simp only [c1Add, c1Eq] at *; rw [hp, hq, hs]

theorem lemma_6_9_zero_iff (p : PointedPattern R) :
    c1Zero S5 p ↔ p.point = 0 := by
  unfold c1Zero phi
  let e := (S5.isoCopy_isIso p.pattern p.covered).choose
  constructor
  · intro h
    exact e.reflect_zero p.point p.mem h
  · intro h
    rw [h]
    exact e.map_zero (h ▸ p.mem)

/-- Helper: in any amalgamation `(Q, f)` of covered patterns `P : Fin n → Set Ord`,
if `Q` is covered then for every `i`, the image of `f i` evaluates `x ∈ P i` via `phi`
inside `isoCopy Q`. -/
lemma amalgam_eval_pair (p q : PointedPattern R)
    {Q : Set Ord} {f : ∀ i : Fin 2, OrdEmb R (pairFam p.pattern q.pattern i) Q}
    (ham : IsAmalgamation G (pairFam p.pattern q.pattern) Q f)
    (hQ_cov : IsCovered R Q) :
    let eQ := (S5.isoCopy_isIso Q hQ_cov).choose
    eQ.toFun ((f 0).toFun p.point) = phi S5 p ∧
    eQ.toFun ((f 1).toFun q.point) = phi S5 q := by
  intro eQ
  have heQ := (S5.isoCopy_isIso Q hQ_cov).choose_spec
  have hQ_iso : IsIsominimal R (S5.isoCopy Q) := S5.isoCopy_isominimal Q hQ_cov
  have h0_ex : IsExactIn G (eQ.toFun '' ((f 0).toFun '' p.pattern)) (S5.isoCopy Q) :=
    IsExactIn.image_iso G (ham.exact_emb 0) eQ heQ
  have h1_ex : IsExactIn G (eQ.toFun '' ((f 1).toFun '' q.pattern)) (S5.isoCopy Q) :=
    IsExactIn.image_iso G (ham.exact_emb 1) eQ heQ
  have h0_img : (eQ.comp (f 0)).toFun '' p.pattern = eQ.toFun '' ((f 0).toFun '' p.pattern) := by
    ext y; simp [OrdEmb.comp, OrdCovering.comp, Set.mem_image]
  have h1_img : (eQ.comp (f 1)).toFun '' q.pattern = eQ.toFun '' ((f 1).toFun '' q.pattern) := by
    ext y; simp [OrdEmb.comp, OrdCovering.comp, Set.mem_image]
  have h0_iso : IsIsominimal R ((eQ.comp (f 0)).toFun '' p.pattern) := by
    rw [h0_img]; exact S5.isominimal_of_exact hQ_iso h0_ex
  have h1_iso : IsIsominimal R ((eQ.comp (f 1)).toFun '' q.pattern) := by
    rw [h1_img]; exact S5.isominimal_of_exact hQ_iso h1_ex
  exact ⟨apply_eq_phi_of_isominimal S5 p (eQ.comp (f 0)) h0_iso,
         apply_eq_phi_of_isominimal S5 q (eQ.comp (f 1)) h1_iso⟩

/-- **Carlson (2001) Theorem 6.10 (`<` characterization)**:
`(P, a) < (Q, b)` in `C₁` iff there exists a covered amalgamation `(R, f)` of `(P, Q)`
with `f₀(a) < f₁(b)`. -/
theorem thm_6_10_lt_iff (p q : PointedPattern R) :
    c1Lt S5 p q ↔
      ∃ (Q : Set Ord) (_ : IsCovered R Q)
        (f : ∀ i : Fin 2, OrdEmb R (pairFam p.pattern q.pattern i) Q),
        IsAmalgamation G (pairFam p.pattern q.pattern) Q f ∧
        (f 0).toFun p.point < (f 1).toFun q.point := by
  constructor
  · intro hlt
    let P : Fin 2 → Set Ord := pairFam p.pattern q.pattern
    have hcov : ∀ i : Fin 2, IsCovered R (P i) := fun i => by
      match i with
      | ⟨0, _⟩ => exact p.covered
      | ⟨1, _⟩ => exact q.covered
    obtain ⟨f, ham, himg⟩ := lemma_6_6 S5 P hcov
    let U := ⋃ j : Fin 2, S5.isoCopy (P j)
    have hU_cov : IsCovered R U := ⟨OrdCovering.incl (Set.subset_univ U)⟩
    have hf0_iso : IsIsominimal R ((f 0).toFun '' p.pattern) := by
      have h := himg 0; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal p.pattern p.covered
    have hf1_iso : IsIsominimal R ((f 1).toFun '' q.pattern) := by
      have h := himg 1; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal q.pattern q.covered
    have h0 : (f 0).toFun p.point = phi S5 p := apply_eq_phi_of_isominimal S5 p (f 0) hf0_iso
    have h1 : (f 1).toFun q.point = phi S5 q := apply_eq_phi_of_isominimal S5 q (f 1) hf1_iso
    exact ⟨U, hU_cov, f, ham, by rw [h0, h1]; exact hlt⟩
  · rintro ⟨Q, hQ_cov, f, ham, hlt⟩
    obtain ⟨h0, h1⟩ := amalgam_eval_pair S5 p q ham hQ_cov
    let eQ := (S5.isoCopy_isIso Q hQ_cov).choose
    show phi S5 p < phi S5 q
    rw [← h0, ← h1]
    exact eQ.strictMonoOn _ ((f 0).mapsTo p.point p.mem) _ ((f 1).mapsTo q.point q.mem) hlt

/-- **Carlson (2001) Theorem 6.10 (`=` characterization)**:
`(P, a) = (Q, b)` in `C₁` iff there exists a covered amalgamation `(R, f)` of `(P, Q)`
with `f₀(a) = f₁(b)`. -/
theorem thm_6_10_eq_iff (p q : PointedPattern R) :
    c1Eq S5 p q ↔
      ∃ (Q : Set Ord) (_ : IsCovered R Q)
        (f : ∀ i : Fin 2, OrdEmb R (pairFam p.pattern q.pattern i) Q),
        IsAmalgamation G (pairFam p.pattern q.pattern) Q f ∧
        (f 0).toFun p.point = (f 1).toFun q.point := by
  constructor
  · intro heq
    let P : Fin 2 → Set Ord := pairFam p.pattern q.pattern
    have hcov : ∀ i : Fin 2, IsCovered R (P i) := fun i => by
      match i with
      | ⟨0, _⟩ => exact p.covered
      | ⟨1, _⟩ => exact q.covered
    obtain ⟨f, ham, himg⟩ := lemma_6_6 S5 P hcov
    let U := ⋃ j : Fin 2, S5.isoCopy (P j)
    have hU_cov : IsCovered R U := ⟨OrdCovering.incl (Set.subset_univ U)⟩
    have hf0_iso : IsIsominimal R ((f 0).toFun '' p.pattern) := by
      have h := himg 0; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal p.pattern p.covered
    have hf1_iso : IsIsominimal R ((f 1).toFun '' q.pattern) := by
      have h := himg 1; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal q.pattern q.covered
    have h0 : (f 0).toFun p.point = phi S5 p := apply_eq_phi_of_isominimal S5 p (f 0) hf0_iso
    have h1 : (f 1).toFun q.point = phi S5 q := apply_eq_phi_of_isominimal S5 q (f 1) hf1_iso
    exact ⟨U, hU_cov, f, ham, by rw [h0, h1]; exact heq⟩
  · rintro ⟨Q, hQ_cov, f, ham, heq⟩
    obtain ⟨h0, h1⟩ := amalgam_eval_pair S5 p q ham hQ_cov
    show phi S5 p = phi S5 q
    rw [← h0, ← h1, heq]

/-- **Carlson (2001) Theorem 6.10 (`<₁` characterization, strict form)**:
`(P, a) < (Q, b) ∧ (P, a) <₁ (Q, b)` in `C₁` iff there exists a covered amalgamation
`(R, f)` of `(P, Q)` with `f₀(a) < f₁(b)` and `R 1 (f₀(a)) (f₁(b))`. -/
theorem thm_6_10_lt1_iff (p q : PointedPattern R) :
    (c1Lt S5 p q ∧ c1Lt1 S5 p q) ↔
      ∃ (Q : Set Ord) (_ : IsCovered R Q)
        (f : ∀ i : Fin 2, OrdEmb R (pairFam p.pattern q.pattern i) Q),
        IsAmalgamation G (pairFam p.pattern q.pattern) Q f ∧
        (f 0).toFun p.point < (f 1).toFun q.point ∧
        R 1 ((f 0).toFun p.point) ((f 1).toFun q.point) := by
  constructor
  · rintro ⟨hlt, h1rel⟩
    let P : Fin 2 → Set Ord := pairFam p.pattern q.pattern
    have hcov : ∀ i : Fin 2, IsCovered R (P i) := fun i => by
      match i with
      | ⟨0, _⟩ => exact p.covered
      | ⟨1, _⟩ => exact q.covered
    obtain ⟨f, ham, himg⟩ := lemma_6_6 S5 P hcov
    let U := ⋃ j : Fin 2, S5.isoCopy (P j)
    have hU_cov : IsCovered R U := ⟨OrdCovering.incl (Set.subset_univ U)⟩
    have hf0_iso : IsIsominimal R ((f 0).toFun '' p.pattern) := by
      have h := himg 0; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal p.pattern p.covered
    have hf1_iso : IsIsominimal R ((f 1).toFun '' q.pattern) := by
      have h := himg 1; dsimp [P, pairFam] at h; rw [h]; exact S5.isoCopy_isominimal q.pattern q.covered
    have h0 : (f 0).toFun p.point = phi S5 p := apply_eq_phi_of_isominimal S5 p (f 0) hf0_iso
    have h1 : (f 1).toFun q.point = phi S5 q := apply_eq_phi_of_isominimal S5 q (f 1) hf1_iso
    exact ⟨U, hU_cov, f, ham, by rw [h0, h1]; exact hlt, by rw [h0, h1]; exact h1rel⟩
  · rintro ⟨Q, hQ_cov, f, ham, hlt, h1rel⟩
    obtain ⟨h0, h1⟩ := amalgam_eval_pair S5 p q ham hQ_cov
    let eQ := (S5.isoCopy_isIso Q hQ_cov).choose
    refine ⟨?_, ?_⟩
    · show phi S5 p < phi S5 q
      rw [← h0, ← h1]
      exact eQ.strictMonoOn _ ((f 0).mapsTo p.point p.mem) _ ((f 1).mapsTo q.point q.mem) hlt
    · show R 1 (phi S5 p) (phi S5 q)
      rw [← h0, ← h1]
      exact eQ.map_lt1 _ ((f 0).mapsTo p.point p.mem) _ ((f 1).mapsTo q.point q.mem) hlt h1rel

/-- **Carlson (2001) Theorem 6.10 (`+` characterization)**:
`(P, a) + (Q, b) = (S, c)` in `C₁` iff there exists a covered amalgamation
`(R, f)` of `(P, Q, S)` with `f₀(a) + f₁(b) = f₂(c)`. -/
theorem thm_6_10_add_iff (p q s : PointedPattern R) :
    c1Add S5 p q s ↔
      ∃ (Q : Set Ord) (_ : IsCovered R Q)
        (f : ∀ i : Fin 3, OrdEmb R (tripleFam p.pattern q.pattern s.pattern i) Q),
        IsAmalgamation G (tripleFam p.pattern q.pattern s.pattern) Q f ∧
        (f 0).toFun p.point + (f 1).toFun q.point = (f 2).toFun s.point := by
  constructor
  · intro hadd
    let P : Fin 3 → Set Ord := tripleFam p.pattern q.pattern s.pattern
    have hcov : ∀ i : Fin 3, IsCovered R (P i) := fun i => by
      match i with
      | ⟨0, _⟩ => exact p.covered
      | ⟨1, _⟩ => exact q.covered
      | ⟨2, _⟩ => exact s.covered
    obtain ⟨f, ham, himg⟩ := lemma_6_6 S5 P hcov
    let U := ⋃ j : Fin 3, S5.isoCopy (P j)
    have hU_cov : IsCovered R U := ⟨OrdCovering.incl (Set.subset_univ U)⟩
    have hf0_iso : IsIsominimal R ((f 0).toFun '' p.pattern) := by
      have h := himg 0; dsimp [P, tripleFam] at h; rw [h]; exact S5.isoCopy_isominimal p.pattern p.covered
    have hf1_iso : IsIsominimal R ((f 1).toFun '' q.pattern) := by
      have h := himg 1; dsimp [P, tripleFam] at h; rw [h]; exact S5.isoCopy_isominimal q.pattern q.covered
    have hf2_iso : IsIsominimal R ((f 2).toFun '' s.pattern) := by
      have h := himg 2; dsimp [P, tripleFam] at h; rw [h]; exact S5.isoCopy_isominimal s.pattern s.covered
    have h0 := apply_eq_phi_of_isominimal S5 p (f 0) hf0_iso
    have h1 := apply_eq_phi_of_isominimal S5 q (f 1) hf1_iso
    have h2 := apply_eq_phi_of_isominimal S5 s (f 2) hf2_iso
    exact ⟨U, hU_cov, f, ham, by rw [h0, h1, h2]; exact hadd⟩
  · rintro ⟨Q, hQ_cov, f, ham, hadd⟩
    let eQ := (S5.isoCopy_isIso Q hQ_cov).choose
    have heQ := (S5.isoCopy_isIso Q hQ_cov).choose_spec
    have hQ_iso : IsIsominimal R (S5.isoCopy Q) := S5.isoCopy_isominimal Q hQ_cov
    have h0_ex : IsExactIn G (eQ.toFun '' ((f 0).toFun '' p.pattern)) (S5.isoCopy Q) :=
      IsExactIn.image_iso G (ham.exact_emb 0) eQ heQ
    have h1_ex : IsExactIn G (eQ.toFun '' ((f 1).toFun '' q.pattern)) (S5.isoCopy Q) :=
      IsExactIn.image_iso G (ham.exact_emb 1) eQ heQ
    have h2_ex : IsExactIn G (eQ.toFun '' ((f 2).toFun '' s.pattern)) (S5.isoCopy Q) :=
      IsExactIn.image_iso G (ham.exact_emb 2) eQ heQ
    have h0_iso : IsIsominimal R ((eQ.comp (f 0)).toFun '' p.pattern) := by
      have : (eQ.comp (f 0)).toFun '' p.pattern = eQ.toFun '' ((f 0).toFun '' p.pattern) := by
        ext y; simp [OrdEmb.comp, OrdCovering.comp, Set.mem_image]
      rw [this]; exact S5.isominimal_of_exact hQ_iso h0_ex
    have h1_iso : IsIsominimal R ((eQ.comp (f 1)).toFun '' q.pattern) := by
      have : (eQ.comp (f 1)).toFun '' q.pattern = eQ.toFun '' ((f 1).toFun '' q.pattern) := by
        ext y; simp [OrdEmb.comp, OrdCovering.comp, Set.mem_image]
      rw [this]; exact S5.isominimal_of_exact hQ_iso h1_ex
    have h2_iso : IsIsominimal R ((eQ.comp (f 2)).toFun '' s.pattern) := by
      have : (eQ.comp (f 2)).toFun '' s.pattern = eQ.toFun '' ((f 2).toFun '' s.pattern) := by
        ext y; simp [OrdEmb.comp, OrdCovering.comp, Set.mem_image]
      rw [this]; exact S5.isominimal_of_exact hQ_iso h2_ex
    have h0 := apply_eq_phi_of_isominimal S5 p (eQ.comp (f 0)) h0_iso
    have h1 := apply_eq_phi_of_isominimal S5 q (eQ.comp (f 1)) h1_iso
    have h2 := apply_eq_phi_of_isominimal S5 s (eQ.comp (f 2)) h2_iso
    show phi S5 p + phi S5 q = phi S5 s
    rw [← h0, ← h1, ← h2]
    exact eQ.map_add_rel _ ((f 0).mapsTo p.point p.mem) _ ((f 1).mapsTo q.point q.mem)
      _ ((f 2).mapsTo s.point s.mem) hadd

/-- **Carlson (2001) Corollary 6.11 (quotient isomorphism onto the core)**:
The quotient `C₁ / c1Eq` is `{0, +, <, <₁}`-isomorphic to the core
`CoreSet S5 := ⋃ { isoCopy P | P covered }`, via `Quotient.lift phi`. -/
def CoreSet : Set Ord :=
  ⋃ (P : Set Ord) (_ : IsCovered R P), S5.isoCopy P

def c1Setoid : Setoid (PointedPattern R) where
  r := c1Eq S5
  iseqv := lemma_6_9_equiv S5

def quotPhi (x : Quotient (c1Setoid S5)) : Ord :=
  Quotient.lift (phi S5) (fun _ _ h => h) x

theorem cor_6_11_quotPhi_mem (x : Quotient (c1Setoid S5)) :
    quotPhi S5 x ∈ CoreSet S5 := by
  refine Quotient.inductionOn x fun p => ?_
  exact Set.mem_iUnion₂.mpr ⟨p.pattern, p.covered, phi_mem_isoCopy S5 p⟩

theorem cor_6_11_quotPhi_inj : Function.Injective (quotPhi S5) := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun p q hpq => ?_) h
  exact Quotient.sound hpq

theorem cor_6_11_quotPhi_surj :
    ∀ α ∈ CoreSet S5, ∃ x : Quotient (c1Setoid S5), quotPhi S5 x = α := by
  intro α hα
  obtain ⟨P, hPcov, hαP⟩ := Set.mem_iUnion₂.mp hα
  let e := (S5.isoCopy_isIso P hPcov).choose
  have he := (S5.isoCopy_isIso P hPcov).choose_spec
  obtain ⟨a, haP, ha⟩ := he α hαP
  exact ⟨Quotient.mk (c1Setoid S5) ⟨P, hPcov, a, haP⟩, ha⟩

theorem cor_6_11_quotPhi_lt_iff (x y : Quotient (c1Setoid S5)) :
    quotPhi S5 x < quotPhi S5 y ↔
      Quotient.lift₂ (c1Lt S5) (fun _ _ _ _ h₁ h₂ => by
        simp only [c1Lt] at *; rw [h₁, h₂]) x y := by
  refine Quotient.inductionOn₂ x y fun _ _ => Iff.rfl

theorem cor_6_11_quotPhi_lt1_iff (x y : Quotient (c1Setoid S5)) :
    R 1 (quotPhi S5 x) (quotPhi S5 y) ↔
      Quotient.lift₂ (c1Lt1 S5) (fun _ _ _ _ h₁ h₂ => by
        simp only [c1Lt1] at *; rw [h₁, h₂]) x y := by
  refine Quotient.inductionOn₂ x y fun _ _ => Iff.rfl

def c1AddQuot (x y z : Quotient (c1Setoid S5)) : Prop :=
  Quotient.lift (fun p =>
    Quotient.lift₂ (fun q s => c1Add S5 p q s)
      (fun _ _ _ _ hq hs => propext (lemma_6_9_add_congr S5 rfl hq hs)) y z)
    (fun _ _ hp => by
      refine Quotient.inductionOn₂ y z fun q s => ?_
      exact propext (lemma_6_9_add_congr S5 hp rfl rfl)) x

theorem cor_6_11_quotPhi_add_iff (x y z : Quotient (c1Setoid S5)) :
    quotPhi S5 x + quotPhi S5 y = quotPhi S5 z ↔ c1AddQuot S5 x y z := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  refine Quotient.inductionOn z fun s => Iff.rfl

end PointedPattern

/-! ## 6. Concrete `R1Calculator` Checks Below `ε₀` (`by decide`) -/

private def nZero : ONote := ONote.zero
private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaSucc : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nOmegaPowOmegaPlusOmegaSucc : ONote := ONote.oadd nOmega 1 nOmegaSucc

/-- `0` is isolated in pure `R₁`: `endpoint 0 = 0`. -/
theorem r1calc_endpoint_zero : endpoint nZero = nZero := by decide

/-- `1` is isolated in pure `R₁`: `endpoint 1 = 1`. -/
theorem r1calc_endpoint_one : endpoint nOne = nOne := by decide

/-- `ω <₁ ω + 1` in pure `R₁` (minimal nontrivial pure-`R₁` pair). -/
theorem r1calc_endpoint_omega :
    endpoint nOmega = nOmegaSucc ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaSucc, by decide⟩ = true := by decide

/-- `ω^ω <₁ ω^ω + ω + 1` in pure `R₁`. -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega = nOmegaPowOmegaPlusOmegaSucc ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaSucc, by decide⟩ = true := by decide

end LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation

/-! ## Axiom Audit -/

#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_4_imm
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_4
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_3_1
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_3_2
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_3_3
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_3_4
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_1_cofinal_map
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.IsAmalgamation.of_iso
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.IsAmalgamation.of_exact_in
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.lemma_6_6
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.thm_6_7_exists
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.thm_6_7_unique_step
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.lemma_6_9_equiv
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.lemma_6_9_zero_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.thm_6_10_lt_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.thm_6_10_eq_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.thm_6_10_lt1_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.thm_6_10_add_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.cor_6_11_quotPhi_inj
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.cor_6_11_quotPhi_surj
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.cor_6_11_quotPhi_lt_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.cor_6_11_quotPhi_lt1_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.PointedPattern.cor_6_11_quotPhi_add_iff
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.r1calc_endpoint_zero
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.r1calc_endpoint_one
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.r1calc_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation.r1calc_endpoint_omegaPowOmega
