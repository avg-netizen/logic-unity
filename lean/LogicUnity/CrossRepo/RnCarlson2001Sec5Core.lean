import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import R1Calculator.Correctness

/-!
# RnCarlson2001Sec5Core: Coverings, Isominimal Realizations, and the Core of `R₁⁺`

Formalizes the core-characterization framework of Timothy J. Carlson,
*Elementary Patterns of Resemblance*, APAL 108 (2001), §5 (Defs. 5.1, 5.4, 5.6;
Lemmas 5.2, 5.5, 5.7(1–4), 5.8; Theorems 5.9, 5.10, 5.12)
against `OriginalProblems.Patterns.presents (· ≤ 1) true R` (`R₁⁺`):

1. **Coverings and covers (`OrdCovering`, `IsCover`, `IsCovered`, `IsIsoR1`)**:
   * Definition 5.1, Lemma 5.2 (`OrdCovering.id`, `OrdCovering.comp`).
   * Uniqueness of a surjective covering on a well-ordered domain (`OrdCovering.eqOn_of_surj`).
   * Pointwise inflation on self-coverings (`OrdCovering.le_self_of_mapsTo_self`).
2. **Isominimality and Lemma 5.5 (`PwLE`, `IsIsominimal`)**:
   * Uniqueness of isominimal realizations (`IsIsominimal.eq_of_iso`).
   * Closure of isominimality under binary and finite unions
     (`IsIsominimal.union`, `IsIsominimal.biUnion_finset`) — unconditionally, in 3 lines!
   * **Lemma 5.5** (`lemma_5_5`): for any covered `P` whose coverings extend to `P⁺`,
     every cover `Q ⊆ P⁺` of `P` satisfies `P ≤_pw Q`.
3. **Fair sequences and union coverings (Def. 5.6, Lemma 5.7, Lemma 5.8)**:
   * `lemma_5_7_1` (closedness of `⋃ n, P n`), `lemma_5_7_2` (extending a covering of `P 0`
     to `⋃ n, P n` by recursion), `lemma_5_7_3` (covering image is order-isomorphic to an ordinal).
   * `lemma_5_7_4` (under fairness, `a <₁ b` implies finite reflection below `a`).
   * `lemma_5_8_correct_in_R1` (initial-segment correctness in `R₁⁺`, assuming finite `P n`).
4. **Isominimal realizations and generation (Theorems 5.9, 5.10)**:
   * `thm_5_9_unique` from a `Thm59Witness`.
   * `thm_5_10` (iff characterization of generation for covered patterns, conditional on explicit
     `mc`/extension/isominimal-copy/pullback hypotheses).
5. **Characterizing the Core of `R₁⁺` (Theorem 5.12)**:
   * `InCore R α`: `α` belongs to some finite additively closed isominimal substructure of `R₁⁺`.
   * `not_reflectsInf_of_inCore`: no element of `InCore R` satisfies `ReflectsInf R`.
   * `core_least_outside_reflectsInf`: if `InCore` is downward-closed and every finite closed
     substructure has an isominimal copy, the least `κ ∉ InCore` satisfies `ReflectsInf R κ`.
   * `thm_5_12`: characterization of the core as `Set.Iio κ` for the least `κ` with `ReflectsInf R κ`
     (or `Set.univ` if none).
6. **Sub-`ε₀` `R1Calculator` checks (`by decide`)**:
   * Verified `endpoint` / `intervalCheck` values at `0, 1, ω, ω + 1, ω², ω² + 2, ω^ω, ω^ω + ω + 1`.
-/

namespace LogicUnity.CrossRepo.RnCarlson2001Sec5Core

open Classical
open OriginalProblems.Patterns

universe u

private abbrev Ord : Type 1 := Ordinal.{0}

/-! ### 1. Substructures of `R₁⁺`, Coverings, and Covers (Def. 5.1, Lemma 5.2, Def. 5.4) -/

/-- A subset of `Ordinal` closed under `0` and ordinal addition. -/
def IsAddClosed (S : Set Ord) : Prop :=
  (0 : Ord) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

/-- A subset `P ⊆ Q` is correct in `(Q, <, R 1)` (using the corrected `b ≤ c` from Carlson §4). -/
def IsCorrectIn (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) : Prop :=
  P ⊆ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, a < b → R 1 a b → ∃ c ∈ P, b ≤ c ∧ R 1 a c

/-- A covering (Def. 5.1) of `P` into `Q` for the language `{0, +, <, <₁}`. -/
structure OrdCovering (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) where
  toFun : Ord → Ord
  mapsTo : ∀ x ∈ P, toFun x ∈ Q
  strictMonoOn : ∀ x ∈ P, ∀ y ∈ P, x < y → toFun x < toFun y
  map_zero : (0 : Ord) ∈ P → toFun 0 = 0
  map_add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P → toFun (x + y) = toFun x + toFun y
  map_lt1 : ∀ x ∈ P, ∀ y ∈ P, x < y → R 1 x y → R 1 (toFun x) (toFun y)

namespace OrdCovering

variable {R : ℕ → Ord → Ord → Prop} {P Q S : Set Ord}

/-- Identity covering on any set `P`. -/
def id (P : Set Ord) : OrdCovering R P P where
  toFun := fun x => x
  mapsTo := fun _ hx => hx
  strictMonoOn := fun _ _ _ _ h => h
  map_zero := fun _ => rfl
  map_add := fun _ _ _ _ _ => rfl
  map_lt1 := fun _ _ _ _ _ h => h

/-- Inclusion covering when `P ⊆ Q`. -/
def incl (hPQ : P ⊆ Q) : OrdCovering R P Q where
  toFun := fun x => x
  mapsTo := fun _ hx => hPQ hx
  strictMonoOn := fun _ _ _ _ h => h
  map_zero := fun _ => rfl
  map_add := fun _ _ _ _ _ => rfl
  map_lt1 := fun _ _ _ _ _ h => h

/-- **Carlson (2001) Lemma 5.2**: composition of coverings is a covering. -/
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

/-- Restrict the domain of a covering to a subset `P' ⊆ P`. -/
def restrictDom (h : OrdCovering R P Q) (hP' : P' ⊆ P) : OrdCovering R P' Q where
  toFun := h.toFun
  mapsTo := fun x hx => h.mapsTo x (hP' hx)
  strictMonoOn := fun x hx y hy hxy => h.strictMonoOn x (hP' hx) y (hP' hy) hxy
  map_zero := fun h0 => h.map_zero (hP' h0)
  map_add := fun x hx y hy hxy => h.map_add x (hP' hx) y (hP' hy) (hP' hxy)
  map_lt1 := fun x hx y hy hxy h1 => h.map_lt1 x (hP' hx) y (hP' hy) hxy h1

/-- Widen the codomain of a covering to a superset `Q' ⊇ Q`. -/
def widenCod (h : OrdCovering R P Q) (hQ' : Q ⊆ Q') : OrdCovering R P Q' where
  toFun := h.toFun
  mapsTo := fun x hx => hQ' (h.mapsTo x hx)
  strictMonoOn := h.strictMonoOn
  map_zero := h.map_zero
  map_add := h.map_add
  map_lt1 := h.map_lt1

/-- Every covering is injective on its domain. -/
lemma injOn (h : OrdCovering R P Q) : Set.InjOn h.toFun P := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact (lt_irrefl _ (hxy ▸ h.strictMonoOn x hx y hy hlt)).elim
  · exact heq
  · exact (lt_irrefl _ (hxy ▸ h.strictMonoOn y hy x hx hgt)).elim

/-- A covering mapping `P` into `P` satisfies `x ≤ h x` for all `x ∈ P`. -/
lemma le_self_of_mapsTo_self (h : OrdCovering R P P) : ∀ x ∈ P, x ≤ h.toFun x := by
  intro x
  exact WellFoundedLT.induction (motive := fun x => x ∈ P → x ≤ h.toFun x) x fun x ih hx => by
    by_contra hlt
    push Not at hlt
    have h_img : h.toFun x ∈ P := h.mapsTo x hx
    have h_ih : h.toFun x ≤ h.toFun (h.toFun x) := ih (h.toFun x) hlt h_img
    have h_strict : h.toFun (h.toFun x) < h.toFun x := h.strictMonoOn (h.toFun x) h_img x hx hlt
    exact (not_lt_of_ge h_ih) h_strict

/-- **Range-uniqueness of coverings (after Def. 5.1)**:
Two surjective coverings `f, g : P → Q` agree on all of `P`. -/
theorem eqOn_of_surj (f g : OrdCovering R P Q)
    (hf : ∀ y ∈ Q, ∃ x ∈ P, f.toFun x = y)
    (hg : ∀ y ∈ Q, ∃ x ∈ P, g.toFun x = y) :
    ∀ x ∈ P, f.toFun x = g.toFun x := by
  intro x
  exact WellFoundedLT.induction (motive := fun x => x ∈ P → f.toFun x = g.toFun x) x fun x ih hx => by
    rcases lt_trichotomy (f.toFun x) (g.toFun x) with hlt | heq | hgt
    · obtain ⟨y, hyP, hy⟩ := hg (f.toFun x) (f.mapsTo x hx)
      have hyx : y < x := by
        by_contra hge
        push Not at hge
        rcases hge.eq_or_lt with rfl | hxy
        · exact hlt.ne hy.symm
        · exact (lt_asymm hlt) (hy ▸ g.strictMonoOn x hx y hyP hxy)
      have hfy_eq : f.toFun y = g.toFun y := ih y hyx hyP
      have hfy_lt : f.toFun y < f.toFun x := f.strictMonoOn y hyP x hx hyx
      exact (lt_irrefl _ (hy ▸ hfy_eq ▸ hfy_lt)).elim
    · exact heq
    · obtain ⟨y, hyP, hy⟩ := hf (g.toFun x) (g.mapsTo x hx)
      have hyx : y < x := by
        by_contra hge
        push Not at hge
        rcases hge.eq_or_lt with rfl | hxy
        · exact hgt.ne hy.symm
        · exact (lt_asymm hgt) (hy ▸ f.strictMonoOn x hx y hyP hxy)
      have hfy_eq : f.toFun y = g.toFun y := ih y hyx hyP
      have hgy_lt : g.toFun y < g.toFun x := g.strictMonoOn y hyP x hx hyx
      exact (lt_irrefl _ (hy ▸ hfy_eq.symm ▸ hgy_lt)).elim

end OrdCovering

/-- `IsCover R P Q`: there is a surjective covering of `P` onto `Q`. -/
def IsCover (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) : Prop :=
  ∃ h : OrdCovering R P Q, ∀ y ∈ Q, ∃ x ∈ P, h.toFun x = y

/-- `IsCovered R P` (Def. 5.4): `P` admits a covering into `R₁⁺` (`Set.univ`). -/
def IsCovered (R : ℕ → Ord → Ord → Prop) (P : Set Ord) : Prop :=
  Nonempty (OrdCovering R P Set.univ)

/-- Strong isomorphism of `{0, +, <, <₁}`-substructures (preserving and reflecting `<₁`). -/
structure IsIsoR1 (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) where
  toFun : Ord → Ord
  invFun : Ord → Ord
  mapsTo : ∀ x ∈ P, toFun x ∈ Q
  invMapsTo : ∀ y ∈ Q, invFun y ∈ P
  left_inv : ∀ x ∈ P, invFun (toFun x) = x
  right_inv : ∀ y ∈ Q, toFun (invFun y) = y
  strictMonoOn : ∀ x ∈ P, ∀ y ∈ P, x < y → toFun x < toFun y
  map_zero : (0 : Ord) ∈ P → toFun 0 = 0
  inv_map_zero : (0 : Ord) ∈ Q → invFun 0 = 0
  map_add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P → toFun (x + y) = toFun x + toFun y
  inv_map_add : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q → invFun (x + y) = invFun x + invFun y
  map_lt1_iff : ∀ x ∈ P, ∀ y ∈ P, x < y → (R 1 (toFun x) (toFun y) ↔ R 1 x y)

def IsIsoR1.toCovering {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (e : IsIsoR1 R P Q) : OrdCovering R P Q where
  toFun := e.toFun
  mapsTo := e.mapsTo
  strictMonoOn := e.strictMonoOn
  map_zero := e.map_zero
  map_add := e.map_add
  map_lt1 := fun x hx y hy hxy h1 => (e.map_lt1_iff x hx y hy hxy).mpr h1

def IsIsoR1.symm {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (e : IsIsoR1 R P Q) : IsIsoR1 R Q P where
  toFun := e.invFun
  invFun := e.toFun
  mapsTo := e.invMapsTo
  invMapsTo := e.mapsTo
  left_inv := e.right_inv
  right_inv := e.left_inv
  strictMonoOn := fun x hx y hy hxy => by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hlt
    · have : x = y := by
        calc x = e.toFun (e.invFun x) := (e.right_inv x hx).symm
          _ = e.toFun (e.invFun y) := by rw [heq]
          _ = y := e.right_inv y hy
      exact hxy.ne this
    · have := e.strictMonoOn _ (e.invMapsTo y hy) _ (e.invMapsTo x hx) hlt
      rw [e.right_inv y hy, e.right_inv x hx] at this
      exact lt_asymm hxy this
  map_zero := e.inv_map_zero
  inv_map_zero := e.map_zero
  map_add := e.inv_map_add
  inv_map_add := e.map_add
  map_lt1_iff := fun x hx y hy hxy => by
    have hlt : e.invFun x < e.invFun y := by
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with heq | hlt'
      · have : x = y := by
          calc x = e.toFun (e.invFun x) := (e.right_inv x hx).symm
            _ = e.toFun (e.invFun y) := by rw [heq]
            _ = y := e.right_inv y hy
        exact hxy.ne this
      · have := e.strictMonoOn _ (e.invMapsTo y hy) _ (e.invMapsTo x hx) hlt'
        rw [e.right_inv y hy, e.right_inv x hx] at this
        exact lt_asymm hxy this
    have h := e.map_lt1_iff _ (e.invMapsTo x hx) _ (e.invMapsTo y hy) hlt
    rw [e.right_inv x hx, e.right_inv y hy] at h
    exact h.symm

/-! ### 2. Isominimality, Pointwise Order, and Lemma 5.5 -/

/-- `PwLE P Q`: `P` is pointwise `≤` `Q` along a unique strictly order-preserving bijection. -/
def PwLE (P Q : Set Ord) : Prop :=
  ∃ f : Ord → Ord, (∀ x ∈ P, f x ∈ Q) ∧
    (∀ x ∈ P, ∀ y ∈ P, x < y → f x < f y) ∧
    (∀ y ∈ Q, ∃ x ∈ P, f x = y) ∧
    (∀ x ∈ P, x ≤ f x)

/-- For any two covers of `P` onto `Q`, `PwLE P Q` holds iff the covering satisfies `x ≤ h x`. -/
lemma pwLE_iff_of_cover {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (h : OrdCovering R P Q) (hsurj : ∀ y ∈ Q, ∃ x ∈ P, h.toFun x = y) :
    PwLE P Q ↔ ∀ x ∈ P, x ≤ h.toFun x := by
  constructor
  · rintro ⟨f, hfQ, hfmono, hfsurj, hfle⟩ x hx
    have hEq : ∀ z ∈ P, f z = h.toFun z := by
      intro z
      exact WellFoundedLT.induction (motive := fun z => z ∈ P → f z = h.toFun z) z fun z ih hz => by
        rcases lt_trichotomy (f z) (h.toFun z) with hlt | heq | hgt
        · obtain ⟨y, hyP, hy⟩ := hsurj (f z) (hfQ z hz)
          have hyz : y < z := by
            by_contra hge
            push Not at hge
            rcases hge.eq_or_lt with rfl | hzy
            · exact hlt.ne hy.symm
            · exact lt_asymm hlt (hy ▸ h.strictMonoOn z hz y hyP hzy)
          have hfy_eq := ih y hyz hyP
          have hfy_lt := hfmono y hyP z hz hyz
          exact (lt_irrefl _ (hy ▸ hfy_eq ▸ hfy_lt)).elim
        · exact heq
        · obtain ⟨y, hyP, hy⟩ := hfsurj (h.toFun z) (h.mapsTo z hz)
          have hyz : y < z := by
            by_contra hge
            push Not at hge
            rcases hge.eq_or_lt with rfl | hzy
            · exact hgt.ne hy.symm
            · exact lt_asymm hgt (hy ▸ hfmono z hz y hyP hzy)
          have hfy_eq := ih y hyz hyP
          have hhy_lt := h.strictMonoOn y hyP z hz hyz
          exact (lt_irrefl _ (hy ▸ hfy_eq.symm ▸ hhy_lt)).elim
    exact hEq x hx ▸ hfle x hx
  · intro hle
    exact ⟨h.toFun, h.mapsTo, h.strictMonoOn, hsurj, hle⟩

/-- `IsIsominimal R P`: `P` is pointwise minimal among all covers of `P` in `R₁⁺`. -/
def IsIsominimal (R : ℕ → Ord → Ord → Prop) (P : Set Ord) : Prop :=
  ∀ h : OrdCovering R P Set.univ, ∀ x ∈ P, x ≤ h.toFun x

/-- Equivalent formulation using `IsCover`. -/
lemma isIsominimal_iff_isCover {R : ℕ → Ord → Ord → Prop} {P : Set Ord} :
    IsIsominimal R P ↔ ∀ Q : Set Ord, IsCover R P Q → PwLE P Q := by
  constructor
  · intro hIso Q ⟨h, hsurj⟩
    exact (pwLE_iff_of_cover h hsurj).mpr (hIso (h.widenCod (Set.subset_univ Q)))
  · intro hCov h x hx
    have hcover : IsCover R P (h.toFun '' P) :=
      ⟨{ toFun := h.toFun
         mapsTo := fun a ha => ⟨a, ha, rfl⟩
         strictMonoOn := h.strictMonoOn
         map_zero := h.map_zero
         map_add := h.map_add
         map_lt1 := h.map_lt1 },
       fun _ hy => hy⟩
    have hpw := hCov (h.toFun '' P) hcover
    have hle : x ≤ hcover.choose.toFun x := (pwLE_iff_of_cover hcover.choose hcover.choose_spec).mp hpw x hx
    have heq : hcover.choose.toFun x = h.toFun x := OrdCovering.eqOn_of_surj hcover.choose
      { toFun := h.toFun
        mapsTo := fun a ha => ⟨a, ha, rfl⟩
        strictMonoOn := h.strictMonoOn
        map_zero := h.map_zero
        map_add := h.map_add
        map_lt1 := h.map_lt1 }
      hcover.choose_spec (fun _ hy => hy) x hx
    exact heq ▸ hle

/-- **Uniqueness of isominimal realizations**: if `P` and `Q` are both isominimal and
isomorphic (`IsIsoR1 R P Q`), then `P = Q` and the isomorphism is the identity on `P`. -/
theorem IsIsominimal.eq_of_iso {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (hP : IsIsominimal R P) (hQ : IsIsominimal R Q) (e : IsIsoR1 R P Q) :
    P = Q ∧ ∀ x ∈ P, e.toFun x = x := by
  have hle : ∀ x ∈ P, x ≤ e.toFun x := hP (e.toCovering.widenCod (Set.subset_univ Q))
  have hge : ∀ x ∈ P, e.toFun x ≤ x := by
    intro x hx
    have h1 := hQ (e.symm.toCovering.widenCod (Set.subset_univ P)) (e.toFun x) (e.mapsTo x hx)
    change e.toFun x ≤ e.invFun (e.toFun x) at h1
    rwa [e.left_inv x hx] at h1
  have hfix : ∀ x ∈ P, e.toFun x = x := fun x hx => le_antisymm (hge x hx) (hle x hx)
  refine ⟨?_, hfix⟩
  ext y
  constructor
  · intro hyP
    have := e.mapsTo y hyP
    rwa [hfix y hyP] at this
  · intro hyQ
    have hxP := e.invMapsTo y hyQ
    have h1 := hfix (e.invFun y) hxP
    rw [e.right_inv y hyQ] at h1
    rwa [h1]

/-- **Binary union of isominimal substructures is isominimal** (used in Carlson 2001 Thm. 5.12). -/
theorem IsIsominimal.union {R : ℕ → Ord → Ord → Prop} {P Q : Set Ord}
    (hP : IsIsominimal R P) (hQ : IsIsominimal R Q) :
    IsIsominimal R (P ∪ Q) := by
  intro h x hx
  rcases hx with hxP | hxQ
  · exact hP (h.restrictDom Set.subset_union_left) x hxP
  · exact hQ (h.restrictDom Set.subset_union_right) x hxQ

/-- **Finite union of isominimal substructures is isominimal** (used in Carlson 2001 Thm. 5.12). -/
theorem IsIsominimal.biUnion_finset {R : ℕ → Ord → Ord → Prop} {ι : Type*}
    (s : Finset ι) (F : ι → Set Ord) (hF : ∀ i ∈ s, IsIsominimal R (F i)) :
    IsIsominimal R (⋃ i ∈ s, F i) := by
  intro h x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, his, hxi⟩ := hx
  exact hF i his (h.restrictDom (fun y hy => Set.mem_biUnion his hy)) x hxi

/-- **Carlson (2001) Lemma 5.5**:
Assume `P` is a covered pattern and every covering of `P` into `R₁⁺` extends to a covering
of `P⁺` into `R₁⁺`. If `Q ⊆ P⁺` is a cover of `P`, then `P ≤_pw Q`. -/
theorem lemma_5_5 {R : ℕ → Ord → Ord → Prop} {P Pplus Q : Set Ord}
    (hcov : IsCovered R P)
    (hPsub : P ⊆ Pplus)
    (hext : ∀ h : OrdCovering R P Set.univ,
      ∃ h' : OrdCovering R Pplus Set.univ, ∀ x ∈ P, h'.toFun x = h.toFun x)
    (hQsub : Q ⊆ Pplus)
    (hQcov : IsCover R P Q) :
    PwLE P Q := by
  obtain ⟨g, hgsurj⟩ := hQcov
  rw [pwLE_iff_of_cover g hgsurj]
  by_contra hnot
  push Not at hnot
  obtain ⟨p, hpP, hgp_lt⟩ := hnot
  let S : Set Ord := {α | ∃ h : OrdCovering R P Set.univ, h.toFun p = α}
  have hSne : S.Nonempty := by
    obtain ⟨h0⟩ := hcov
    exact ⟨h0.toFun p, h0, rfl⟩
  have hSmem : sInf S ∈ S := csInf_mem hSne
  obtain ⟨hmin, hhmin_p⟩ := hSmem
  obtain ⟨hmin', hhmin'_eq⟩ := hext hmin
  let hnew : OrdCovering R P Set.univ := hmin'.comp (g.widenCod hQsub)
  have hhnew_p : hnew.toFun p ∈ S := ⟨hnew, rfl⟩
  have hlt_new : hnew.toFun p < hmin.toFun p := by
    change hmin'.toFun (g.toFun p) < hmin.toFun p
    calc hmin'.toFun (g.toFun p)
        < hmin'.toFun p := hmin'.strictMonoOn _ (hQsub (g.mapsTo p hpP)) p (hPsub hpP) hgp_lt
      _ = hmin.toFun p := hhmin'_eq p hpP
  have hmin_le : sInf S ≤ hnew.toFun p := csInf_le ⟨0, fun _ _ => bot_le⟩ hhnew_p
  exact (not_lt_of_ge hmin_le) (hhmin_p ▸ hlt_new)

/-! ### 3. Fair Sequences, Union Coverings, and Initial-Segment Correctness (Def. 5.6, Lemmas 5.7–5.8) -/

/-- A subset `X` of `Pω` is reflected below `a` from `[a, b)` inside `Q` (Carlson Def. 5.6). -/
def ReflectsBelow (R : ℕ → Ord → Ord → Prop) (P Q : Set Ord) (a b : Ord) : Prop :=
  ∃ f : Ord → Ord,
    (∀ x ∈ P, x < a → f x = x) ∧
    (∀ y ∈ P, a ≤ y → y < b → f y ∈ Q ∧ f y < a ∧ ∀ x ∈ P, x < a → x < f y) ∧
    (∀ x ∈ P, ∀ y ∈ P, x < b → y < b → x < y → f x < f y) ∧
    (∀ x ∈ P, ∀ y ∈ P, x < b → y < b → x + y ∈ P → x + y < b → f (x + y) = f x + f y) ∧
    (∀ x ∈ P, ∀ y ∈ P, x < b → y < b → x < y → (R 1 (f x) (f y) ↔ R 1 x y))

/-- **Carlson (2001) Definition 5.6**: fair increasing sequence of substructures. -/
structure IsFairSeq (R : ℕ → Ord → Ord → Prop) (P : ℕ → Set Ord) : Prop where
  mono : ∀ n, P n ⊆ P (n + 1)
  zero_mem : (0 : Ord) ∈ P 0
  add_total : ∀ x ∈ ⋃ n, P n, ∀ y ∈ ⋃ n, P n, x + y ∈ ⋃ n, P n
  fair : ∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a < b → R 1 a b →
    ∃ m, n < m ∧ ReflectsBelow R (P m) (P (m + 1)) a b

lemma IsFairSeq.mono_le {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hf : IsFairSeq R P) {n m : ℕ} (hnm : n ≤ m) : P n ⊆ P m := by
  induction hnm with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (hf.mono _)

/-- **Carlson (2001) Lemma 5.7(1)**: the union `⋃ n, P n` of a fair sequence is additively closed. -/
theorem lemma_5_7_1 {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hf : IsFairSeq R P) : IsAddClosed (⋃ n, P n) :=
  ⟨Set.mem_iUnion.mpr ⟨0, hf.zero_mem⟩, hf.add_total⟩

/-- **Carlson (2001) Lemma 5.7(2)**: given one-step covering extension, every covering of `P 0`
into `R₁⁺` extends to a covering of `⋃ n, P n` into `R₁⁺`. -/
theorem lemma_5_7_2 {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hmono : ∀ n, P n ⊆ P (n + 1))
    (hext : ∀ n (h : OrdCovering R (P n) Set.univ),
      ∃ h' : OrdCovering R (P (n + 1)) Set.univ, ∀ x ∈ P n, h'.toFun x = h.toFun x)
    (h0 : OrdCovering R (P 0) Set.univ) :
    ∃ hω : OrdCovering R (⋃ n, P n) Set.univ, ∀ x ∈ P 0, hω.toFun x = h0.toFun x := by
  have hmono_le : ∀ {n m : ℕ}, n ≤ m → P n ⊆ P m := fun {n m} hnm => by
    induction hnm with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let seq : ∀ n : ℕ, OrdCovering R (P n) Set.univ := fun n =>
    Nat.rec h0 (fun k hk => (hext k hk).choose) n
  have hstep : ∀ k, ∀ x ∈ P k, (seq (k + 1)).toFun x = (seq k).toFun x :=
    fun k x hx => (hext k (seq k)).choose_spec x hx
  have hagree : ∀ {n m : ℕ}, n ≤ m → ∀ x ∈ P n, (seq m).toFun x = (seq n).toFun x := by
    intro n m hnm
    induction hnm with
    | refl => intro x _; rfl
    | @step k hnk ih =>
      intro x hx
      rw [hstep k x (hmono_le hnk hx), ih x hx]
  have hwell : ∀ {n m : ℕ} {x : Ord}, x ∈ P n → x ∈ P m → (seq n).toFun x = (seq m).toFun x := by
    intro n m x hn hm
    rcases le_total n m with hnm | hmn
    · exact (hagree hnm x hn).symm
    · exact hagree hmn x hm
  let f : Ord → Ord := fun x =>
    if hx : ∃ n, x ∈ P n then (seq hx.choose).toFun x else 0
  have hf_eq : ∀ n, ∀ x ∈ P n, f x = (seq n).toFun x := by
    intro n x hx
    have hex : ∃ m, x ∈ P m := ⟨n, hx⟩
    simp only [f, dif_pos hex]
    exact hwell hex.choose_spec hx
  refine ⟨{
    toFun := f
    mapsTo := fun _ _ => Set.mem_univ _
    strictMonoOn := fun x hx y hy hxy => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
      let k := max n m
      have hxk : x ∈ P k := hmono_le (le_max_left n m) hn
      have hyk : y ∈ P k := hmono_le (le_max_right n m) hm
      rw [hf_eq k x hxk, hf_eq k y hyk]
      exact (seq k).strictMonoOn x hxk y hyk hxy
    map_zero := fun h0U => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h0U
      rw [hf_eq n 0 hn, (seq n).map_zero hn]
    map_add := fun x hx y hy hxy => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hxy
      let k := max (max n m) l
      have hxk : x ∈ P k := hmono_le ((le_max_left n m).trans (le_max_left _ l)) hn
      have hyk : y ∈ P k := hmono_le ((le_max_right n m).trans (le_max_left _ l)) hm
      have hxyk : x + y ∈ P k := hmono_le (le_max_right _ l) hl
      rw [hf_eq k (x + y) hxyk, hf_eq k x hxk, hf_eq k y hyk]
      exact (seq k).map_add x hxk y hyk hxyk
    map_lt1 := fun x hx y hy hxy h1 => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
      let k := max n m
      have hxk : x ∈ P k := hmono_le (le_max_left n m) hn
      have hyk : y ∈ P k := hmono_le (le_max_right n m) hm
      rw [hf_eq k x hxk, hf_eq k y hyk]
      exact (seq k).map_lt1 x hxk y hyk hxy h1
  }, fun x hx => hf_eq 0 x hx⟩

/-- **Carlson (2001) Lemma 5.7(3)**: if `P 0` is covered and coverings extend step-by-step,
then `⋃ n, P n` is covered (its image is a well-ordered subset of `Ordinal`). -/
theorem lemma_5_7_3 {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hmono : ∀ n, P n ⊆ P (n + 1))
    (hext : ∀ n (h : OrdCovering R (P n) Set.univ),
      ∃ h' : OrdCovering R (P (n + 1)) Set.univ, ∀ x ∈ P n, h'.toFun x = h.toFun x)
    (hcov : IsCovered R (P 0)) :
    IsCovered R (⋃ n, P n) := by
  obtain ⟨h0⟩ := hcov
  obtain ⟨hω, _⟩ := lemma_5_7_2 hmono hext h0
  exact ⟨hω⟩

/-- **Carlson (2001) Lemma 5.7(4)**: in a fair sequence, `a <₁ b` implies that for any
finite `X ⊆ Pω` below `a` and any finite `Y ⊆ Pω` in `[a, b)`, there is a reflection `f`
fixing `X`, sending `Y` strictly between `X` and `a`, and preserving `<`, `+`, and `<₁`. -/
theorem lemma_5_7_4 {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hf : IsFairSeq R P)
    {a b : Ord} (ha : a ∈ ⋃ n, P n) (hb : b ∈ ⋃ n, P n) (hab : a < b) (h1 : R 1 a b)
    (X Y : Finset Ord)
    (hX : ∀ x ∈ X, x ∈ ⋃ n, P n ∧ x < a)
    (hY : ∀ y ∈ Y, y ∈ ⋃ n, P n ∧ a ≤ y ∧ y < b) :
    ∃ f : Ord → Ord,
      (∀ x ∈ X, f x = x) ∧
      (∀ y ∈ Y, f y ∈ ⋃ n, P n ∧ f y < a ∧ ∀ x ∈ X, x < f y) ∧
      (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → f x < f y) ∧
      (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → (R 1 (f x) (f y) ↔ R 1 x y)) := by
  have hex_fin : ∀ (S : Finset Ord), (∀ z ∈ S, z ∈ ⋃ n, P n) → ∃ n, ∀ z ∈ S, z ∈ P n := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z S _ ih =>
      obtain ⟨n1, hn1⟩ := Set.mem_iUnion.mp (hS z (Finset.mem_insert_self z S))
      obtain ⟨n2, hn2⟩ := ih (fun w hw => hS w (Finset.mem_insert_of_mem hw))
      refine ⟨max n1 n2, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact hf.mono_le (le_max_left n1 n2) hn1
      · exact hf.mono_le (le_max_right n1 n2) (hn2 w hwS)
  obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
  obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
  obtain ⟨nXY, hnXY⟩ := hex_fin (X ∪ Y) (fun z hz => by
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact (hX z hzX).1
    · exact (hY z hzY).1)
  let N := max (max na nb) nXY
  have haN : a ∈ P N := hf.mono_le ((le_max_left na nb).trans (le_max_left _ nXY)) hna
  have hbN : b ∈ P N := hf.mono_le ((le_max_right na nb).trans (le_max_left _ nXY)) hnb
  obtain ⟨m, hNm, f, hfix, hmap, hmono, _, hlt1⟩ := hf.fair N a haN b hbN hab h1
  have hmem_m : ∀ z ∈ X ∪ Y, z ∈ P m := fun z hz =>
    hf.mono_le ((le_max_right _ nXY).trans hNm.le) (hnXY z hz)
  have hlt_b : ∀ z ∈ X ∪ Y, z < b := fun z hz => by
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact (hX z hzX).2.trans hab
    · exact (hY z hzY).2.2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hfix x (hmem_m x (Finset.mem_union_left Y hx)) (hX x hx).2
  · intro y hy
    obtain ⟨hmem, hlt, hgtX⟩ := hmap y (hmem_m y (Finset.mem_union_right X hy)) (hY y hy).2.1 (hY y hy).2.2
    exact ⟨Set.mem_iUnion.mpr ⟨m + 1, hmem⟩, hlt,
      fun x hx => hgtX x (hmem_m x (Finset.mem_union_left Y hx)) (hX x hx).2⟩
  · intro x hx y hy hxy
    exact hmono x (hmem_m x hx) y (hmem_m y hy) (hlt_b x hx) (hlt_b y hy) hxy
  · intro x hx y hy hxy
    exact hlt1 x (hmem_m x hx) y (hmem_m y hy) (hlt_b x hx) (hlt_b y hy) hxy

/-- **Carlson (2001) Lemma 5.8 (initial-segment correctness)**:
If `Pω = ⋃ n, P n` is an initial segment `Set.Iio λ` of `Ordinal` containing `1`,
each `P n` is finite and correct in `Pω`, and `Pω` is closed under `+`, then
`Pω` is closed upward under `R 1` (hence `IsCorrectIn R Pω Set.univ`). -/
theorem lemma_5_8_correct_in_R1 {R : ℕ → Ord → Ord → Prop} {P : ℕ → Set Ord}
    (hR : presents (· ≤ 1) true R)
    (hfin : ∀ n, (P n).Finite)
    (hclosed : IsAddClosed (⋃ n, P n))
    (h1_mem : (1 : Ord) ∈ ⋃ n, P n)
    (hinit : ∃ lam : Ord, (⋃ n, P n) = Set.Iio lam)
    (hcorr : ∀ n, IsCorrectIn R (P n) (⋃ k, P k)) :
    (∀ a ∈ ⋃ n, P n, ∀ b : Ord, a < b → R 1 a b → b ∈ ⋃ n, P n) ∧
      IsCorrectIn R (⋃ n, P n) Set.univ := by
  have hup : ∀ a ∈ ⋃ n, P n, ∀ b : Ord, a < b → R 1 a b → b ∈ ⋃ n, P n := by
    intro a ha b hab h1ab
    obtain ⟨lam, hlam⟩ := hinit
    by_contra hnot
    have hlam_le : lam ≤ b := by
      by_contra hlt
      push Not at hlt
      exact hnot (by rw [hlam]; exact hlt)
    obtain ⟨n, han⟩ := Set.mem_iUnion.mp ha
    have hPn_ne : (hfin n).toFinset.Nonempty := ⟨a, (hfin n).mem_toFinset.mpr han⟩
    let M : Ord := (hfin n).toFinset.max' hPn_ne
    have hM_mem : M ∈ P n := (hfin n).mem_toFinset.mp (Finset.max'_mem _ hPn_ne)
    have ha_le_M : a ≤ M := Finset.le_max' _ a ((hfin n).mem_toFinset.mpr han)
    have hM_in_U : M ∈ ⋃ k, P k := Set.mem_iUnion.mpr ⟨n, hM_mem⟩
    have hM1_in_U : M + 1 ∈ ⋃ k, P k := hclosed.2 M hM_in_U 1 h1_mem
    have hM1_lt_lam : M + 1 < lam := by rwa [hlam] at hM1_in_U
    have ha_lt_M1 : a < M + 1 := lt_of_le_of_lt ha_le_M (Order.lt_succ M)
    have h1_aM1 : R 1 a (M + 1) :=
      Proofs.N61.rowOne_between hR (by decide) ha_lt_M1.le (hM1_lt_lam.le.trans hlam_le) h1ab
    obtain ⟨c, hcPn, hM1_le_c, _⟩ := (hcorr n).2 a han (M + 1) hM1_in_U ha_lt_M1 h1_aM1
    have hc_le_M : c ≤ M := Finset.le_max' _ c ((hfin n).mem_toFinset.mpr hcPn)
    exact (not_lt_of_ge (hM1_le_c.trans hc_le_M)) (Order.lt_succ M)
  exact ⟨hup, Set.subset_univ _, fun a ha b _ hab h1ab => ⟨b, hup a ha b hab h1ab, le_rfl, h1ab⟩⟩

/-! ### 4. Isominimal Realizations and Generation (Theorems 5.9, 5.10, Corollary 5.11) -/

/-- `Thm59Witness R P Pstar`: the five properties of the isominimal realization `P*` of `P`
in Carlson (2001) Theorem 5.9. -/
structure Thm59Witness (R : ℕ → Ord → Ord → Prop) (P Pstar : Set Ord)
    (mc : Set Ord → Ord) (Generates : Set Ord → Set Ord → Prop) : Prop where
  iso : Nonempty (IsIsoR1 R P Pstar)
  closed : IsAddClosed Pstar
  correct : IsCorrectIn R Pstar Set.univ
  isominimal : IsIsominimal R Pstar
  gen_of_mc_le : ∀ Q : Set Ord, Pstar ⊆ Q → mc Q ≤ mc Pstar → Generates Pstar Q

/-- **Carlson (2001) Theorem 5.9 uniqueness**: any two witnesses `P₁*`, `P₂*` for isomorphic
patterns `P` are equal. -/
theorem thm_5_9_unique {R : ℕ → Ord → Ord → Prop} {P P1 P2 : Set Ord}
    {mc : Set Ord → Ord} {Gen : Set Ord → Set Ord → Prop}
    (w1 : Thm59Witness R P P1 mc Gen) (w2 : Thm59Witness R P P2 mc Gen) :
    P1 = P2 := by
  obtain ⟨e1⟩ := w1.iso
  obtain ⟨e2⟩ := w2.iso
  let e12 : IsIsoR1 R P1 P2 :=
    { toFun := fun x => e2.toFun (e1.invFun x)
      invFun := fun y => e1.toFun (e2.invFun y)
      mapsTo := fun x hx => e2.mapsTo _ (e1.invMapsTo x hx)
      invMapsTo := fun y hy => e1.mapsTo _ (e2.invMapsTo y hy)
      left_inv := fun x hx => by
        rw [e2.left_inv _ (e1.invMapsTo x hx), e1.right_inv x hx]
      right_inv := fun y hy => by
        rw [e1.left_inv _ (e2.invMapsTo y hy), e2.right_inv y hy]
      strictMonoOn := fun x hx y hy hxy =>
        e2.strictMonoOn _ (e1.invMapsTo x hx) _ (e1.invMapsTo y hy)
          (e1.symm.strictMonoOn x hx y hy hxy)
      map_zero := fun h0 => by
        have h0P : (0 : Ord) ∈ P := by
          have := e1.invMapsTo 0 h0
          rwa [e1.inv_map_zero h0] at this
        rw [e1.inv_map_zero h0, e2.map_zero h0P]
      inv_map_zero := fun h0 => by
        have h0P : (0 : Ord) ∈ P := by
          have := e2.invMapsTo 0 h0
          rwa [e2.inv_map_zero h0] at this
        rw [e2.inv_map_zero h0, e1.map_zero h0P]
      map_add := fun x hx y hy hxy => by
        have hsumP : e1.invFun x + e1.invFun y ∈ P := by
          have := e1.invMapsTo (x + y) hxy
          rwa [e1.inv_map_add x hx y hy hxy] at this
        rw [e1.inv_map_add x hx y hy hxy,
          e2.map_add _ (e1.invMapsTo x hx) _ (e1.invMapsTo y hy) hsumP]
      inv_map_add := fun x hx y hy hxy => by
        have hsumP : e2.invFun x + e2.invFun y ∈ P := by
          have := e2.invMapsTo (x + y) hxy
          rwa [e2.inv_map_add x hx y hy hxy] at this
        rw [e2.inv_map_add x hx y hy hxy,
          e1.map_add _ (e2.invMapsTo x hx) _ (e2.invMapsTo y hy) hsumP]
      map_lt1_iff := fun x hx y hy hxy => by
        have hlt : e1.invFun x < e1.invFun y := e1.symm.strictMonoOn x hx y hy hxy
        have h1 := e2.map_lt1_iff _ (e1.invMapsTo x hx) _ (e1.invMapsTo y hy) hlt
        have h2 := e1.symm.map_lt1_iff x hx y hy hxy
        change R 1 (e1.invFun x) (e1.invFun y) ↔ R 1 x y at h2
        rw [h1, h2] }
  exact (w1.isominimal.eq_of_iso w2.isominimal e12).1

/-- **Carlson (2001) Theorem 5.10** (generation characterization for covered patterns):
Given a covered pattern `P ⊆ Q` with isominimal realization `P*` satisfying `Thm59Witness`,
`P` generates `Q` iff (1) `mc Q = mc P`, (2) `Q` is covered, and (3) the isominimal realization
`Q*` of `Q` extends the isomorphism `eP : P ≃ P*`. -/
theorem thm_5_10 {R : ℕ → Ord → Ord → Prop} {P Q Pstar : Set Ord}
    {mc : Set Ord → Ord} {Gen : Set Ord → Set Ord → Prop}
    (hPQ : P ⊆ Q)
    (eP : IsIsoR1 R P Pstar)
    (hPiso : IsIsominimal R Pstar)
    (hP5 : ∀ S : Set Ord, Pstar ⊆ S → mc S ≤ mc Pstar → Gen Pstar S)
    (h_mc_eq : Gen P Q → mc Q = mc P)
    (h_mc_iso : ∀ {A B : Set Ord}, IsIsoR1 R A B → mc A = mc B)
    (h_cov_ext : Gen P Q →
      ∃ h : OrdCovering R Q Set.univ, ∀ x ∈ P, h.toFun x = eP.toFun x)
    (h_Qstar : IsCovered R Q →
      ∃ (Qstar : Set Ord) (_ : IsIsoR1 R Q Qstar), IsIsominimal R Qstar)
    (h_gen_pullback : ∀ (Qstar : Set Ord) (eQ : IsIsoR1 R Q Qstar),
      (∀ x ∈ P, eQ.toFun x = eP.toFun x) → Gen Pstar Qstar → Gen P Q) :
    Gen P Q ↔
      mc Q = mc P ∧ IsCovered R Q ∧
      ∃ (Qstar : Set Ord) (eQ : IsIsoR1 R Q Qstar),
        IsIsominimal R Qstar ∧ ∀ x ∈ P, eQ.toFun x = eP.toFun x := by
  constructor
  · intro hgen
    have hmc : mc Q = mc P := h_mc_eq hgen
    obtain ⟨h, hh_eq⟩ := h_cov_ext hgen
    have hQcov : IsCovered R Q := ⟨h⟩
    obtain ⟨Qstar, eQ, hQiso⟩ := h_Qstar hQcov
    -- Compose `h` with `eQ.symm` to map `Q*` into `R₁⁺`, sending `eQ(x) ↦ eP(x)` for `x ∈ P`.
    let h' : OrdCovering R Qstar Set.univ := h.comp eQ.symm.toCovering
    have hle_Q : ∀ x ∈ P, eQ.toFun x ≤ eP.toFun x := by
      intro x hx
      have h1 := hQiso h' (eQ.toFun x) (eQ.mapsTo x (hPQ hx))
      change eQ.toFun x ≤ h.toFun (eQ.invFun (eQ.toFun x)) at h1
      rwa [eQ.left_inv x (hPQ hx), hh_eq x hx] at h1
    let k : OrdCovering R Pstar Set.univ :=
      (eQ.toCovering.widenCod (Set.subset_univ Qstar)).comp
        ((OrdCovering.incl hPQ).comp eP.symm.toCovering)
    have hge_Q : ∀ x ∈ P, eP.toFun x ≤ eQ.toFun x := by
      intro x hx
      have h1 := hPiso k (eP.toFun x) (eP.mapsTo x hx)
      change eP.toFun x ≤ eQ.toFun (eP.invFun (eP.toFun x)) at h1
      rwa [eP.left_inv x hx] at h1
    have heq_on_P : ∀ x ∈ P, eQ.toFun x = eP.toFun x :=
      fun x hx => le_antisymm (hle_Q x hx) (hge_Q x hx)
    exact ⟨hmc, hQcov, Qstar, eQ, hQiso, heq_on_P⟩
  · rintro ⟨hmc, _, Qstar, eQ, _, heq_on_P⟩
    have hsub : Pstar ⊆ Qstar := by
      intro y hy
      have hxP := eP.invMapsTo y hy
      have h1 := heq_on_P (eP.invFun y) hxP
      rw [eP.right_inv y hy] at h1
      rw [← h1]
      exact eQ.mapsTo _ (hPQ hxP)
    have hmc_le : mc Qstar ≤ mc Pstar := by
      have h1 : mc Q = mc Qstar := h_mc_iso eQ
      have h2 : mc P = mc Pstar := h_mc_iso eP
      rw [← h1, ← h2, hmc]
    exact h_gen_pullback Qstar eQ heq_on_P (hP5 Qstar hsub hmc_le)

/-! ### 5. Characterizing the Core of `R₁⁺` (Carlson 2001 Theorem 5.12) -/

/-- `InCore R α`: `α` belongs to some finite additively closed isominimal substructure of `R₁⁺`. -/
def InCore (R : ℕ → Ord → Ord → Prop) (α : Ord) : Prop :=
  ∃ P : Set Ord, P.Finite ∧ IsAddClosed P ∧ IsIsominimal R P ∧ α ∈ P

/-- `ReflectsInf R κ`: Carlson's `κ <₁ ∞` reflection property on finite subsets of `Ord`:
for every finite `X < κ` and finite `Y` with `κ ≤ Y`, there exists a map `f` fixing `X`,
sending `Y` strictly between `X` and `κ`, and preserving `<`, `+`, and `<₁`. -/
def ReflectsInf (R : ℕ → Ord → Ord → Prop) (κ : Ord) : Prop :=
  ∀ (X Y : Finset Ord), (∀ x ∈ X, x < κ) → (∀ y ∈ Y, κ ≤ y) →
    ∃ f : Ord → Ord,
      (∀ x ∈ X, f x = x) ∧
      (∀ y ∈ Y, f y < κ ∧ ∀ x ∈ X, x < f y) ∧
      (∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a < b → f a < f b) ∧
      (∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a + b ∈ X ∪ Y → f (a + b) = f a + f b) ∧
      (∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a < b → (R 1 (f a) (f b) ↔ R 1 a b))

/-- If `κ` is in `InCore R`, then `κ` CANNOT satisfy `ReflectsInf R κ`! -/
theorem not_reflectsInf_of_inCore {R : ℕ → Ord → Ord → Prop} {κ : Ord}
    (hcore : InCore R κ) : ¬ ReflectsInf R κ := by
  intro hrefl
  obtain ⟨P, hPfin, _, hPiso, hκP⟩ := hcore
  let Pset := hPfin.toFinset
  let X := Pset.filter (fun x => x < κ)
  let Y := Pset.filter (fun y => κ ≤ y)
  have hXlt : ∀ x ∈ X, x < κ := fun x hx => (Finset.mem_filter.mp hx).2
  have hYge : ∀ y ∈ Y, κ ≤ y := fun y hy => (Finset.mem_filter.mp hy).2
  have hXY_eq : ∀ z, z ∈ X ∪ Y ↔ z ∈ P := by
    intro z
    simp only [Finset.mem_union, X, Y, Finset.mem_filter, Pset, hPfin.mem_toFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases lt_or_ge z κ with hlt | hge
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hge⟩
  obtain ⟨f, hfix, hmap, hmono, hadd, hlt1⟩ := hrefl X Y hXlt hYge
  let hcov : OrdCovering R P Set.univ :=
    { toFun := f
      mapsTo := fun _ _ => Set.mem_univ _
      strictMonoOn := fun a ha b hb hab =>
        hmono a ((hXY_eq a).mpr ha) b ((hXY_eq b).mpr hb) hab
      map_zero := fun h0 => by
        by_cases hz : (0 : Ord) < κ
        · exact hfix 0 (Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr h0, hz⟩)
        · have hκ0 : κ = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hz)
          have hlt0 : f 0 < κ := (hmap 0 (Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr h0, hκ0.le⟩)).1
          rw [hκ0] at hlt0
          exact (not_lt_of_ge (bot_le : (0 : Ord) ≤ f 0) hlt0).elim
      map_add := fun a ha b hb hab =>
        hadd a ((hXY_eq a).mpr ha) b ((hXY_eq b).mpr hb) ((hXY_eq (a + b)).mpr hab)
      map_lt1 := fun a ha b hb hab h1 =>
        (hlt1 a ((hXY_eq a).mpr ha) b ((hXY_eq b).mpr hb) hab).mpr h1 }
  have hle : κ ≤ f κ := hPiso hcov κ hκP
  have hκY : κ ∈ Y := Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr hκP, le_rfl⟩
  have hlt : f κ < κ := (hmap κ hκY).1
  exact (not_lt_of_ge hle) hlt

/-- **Carlson (2001) Theorem 5.12** (forward direction):
Assume `InCore R` is downward closed and every finite additively closed subset of `R₁⁺`
admits an isominimal copy. If `κ` is the least ordinal not in `InCore R`, then `ReflectsInf R κ`. -/
theorem core_least_outside_reflectsInf {R : ℕ → Ord → Ord → Prop} {κ : Ord}
    (hκ_not : ¬ InCore R κ)
    (hbelow : ∀ α < κ, InCore R α)
    (hdown : ∀ {α β : Ord}, α < β → InCore R β → InCore R α)
    (hisocopy : ∀ (S : Set Ord), S.Finite → IsAddClosed S →
      ∃ (Sstar : Set Ord) (_ : IsIsoR1 R S Sstar), IsIsominimal R Sstar)
    (hadd_closure : ∀ (T : Finset Ord),
      ∃ (S : Set Ord), S.Finite ∧ IsAddClosed S ∧ (∀ z ∈ T, z ∈ S)) :
    ReflectsInf R κ := by
  intro X Y hXlt hYge
  -- For each `x ∈ X`, pick a finite add-closed isominimal `Px x ∋ x`.
  let Px : ∀ x : Ord, Set Ord := fun x =>
    if hx : x ∈ X then (hbelow x (hXlt x hx)).choose else ∅
  have hPx_fin : ∀ x ∈ X, (Px x).Finite := by
    intro x hx; simp only [Px, dif_pos hx]; exact (hbelow x (hXlt x hx)).choose_spec.1
  have hPx_iso : ∀ x ∈ X, IsIsominimal R (Px x) := by
    intro x hx; simp only [Px, dif_pos hx]; exact (hbelow x (hXlt x hx)).choose_spec.2.2.1
  have hPx_mem : ∀ x ∈ X, x ∈ Px x := by
    intro x hx; simp only [Px, dif_pos hx]; exact (hbelow x (hXlt x hx)).choose_spec.2.2.2
  -- Finite union `P_X` of all `Px x` (`x ∈ X`) is finite and isominimal.
  let P_X : Set Ord := ⋃ x ∈ X, Px x
  have hPX_fin : P_X.Finite := X.finite_toSet.biUnion (fun x hx => hPx_fin x hx)
  have hPX_iso : IsIsominimal R P_X := IsIsominimal.biUnion_finset X Px hPx_iso
  have hX_sub_PX : ∀ x ∈ X, x ∈ P_X := fun x hx => Set.mem_biUnion hx (hPx_mem x hx)
  -- Close `P_X ∪ Y` under addition inside a finite add-closed set `S`.
  let T : Finset Ord := hPX_fin.toFinset ∪ Y
  obtain ⟨S, hS_fin, hS_closed, hS_sub⟩ := hadd_closure T
  have hPX_sub_S : P_X ⊆ S := fun z hz => hS_sub z (Finset.mem_union_left Y (hPX_fin.mem_toFinset.mpr hz))
  have hY_sub_S : ∀ y ∈ Y, y ∈ S := fun y hy => hS_sub y (Finset.mem_union_right _ hy)
  have hXY_sub_S : ∀ z ∈ X ∪ Y, z ∈ S := fun z hz => by
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact hPX_sub_S (hX_sub_PX z hzX)
    · exact hY_sub_S z hzY
  -- Take the isominimal copy `S*` of `S` via `e : S ≃ S*`.
  obtain ⟨Sstar, e, hSstar_iso⟩ := hisocopy S hS_fin hS_closed
  -- `S*` is finite, add-closed, and isominimal, so every element of `S*` is in `InCore R`, hence `< κ`.
  have hSstar_fin : Sstar.Finite := by
    have hEq : Sstar = e.toFun '' S := by
      ext y; constructor
      · intro hy; exact ⟨e.invFun y, e.invMapsTo y hy, e.right_inv y hy⟩
      · rintro ⟨x, hx, rfl⟩; exact e.mapsTo x hx
    rw [hEq]; exact hS_fin.image e.toFun
  have hSstar_closed : IsAddClosed Sstar := by
    refine ⟨?_, ?_⟩
    · have h0 := e.mapsTo 0 hS_closed.1
      rwa [e.map_zero hS_closed.1] at h0
    · intro a ha b hb
      have haS := e.invMapsTo a ha
      have hbS := e.invMapsTo b hb
      have hsum := e.mapsTo (e.invFun a + e.invFun b) (hS_closed.2 _ haS _ hbS)
      rwa [e.map_add _ haS _ hbS (hS_closed.2 _ haS _ hbS),
        e.right_inv a ha, e.right_inv b hb] at hsum
  have hSstar_lt : ∀ z ∈ Sstar, z < κ := by
    intro z hz
    have hz_core : InCore R z := ⟨Sstar, hSstar_fin, hSstar_closed, hSstar_iso, hz⟩
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hlt
    · exact hκ_not hz_core
    · exact hκ_not (hdown hlt hz_core)
  -- `e` fixes `P_X` pointwise: `z ≤ e z` (by `hPX_iso`) and `e z ≤ z` (by `hSstar_iso` on `e.symm`).
  have he_fix : ∀ z ∈ P_X, e.toFun z = z := by
    intro z hz
    have hle : z ≤ e.toFun z :=
      hPX_iso ((e.toCovering.restrictDom hPX_sub_S).widenCod (Set.subset_univ Sstar)) z hz
    have hge : e.toFun z ≤ z := by
      have h1 := hSstar_iso (e.symm.toCovering.widenCod (Set.subset_univ S)) (e.toFun z) (e.mapsTo z (hPX_sub_S hz))
      change e.toFun z ≤ e.invFun (e.toFun z) at h1
      rwa [e.left_inv z (hPX_sub_S hz)] at h1
    exact le_antisymm hge hle
  refine ⟨e.toFun, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact he_fix x (hX_sub_PX x hx)
  · intro y hy
    refine ⟨hSstar_lt _ (e.mapsTo y (hY_sub_S y hy)), fun x hx => ?_⟩
    rw [← he_fix x (hX_sub_PX x hx)]
    exact e.strictMonoOn x (hPX_sub_S (hX_sub_PX x hx)) y (hY_sub_S y hy)
      ((hXlt x hx).trans_le (hYge y hy))
  · intro a ha b hb hab
    exact e.strictMonoOn a (hXY_sub_S a ha) b (hXY_sub_S b hb) hab
  · intro a ha b hb hab
    exact e.map_add a (hXY_sub_S a ha) b (hXY_sub_S b hb) (hXY_sub_S (a + b) hab)
  · intro a ha b hb hab
    exact e.map_lt1_iff a (hXY_sub_S a ha) b (hXY_sub_S b hb) hab

/-- **Carlson (2001) Theorem 5.12** (complete dichotomy):
Under downward closure of `InCore R`, isominimal copies of finite add-closed subsets,
and finite additive closure, the core `InCore R` is either:
- `Set.Iio κ` for the least ordinal `κ` satisfying `ReflectsInf R κ` (`κ <₁ ∞`), or
- all of `Ordinal` (`Set.univ`) if no ordinal satisfies `ReflectsInf R κ`. -/
theorem thm_5_12 {R : ℕ → Ord → Ord → Prop}
    (hdown : ∀ {α β : Ord}, α < β → InCore R β → InCore R α)
    (hisocopy : ∀ (S : Set Ord), S.Finite → IsAddClosed S →
      ∃ (Sstar : Set Ord) (_ : IsIsoR1 R S Sstar), IsIsominimal R Sstar)
    (hadd_closure : ∀ (T : Finset Ord),
      ∃ (S : Set Ord), S.Finite ∧ IsAddClosed S ∧ (∀ z ∈ T, z ∈ S)) :
    (∃ κ : Ord, ReflectsInf R κ ∧ (∀ α < κ, ¬ ReflectsInf R α) ∧
      {α | InCore R α} = Set.Iio κ) ∨
    ((∀ κ : Ord, ¬ ReflectsInf R κ) ∧ ∀ α : Ord, InCore R α) := by
  by_cases hex : ∃ κ : Ord, ¬ InCore R κ
  · left
    let S : Set Ord := {κ | ¬ InCore R κ}
    have hSne : S.Nonempty := hex
    let κ : Ord := sInf S
    have hκ_not : ¬ InCore R κ := csInf_mem hSne
    have hbelow : ∀ α < κ, InCore R α := by
      intro α hα
      by_contra hnot
      exact (not_lt_of_ge (csInf_le ⟨0, fun _ _ => bot_le⟩ hnot)) hα
    have hrefl : ReflectsInf R κ :=
      core_least_outside_reflectsInf hκ_not hbelow hdown hisocopy hadd_closure
    refine ⟨κ, hrefl, fun α hα => not_reflectsInf_of_inCore (hbelow α hα), ?_⟩
    ext α
    simp only [Set.mem_setOf_eq, Set.mem_Iio]
    constructor
    · intro hα
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with rfl | hlt
      · exact hκ_not hα
      · exact hκ_not (hdown hlt hα)
    · exact hbelow α
  · right
    push Not at hex
    exact ⟨fun κ => not_reflectsInf_of_inCore (hex κ), hex⟩

/-! ### 6. Concrete `R1Calculator` Checks Below `ε₀` (`by decide`) -/

section SubEps0Checks

open R1Calculator

private def oOne : ONote := ONote.ofNat 1
private def oTwo : ONote := ONote.ofNat 2
private def oOmega : ONote := ONote.omega
private def oOmegaSucc : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 0
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 0
private def oOmegaPowOmegaPlusOmegaSucc : ONote := ONote.oadd oOmega 1 oOmegaSucc

theorem r1calc_zero_one :
    endpoint 0 = 0 ∧ endpoint oOne = oOne := by decide

theorem r1calc_omega_interval :
    endpoint oOmega = oOmegaSucc ∧
      intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaSucc, by decide⟩ = true := by decide

theorem r1calc_omegaSq_interval :
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
      intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true := by decide

theorem r1calc_omegaPowOmega_endpoint :
    endpoint oOmegaPowOmega = oOmegaPowOmegaPlusOmegaSucc := by decide

end SubEps0Checks

end LogicUnity.CrossRepo.RnCarlson2001Sec5Core

#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.OrdCovering.comp
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.OrdCovering.eqOn_of_surj
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.OrdCovering.le_self_of_mapsTo_self
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.IsIsominimal.eq_of_iso
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.IsIsominimal.union
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.IsIsominimal.biUnion_finset
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_5
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_7_1
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_7_2
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_7_3
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_7_4
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.lemma_5_8_correct_in_R1
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.thm_5_9_unique
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.thm_5_10
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.not_reflectsInf_of_inCore
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.core_least_outside_reflectsInf
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.thm_5_12
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.r1calc_zero_one
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.r1calc_omega_interval
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.r1calc_omegaSq_interval
#print axioms LogicUnity.CrossRepo.RnCarlson2001Sec5Core.r1calc_omegaPowOmega_endpoint
