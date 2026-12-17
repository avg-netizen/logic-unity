import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Order.WellFounded
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.WithBot

/-!
# Freund & Rathjen (2021): Dilator `ν`-Collapses `ψ_ν(D)`, Categoricity,
# Unconditional Well-Foundedness, and `1`-Collapse / Bachmann–Howard Equivalence

Formalizes unconditionally in Lean 4 (standard axioms only, zero `sorry`, zero `native_decide`)
Sections 1–4 of Anton Freund & Michael Rathjen (2021),
*Well ordering principles for iterated Π¹₁-comprehension* (`arXiv:2112.08005v1`):

1. **Predilators, Dilators & `ν`-Collapses (§1):**
   `Predilator`, `Dilator`, `BHCollapse` (Def. 1.2), `NuCollapse` (Def. 1.4: `π : X ↪o ν ×ₗ D(X)`,
   well-founded subterm relation `⊳`, `GD_γ`, `G_γ`, range condition).
2. **Existence, Functoriality & Categoricity (§2):**
   - `prop_2_1`: Unique commuting embedding `f : X ↪o Y` from a `μ`-collapse `X` to a `ν`-collapse `Y`
     over any embedding `I : μ ↪o ν` (Proposition 2.1).
   - `cor_2_2`: Order-isomorphism categoricity `X ≃o Y` of all `ν`-fixed points of `D` (Corollary 2.2).
   - `Trace` & `normalForm_exists_unique` (Definition 2.3, Lemma 2.4).
   - Explicit term system `PsiPlus ν D` with linear order (`Lemma 2.7`) and suborder `Psi ν D`
     satisfying `thm_2_9 : NuCollapse ν D (Psi ν D)` (Theorem 2.9) and `cor_2_10` (Corollary 2.10).
3. **Unconditional Well-Foundedness of `ν`-Fixed Points (§3):**
   `X_α`, `E_α^D`, `E_α` (Def. 3.2), `W_α` & `W` by well-founded recursion on `ν` (Def. 3.3),
   `lemma_3_4`, `cor_3_5`, `lemma_3_6`, `B` & `M` (Def. 3.7), `lemma_3_8`, `prop_3_9` (`M ⊆ B`),
   `V` (Def. 3.10), `cor_3_11`, and `thm_3_12` (`WellFounded ((· < ·) : X → X → Prop)` for every
   `ν`-fixed point `X` of a dilator `D`, hence `psi_wellFounded` for `Psi ν D`).
4. **Booting Up & Concrete Dilator Instantiations (§4 & Example 1.5):**
   - `prop_4_1`: Extracting a `1`-fixed point from a well-founded surjective Bachmann–Howard collapse.
   - `omegaDilator` (Example 1.5: Cantor normal form dilator `ω(·)`) and predilator composition `comp`.
   - `thm_4_2`: Every `1`-fixed point of `ω ∘ D` is a Bachmann–Howard fixed point of `D`.
   - `prop_4_3`: `ω(Y)` is a `1`-fixed point of `X ↦ 1 + Y × X`.
   - Unconditional well-foundedness of `Psi (Fin 1) omegaDilator` (`ε₀`) and
     `Psi (WithTop ℕ) omegaDilator` (Buchholz's `OT`, `1^∞ = ψ(Ω_ω)`).
-/

namespace LogicUnity.CrossRepo.RnDilatorIteratedCollapse

open Classical

/-! ### 0. Order-Embedding Helpers -/

/-- Lexicographic product of two order embeddings. -/
noncomputable def prodLexEmb {α β γ δ : Type} [LinearOrder α] [LinearOrder β]
    [LinearOrder γ] [LinearOrder δ] (f : α ↪o γ) (g : β ↪o δ) : (α ×ₗ β) ↪o (γ ×ₗ δ) where
  toFun p := toLex (f (ofLex p).1, g (ofLex p).2)
  inj' p q h := by
    have h1 := congrArg (fun x => (ofLex x).1) h
    have h2 := congrArg (fun x => (ofLex x).2) h
    simp only [ofLex_toLex] at h1 h2
    exact ofLex.injective (Prod.ext (f.injective h1) (g.injective h2))
  map_rel_iff' {p q} := by
    change toLex (f (ofLex p).1, g (ofLex p).2) ≤ toLex (f (ofLex q).1, g (ofLex q).2) ↔ p ≤ q
    simp only [Prod.Lex.le_iff, ofLex_toLex, f.lt_iff_lt, f.injective.eq_iff, g.le_iff_le]

@[simp]
theorem prodLexEmb_apply {α β γ δ : Type} [LinearOrder α] [LinearOrder β]
    [LinearOrder γ] [LinearOrder δ] (f : α ↪o γ) (g : β ↪o δ) (p : α ×ₗ β) :
    prodLexEmb f g p = toLex (f (ofLex p).1, g (ofLex p).2) := rfl

/-- Identity order embedding. -/
def idEmb (X : Type) [LinearOrder X] : X ↪o X := RelEmbedding.refl (· ≤ ·)

@[simp]
theorem idEmb_apply {X : Type} [LinearOrder X] (x : X) : idEmb X x = x := rfl

/-- Composition of order embeddings `(g ∘ f)`. -/
def compEmb {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (g : Y ↪o Z) (f : X ↪o Y) : X ↪o Z := f.trans g

@[simp]
theorem compEmb_apply {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (g : Y ↪o Z) (f : X ↪o Y) (x : X) : compEmb g f x = g (f x) := rfl

/-- Inclusion order embedding of a subtype. -/
def subtypeEmb {X : Type} [LinearOrder X] (S : Set X) : S ↪o X :=
  OrderEmbedding.subtype S

/-- Inclusion order embedding between nested subtypes. -/
def subtypeMonoEmb {X : Type} [LinearOrder X] {S T : Set X} (h : S ⊆ T) : S ↪o T where
  toFun x := ⟨x.1, h x.2⟩
  inj' _ _ heq := Subtype.ext (by simpa using congrArg Subtype.val heq)
  map_rel_iff' := Iff.rfl

/-- Inclusion order embedding of a `Finset` into `X`. -/
def finsetEmb {X : Type} [LinearOrder X] (a : Finset X) : a ↪o X where
  toFun x := x.1
  inj' _ _ heq := Subtype.ext heq
  map_rel_iff' := Iff.rfl

/-- Inclusion order embedding between nested `Finset`s. -/
def finsetMonoEmb {X : Type} [LinearOrder X] {a b : Finset X} (h : a ⊆ b) : a ↪o b where
  toFun x := ⟨x.1, h x.2⟩
  inj' _ _ heq := Subtype.ext (by simpa using congrArg Subtype.val heq)
  map_rel_iff' := Iff.rfl

/-- Unique order isomorphism between `Fin a.card` and a finite linearly ordered set `a : Finset X`. -/
noncomputable def finsetOrderIso {X : Type} [LinearOrder X] (a : Finset X) : Fin a.card ≃o a :=
  a.orderIsoOfFin rfl

/-- Strictly increasing enumeration `Fin a.card ↪o X` with range `a`. -/
noncomputable def finsetEnum {X : Type} [LinearOrder X] (a : Finset X) : Fin a.card ↪o X :=
  compEmb (finsetEmb a) (finsetOrderIso a).toOrderEmbedding

theorem finsetEnum_range {X : Type} [LinearOrder X] (a : Finset X) :
    Set.range (finsetEnum a) = (a : Set X) := by
  ext x
  simp only [Set.mem_range, finsetEnum, compEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact (finsetOrderIso a i).2
  · intro hx
    refine ⟨(finsetOrderIso a).symm ⟨x, hx⟩, ?_⟩
    change ((finsetOrderIso a) ((finsetOrderIso a).symm ⟨x, hx⟩)).1 = x
    simp

theorem finsetEnum_image_univ {X : Type} [LinearOrder X] (a : Finset X) :
    Finset.univ.image (finsetEnum a) = a := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have h := Set.ext_iff.mp (finsetEnum_range a) x
  simpa [Set.mem_range] using h

/-- Two order embeddings `Fin n ↪o X` and `Fin m ↪o X` with the same range have `n = m` and
agree up to `Fin.cast`. -/
theorem fin_emb_unique {X : Type} [LinearOrder X] {n m : ℕ}
    (e₁ : Fin n ↪o X) (e₂ : Fin m ↪o X) (hr : Set.range e₁ = Set.range e₂) :
    ∃ h : n = m, ∀ i : Fin n, e₁ i = e₂ (Fin.cast h i) := by
  have hcard : (Finset.univ.image e₁).card = (Finset.univ.image e₂).card := by
    congr 1
    ext x
    have := Set.ext_iff.mp hr x
    simpa [Set.mem_range] using this
  rw [Finset.card_image_of_injective _ e₁.injective,
      Finset.card_image_of_injective _ e₂.injective,
      Finset.card_fin, Finset.card_fin] at hcard
  refine ⟨hcard, ?_⟩
  subst hcard
  -- Now e₁, e₂ : Fin n ↪o X have the same range; show e₁ = e₂ by strong induction on i.1.
  intro i
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he₁_in : e₁ ⟨k, hk⟩ ∈ Set.range e₂ := hr ▸ ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := he₁_in
    have he₂_in : e₂ ⟨k, hk⟩ ∈ Set.range e₁ := hr.symm ▸ ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨m', hm'⟩ := he₂_in
    have hle : k ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      have := ih j.1 hlt j.2
      simp only [Fin.cast_refl, id_eq] at this
      rw [show (⟨j.1, j.2⟩ : Fin n) = j from Fin.eta j j.2, hj] at this
      exact hlt.ne (congrArg Fin.val (e₁.injective this))
    have hle2 : k ≤ m'.1 := by
      by_contra hlt
      push Not at hlt
      have := ih m'.1 hlt m'.2
      simp only [Fin.cast_refl, id_eq] at this
      rw [show (⟨m'.1, m'.2⟩ : Fin n) = m' from Fin.eta m' m'.2, hm'] at this
      exact hlt.ne' (congrArg Fin.val (e₂.injective this))
    have h1 : e₁ ⟨k, hk⟩ ≤ e₁ m' := e₁.monotone hle2
    rw [hm'] at h1
    have h2 : e₂ ⟨k, hk⟩ ≤ e₂ j := e₂.monotone hle
    rw [hj] at h2
    exact le_antisymm h1 h2

/-! ### 1. Predilators, Dilators, Bachmann–Howard Collapses, and `ν`-Collapses (§1) -/

/-- Definition 1.1: A predilator is a functor `D : LO → LO` together with a natural
transformation `supp : D ⇒ Finset` satisfying the support condition. -/
structure Predilator where
  obj : (X : Type) → [LinearOrder X] → Type
  lin : (X : Type) → [LinearOrder X] → LinearOrder (obj X)
  map : {X Y : Type} → [LinearOrder X] → [LinearOrder Y] → (X ↪o Y) →
    @OrderEmbedding (obj X) (obj Y) (lin X).toLE (lin Y).toLE
  map_id : ∀ {X : Type} [LinearOrder X] (x : obj X), map (idEmb X) x = x
  map_comp : ∀ {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (g : Y ↪o Z) (f : X ↪o Y) (x : obj X), map (compEmb g f) x = map g (map f x)
  supp : {X : Type} → [LinearOrder X] → obj X → Finset X
  supp_natural : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (x : obj X),
    supp (map f x) = (supp x).image f
  supp_cond : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (y : obj Y),
    (∀ s ∈ supp y, s ∈ Set.range f) → ∃ x : obj X, map f x = y

attribute [instance] Predilator.lin

/-- A dilator is a predilator that preserves well-foundedness. -/
structure Dilator extends Predilator where
  preserves_wf : ∀ {X : Type} [LinearOrder X],
    WellFounded ((· < ·) : X → X → Prop) →
    WellFounded ((· < ·) : obj X → obj X → Prop)

namespace Predilator

variable (D : Predilator)

theorem map_congr {X Y : Type} [LinearOrder X] [LinearOrder Y] {f g : X ↪o Y}
    (h : ∀ x, f x = g x) (τ : D.obj X) : D.map f τ = D.map g τ := by
  have hfg : f = g := DFunLike.ext f g h
  rw [hfg]

theorem map_eq_of_supp_eq {X Y : Type} [LinearOrder X] [LinearOrder Y] {f g : X ↪o Y}
    {τ : D.obj X} (h : ∀ s ∈ D.supp τ, f s = g s) : D.map f τ = D.map g τ := by
  let a := D.supp τ
  obtain ⟨τ₀, hτ₀⟩ := D.supp_cond (finsetEmb a) τ (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  rw [← hτ₀, ← D.map_comp, ← D.map_comp]
  apply D.map_congr
  intro ⟨s, hs⟩
  exact h s hs

theorem supp_mem_range_of_map {X Y : Type} [LinearOrder X] [LinearOrder Y]
    (f : X ↪o Y) (x : D.obj X) {s : Y} (hs : s ∈ D.supp (D.map f x)) : s ∈ Set.range f := by
  rw [D.supp_natural] at hs
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨r, rfl⟩

end Predilator

/-- Definition 1.2: A Bachmann–Howard collapse for a predilator `D` on a linear order `Z`. -/
structure BHCollapse (D : Predilator) (Z : Type) [LinearOrder Z] where
  theta : D.obj Z → Z
  mono : ∀ σ τ : D.obj Z, σ < τ → (∀ r ∈ D.supp σ, r < theta τ) → theta σ < theta τ
  supp_lt : ∀ σ : D.obj Z, ∀ r ∈ D.supp σ, r < theta σ

/-- Data for Definition 1.4: an order embedding `π : X ↪o ν ×ₗ D(X)` with well-founded
subterm relation `s ⊳ t ↔ s ∈ supp (π t).2`. -/
structure NuCollapseData (ν : Type) [LinearOrder ν] (D : Predilator) (X : Type) [LinearOrder X] where
  pi : X ↪o (ν ×ₗ D.obj X)
  wf_subterm : WellFounded (fun s t : X => s ∈ D.supp (ofLex (pi t)).2)

namespace NuCollapseData

variable {ν : Type} [LinearOrder ν] {D : Predilator} {X : Type} [LinearOrder X]
variable (c : NuCollapseData ν D X)

/-- First component `α` of `π(t) = (α, τ)`. -/
def piFst (t : X) : ν := (ofLex (c.pi t)).1

/-- Second component `τ` of `π(t) = (α, τ)`. -/
def piSnd (t : X) : D.obj X := (ofLex (c.pi t)).2

/-- Subterm relation `s ⊳ t :⇔ s ∈ supp_X(τ)` where `π(t) = (α, τ)`. -/
def subterm (s t : X) : Prop := s ∈ D.supp (c.piSnd t)

theorem pi_eq (t : X) : c.pi t = toLex (c.piFst t, c.piSnd t) := by
  simp [piFst, piSnd]

/-- `G^D_γ : X → [D(X)]^{<ω}` from Definition 1.4, defined by recursion along `⊳`. -/
noncomputable def GD (γ : ν) : X → Finset (D.obj X) :=
  c.wf_subterm.fix fun t ih =>
    if γ ≤ c.piFst t then
      insert (c.piSnd t) ((D.supp (c.piSnd t)).attach.biUnion fun s => ih s.1 s.2)
    else ∅

/-- `G_γ : D(X) → [D(X)]^{<ω}` from Definition 1.4. -/
noncomputable def G (γ : ν) (τ : D.obj X) : Finset (D.obj X) :=
  (D.supp τ).biUnion (c.GD γ)

theorem GD_eq (γ : ν) (t : X) :
    c.GD γ t = if γ ≤ c.piFst t then insert (c.piSnd t) (c.G γ (c.piSnd t)) else ∅ := by
  conv_lhs => unfold GD
  rw [WellFounded.fix_eq]
  split_ifs with h
  · congr 1
    ext σ
    simp [G, GD]
  · rfl

theorem GD_of_le {γ : ν} {t : X} (h : γ ≤ c.piFst t) :
    c.GD γ t = insert (c.piSnd t) (c.G γ (c.piSnd t)) := by
  rw [GD_eq, if_pos h]

theorem GD_of_lt {γ : ν} {t : X} (h : c.piFst t < γ) :
    c.GD γ t = ∅ := by
  rw [GD_eq, if_neg (not_le.mpr h)]

theorem mem_G_iff {γ : ν} {τ σ : D.obj X} :
    σ ∈ c.G γ τ ↔ ∃ s ∈ D.supp τ, σ ∈ c.GD γ s := by
  simp [G]

/-- Finite downward closure of `t` under `⊳`. -/
noncomputable def downClose : X → Finset X :=
  c.wf_subterm.fix fun t ih =>
    insert t ((D.supp (c.piSnd t)).attach.biUnion fun s => ih s.1 s.2)

theorem downClose_eq (t : X) :
    c.downClose t = insert t ((D.supp (c.piSnd t)).biUnion c.downClose) := by
  conv_lhs => unfold downClose
  rw [WellFounded.fix_eq]
  congr 1
  ext r
  simp [downClose]

theorem mem_downClose_self (t : X) : t ∈ c.downClose t := by
  rw [downClose_eq]; exact Finset.mem_insert_self ..

theorem downClose_closed {t s r : X} (hs : s ∈ c.downClose t) (hr : c.subterm r s) :
    r ∈ c.downClose t := by
  induction t using c.wf_subterm.induction generalizing s r with
  | h t ih =>
    rw [downClose_eq] at hs ⊢
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, c.mem_downClose_self r⟩)
    · obtain ⟨u, hu, hsu⟩ := Finset.mem_biUnion.mp hs'
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, ih u hu hsu hr⟩)

/-- Proper downward closure of `t` under `⊳` (all strict predecessors in `⊳⁺`). -/
noncomputable def strictDownClose (t : X) : Finset X :=
  (D.supp (c.piSnd t)).biUnion c.downClose

theorem strictDownClose_closed {t s r : X} (hs : s ∈ c.strictDownClose t) (hr : c.subterm r s) :
    r ∈ c.strictDownClose t := by
  obtain ⟨u, hu, hsu⟩ := Finset.mem_biUnion.mp hs
  exact Finset.mem_biUnion.mpr ⟨u, hu, c.downClose_closed hsu hr⟩

theorem not_mem_strictDownClose_self (t : X) : t ∉ c.strictDownClose t := by
  have htr : ∀ x y : X, y ∈ c.downClose x → y = x ∨ Relation.TransGen c.subterm y x := by
    intro x
    induction x using c.wf_subterm.induction with
    | h x ih =>
      intro y hy
      rw [downClose_eq] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl rfl
      · obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.mp hy'
        rcases ih u hu y hyu with rfl | htr
        · exact Or.inr (Relation.TransGen.single hu)
        · exact Or.inr (htr.tail hu)
  intro hmem
  obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.mp hmem
  have hcyc : Relation.TransGen c.subterm t t := by
    rcases htr u t htu with rfl | h'
    · exact Relation.TransGen.single hu
    · exact h'.tail hu
  exact (c.wf_subterm.transGen.irrefl).irrefl t hcyc

end NuCollapseData

/-- Definition 1.4: A `ν`-collapse for a predilator `D` on a linear order `X`. -/
structure NuCollapse (ν : Type) [LinearOrder ν] (D : Predilator) (X : Type) [LinearOrder X]
    extends NuCollapseData ν D X where
  range_pi : ∀ (α : ν) (τ : D.obj X),
    (∃ t : X, pi t = toLex (α, τ)) ↔ ∀ σ ∈ toNuCollapseData.G α τ, σ < τ

namespace NuCollapse

variable {ν : Type} [LinearOrder ν] {D : Predilator} {X : Type} [LinearOrder X]
variable (c : NuCollapse ν D X)

theorem G_lt_self (t : X) : ∀ σ ∈ c.G (c.piFst t) (c.piSnd t), σ < c.piSnd t :=
  (c.range_pi (c.piFst t) (c.piSnd t)).mp ⟨t, c.pi_eq t⟩

end NuCollapse

/-! ### 2. Functoriality & Categoricity of `ν`-Fixed Points (Proposition 2.1, Corollary 2.2) -/

section Prop21

variable {μ ν : Type} [LinearOrder μ] [LinearOrder ν] {D : Predilator}
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

/-- A subset `a : Finset X` is `⊳`-closed if `s ⊳ t ∈ a → s ∈ a`. -/
def IsClosed (c : NuCollapseData μ D X) (a : Finset X) : Prop :=
  ∀ t ∈ a, ∀ s, c.subterm s t → s ∈ a

/-- Restricted map `π_a : a ↪o μ ×ₗ D(a)` on a closed finite subset `a`. -/
noncomputable def piSub (c : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed c a) :
    a ↪o (μ ×ₗ D.obj a) := by
  have hex : ∀ t : a, ∃ τ₀ : D.obj a, D.map (finsetEmb a) τ₀ = c.piSnd t.1 := fun t =>
    D.supp_cond (finsetEmb a) (c.piSnd t.1) fun s hs => ⟨⟨s, ha t.1 t.2 s hs⟩, rfl⟩
  let g : a → μ ×ₗ D.obj a := fun t => toLex (c.piFst t.1, (hex t).choose)
  have hcomm : ∀ t : a, prodLexEmb (idEmb μ) (D.map (finsetEmb a)) (g t) = c.pi t.1 := by
    intro t
    simp only [g, prodLexEmb_apply, ofLex_toLex, idEmb_apply, (hex t).choose_spec, c.pi_eq]
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro s t hst
    apply Subtype.ext
    apply c.pi.injective
    rw [← hcomm s, ← hcomm t, hst]
  · intro s t
    have := (prodLexEmb (idEmb μ) (D.map (finsetEmb a))).le_iff_le (a := g s) (b := g t)
    rw [hcomm s, hcomm t, c.pi.le_iff_le] at this
    exact this.symm

theorem piSub_comm (c : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed c a) (t : a) :
    prodLexEmb (idEmb μ) (D.map (finsetEmb a)) (piSub c a ha t) = c.pi t.1 := by
  have hex : ∃ τ₀ : D.obj a, D.map (finsetEmb a) τ₀ = c.piSnd t.1 :=
    D.supp_cond (finsetEmb a) (c.piSnd t.1) fun s hs => ⟨⟨s, ha t.1 t.2 s hs⟩, rfl⟩
  change prodLexEmb (idEmb μ) (D.map (finsetEmb a)) (toLex (c.piFst t.1, hex.choose)) = c.pi t.1
  rw [prodLexEmb_apply, ofLex_toLex, idEmb_apply, hex.choose_spec, c.pi_eq]

theorem piSub_fst (c : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed c a) (t : a) :
    (ofLex (piSub c a ha t)).1 = c.piFst t.1 := by
  have := congrArg (fun p => (ofLex p).1) (piSub_comm c a ha t)
  simpa [prodLexEmb_apply, idEmb_apply, NuCollapseData.piFst] using this

theorem piSub_snd_map (c : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed c a) (t : a) :
    D.map (finsetEmb a) (ofLex (piSub c a ha t)).2 = c.piSnd t.1 := by
  have := congrArg (fun p => (ofLex p).2) (piSub_comm c a ha t)
  simpa [prodLexEmb_apply, NuCollapseData.piSnd] using this

/-- `a`-approximation of the commuting embedding `X ↪o Y`. -/
def IsApprox (cX : NuCollapseData μ D X) (cY : NuCollapseData ν D Y) (I : μ ↪o ν)
    (a : Finset X) (ha : IsClosed cX a) (f : a ↪o Y) : Prop :=
  ∀ t : a, cY.pi (f t) = prodLexEmb I (D.map f) (piSub cX a ha t)

theorem piSub_restrict (cX : NuCollapseData μ D X) {a b : Finset X}
    (ha : IsClosed cX a) (hb : IsClosed cX b) (hab : a ⊆ b) (t : a) :
    prodLexEmb (idEmb μ) (D.map (finsetMonoEmb hab)) (piSub cX a ha t) =
      piSub cX b hb ⟨t.1, hab t.2⟩ := by
  apply (prodLexEmb (idEmb μ) (D.map (finsetEmb b))).injective
  rw [piSub_comm cX b hb]
  have hcomp : compEmb (finsetEmb b) (finsetMonoEmb hab) = finsetEmb a := by
    ext x; rfl
  rw [← piSub_comm cX a ha t]
  simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
  congr 1
  exact Prod.ext rfl (by rw [← D.map_comp, hcomp])

theorem isApprox_restrict {cX : NuCollapseData μ D X} {cY : NuCollapseData ν D Y} {I : μ ↪o ν}
    {a b : Finset X} (ha : IsClosed cX a) (hb : IsClosed cX b) (hab : a ⊆ b)
    {fb : b ↪o Y} (hfb : IsApprox cX cY I b hb fb) :
    IsApprox cX cY I a ha (compEmb fb (finsetMonoEmb hab)) := by
  intro t
  change cY.pi (fb ⟨t.1, hab t.2⟩) = _
  rw [hfb ⟨t.1, hab t.2⟩, ← piSub_restrict cX ha hb hab t]
  simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
  congr 1
  exact Prod.ext rfl (by rw [← D.map_comp])

/-- Claim 1 of Proposition 2.1: any two approximations agree on `a ∩ b`. -/
theorem isApprox_unique {cX : NuCollapseData μ D X} {cY : NuCollapseData ν D Y} {I : μ ↪o ν}
    {a b : Finset X} {ha : IsClosed cX a} {hb : IsClosed cX b}
    {fa : a ↪o Y} {fb : b ↪o Y}
    (hfa : IsApprox cX cY I a ha fa) (hfb : IsApprox cX cY I b hb fb) :
    ∀ t (hta : t ∈ a) (htb : t ∈ b), fa ⟨t, hta⟩ = fb ⟨t, htb⟩ := by
  intro t
  induction t using cX.wf_subterm.induction with
  | h t ih =>
    intro hta htb
    let c := a ∩ b
    have hc : IsClosed cX c := fun u hu s hs =>
      Finset.mem_inter.mpr ⟨ha u (Finset.mem_inter.mp hu).1 s hs,
                            hb u (Finset.mem_inter.mp hu).2 s hs⟩
    have hca : c ⊆ a := Finset.inter_subset_left
    have hcb : c ⊆ b := Finset.inter_subset_right
    let fa' : c ↪o Y := compEmb fa (finsetMonoEmb hca)
    let fb' : c ↪o Y := compEmb fb (finsetMonoEmb hcb)
    have hfa' : IsApprox cX cY I c hc fa' := isApprox_restrict hc ha hca hfa
    have hfb' : IsApprox cX cY I c hc fb' := isApprox_restrict hc hb hcb hfb
    have htc : t ∈ c := Finset.mem_inter.mpr ⟨hta, htb⟩
    change fa' ⟨t, htc⟩ = fb' ⟨t, htc⟩
    apply cY.pi.injective
    rw [hfa' ⟨t, htc⟩, hfb' ⟨t, htc⟩]
    simp only [prodLexEmb_apply]
    congr 1
    refine Prod.ext rfl ?_
    apply D.map_eq_of_supp_eq
    intro ⟨s, hsc⟩ hs
    have hsub : cX.subterm s t := by
      unfold NuCollapseData.subterm
      rw [← piSub_snd_map cX c hc ⟨t, htc⟩, D.supp_natural]
      exact Finset.mem_image.mpr ⟨⟨s, hsc⟩, hs, rfl⟩
    exact ih s hsub (hca hsc) (hcb hsc)

/-- Claim 2 of Proposition 2.1 (binary union of finite closed approximations). -/
theorem isApprox_union {cX : NuCollapseData μ D X} {cY : NuCollapseData ν D Y} {I : μ ↪o ν} :
    ∀ n : ℕ, ∀ {a₀ a₁ : Finset X} {ha₀ : IsClosed cX a₀} {ha₁ : IsClosed cX a₁}
      {f₀ : a₀ ↪o Y} {f₁ : a₁ ↪o Y},
      (a₀ ∪ a₁).card ≤ n →
      IsApprox cX cY I a₀ ha₀ f₀ → IsApprox cX cY I a₁ ha₁ f₁ →
      ∃ f : (a₀ ∪ a₁ : Finset X) ↪o Y,
        IsApprox cX cY I (a₀ ∪ a₁)
          (fun t ht s hs => by
            rcases Finset.mem_union.mp ht with h | h
            · exact Finset.mem_union_left _ (ha₀ t h s hs)
            · exact Finset.mem_union_right _ (ha₁ t h s hs)) f ∧
        (∀ t (ht : t ∈ a₀), f ⟨t, Finset.mem_union_left _ ht⟩ = f₀ ⟨t, ht⟩) ∧
        (∀ t (ht : t ∈ a₁), f ⟨t, Finset.mem_union_right _ ht⟩ = f₁ ⟨t, ht⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a₀ a₁ ha₀ ha₁ f₀ f₁ hcard hf₀ hf₁
    let u := a₀ ∪ a₁
    have hu : IsClosed cX u := fun t ht s hs => by
      rcases Finset.mem_union.mp ht with h | h
      · exact Finset.mem_union_left _ (ha₀ t h s hs)
      · exact Finset.mem_union_right _ (ha₁ t h s hs)
    let gFun : u → Y := fun x =>
      if h : x.1 ∈ a₀ then f₀ ⟨x.1, h⟩
      else f₁ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩
    have hg₀ : ∀ t (ht : t ∈ a₀), gFun ⟨t, Finset.mem_union_left _ ht⟩ = f₀ ⟨t, ht⟩ := by
      intro t ht; simp [gFun, ht]
    have hg₁ : ∀ t (ht : t ∈ a₁), gFun ⟨t, Finset.mem_union_right _ ht⟩ = f₁ ⟨t, ht⟩ := by
      intro t ht
      by_cases h0 : t ∈ a₀
      · simp only [gFun, h0, ↓reduceDIte]
        exact isApprox_unique hf₀ hf₁ t h0 ht
      · simp [gFun, h0]
    -- Key step: strict monotonicity `t₀ < t₁ → gFun t₀ < gFun t₁`.
    have hstrict : ∀ x₀ x₁ : u, x₀ < x₁ → gFun x₀ < gFun x₁ := by
      intro x₀ x₁ hlt
      -- If both are in a₀ or both in a₁, immediate from f₀ or f₁.
      by_cases h00 : x₀.1 ∈ a₀ ∧ x₁.1 ∈ a₀
      · rw [show gFun x₀ = f₀ ⟨x₀.1, h00.1⟩ from hg₀ x₀.1 h00.1,
            show gFun x₁ = f₀ ⟨x₁.1, h00.2⟩ from hg₀ x₁.1 h00.2]
        exact f₀.lt_iff_lt.mpr hlt
      by_cases h11 : x₀.1 ∈ a₁ ∧ x₁.1 ∈ a₁
      · rw [show gFun x₀ = f₁ ⟨x₀.1, h11.1⟩ from hg₁ x₀.1 h11.1,
            show gFun x₁ = f₁ ⟨x₁.1, h11.2⟩ from hg₁ x₁.1 h11.2]
        exact f₁.lt_iff_lt.mpr hlt
      -- Otherwise one is in a₀ and the other in a₁ (symmetrically).
      -- Let a'₀ = strictDownClose x₀.1, a'₁ = strictDownClose x₁.1.
      have hsub_u : ∀ x : u, cX.strictDownClose x.1 ⊆ u := by
        intro x r hr
        obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp hr
        have hs_u : s ∈ u := hu x.1 x.2 s hs
        -- r ∈ downClose s and s ∈ u, and u is closed
        have hclose : ∀ s ∈ u, ∀ r ∈ cX.downClose s, r ∈ u := by
          intro s
          induction s using cX.wf_subterm.induction with
          | h s ihs =>
            intro hsu r hr
            rw [NuCollapseData.downClose_eq] at hr
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact hsu
            · obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr'
              exact ihs w hw (hu s hsu w hw) r hrw
        exact hclose s hs_u r hrs
      -- helper for any closed set `a`: `x ∈ a → strictDownClose x ⊆ a`
      have hsub_closed : ∀ {a : Finset X}, IsClosed cX a → ∀ x ∈ a, cX.strictDownClose x ⊆ a := by
        intro a ha x hx r hr
        obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp hr
        have hclose : ∀ s ∈ a, ∀ r ∈ cX.downClose s, r ∈ a := by
          intro s
          induction s using cX.wf_subterm.induction with
          | h s ihs =>
            intro hsa r hr
            rw [NuCollapseData.downClose_eq] at hr
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact hsa
            · obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr'
              exact ihs w hw (ha s hsa w hw) r hrw
        exact hclose s (ha x hx s hs) r hrs
      let a'₀ := cX.strictDownClose x₀.1
      let a'₁ := cX.strictDownClose x₁.1
      have ha'₀ : IsClosed cX a'₀ := fun t ht s hs => cX.strictDownClose_closed ht hs
      have ha'₁ : IsClosed cX a'₁ := fun t ht s hs => cX.strictDownClose_closed ht hs
      -- Either x₀ ∉ a'₀ ∪ a'₁ or x₁ ∉ a'₀ ∪ a'₁ (otherwise x₀ ⊳⁺ x₁ ⊳⁺ x₀, contradicting wf).
      have hssub : (a'₀ ∪ a'₁).card < u.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset (hsub_u x₀) (hsub_u x₁), ?_⟩
        intro heq
        have hx₀_in : x₀.1 ∈ a'₀ ∪ a'₁ := by rw [heq]; exact x₀.2
        have hx₁_in : x₁.1 ∈ a'₀ ∪ a'₁ := by rw [heq]; exact x₁.2
        have hx₀_in1 : x₀.1 ∈ a'₁ := (Finset.mem_union.mp hx₀_in).resolve_left (cX.not_mem_strictDownClose_self x₀.1)
        have hx₁_in0 : x₁.1 ∈ a'₀ := (Finset.mem_union.mp hx₁_in).resolve_right (cX.not_mem_strictDownClose_self x₁.1)
        -- TransGen cycle:
        have htr_of_mem : ∀ x y, y ∈ cX.strictDownClose x → Relation.TransGen cX.subterm y x := by
          intro x y hy
          obtain ⟨s, hs, hys⟩ := Finset.mem_biUnion.mp hy
          have htr_dc : ∀ s y, y ∈ cX.downClose s → y = s ∨ Relation.TransGen cX.subterm y s := by
            intro s
            induction s using cX.wf_subterm.induction with
            | h s ihs =>
              intro y hy
              rw [NuCollapseData.downClose_eq] at hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Or.inl rfl
              · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp hy'
                rcases ihs w hw y hyw with rfl | h'
                · exact Or.inr (Relation.TransGen.single hw)
                · exact Or.inr (h'.tail hw)
          rcases htr_dc s y hys with rfl | h'
          · exact Relation.TransGen.single hs
          · exact h'.tail hs
        exact (cX.wf_subterm.transGen.irrefl).irrefl x₀.1
          ((htr_of_mem x₁.1 x₀.1 hx₀_in1).trans (htr_of_mem x₀.1 x₁.1 hx₁_in0))
      -- Restrict approximations to a'₀ and a'₁ and combine via IH!
      have getApprox : ∀ x : u, ∃ f' : (cX.strictDownClose x.1 : Finset X) ↪o Y,
          IsApprox cX cY I (cX.strictDownClose x.1)
            (fun t ht s hs => cX.strictDownClose_closed ht hs) f' ∧
          ∀ (r : cX.strictDownClose x.1), f' r = gFun ⟨r.1, hsub_u x r.2⟩ := by
        intro x
        rcases Finset.mem_union.mp x.2 with hx₀ | hx₁
        · have hsub := hsub_closed ha₀ x.1 hx₀
          refine ⟨compEmb f₀ (finsetMonoEmb hsub), isApprox_restrict _ ha₀ hsub hf₀, fun r => ?_⟩
          exact (hg₀ r.1 (hsub r.2)).symm
        · have hsub := hsub_closed ha₁ x.1 hx₁
          refine ⟨compEmb f₁ (finsetMonoEmb hsub), isApprox_restrict _ ha₁ hsub hf₁, fun r => ?_⟩
          exact (hg₁ r.1 (hsub r.2)).symm
      obtain ⟨f'₀, hf'₀, hgf₀⟩ := getApprox x₀
      obtain ⟨f'₁, hf'₁, hgf₁⟩ := getApprox x₁
      obtain ⟨f', hf', hf'0_eq, hf'1_eq⟩ := ih (a'₀ ∪ a'₁).card (hssub.trans_le hcard) le_rfl hf'₀ hf'₁
      -- Write π(xᵢ) in terms of τᵢ ∈ D(a'ᵢ):
      have hτ : ∀ (x : u), ∃ τ : D.obj (cX.strictDownClose x.1),
          D.map (finsetEmb (cX.strictDownClose x.1)) τ = cX.piSnd x.1 := fun x =>
        D.supp_cond (finsetEmb _) (cX.piSnd x.1) fun s hs =>
          ⟨⟨s, Finset.mem_biUnion.mpr ⟨s, hs, cX.mem_downClose_self s⟩⟩, rfl⟩
      obtain ⟨τ₀, hτ₀⟩ := hτ x₀
      obtain ⟨τ₁, hτ₁⟩ := hτ x₁
      -- Compute cY.pi (gFun xᵢ) = toLex (I (cX.piFst xᵢ.1), D.map f' (D.map ιᵢ τᵢ)):
      have hpi_g : ∀ (x : u) (hx_sub : cX.strictDownClose x.1 ⊆ a'₀ ∪ a'₁)
          (f'x : (cX.strictDownClose x.1 : Finset X) ↪o Y)
          (hf'x_eq : ∀ r : cX.strictDownClose x.1, f' ⟨r.1, hx_sub r.2⟩ = f'x r)
          (hf'x_g : ∀ r : cX.strictDownClose x.1, f'x r = gFun ⟨r.1, hsub_u x r.2⟩)
          (τ : D.obj (cX.strictDownClose x.1))
          (hτx : D.map (finsetEmb (cX.strictDownClose x.1)) τ = cX.piSnd x.1),
          cY.pi (gFun x) = toLex (I (cX.piFst x.1), D.map f' (D.map (finsetMonoEmb hx_sub) τ)) := by
        intro x hx_sub f'x hf'x_eq hf'x_g τ hτx
        rcases Finset.mem_union.mp x.2 with hx0 | hx1
        · rw [show gFun x = f₀ ⟨x.1, hx0⟩ from hg₀ x.1 hx0, hf₀ ⟨x.1, hx0⟩]
          rw [prodLexEmb_apply, piSub_fst]
          congr 1; refine Prod.ext rfl ?_
          have hsub0 := hsub_closed ha₀ x.1 hx0
          have heqτ : D.map (finsetMonoEmb hsub0) τ = (ofLex (piSub cX a₀ ha₀ ⟨x.1, hx0⟩)).2 := by
            apply (D.map (finsetEmb a₀)).injective
            rw [← D.map_comp, piSub_snd_map cX a₀ ha₀ ⟨x.1, hx0⟩]
            exact hτx
          rw [← heqτ, ← D.map_comp, ← D.map_comp]
          apply D.map_congr
          intro r
          change f₀ ⟨r.1, hsub0 r.2⟩ = f' ⟨r.1, hx_sub r.2⟩
          rw [hf'x_eq r, hf'x_g r, hg₀ r.1 (hsub0 r.2)]
        · rw [show gFun x = f₁ ⟨x.1, hx1⟩ from hg₁ x.1 hx1, hf₁ ⟨x.1, hx1⟩]
          rw [prodLexEmb_apply, piSub_fst]
          congr 1; refine Prod.ext rfl ?_
          have hsub1 := hsub_closed ha₁ x.1 hx1
          have heqτ : D.map (finsetMonoEmb hsub1) τ = (ofLex (piSub cX a₁ ha₁ ⟨x.1, hx1⟩)).2 := by
            apply (D.map (finsetEmb a₁)).injective
            rw [← D.map_comp, piSub_snd_map cX a₁ ha₁ ⟨x.1, hx1⟩]
            exact hτx
          rw [← heqτ, ← D.map_comp, ← D.map_comp]
          apply D.map_congr
          intro r
          change f₁ ⟨r.1, hsub1 r.2⟩ = f' ⟨r.1, hx_sub r.2⟩
          rw [hf'x_eq r, hf'x_g r, hg₁ r.1 (hsub1 r.2)]
      have hpi0 := hpi_g x₀ Finset.subset_union_left f'₀ (fun r => hf'0_eq r.1 r.2) hgf₀ τ₀ hτ₀
      have hpi1 := hpi_g x₁ Finset.subset_union_right f'₁ (fun r => hf'1_eq r.1 r.2) hgf₁ τ₁ hτ₁
      rw [← cY.pi.lt_iff_lt, hpi0, hpi1, Prod.Lex.lt_iff]
      simp only [ofLex_toLex]
      have hpi_lt : cX.pi x₀.1 < cX.pi x₁.1 := cX.pi.lt_iff_lt.mpr hlt
      rw [cX.pi_eq x₀.1, cX.pi_eq x₁.1, Prod.Lex.lt_iff] at hpi_lt
      simp only [ofLex_toLex] at hpi_lt
      rcases hpi_lt with hα | ⟨hα, hτlt⟩
      · exact Or.inl (I.lt_iff_lt.mpr hα)
      · refine Or.inr ⟨congrArg I hα, (D.map f').lt_iff_lt.mpr ?_⟩
        rw [← (D.map (finsetEmb (a'₀ ∪ a'₁))).lt_iff_lt, ← D.map_comp, ← D.map_comp]
        have h0 : compEmb (finsetEmb (a'₀ ∪ a'₁)) (finsetMonoEmb (Finset.subset_union_left (s₂ := a'₁))) =
            finsetEmb a'₀ := by ext r; rfl
        have h1 : compEmb (finsetEmb (a'₀ ∪ a'₁)) (finsetMonoEmb (Finset.subset_union_right (s₁ := a'₀))) =
            finsetEmb a'₁ := by ext r; rfl
        rw [h0, h1, hτ₀, hτ₁]
        exact hτlt
    let f : u ↪o Y := OrderEmbedding.ofStrictMono gFun hstrict
    refine ⟨f, ?_, hg₀, hg₁⟩
    intro x
    rcases Finset.mem_union.mp x.2 with hx0 | hx1
    · change cY.pi (gFun x) = _
      rw [show gFun x = f₀ ⟨x.1, hx0⟩ from hg₀ x.1 hx0, hf₀ ⟨x.1, hx0⟩,
          ← piSub_restrict cX ha₀ hu Finset.subset_union_left ⟨x.1, hx0⟩]
      simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
      congr 1
      refine Prod.ext rfl ?_
      rw [← D.map_comp]
      apply D.map_congr
      intro r
      exact (hg₀ r.1 r.2).symm
    · change cY.pi (gFun x) = _
      rw [show gFun x = f₁ ⟨x.1, hx1⟩ from hg₁ x.1 hx1, hf₁ ⟨x.1, hx1⟩,
          ← piSub_restrict cX ha₁ hu Finset.subset_union_right ⟨x.1, hx1⟩]
      simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
      congr 1
      refine Prod.ext rfl ?_
      rw [← D.map_comp]
      apply D.map_congr
      intro r
      exact (hg₁ r.1 r.2).symm

/-- Local `GD` on a closed finite subset `a` (for Claim 3 of Proposition 2.1). -/
noncomputable def nuCollapseDataSub (cX : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed cX a) :
    NuCollapseData μ D a where
  pi := piSub cX a ha
  wf_subterm := by
    refine Subrelation.wf (r := InvImage cX.subterm Subtype.val) ?_ (InvImage.wf Subtype.val cX.wf_subterm)
    intro s t hs
    change cX.subterm s.1 t.1
    unfold NuCollapseData.subterm
    rw [← piSub_snd_map cX a ha t, D.supp_natural]
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

theorem GD_sub_map (cX : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed cX a) (γ : μ) :
    ∀ t : a, ((nuCollapseDataSub cX a ha).GD γ t).image (D.map (finsetEmb a)) = cX.GD γ t.1 := by
  intro t
  induction t using (nuCollapseDataSub cX a ha).wf_subterm.induction with
  | h t ih =>
    rw [NuCollapseData.GD_eq, NuCollapseData.GD_eq]
    have hfst : (nuCollapseDataSub cX a ha).piFst t = cX.piFst t.1 := piSub_fst cX a ha t
    rw [hfst]
    split_ifs with hγ
    · rw [Finset.image_insert]
      have hsnd : D.map (finsetEmb a) ((nuCollapseDataSub cX a ha).piSnd t) = cX.piSnd t.1 :=
        piSub_snd_map cX a ha t
      rw [hsnd]
      congr 1
      ext σ
      simp only [Finset.mem_image, NuCollapseData.mem_G_iff]
      constructor
      · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
        refine ⟨s.1, ?_, ?_⟩
        · rw [← hsnd, D.supp_natural]; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
        · rw [← ih s hs]; exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
      · rintro ⟨s, hs, hσ⟩
        rw [← hsnd, D.supp_natural] at hs
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        change σ ∈ cX.GD γ s'.1 at hσ
        rw [← ih s' hs'] at hσ
        obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
        exact ⟨σ₀, ⟨s', hs', hσ₀⟩, rfl⟩
    · simp

theorem G_sub_map (cX : NuCollapseData μ D X) (a : Finset X) (ha : IsClosed cX a) (γ : μ)
    (τ : D.obj a) :
    ((nuCollapseDataSub cX a ha).G γ τ).image (D.map (finsetEmb a)) =
      cX.G γ (D.map (finsetEmb a) τ) := by
  ext σ
  simp only [Finset.mem_image, NuCollapseData.mem_G_iff, D.supp_natural]
  constructor
  · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
    refine ⟨s.1, ⟨s, hs, rfl⟩, ?_⟩
    rw [← GD_sub_map cX a ha γ s]
    exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hσ⟩
    change σ ∈ cX.GD γ s.1 at hσ
    rw [← GD_sub_map cX a ha γ s] at hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩

theorem GD_approx_map {cX : NuCollapseData μ D X} {cY : NuCollapseData ν D Y} {I : μ ↪o ν}
    {a : Finset X} {ha : IsClosed cX a} {f : a ↪o Y}
    (hf : IsApprox cX cY I a ha f) (γ : μ) :
    ∀ t : a, ((nuCollapseDataSub cX a ha).GD γ t).image (D.map f) = cY.GD (I γ) (f t) := by
  intro t
  induction t using (nuCollapseDataSub cX a ha).wf_subterm.induction with
  | h t ih =>
    rw [NuCollapseData.GD_eq, NuCollapseData.GD_eq]
    have hpi : cY.pi (f t) = toLex (I ((nuCollapseDataSub cX a ha).piFst t),
        D.map f ((nuCollapseDataSub cX a ha).piSnd t)) := by
      simpa [nuCollapseDataSub, NuCollapseData.piFst, NuCollapseData.piSnd, prodLexEmb_apply] using hf t
    have hfst : cY.piFst (f t) = I ((nuCollapseDataSub cX a ha).piFst t) := by
      simpa [NuCollapseData.piFst] using congrArg (fun p => (ofLex p).1) hpi
    have hsnd : cY.piSnd (f t) = D.map f ((nuCollapseDataSub cX a ha).piSnd t) := by
      simpa [NuCollapseData.piSnd] using congrArg (fun p => (ofLex p).2) hpi
    rw [hfst]
    by_cases hγ : γ ≤ (nuCollapseDataSub cX a ha).piFst t
    · have hγ' : I γ ≤ I ((nuCollapseDataSub cX a ha).piFst t) := I.le_iff_le.mpr hγ
      rw [if_pos hγ, if_pos hγ', Finset.image_insert, ← hsnd]
      congr 1
      ext σ
      simp only [Finset.mem_image, NuCollapseData.mem_G_iff, hsnd, D.supp_natural]
      constructor
      · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
        refine ⟨f s, ⟨s, hs, rfl⟩, ?_⟩
        rw [← ih s hs]
        exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, hσ⟩
        rw [← ih s hs] at hσ
        obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
        exact ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
    · have hγ' : ¬ I γ ≤ I ((nuCollapseDataSub cX a ha).piFst t) := fun h => hγ (I.le_iff_le.mp h)
      rw [if_neg hγ, if_neg hγ']
      simp

theorem G_approx_map {cX : NuCollapseData μ D X} {cY : NuCollapseData ν D Y} {I : μ ↪o ν}
    {a : Finset X} {ha : IsClosed cX a} {f : a ↪o Y}
    (hf : IsApprox cX cY I a ha f) (γ : μ) (τ : D.obj a) :
    ((nuCollapseDataSub cX a ha).G γ τ).image (D.map f) = cY.G (I γ) (D.map f τ) := by
  ext σ
  simp only [Finset.mem_image, NuCollapseData.mem_G_iff, D.supp_natural]
  constructor
  · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
    refine ⟨f s, ⟨s, hs, rfl⟩, ?_⟩
    rw [← GD_approx_map hf γ s]
    exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hσ⟩
    rw [← GD_approx_map hf γ s] at hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩

/-- Claim 3 of Proposition 2.1: every `t : X` lies in the domain of some finite closed approximation. -/
theorem exists_local_approx (cX : NuCollapse μ D X) (cY : NuCollapse ν D Y) (I : μ ↪o ν) :
    ∀ t : X, ∃ (a : Finset X) (ha : IsClosed cX.toNuCollapseData a),
      t ∈ a ∧ ∃ f : a ↪o Y, IsApprox cX.toNuCollapseData cY.toNuCollapseData I a ha f := by
  intro t
  induction t using cX.wf_subterm.induction with
  | h t ih =>
    -- Combine finite approximations for all s ∈ supp (piSnd t).
    have hcomb : ∀ (S : Finset X), (∀ s ∈ S, cX.subterm s t) →
        ∃ (b : Finset X) (hb : IsClosed cX.toNuCollapseData b),
          S ⊆ b ∧ ∃ fb : b ↪o Y, IsApprox cX.toNuCollapseData cY.toNuCollapseData I b hb fb := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), Finset.empty_subset _,
          ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩,
            fun {x _} => absurd x.2 (Finset.notMem_empty _)⟩,
          fun x => absurd x.2 (Finset.notMem_empty _)⟩
      | insert s S' hsS' ihS =>
        intro hsub
        obtain ⟨b₁, hb₁, hS'b₁, fb₁, hfb₁⟩ := ihS (fun r hr => hsub r (Finset.mem_insert_of_mem hr))
        obtain ⟨b₂, hb₂, hsb₂, fb₂, hfb₂⟩ := ih s (hsub s (Finset.mem_insert_self ..))
        obtain ⟨fb, hfb, _, _⟩ := isApprox_union (b₁ ∪ b₂).card le_rfl hfb₁ hfb₂
        refine ⟨b₁ ∪ b₂, ?_, ?_, fb, hfb⟩
        · intro u hu r hr
          rcases Finset.mem_union.mp hu with h | h
          · exact Finset.mem_union_left _ (hb₁ u h r hr)
          · exact Finset.mem_union_right _ (hb₂ u h r hr)
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact Finset.mem_union_right _ hsb₂
          · exact Finset.mem_union_left _ (hS'b₁ hr')
    obtain ⟨b, hb, hsuppb, fb, hfb⟩ := hcomb (D.supp (cX.piSnd t)) (fun _ hs => hs)
    by_cases htb : t ∈ b
    · exact ⟨b, hb, htb, fb, hfb⟩
    -- Extend fb from b to a := insert t b.
    let a := insert t b
    have ha : IsClosed cX.toNuCollapseData a := by
      intro u hu s hs
      rcases Finset.mem_insert.mp hu with rfl | hub
      · exact Finset.mem_insert_of_mem (hsuppb hs)
      · exact Finset.mem_insert_of_mem (hb u hub s hs)
    obtain ⟨τ, hτ⟩ := D.supp_cond (finsetEmb b) (cX.piSnd t) (fun s hs => ⟨⟨s, hsuppb hs⟩, rfl⟩)
    -- Show (I (cX.piFst t), D.map fb τ) ∈ range cY.pi.
    have hin_range : ∃ y : Y, cY.pi y = toLex (I (cX.piFst t), D.map fb τ) := by
      rw [cY.range_pi]
      intro σ hσ
      rw [← G_approx_map hfb (cX.piFst t) τ] at hσ
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
      apply (D.map fb).lt_iff_lt.mpr
      rw [← (D.map (finsetEmb b)).lt_iff_lt, hτ]
      apply cX.G_lt_self t
      rw [← hτ, ← G_sub_map cX.toNuCollapseData b hb (cX.piFst t) τ]
      exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
    obtain ⟨yt, hyt⟩ := hin_range
    let fFun : a → Y := fun x =>
      if h : x.1 ∈ b then fb ⟨x.1, h⟩ else yt
    have hfb_eq : ∀ x : b, fFun ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = fb x := fun x => by
      simp [fFun, x.2]
    have hft_eq : fFun ⟨t, Finset.mem_insert_self ..⟩ = yt := by
      simp [fFun, htb]
    -- Compute cY.pi (fFun x) for all x : a in terms of (finsetEmb b) / fb!
    have hba : b ⊆ a := Finset.subset_insert t b
    have hpi_a : ∀ x : a, ∃ σ : D.obj b,
        D.map (finsetEmb b) σ = cX.piSnd x.1 ∧
        cY.pi (fFun x) = toLex (I (cX.piFst x.1), D.map fb σ) := by
      intro x
      by_cases hxb : x.1 ∈ b
      · refine ⟨(ofLex (piSub cX.toNuCollapseData b hb ⟨x.1, hxb⟩)).2,
          piSub_snd_map cX.toNuCollapseData b hb ⟨x.1, hxb⟩, ?_⟩
        simp only [fFun, hxb, ↓reduceDIte]
        rw [hfb ⟨x.1, hxb⟩]
        simp [prodLexEmb, piSub_fst]
      · have hxt : x.1 = t := (Finset.mem_insert.mp x.2).resolve_right hxb
        refine ⟨τ, hxt ▸ hτ, ?_⟩
        simp only [fFun, hxt, htb, ↓reduceDIte, hyt]
    -- Hence fFun is strictly monotone (since cY.pi and cX.pi are order embeddings).
    have hmono : ∀ x₁ x₂ : a, fFun x₁ ≤ fFun x₂ ↔ x₁ ≤ x₂ := by
      intro x₁ x₂
      obtain ⟨σ₁, hσ₁, hpi₁⟩ := hpi_a x₁
      obtain ⟨σ₂, hσ₂, hpi₂⟩ := hpi_a x₂
      rw [← cY.pi.le_iff_le, hpi₁, hpi₂, Prod.Lex.le_iff]
      simp only [ofLex_toLex, I.lt_iff_lt, I.injective.eq_iff, (D.map fb).le_iff_le]
      rw [← (D.map (finsetEmb b)).le_iff_le, hσ₁, hσ₂]
      have := (cX.pi.le_iff_le (a := x₁.1) (b := x₂.1))
      rw [cX.pi_eq x₁.1, cX.pi_eq x₂.1, Prod.Lex.le_iff] at this
      simp only [ofLex_toLex] at this
      exact this
    let fa : a ↪o Y :=
      ⟨⟨fFun, fun x₁ x₂ h => le_antisymm ((hmono x₁ x₂).mp h.le) ((hmono x₂ x₁).mp h.ge)⟩,
        fun {x₁ x₂} => hmono x₁ x₂⟩
    refine ⟨a, ha, Finset.mem_insert_self .., fa, ?_⟩
    intro x
    obtain ⟨σ, hσ, hpix⟩ := hpi_a x
    change cY.pi (fFun x) = _
    rw [hpix, prodLexEmb_apply, piSub_fst]
    congr 1
    refine Prod.ext rfl ?_
    have hσ_eq : D.map (finsetMonoEmb hba) σ = (ofLex (piSub cX.toNuCollapseData a ha x)).2 := by
      apply (D.map (finsetEmb a)).injective
      rw [← D.map_comp, piSub_snd_map cX.toNuCollapseData a ha x]
      exact hσ
    rw [← hσ_eq, ← D.map_comp]
    apply D.map_congr
    intro r
    exact (hfb_eq r).symm

/-- **Proposition 2.1 (Freund & Rathjen 2021):** Given a `μ`-collapse `X`, a `ν`-collapse `Y`,
and an order embedding `I : μ ↪o ν`, there is a unique order embedding `f : X ↪o Y` such that
`cY.pi (f t) = (I × D(f)) (cX.pi t)` for all `t : X`. -/
theorem prop_2_1 (cX : NuCollapse μ D X) (cY : NuCollapse ν D Y) (I : μ ↪o ν) :
    ∃! f : X ↪o Y, ∀ t : X, cY.pi (f t) = prodLexEmb I (D.map f) (cX.pi t) := by
  choose a ha hmem fa hfa using exists_local_approx cX cY I
  let fFun : X → Y := fun t => fa t ⟨t, hmem t⟩
  have hagree : ∀ (t : X) (b : Finset X) (hb : IsClosed cX.toNuCollapseData b) (fb : b ↪o Y),
      IsApprox cX.toNuCollapseData cY.toNuCollapseData I b hb fb →
      ∀ (htb : t ∈ b), fb ⟨t, htb⟩ = fFun t := fun t b hb fb hfb htb =>
    isApprox_unique hfb (hfa t) t htb (hmem t)
  have hmono : ∀ t₀ t₁ : X, fFun t₀ ≤ fFun t₁ ↔ t₀ ≤ t₁ := by
    intro t₀ t₁
    obtain ⟨f01, _, h0, h1⟩ := isApprox_union (a t₀ ∪ a t₁).card le_rfl (hfa t₀) (hfa t₁)
    rw [show fFun t₀ = f01 ⟨t₀, Finset.mem_union_left _ (hmem t₀)⟩ from (h0 t₀ (hmem t₀)).symm,
        show fFun t₁ = f01 ⟨t₁, Finset.mem_union_right _ (hmem t₁)⟩ from (h1 t₁ (hmem t₁)).symm,
        f01.le_iff_le]
    rfl
  let f : X ↪o Y :=
    ⟨⟨fFun, fun t₀ t₁ h => le_antisymm ((hmono t₀ t₁).mp h.le) ((hmono t₁ t₀).mp h.ge)⟩,
      fun {t₀ t₁} => hmono t₀ t₁⟩
  refine ⟨f, ?_, ?_⟩
  · intro t
    change cY.pi (fa t ⟨t, hmem t⟩) = _
    rw [hfa t ⟨t, hmem t⟩, ← piSub_comm cX.toNuCollapseData (a t) (ha t) ⟨t, hmem t⟩]
    simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
    congr 1
    refine Prod.ext rfl ?_
    rw [← D.map_comp]
    apply D.map_congr
    intro r
    exact hagree r.1 (a t) (ha t) (fa t) (hfa t) r.2
  · intro g hg
    apply DFunLike.ext
    intro t
    induction t using cX.wf_subterm.induction with
    | h t ih =>
      apply cY.pi.injective
      rw [hg t]
      have hf_t : cY.pi (f t) = prodLexEmb I (D.map f) (cX.pi t) := by
        change cY.pi (fa t ⟨t, hmem t⟩) = _
        rw [hfa t ⟨t, hmem t⟩, ← piSub_comm cX.toNuCollapseData (a t) (ha t) ⟨t, hmem t⟩]
        simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
        congr 1
        refine Prod.ext rfl ?_
        rw [← D.map_comp]
        apply D.map_congr
        intro r
        exact hagree r.1 (a t) (ha t) (fa t) (hfa t) r.2
      rw [hf_t]
      simp only [prodLexEmb_apply]
      congr 1
      refine Prod.ext rfl ?_
      exact D.map_eq_of_supp_eq fun s hs => ih s hs

/-- **Corollary 2.2 (Categoricity of `ν`-fixed points):** Any two `ν`-fixed points of a
predilator `D` are order isomorphic. -/
noncomputable def cor_2_2 (cX : NuCollapse ν D X) (cY : NuCollapse ν D Y) : X ≃o Y := by
  have hXY := prop_2_1 cX cY (idEmb ν)
  have hYX := prop_2_1 cY cX (idEmb ν)
  have hXX := prop_2_1 cX cX (idEmb ν)
  have hYY := prop_2_1 cY cY (idEmb ν)
  let f := hXY.choose
  let g := hYX.choose
  have hf : ∀ t, cY.pi (f t) = prodLexEmb (idEmb ν) (D.map f) (cX.pi t) := hXY.choose_spec.1
  have hg : ∀ t, cX.pi (g t) = prodLexEmb (idEmb ν) (D.map g) (cY.pi t) := hYX.choose_spec.1
  have hgf_comm : ∀ t, cX.pi ((compEmb g f) t) =
      prodLexEmb (idEmb ν) (D.map (compEmb g f)) (cX.pi t) := by
    intro t
    rw [compEmb_apply, hg (f t), hf t]
    simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
    congr 1; exact Prod.ext rfl (by rw [D.map_comp])
  have hidX_comm : ∀ t, cX.pi ((idEmb X) t) =
      prodLexEmb (idEmb ν) (D.map (idEmb X)) (cX.pi t) := by
    intro t
    simp only [idEmb_apply, prodLexEmb_apply, D.map_id, Prod.mk.eta, toLex_ofLex]
  have hgf : compEmb g f = idEmb X :=
    (hXX.choose_spec.2 _ hgf_comm).trans (hXX.choose_spec.2 _ hidX_comm).symm
  have hfg_comm : ∀ t, cY.pi ((compEmb f g) t) =
      prodLexEmb (idEmb ν) (D.map (compEmb f g)) (cY.pi t) := by
    intro t
    rw [compEmb_apply, hf (g t), hg t]
    simp only [prodLexEmb_apply, ofLex_toLex, idEmb_apply]
    congr 1; exact Prod.ext rfl (by rw [D.map_comp])
  have hidY_comm : ∀ t, cY.pi ((idEmb Y) t) =
      prodLexEmb (idEmb ν) (D.map (idEmb Y)) (cY.pi t) := by
    intro t
    simp only [idEmb_apply, prodLexEmb_apply, D.map_id, Prod.mk.eta, toLex_ofLex]
  have hfg : compEmb f g = idEmb Y :=
    (hYY.choose_spec.2 _ hfg_comm).trans (hYY.choose_spec.2 _ hidY_comm).symm
  exact
    { toFun := f
      invFun := g
      left_inv := fun t => congrFun (congrArg DFunLike.coe hgf) t
      right_inv := fun t => congrFun (congrArg DFunLike.coe hfg) t
      map_rel_iff' := f.map_rel_iff' }

end Prop21

/-! ### 2b. Trace Normal Forms, `PsiPlus`, `Psi`, and Existence of `ν`-Fixed Points (Lemma 2.4 – Corollary 2.10) -/

section TermSystem

/-- Definition 2.3: The trace `Tr(D)` of a predilator `D`. -/
def Trace (D : Predilator) : Type :=
  { p : Σ n : ℕ, D.obj (Fin n) // D.supp p.2 = Finset.univ }

/-- **Lemma 2.4 (Normal Form):** Every `σ ∈ D(X)` has a unique representation
`σ = D(e)(σ₀)` with `⟨⟨n, σ₀⟩, hsupp⟩ : Trace D` and `e : Fin n ↪o X`. -/
theorem normalForm_exists_unique (D : Predilator) {X : Type} [LinearOrder X] (σ : D.obj X) :
    ∃! p : Σ (t : Trace D), (Fin t.1.1 ↪o X), D.map p.2 p.1.1.2 = σ := by
  let S := D.supp σ
  let e : Fin S.card ↪o X := finsetEnum S
  have hrange : Set.range e = (S : Set X) := finsetEnum_range S
  have hex : ∃ σ₀ : D.obj (Fin S.card), D.map e σ₀ = σ :=
    D.supp_cond e σ fun s hs => by
      have : s ∈ Set.range e := hrange.symm ▸ Finset.mem_coe.mpr hs
      exact this
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hsupp : D.supp σ₀ = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    have hi : e i ∈ D.supp σ := by
      have : e i ∈ (S : Set X) := hrange ▸ ⟨i, rfl⟩
      exact Finset.mem_coe.mp this
    rw [← hσ₀, D.supp_natural] at hi
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hi
    exact e.injective hje ▸ hj
  refine ⟨⟨⟨⟨S.card, σ₀⟩, hsupp⟩, e⟩, hσ₀, ?_⟩
  rintro ⟨⟨⟨m, τ₀⟩, hsupp_τ⟩, e'⟩ hτ₀
  have hrange_eq : Set.range e' = Set.range e := by
    have hr1 : Set.range e' = (D.supp σ : Set X) := by
      ext x
      rw [← hτ₀, D.supp_natural, Finset.coe_image, hsupp_τ, Finset.coe_univ, Set.image_univ]
    exact hr1.trans hrange.symm
  obtain ⟨hcard, heq⟩ := fin_emb_unique e' e hrange_eq
  dsimp only at hcard heq hτ₀ hsupp_τ
  subst hcard
  have he' : e' = e := DFunLike.ext e' e fun i => by simpa using heq i
  subst he'
  have hσ_eq : τ₀ = σ₀ := (D.map e).injective (hτ₀.trans hσ₀.symm)
  subst hσ_eq
  rfl

/-- Strict total order predicate on a finite set `S`. -/
def IsStrictTotalOn {α : Type} (r : α → α → Prop) (S : Finset α) : Prop :=
  (∀ x ∈ S, ¬ r x x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) ∧
  (∀ x ∈ S, ∀ y ∈ S, r x y ∨ x = y ∨ r y x)

/-- Build a `LinearOrder` on a finite subtype `S` from a strict total order `r` on `S`. -/
@[implicit_reducible]
noncomputable def linearOrderOn {α : Type} (S : Finset α) (r : α → α → Prop)
    (h : IsStrictTotalOn r S) : LinearOrder S := by
  classical
  exact
    { le := fun a b => r a.1 b.1 ∨ a = b
      lt := fun a b => r a.1 b.1
      le_refl := fun a => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact Or.inl (h.2.1 a.1 a.2 b.1 b.2 c.1 c.2 hab hbc)
          · exact Or.inl hab
        · exact hbc
      le_antisymm := fun a b hab hba => by
        rcases hab with hab | rfl
        · rcases hba with hba | rfl
          · exact absurd (h.2.1 a.1 a.2 b.1 b.2 a.1 a.2 hab hba) (h.1 a.1 a.2)
          · rfl
        · rfl
      le_total := fun a b => by
        rcases h.2.2 a.1 a.2 b.1 b.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr (Subtype.ext heq))
        · exact Or.inr (Or.inl hgt)
      toDecidableLE := Classical.decRel _
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro hab
          refine ⟨Or.inl hab, ?_⟩
          rintro (hba | heq)
          · exact h.1 a.1 a.2 (h.2.1 a.1 a.2 b.1 b.2 a.1 a.2 hab hba)
          · subst heq; exact h.1 b.1 b.2 hab
        · rintro ⟨hab | heq, hnot⟩
          · exact hab
          · subst heq; exact absurd (Or.inr rfl) hnot }

/-- Raw terms for the explicit term system `Ψ⁺(D)` (Definition 2.5). -/
inductive RawTerm (ν : Type) (D : Predilator) : Type
  | mk (α : ν) (n : ℕ) (σ : D.obj (Fin n)) (args : Fin n → RawTerm ν D)

namespace RawTerm

variable {ν : Type} {D : Predilator}

/-- Tree depth of a raw term. -/
def depth : RawTerm ν D → ℕ
  | .mk _ _ _ args => 1 + Finset.univ.sup (fun i => (args i).depth)

theorem depth_arg_lt (α : ν) (n : ℕ) (σ : D.obj (Fin n)) (args : Fin n → RawTerm ν D)
    (i : Fin n) : (args i).depth < (RawTerm.mk α n σ args).depth := by
  change (args i).depth < 1 + Finset.univ.sup (fun j => (args j).depth)
  have hle : (args i).depth ≤ Finset.univ.sup (fun j => (args j).depth) :=
    Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)
  omega

/-- Direct subterms of a raw term as a `Finset`. -/
noncomputable def argSet : RawTerm ν D → Finset (RawTerm ν D)
  | .mk _ _ _ args => Finset.univ.image args

theorem depth_lt_of_mem_argSet {s x : RawTerm ν D} (hx : x ∈ s.argSet) :
    x.depth < s.depth := by
  cases s with
  | mk α n σ args =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact depth_arg_lt α n σ args i

/-- Step function for defining `rawLt` by well-founded recursion on `max s.depth t.depth`. -/
noncomputable def rawLtAux [LinearOrder ν] :
    (p : RawTerm ν D × RawTerm ν D) →
    ((q : RawTerm ν D × RawTerm ν D) →
      max q.1.depth q.2.depth < max p.1.depth p.2.depth → Prop) → Prop
  | (.mk α n σ a, .mk β m τ b), rec =>
    α < β ∨
    (α = β ∧
      let S : Finset (RawTerm ν D) := Finset.univ.image a ∪ Finset.univ.image b
      let r : RawTerm ν D → RawTerm ν D → Prop := fun x y =>
        if hx : x ∈ S then
          if hy : y ∈ S then
            have hlt : max x.depth y.depth <
                max (RawTerm.mk α n σ a).depth (RawTerm.mk β m τ b).depth := by
              have hx' : x.depth < max (RawTerm.mk α n σ a).depth (RawTerm.mk β m τ b).depth := by
                rcases Finset.mem_union.mp hx with hx1 | hx2
                · exact lt_of_lt_of_le (depth_lt_of_mem_argSet (s := RawTerm.mk α n σ a) hx1) (le_max_left _ _)
                · exact lt_of_lt_of_le (depth_lt_of_mem_argSet (s := RawTerm.mk β m τ b) hx2) (le_max_right _ _)
              have hy' : y.depth < max (RawTerm.mk α n σ a).depth (RawTerm.mk β m τ b).depth := by
                rcases Finset.mem_union.mp hy with hy1 | hy2
                · exact lt_of_lt_of_le (depth_lt_of_mem_argSet (s := RawTerm.mk α n σ a) hy1) (le_max_left _ _)
                · exact lt_of_lt_of_le (depth_lt_of_mem_argSet (s := RawTerm.mk β m τ b) hy2) (le_max_right _ _)
              exact max_lt hx' hy'
            rec (x, y) hlt
          else False
        else False
      ∃ (hS : IsStrictTotalOn r S),
        letI : LinearOrder S := linearOrderOn S r hS
        ∃ (ha : ∀ i j : Fin n, i < j → r (a i) (a j)),
        ∃ (hb : ∀ i j : Fin m, i < j → r (b i) (b j)),
          let ea : Fin n ↪o S :=
            OrderEmbedding.ofStrictMono (fun i => ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
              (fun i j hij => ha i j hij)
          let eb : Fin m ↪o S :=
            OrderEmbedding.ofStrictMono (fun j => ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
              (fun i j hij => hb i j hij)
          D.map ea σ < D.map eb τ)

/-- Strict comparison `<` on raw terms, defined by well-founded recursion on `max s.depth t.depth`. -/
noncomputable def rawLt [LinearOrder ν] (s t : RawTerm ν D) : Prop :=
  WellFounded.fix (InvImage.wf (fun p : RawTerm ν D × RawTerm ν D => max p.1.depth p.2.depth) Nat.lt_wfRel.wf)
    rawLtAux (s, t)

theorem rawLt_mk [LinearOrder ν] (α β : ν) (n m : ℕ)
    (σ : D.obj (Fin n)) (τ : D.obj (Fin m))
    (a : Fin n → RawTerm ν D) (b : Fin m → RawTerm ν D) :
    rawLt (RawTerm.mk α n σ a) (RawTerm.mk β m τ b) ↔
    α < β ∨
    (α = β ∧
      let S : Finset (RawTerm ν D) := Finset.univ.image a ∪ Finset.univ.image b
      let r : RawTerm ν D → RawTerm ν D → Prop := fun x y =>
        if x ∈ S then if y ∈ S then rawLt x y else False else False
      ∃ (hS : IsStrictTotalOn r S),
        letI : LinearOrder S := linearOrderOn S r hS
        ∃ (ha : ∀ i j : Fin n, i < j → r (a i) (a j)),
        ∃ (hb : ∀ i j : Fin m, i < j → r (b i) (b j)),
          let ea : Fin n ↪o S :=
            OrderEmbedding.ofStrictMono (fun i => ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
              (fun i j hij => ha i j hij)
          let eb : Fin m ↪o S :=
            OrderEmbedding.ofStrictMono (fun j => ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
              (fun i j hij => hb i j hij)
          D.map ea σ < D.map eb τ) := by
  unfold rawLt
  rw [WellFounded.fix_eq]
  rfl

/-- Well-formedness predicate for `Ψ⁺(D)`: full support, well-formed arguments, strictly increasing arguments. -/
def Good [LinearOrder ν] : RawTerm ν D → Prop
  | .mk _ _ σ args =>
      D.supp σ = Finset.univ ∧
      (∀ i, Good (args i)) ∧
      (∀ i j, i < j → rawLt (args i) (args j))

/-- Simplification of `rawLt` on two `Good` terms when `rawLt` is a strict total order on their argument union. -/
theorem rawLt_mk_iff_of_total [LinearOrder ν]
    {α β : ν} {n m : ℕ} {σ : D.obj (Fin n)} {τ : D.obj (Fin m)}
    {a : Fin n → RawTerm ν D} {b : Fin m → RawTerm ν D}
    (ha_good : Good (RawTerm.mk α n σ a)) (hb_good : Good (RawTerm.mk β m τ b))
    (hS : IsStrictTotalOn (rawLt (ν := ν) (D := D)) (Finset.univ.image a ∪ Finset.univ.image b)) :
    rawLt (RawTerm.mk α n σ a) (RawTerm.mk β m τ b) ↔
      α < β ∨ (α = β ∧
        @LT.lt (@Predilator.obj D (Finset.univ.image a ∪ Finset.univ.image b : Finset (RawTerm ν D))
            (linearOrderOn _ rawLt hS))
          (@D.lin _ (linearOrderOn _ rawLt hS)).toLT
          (@D.map (Fin n) _ _ (linearOrderOn _ rawLt hS)
            (@OrderEmbedding.ofStrictMono (Fin n) _ _ (linearOrderOn _ rawLt hS).toPreorder
              (fun i => ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
              (fun i j hij => ha_good.2.2 i j hij)) σ)
          (@D.map (Fin m) _ _ (linearOrderOn _ rawLt hS)
            (@OrderEmbedding.ofStrictMono (Fin m) _ _ (linearOrderOn _ rawLt hS).toPreorder
              (fun j => ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
              (fun i j hij => hb_good.2.2 i j hij)) τ)) := by
  let S := Finset.univ.image a ∪ Finset.univ.image b
  let instS : LinearOrder S := linearOrderOn S rawLt hS
  let ea : @OrderEmbedding (Fin n) S _ instS.toLE :=
    @OrderEmbedding.ofStrictMono (Fin n) S _ instS.toPreorder
      (fun i => ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
      (fun i j hij => ha_good.2.2 i j hij)
  let eb : @OrderEmbedding (Fin m) S _ instS.toLE :=
    @OrderEmbedding.ofStrictMono (Fin m) S _ instS.toPreorder
      (fun j => ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
      (fun i j hij => hb_good.2.2 i j hij)
  let r : RawTerm ν D → RawTerm ν D → Prop := fun x y =>
    if x ∈ S then if y ∈ S then rawLt x y else False else False
  have hr_eq : ∀ x ∈ S, ∀ y ∈ S, r x y ↔ rawLt x y := fun x hx y hy => by
    simp [r, hx, hy]
  have hSr : IsStrictTotalOn r S :=
    ⟨fun x hx => by simpa [r, hx] using hS.1 x hx,
     fun x hx y hy z hz h1 h2 => by
       simp only [r, hx, hy, hz, ↓reduceIte] at h1 h2 ⊢
       exact hS.2.1 x hx y hy z hz h1 h2,
     fun x hx y hy => by
       simp only [r, hx, hy, ↓reduceIte]
       exact hS.2.2 x hx y hy⟩
  have hlin_eq : linearOrderOn S r hSr = instS := by
    apply LinearOrder.ext_lt
    intro x y
    change r x.1 y.1 ↔ rawLt x.1 y.1
    exact hr_eq x.1 x.2 y.1 y.2
  have htrans : ∀ (inst1 inst2 : LinearOrder S) (heq : inst1 = inst2)
      (e1a : @OrderEmbedding (Fin n) S _ inst1.toLE) (e2a : @OrderEmbedding (Fin n) S _ inst2.toLE)
      (e1b : @OrderEmbedding (Fin m) S _ inst1.toLE) (e2b : @OrderEmbedding (Fin m) S _ inst2.toLE),
      (∀ i, e1a i = e2a i) → (∀ j, e1b j = e2b j) →
      (@LT.lt (@Predilator.obj D S inst1) (@Predilator.lin D S inst1).toLT
        (@D.map (Fin n) S _ inst1 e1a σ) (@D.map (Fin m) S _ inst1 e1b τ)) →
      (@LT.lt (@Predilator.obj D S inst2) (@Predilator.lin D S inst2).toLT
        (@D.map (Fin n) S _ inst2 e2a σ) (@D.map (Fin m) S _ inst2 e2b τ)) := by
    intro inst1 inst2 heq
    subst heq
    intro e1a e2a e1b e2b h1 h2 h
    have h1' : e1a = e2a := DFunLike.ext _ _ h1
    have h2' : e1b = e2b := DFunLike.ext _ _ h2
    subst h1'; subst h2'; exact h
  rw [rawLt_mk]
  constructor
  · rintro (hα | ⟨hα, hS', ha', hb', hlt⟩)
    · exact Or.inl hα
    · refine Or.inr ⟨hα, ?_⟩
      have hlin' : linearOrderOn S r hS' = instS := by
        apply LinearOrder.ext_lt
        intro x y
        change r x.1 y.1 ↔ rawLt x.1 y.1
        exact hr_eq x.1 x.2 y.1 y.2
      exact htrans _ _ hlin' _ ea _ eb (fun _ => rfl) (fun _ => rfl) hlt
  · rintro (hα | ⟨hα, hlt⟩)
    · exact Or.inl hα
    · refine Or.inr ⟨hα, hSr, fun i j hij => ?_, fun i j hij => ?_, ?_⟩
      · exact (hr_eq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
                     _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).mpr
              (ha_good.2.2 i j hij)
      · exact (hr_eq _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
                     _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).mpr
              (hb_good.2.2 i j hij)
      · exact htrans instS (linearOrderOn S r hSr) hlin_eq.symm ea _ eb _ (fun _ => rfl) (fun _ => rfl) hlt

/-- **Lemma 2.7 (Freund & Rathjen 2021):** `rawLt` is a strict linear order on all `Good` terms. -/
theorem rawLt_strictTotal [LinearOrder ν] :
    ∀ k : ℕ,
      (∀ s : RawTerm ν D, s.depth ≤ k → Good s → ¬ rawLt s s) ∧
      (∀ s t u : RawTerm ν D, s.depth ≤ k → t.depth ≤ k → u.depth ≤ k →
        Good s → Good t → Good u → rawLt s t → rawLt t u → rawLt s u) ∧
      (∀ s t : RawTerm ν D, s.depth ≤ k → t.depth ≤ k →
        Good s → Good t → rawLt s t ∨ s = t ∨ rawLt t s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    -- Helper: any finite set of Good terms of depth < k is strictly totally ordered by rawLt.
    have hTot : ∀ (S : Finset (RawTerm ν D)),
        (∀ x ∈ S, Good x ∧ x.depth < k) → IsStrictTotalOn (rawLt (ν := ν) (D := D)) S := by
      intro S hS
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact (ih x.depth (hS x hx).2).1 x le_rfl (hS x hx).1
      · intro x hx y hy z hz
        let m := max (max x.depth y.depth) z.depth
        have hm : m < k := max_lt (max_lt (hS x hx).2 (hS y hy).2) (hS z hz).2
        exact (ih m hm).2.1 x y z (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
          (hS x hx).1 (hS y hy).1 (hS z hz).1
      · intro x hx y hy
        let m := max x.depth y.depth
        have hm : m < k := max_lt (hS x hx).2 (hS y hy).2
        exact (ih m hm).2.2 x y (le_max_left _ _) (le_max_right _ _) (hS x hx).1 (hS y hy).1
    refine ⟨?_, ?_, ?_⟩
    · -- Irreflexivity
      intro s hsk hs
      cases s with
      | mk α n σ a =>
        have hS : IsStrictTotalOn (rawLt (ν := ν) (D := D)) (Finset.univ.image a ∪ Finset.univ.image a) := by
          apply hTot
          intro x hx
          rcases Finset.mem_union.mp hx with h | h <;>
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
            exact ⟨hs.2.1 i, lt_of_lt_of_le (depth_arg_lt α n σ a i) hsk⟩
        rw [rawLt_mk_iff_of_total hs hs hS]
        rintro (hα | ⟨_, hlt⟩)
        · exact lt_irrefl α hα
        · exact lt_irrefl _ hlt
    · -- Transitivity
      intro s t u hsk htk huk hs ht hu hst htu
      cases s with | mk α n σ a =>
      cases t with | mk β m τ b =>
      cases u with | mk γ p ρ c =>
      let Sab := Finset.univ.image a ∪ Finset.univ.image b
      let Sbc := Finset.univ.image b ∪ Finset.univ.image c
      let Sac := Finset.univ.image a ∪ Finset.univ.image c
      let Sabc := Sab ∪ Finset.univ.image c
      have harg_lt : ∀ x ∈ Sabc, Good x ∧ x.depth < k := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h3
        · rcases Finset.mem_union.mp h1 with ha | hb
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            exact ⟨hs.2.1 i, lt_of_lt_of_le (depth_arg_lt α n σ a i) hsk⟩
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
            exact ⟨ht.2.1 j, lt_of_lt_of_le (depth_arg_lt β m τ b j) htk⟩
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h3
          exact ⟨hu.2.1 l, lt_of_lt_of_le (depth_arg_lt γ p ρ c l) huk⟩
      have hSab : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sab :=
        hTot Sab (fun x hx => harg_lt x (Finset.mem_union_left _ hx))
      have hSbc : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sbc :=
        hTot Sbc (fun x hx => harg_lt x (by
          rcases Finset.mem_union.mp hx with hb | hc
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
          · exact Finset.mem_union_right _ hc))
      have hSac : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sac :=
        hTot Sac (fun x hx => harg_lt x (by
          rcases Finset.mem_union.mp hx with ha | hc
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ hc))
      have hSabc : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sabc := hTot Sabc harg_lt
      rw [rawLt_mk_iff_of_total hs ht hSab] at hst
      rw [rawLt_mk_iff_of_total ht hu hSbc] at htu
      rw [rawLt_mk_iff_of_total hs hu hSac]
      rcases hst with hαβ | ⟨rfl, hστ⟩
      · rcases htu with hβγ | ⟨rfl, _⟩
        · exact Or.inl (lt_trans hαβ hβγ)
        · exact Or.inl hαβ
      · rcases htu with hαγ | ⟨rfl, hτρ⟩
        · exact Or.inl hαγ
        · refine Or.inr ⟨rfl, ?_⟩
          letI instSabc : LinearOrder Sabc := linearOrderOn Sabc rawLt hSabc
          letI instSab : LinearOrder Sab := linearOrderOn Sab rawLt hSab
          letI instSbc : LinearOrder Sbc := linearOrderOn Sbc rawLt hSbc
          letI instSac : LinearOrder Sac := linearOrderOn Sac rawLt hSac
          let ιab : Sab ↪o Sabc := OrderEmbedding.ofStrictMono
            (fun x => ⟨x.1, Finset.mem_union_left _ x.2⟩) (fun _ _ h => h)
          let ιbc : Sbc ↪o Sabc := OrderEmbedding.ofStrictMono
            (fun x => ⟨x.1, by rcases Finset.mem_union.mp x.2 with h | h
                               · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                               · exact Finset.mem_union_right _ h⟩) (fun _ _ h => h)
          let ιac : Sac ↪o Sabc := OrderEmbedding.ofStrictMono
            (fun x => ⟨x.1, by rcases Finset.mem_union.mp x.2 with h | h
                               · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
                               · exact Finset.mem_union_right _ h⟩) (fun _ _ h => h)
          have h1 : D.map (compEmb ιab (OrderEmbedding.ofStrictMono
              (fun i => (⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : Sab))
              (fun i j hij => hs.2.2 i j hij))) σ <
            D.map (compEmb ιab (OrderEmbedding.ofStrictMono
              (fun j => (⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : Sab))
              (fun i j hij => ht.2.2 i j hij))) τ := by
            rw [D.map_comp, D.map_comp]
            exact (D.map ιab).lt_iff_lt.mpr hστ
          have h2 : D.map (compEmb ιbc (OrderEmbedding.ofStrictMono
              (fun j => (⟨b j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : Sbc))
              (fun i j hij => ht.2.2 i j hij))) τ <
            D.map (compEmb ιbc (OrderEmbedding.ofStrictMono
              (fun l => (⟨c l, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩ : Sbc))
              (fun i j hij => hu.2.2 i j hij))) ρ := by
            rw [D.map_comp, D.map_comp]
            exact (D.map ιbc).lt_iff_lt.mpr hτρ
          have hb_eq : compEmb ιab (OrderEmbedding.ofStrictMono
              (fun j => (⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : Sab))
              (fun i j hij => ht.2.2 i j hij)) =
            compEmb ιbc (OrderEmbedding.ofStrictMono
              (fun j => (⟨b j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : Sbc))
              (fun i j hij => ht.2.2 i j hij)) := DFunLike.ext _ _ fun _ => rfl
          have ha_eq : compEmb ιab (OrderEmbedding.ofStrictMono
              (fun i => (⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : Sab))
              (fun i j hij => hs.2.2 i j hij)) =
            compEmb ιac (OrderEmbedding.ofStrictMono
              (fun i => (⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : Sac))
              (fun i j hij => hs.2.2 i j hij)) := DFunLike.ext _ _ fun _ => rfl
          have hc_eq : compEmb ιbc (OrderEmbedding.ofStrictMono
              (fun l => (⟨c l, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩ : Sbc))
              (fun i j hij => hu.2.2 i j hij)) =
            compEmb ιac (OrderEmbedding.ofStrictMono
              (fun l => (⟨c l, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩ : Sac))
              (fun i j hij => hu.2.2 i j hij)) := DFunLike.ext _ _ fun _ => rfl
          rw [hb_eq] at h1
          have h3 := lt_trans h1 h2
          rw [ha_eq, hc_eq, D.map_comp, D.map_comp] at h3
          exact (D.map ιac).lt_iff_lt.mp h3
    · -- Trichotomy
      intro s t hsk htk hs ht
      cases s with | mk α n σ a =>
      cases t with | mk β m τ b =>
      let Sab := Finset.univ.image a ∪ Finset.univ.image b
      let Sba := Finset.univ.image b ∪ Finset.univ.image a
      have harg_lt : ∀ x ∈ Sab, Good x ∧ x.depth < k := by
        intro x hx
        rcases Finset.mem_union.mp hx with ha | hb
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact ⟨hs.2.1 i, lt_of_lt_of_le (depth_arg_lt α n σ a i) hsk⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          exact ⟨ht.2.1 j, lt_of_lt_of_le (depth_arg_lt β m τ b j) htk⟩
      have hSab : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sab := hTot Sab harg_lt
      have hSba : IsStrictTotalOn (rawLt (ν := ν) (D := D)) Sba :=
        hTot Sba fun x hx => by
          apply harg_lt x
          simpa only [Sab, Sba, Finset.union_comm] using hx
      rw [rawLt_mk_iff_of_total hs ht hSab, rawLt_mk_iff_of_total ht hs hSba]
      rcases lt_trichotomy α β with hαβ | rfl | hβα
      · exact Or.inl (Or.inl hαβ)
      · letI instSab : LinearOrder Sab := linearOrderOn Sab rawLt hSab
        letI instSba : LinearOrder Sba := linearOrderOn Sba rawLt hSba
        let ea : Fin n ↪o Sab := OrderEmbedding.ofStrictMono
          (fun i => ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
          (fun i j hij => hs.2.2 i j hij)
        let eb : Fin m ↪o Sab := OrderEmbedding.ofStrictMono
          (fun j => ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
          (fun i j hij => ht.2.2 i j hij)
        let swap : Sba ↪o Sab := OrderEmbedding.ofStrictMono
          (fun x => ⟨x.1, by simpa only [Sab, Sba, Finset.union_comm] using x.2⟩) (fun _ _ h => h)
        rcases lt_trichotomy (D.map ea σ) (D.map eb τ) with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
        · -- By normalForm_exists_unique, (n, σ, ea) = (m, τ, eb)!
          obtain ⟨_, _, hu⟩ := normalForm_exists_unique D (D.map ea σ)
          have h1 : (⟨⟨⟨n, σ⟩, hs.1⟩, ea⟩ : Σ t : Trace D, Fin t.1.1 ↪o Sab) =
                    ⟨⟨⟨m, τ⟩, ht.1⟩, eb⟩ :=
            (hu ⟨⟨⟨n, σ⟩, hs.1⟩, ea⟩ rfl).trans (hu ⟨⟨⟨m, τ⟩, ht.1⟩, eb⟩ heq.symm).symm
          have hnm : n = m := congrArg (fun p => p.1.1.1) h1
          subst hnm
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h1
          obtain ⟨_, heab⟩ := h1
          have hστ : σ = τ := (D.map eb).injective (heab ▸ heq)
          subst hστ
          have hab : a = b := funext fun i => congrArg Subtype.val (congrFun (congrArg DFunLike.coe heab) i)
          subst hab
          exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
          rw [← (D.map swap).lt_iff_lt, ← D.map_comp, ← D.map_comp]
          have h1 : compEmb swap (OrderEmbedding.ofStrictMono
              (fun j => (⟨b j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : Sba))
              (fun i j hij => ht.2.2 i j hij)) = eb := DFunLike.ext _ _ fun _ => rfl
          have h2 : compEmb swap (OrderEmbedding.ofStrictMono
              (fun i => (⟨a i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : Sba))
              (fun i j hij => hs.2.2 i j hij)) = ea := DFunLike.ext _ _ fun _ => rfl
          rw [h1, h2]
          exact hgt
      · exact Or.inr (Or.inr (Or.inl hβα))

end RawTerm

/-- The explicit linear order `Ψ⁺(D)` of well-formed terms (Definition 2.5). -/
def PsiPlus (ν : Type) [LinearOrder ν] (D : Predilator) : Type :=
  { t : RawTerm ν D // RawTerm.Good t }

noncomputable instance instLinearOrderPsiPlus (ν : Type) [LinearOrder ν] (D : Predilator) :
    LinearOrder (PsiPlus ν D) := by
  classical
  exact
    { le := fun s t => RawTerm.rawLt s.1 t.1 ∨ s = t
      lt := fun s t => RawTerm.rawLt s.1 t.1
      le_refl := fun _ => Or.inr rfl
      le_trans := fun s t u hst htu => by
        rcases hst with hst | rfl
        · rcases htu with htu | rfl
          · exact Or.inl ((RawTerm.rawLt_strictTotal (max (max s.1.depth t.1.depth) u.1.depth)).2.1
              s.1 t.1 u.1 (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
              s.2 t.2 u.2 hst htu)
          · exact Or.inl hst
        · exact htu
      le_antisymm := fun s t hst hts => by
        rcases hst with hst | rfl
        · rcases hts with hts | rfl
          · have hss := (RawTerm.rawLt_strictTotal (max s.1.depth t.1.depth)).2.1
              s.1 t.1 s.1 (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
              s.2 t.2 s.2 hst hts
            exact absurd hss ((RawTerm.rawLt_strictTotal s.1.depth).1 s.1 le_rfl s.2)
          · rfl
        · rfl
      le_total := fun s t => by
        rcases (RawTerm.rawLt_strictTotal (max s.1.depth t.1.depth)).2.2
            s.1 t.1 (le_max_left _ _) (le_max_right _ _) s.2 t.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr (Subtype.ext heq))
        · exact Or.inr (Or.inl hgt)
      toDecidableLE := Classical.decRel _
      lt_iff_le_not_ge := fun s t => by
        constructor
        · intro hst
          refine ⟨Or.inl hst, ?_⟩
          rintro (hts | heq)
          · have hss := (RawTerm.rawLt_strictTotal (max s.1.depth t.1.depth)).2.1
              s.1 t.1 s.1 (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
              s.2 t.2 s.2 hst hts
            exact (RawTerm.rawLt_strictTotal s.1.depth).1 s.1 le_rfl s.2 hss
          · subst heq; exact (RawTerm.rawLt_strictTotal t.1.depth).1 t.1 le_rfl t.2 hst
        · rintro ⟨hst | heq, hnot⟩
          · exact hst
          · subst heq; exact absurd (Or.inr rfl) hnot }

/-- The canonical order isomorphism `π⁺ : Ψ⁺(D) ≃o ν ×ₗ D(Ψ⁺(D))` (Proposition 2.6 / Lemma 2.7). -/
noncomputable def piPlusIso (ν : Type) [LinearOrder ν] (D : Predilator) :
    PsiPlus ν D ≃o (ν ×ₗ D.obj (PsiPlus ν D)) := by
  let toFun : PsiPlus ν D → ν ×ₗ D.obj (PsiPlus ν D) := fun t =>
    match t with
    | ⟨.mk α n σ a, ht⟩ =>
      let e : Fin n ↪o PsiPlus ν D :=
        OrderEmbedding.ofStrictMono (fun i => ⟨a i, ht.2.1 i⟩) (fun i j hij => ht.2.2 i j hij)
      toLex (α, D.map e σ)
  have hlt_iff : ∀ s t : PsiPlus ν D, toFun s < toFun t ↔ s < t := by
    rintro ⟨⟨α, n, σ, a⟩, hs⟩ ⟨⟨β, m, τ, b⟩, ht⟩
    change toLex (α, D.map _ σ) < toLex (β, D.map _ τ) ↔ RawTerm.rawLt _ _
    let S := Finset.univ.image a ∪ Finset.univ.image b
    have hS_good : ∀ x ∈ S, RawTerm.Good x := by
      intro x hx
      rcases Finset.mem_union.mp hx with ha | hb
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hs.2.1 i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; exact ht.2.1 j
    have hS : IsStrictTotalOn (RawTerm.rawLt (ν := ν) (D := D)) S := by
      refine ⟨fun x hx => (RawTerm.rawLt_strictTotal x.depth).1 x le_rfl (hS_good x hx),
              fun x hx y hy z hz => (RawTerm.rawLt_strictTotal (max (max x.depth y.depth) z.depth)).2.1
                x y z (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
                (hS_good x hx) (hS_good y hy) (hS_good z hz),
              fun x hx y hy => (RawTerm.rawLt_strictTotal (max x.depth y.depth)).2.2
                x y (le_max_left _ _) (le_max_right _ _) (hS_good x hx) (hS_good y hy)⟩
    rw [RawTerm.rawLt_mk_iff_of_total hs ht hS, Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    letI instS : LinearOrder S := linearOrderOn S RawTerm.rawLt hS
    let ι : S ↪o PsiPlus ν D :=
      OrderEmbedding.ofStrictMono (fun x => (⟨x.1, hS_good x.1 x.2⟩ : PsiPlus ν D)) (fun _ _ h => h)
    have h1 : compEmb ι (OrderEmbedding.ofStrictMono
        (fun i => (⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : S))
        (fun i j hij => hs.2.2 i j hij)) =
      (OrderEmbedding.ofStrictMono (fun i => (⟨a i, hs.2.1 i⟩ : PsiPlus ν D))
        (fun i j hij => hs.2.2 i j hij) : Fin n ↪o PsiPlus ν D) := DFunLike.ext _ _ fun _ => rfl
    have h2 : compEmb ι (OrderEmbedding.ofStrictMono
        (fun j => (⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : S))
        (fun i j hij => ht.2.2 i j hij)) =
      (OrderEmbedding.ofStrictMono (fun j => (⟨b j, ht.2.1 j⟩ : PsiPlus ν D))
        (fun i j hij => ht.2.2 i j hij) : Fin m ↪o PsiPlus ν D) := DFunLike.ext _ _ fun _ => rfl
    rw [← h1, ← h2, D.map_comp, D.map_comp, (D.map ι).lt_iff_lt]
  have hsurj : Function.Surjective toFun := by
    intro p
    obtain ⟨⟨⟨⟨n, σ⟩, hsupp⟩, e⟩, heσ, _⟩ := normalForm_exists_unique D (ofLex p).2
    let a : Fin n → RawTerm ν D := fun i => (e i).1
    have hgood : RawTerm.Good (RawTerm.mk (ofLex p).1 n σ a) :=
      ⟨hsupp, fun i => (e i).2, fun i j hij => e.lt_iff_lt.mpr hij⟩
    refine ⟨⟨RawTerm.mk (ofLex p).1 n σ a, hgood⟩, ?_⟩
    change toLex ((ofLex p).1, D.map _ σ) = p
    have heq : (OrderEmbedding.ofStrictMono (fun i => (⟨a i, hgood.2.1 i⟩ : PsiPlus ν D))
        (fun i j hij => hgood.2.2 i j hij) : Fin n ↪o PsiPlus ν D) = e := DFunLike.ext _ _ fun _ => rfl
    rw [heq, heσ, Prod.mk.eta, toLex_ofLex]
  exact StrictMono.orderIsoOfSurjective toFun (fun s t h => (hlt_iff s t).mpr h) hsurj

/-- `NuCollapseData` structure on `Ψ⁺(D)`. -/
noncomputable def nuCollapseDataPsiPlus (ν : Type) [LinearOrder ν] (D : Predilator) :
    NuCollapseData ν D (PsiPlus ν D) where
  pi := (piPlusIso ν D).toOrderEmbedding
  wf_subterm := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun t : PsiPlus ν D => t.1.depth)) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    rintro s ⟨⟨α, n, σ, a⟩, ht⟩ hs
    let e : Fin n ↪o PsiPlus ν D :=
      OrderEmbedding.ofStrictMono (fun i => (⟨a i, ht.2.1 i⟩ : PsiPlus ν D))
        (fun i j hij => ht.2.2 i j hij)
    change s ∈ D.supp (D.map e σ) at hs
    rw [D.supp_natural] at hs
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
    have hval : s.1 = a i := congrArg Subtype.val hi.symm
    change s.1.depth < (RawTerm.mk α n σ a).depth
    rw [hval]
    exact RawTerm.depth_arg_lt α n σ a i

/-- Membership predicate for `Ψ(D) ⊆ Ψ⁺(D)` (Definition 2.8): `t` and all its `⊳`-subterms
satisfy the Buchholz range condition `G_α(τ) < τ`. -/
noncomputable def inPsi {ν : Type} [LinearOrder ν] {D : Predilator} : PsiPlus ν D → Prop :=
  WellFounded.fix (nuCollapseDataPsiPlus ν D).wf_subterm fun t rec =>
    (∀ s (hs : (nuCollapseDataPsiPlus ν D).subterm s t), rec s hs) ∧
    (∀ σ ∈ (nuCollapseDataPsiPlus ν D).G
      ((nuCollapseDataPsiPlus ν D).piFst t) ((nuCollapseDataPsiPlus ν D).piSnd t),
      σ < (nuCollapseDataPsiPlus ν D).piSnd t)

theorem inPsi_iff {ν : Type} [LinearOrder ν] {D : Predilator} (t : PsiPlus ν D) :
    inPsi t ↔
      (∀ s, (nuCollapseDataPsiPlus ν D).subterm s t → inPsi s) ∧
      (∀ σ ∈ (nuCollapseDataPsiPlus ν D).G
        ((nuCollapseDataPsiPlus ν D).piFst t) ((nuCollapseDataPsiPlus ν D).piSnd t),
        σ < (nuCollapseDataPsiPlus ν D).piSnd t) := by
  conv_lhs => unfold inPsi
  rw [WellFounded.fix_eq]
  rfl

/-- The explicit `ν`-fixed point `Ψ(D)` (Definition 2.8). -/
def Psi (ν : Type) [LinearOrder ν] (D : Predilator) : Type :=
  { t : PsiPlus ν D // inPsi t }

noncomputable instance instLinearOrderPsi (ν : Type) [LinearOrder ν] (D : Predilator) :
    LinearOrder (Psi ν D) := inferInstanceAs (LinearOrder { t : PsiPlus ν D // inPsi t })

/-- Inclusion `Ψ(D) ↪o Ψ⁺(D)`. -/
noncomputable def psiEmb (ν : Type) [LinearOrder ν] (D : Predilator) : Psi ν D ↪o PsiPlus ν D :=
  OrderEmbedding.subtype _

/-- **Theorem 2.9 (Freund & Rathjen 2021):** For every linear order `ν` and predilator `D`,
`Ψ(D)` carries a `ν`-collapse `NuCollapse ν D (Psi ν D)`. -/
noncomputable def thm_2_9 (ν : Type) [LinearOrder ν] (D : Predilator) :
    NuCollapse ν D (Psi ν D) := by
  let cPlus := nuCollapseDataPsiPlus ν D
  let ι : Psi ν D ↪o PsiPlus ν D := psiEmb ν D
  have hex : ∀ t : Psi ν D, ∃ τ₀ : D.obj (Psi ν D), D.map ι τ₀ = cPlus.piSnd t.1 := fun t =>
    D.supp_cond ι (cPlus.piSnd t.1) fun s hs =>
      ⟨⟨s, ((inPsi_iff t.1).mp t.2).1 s hs⟩, rfl⟩
  let piFun : Psi ν D → ν ×ₗ D.obj (Psi ν D) := fun t => toLex (cPlus.piFst t.1, (hex t).choose)
  have hcomm : ∀ t : Psi ν D, prodLexEmb (idEmb ν) (D.map ι) (piFun t) = cPlus.pi t.1 := fun t => by
    simp only [piFun, prodLexEmb_apply, ofLex_toLex, idEmb_apply, (hex t).choose_spec, cPlus.pi_eq]
  let piEmb : Psi ν D ↪o (ν ×ₗ D.obj (Psi ν D)) :=
    ⟨⟨piFun, fun s t hst => Subtype.ext (cPlus.pi.injective (by rw [← hcomm s, ← hcomm t, hst]))⟩,
     fun {s t} => by
       have := (prodLexEmb (idEmb ν) (D.map ι)).le_iff_le (a := piFun s) (b := piFun t)
       rw [hcomm s, hcomm t, cPlus.pi.le_iff_le] at this
       exact this.symm⟩
  have hfst : ∀ t : Psi ν D, (ofLex (piEmb t)).1 = cPlus.piFst t.1 := fun t => by
    change (ofLex (piFun t)).1 = cPlus.piFst t.1
    have := congrArg (fun p => (ofLex p).1) (hcomm t)
    simpa [prodLexEmb_apply, idEmb_apply, NuCollapseData.piFst] using this
  have hsnd : ∀ t : Psi ν D, D.map ι (ofLex (piEmb t)).2 = cPlus.piSnd t.1 := fun t => by
    change D.map ι (ofLex (piFun t)).2 = cPlus.piSnd t.1
    have := congrArg (fun p => (ofLex p).2) (hcomm t)
    simpa [prodLexEmb_apply, NuCollapseData.piSnd] using this
  let cPsiData : NuCollapseData ν D (Psi ν D) :=
    { pi := piEmb
      wf_subterm := by
        refine Subrelation.wf (r := InvImage cPlus.subterm Subtype.val) ?_
          (InvImage.wf Subtype.val cPlus.wf_subterm)
        intro s t hs
        change cPlus.subterm s.1 t.1
        unfold NuCollapseData.subterm
        rw [← hsnd t, D.supp_natural]
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩ }
  have hGD : ∀ (γ : ν) (t : Psi ν D), (cPsiData.GD γ t).image (D.map ι) = cPlus.GD γ t.1 := by
    intro γ t
    induction t using cPsiData.wf_subterm.induction with
    | h t ih =>
      rw [NuCollapseData.GD_eq, NuCollapseData.GD_eq]
      change Finset.image (D.map ι) (if γ ≤ (ofLex (piEmb t)).1 then _ else ∅) = _
      rw [hfst t]
      split_ifs with hγ
      · rw [Finset.image_insert]
        have hsnd_t : D.map ι (cPsiData.piSnd t) = cPlus.piSnd t.1 := hsnd t
        rw [hsnd_t]
        congr 1
        ext σ
        simp only [Finset.mem_image, NuCollapseData.mem_G_iff]
        constructor
        · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
          refine ⟨s.1, ?_, ?_⟩
          · rw [← hsnd_t, D.supp_natural]; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
          · rw [← ih s hs]; exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
        · rintro ⟨s, hs, hσ⟩
          rw [← hsnd_t, D.supp_natural] at hs
          obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
          change σ ∈ cPlus.GD γ s'.1 at hσ
          rw [← ih s' hs'] at hσ
          obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
          exact ⟨σ₀, ⟨s', hs', hσ₀⟩, rfl⟩
      · simp
  have hG : ∀ (γ : ν) (τ : D.obj (Psi ν D)),
      (cPsiData.G γ τ).image (D.map ι) = cPlus.G γ (D.map ι τ) := by
    intro γ τ
    ext σ
    simp only [Finset.mem_image, NuCollapseData.mem_G_iff, D.supp_natural]
    constructor
    · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
      refine ⟨s.1, ⟨s, hs, rfl⟩, ?_⟩
      rw [← hGD γ s]
      exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hσ⟩
      change σ ∈ cPlus.GD γ s.1 at hσ
      rw [← hGD γ s] at hσ
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
      exact ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
  refine { toNuCollapseData := cPsiData, range_pi := ?_ }
  intro α τ
  constructor
  · rintro ⟨t, ht⟩
    intro σ₀ hσ₀
    rw [← (D.map ι).lt_iff_lt]
    have hpi_eq : cPlus.pi t.1 = toLex (α, D.map ι τ) := by
      rw [← hcomm t]
      change prodLexEmb (idEmb ν) (D.map ι) (piEmb t) = _
      rw [ht, prodLexEmb_apply, ofLex_toLex, idEmb_apply]
    have hα : cPlus.piFst t.1 = α := by
      simpa [NuCollapseData.piFst] using congrArg (fun p => (ofLex p).1) hpi_eq
    have hτ : cPlus.piSnd t.1 = D.map ι τ := by
      simpa [NuCollapseData.piSnd] using congrArg (fun p => (ofLex p).2) hpi_eq
    rw [← hτ]
    apply ((inPsi_iff t.1).mp t.2).2
    rw [hα, hτ, ← hG α τ]
    exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
  · intro hlt
    let t₀ : PsiPlus ν D := (piPlusIso ν D).symm (toLex (α, D.map ι τ))
    have ht₀_pi : cPlus.pi t₀ = toLex (α, D.map ι τ) := (piPlusIso ν D).apply_symm_apply _
    have ht₀_fst : cPlus.piFst t₀ = α := by
      simpa [NuCollapseData.piFst] using congrArg (fun p => (ofLex p).1) ht₀_pi
    have ht₀_snd : cPlus.piSnd t₀ = D.map ι τ := by
      simpa [NuCollapseData.piSnd] using congrArg (fun p => (ofLex p).2) ht₀_pi
    have ht₀_in : inPsi t₀ := by
      rw [inPsi_iff]
      refine ⟨?_, ?_⟩
      · intro s hs
        change s ∈ D.supp (cPlus.piSnd t₀) at hs
        rw [ht₀_snd, D.supp_natural] at hs
        obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs
        exact s'.2
      · intro σ hσ
        rw [ht₀_fst, ht₀_snd, ← hG α τ] at hσ
        obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
        rw [ht₀_snd]
        exact (D.map ι).lt_iff_lt.mpr (hlt σ₀ hσ₀)
    refine ⟨⟨t₀, ht₀_in⟩, ?_⟩
    apply (prodLexEmb (idEmb ν) (D.map ι)).injective
    change prodLexEmb (idEmb ν) (D.map ι) (piEmb ⟨t₀, ht₀_in⟩) = _
    rw [show prodLexEmb (idEmb ν) (D.map ι) (piEmb ⟨t₀, ht₀_in⟩) = cPlus.pi t₀ from hcomm ⟨t₀, ht₀_in⟩,
        ht₀_pi, prodLexEmb_apply, ofLex_toLex, idEmb_apply]

/-- **Corollary 2.10:** Every predilator `D` admits a `ν`-fixed point `Ψ(D)`, unique up to
order isomorphism. -/
theorem cor_2_10 (ν : Type) [LinearOrder ν] (D : Predilator) :
    Nonempty (NuCollapse ν D (Psi ν D)) :=
  ⟨thm_2_9 ν D⟩

end TermSystem

/-! ### 3. Unconditional Well-Foundedness of Every `ν`-Fixed Point of a Dilator (§3, Theorem 3.12) -/

section WellFoundedness

variable {ν : Type} [LinearOrder ν]
variable {D : Dilator} {X : Type} [LinearOrder X]

/-- Definition 3.2: `X_α := { t ∈ X | π₁(t) ≤ α }`. -/
def Xle (c : NuCollapse ν D.toPredilator X) (α : ν) : Set X :=
  { t : X | c.piFst t ≤ α }

theorem Xle_downward (c : NuCollapse ν D.toPredilator X) {α : ν} {s t : X}
    (ht : t ∈ Xle c α) (hst : s ≤ t) : s ∈ Xle c α := by
  change c.piFst s ≤ α
  have hpi := c.pi.le_iff_le.mpr hst
  rw [c.pi_eq s, c.pi_eq t, Prod.Lex.le_iff] at hpi
  simp only [ofLex_toLex] at hpi
  rcases hpi with hlt | ⟨heq, _⟩
  · exact le_trans hlt.le ht
  · exact heq ▸ ht

/-- Definition 3.2: `E_α^D : X → Finset X` defined by recursion along `⊳`. -/
noncomputable def ED (c : NuCollapse ν D.toPredilator X) (α : ν) : X → Finset X :=
  WellFounded.fix c.wf_subterm fun t rec =>
    if c.piFst t ≤ α then {t}
    else (D.supp (c.piSnd t)).attach.biUnion fun s => rec s.1 s.2

/-- Definition 3.2: `E_α : D(X) → Finset X`. -/
noncomputable def E (c : NuCollapse ν D.toPredilator X) (α : ν) (τ : D.obj X) : Finset X :=
  (D.supp τ).biUnion (ED c α)

theorem ED_eq (c : NuCollapse ν D.toPredilator X) (α : ν) (t : X) :
    ED c α t = if c.piFst t ≤ α then {t} else E c α (c.piSnd t) := by
  conv_lhs => unfold ED
  rw [WellFounded.fix_eq]
  unfold E
  split_ifs with h
  · rfl
  · ext r
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]
    rfl

theorem ED_of_le (c : NuCollapse ν D.toPredilator X) {α : ν} {t : X} (h : c.piFst t ≤ α) :
    ED c α t = {t} := by
  rw [ED_eq, if_pos h]

theorem ED_of_gt (c : NuCollapse ν D.toPredilator X) {α : ν} {t : X} (h : α < c.piFst t) :
    ED c α t = E c α (c.piSnd t) := by
  rw [ED_eq, if_neg (not_le.mpr h)]

theorem mem_E_iff (c : NuCollapse ν D.toPredilator X) (α : ν) (τ : D.obj X) (r : X) :
    r ∈ E c α τ ↔ ∃ s ∈ D.supp τ, r ∈ ED c α s :=
  Finset.mem_biUnion

theorem ED_subset_Xle (c : NuCollapse ν D.toPredilator X) (α : ν) :
    ∀ t : X, ∀ r ∈ ED c α t, r ∈ Xle c α := by
  intro t
  induction t using c.wf_subterm.induction with
  | h t ih =>
    intro r hr
    rw [ED_eq] at hr
    split_ifs at hr with hle
    · rw [Finset.mem_singleton.mp hr]; exact hle
    · obtain ⟨s, hs, hrs⟩ := (mem_E_iff c α (c.piSnd t) r).mp hr
      exact ih s hs r hrs

theorem E_subset_Xle (c : NuCollapse ν D.toPredilator X) (α : ν) (τ : D.obj X) :
    ∀ r ∈ E c α τ, r ∈ Xle c α := by
  intro r hr
  obtain ⟨s, _, hrs⟩ := (mem_E_iff c α τ r).mp hr
  exact ED_subset_Xle c α s r hrs

theorem ED_sub_refl_transGen (c : NuCollapse ν D.toPredilator X) (α : ν) :
    ∀ t : X, ∀ r ∈ ED c α t, r = t ∨ Relation.TransGen c.subterm r t := by
  intro t
  induction t using c.wf_subterm.induction with
  | h t ih =>
    intro r hr
    rw [ED_eq] at hr
    split_ifs at hr with hle
    · exact Or.inl (Finset.mem_singleton.mp hr)
    · obtain ⟨s, hs, hrs⟩ := (mem_E_iff c α (c.piSnd t) r).mp hr
      rcases ih s hs r hrs with rfl | htr
      · exact Or.inr (Relation.TransGen.single hs)
      · exact Or.inr (htr.tail hs)

theorem E_sub_transGen (c : NuCollapse ν D.toPredilator X) (α : ν) {s : X} :
    ∀ r ∈ E c α (c.piSnd s), Relation.TransGen c.subterm r s := by
  intro r hr
  obtain ⟨w, hw, hrw⟩ := (mem_E_iff c α (c.piSnd s) r).mp hr
  rcases ED_sub_refl_transGen c α w r hrw with rfl | htr
  · exact Relation.TransGen.single hw
  · exact htr.tail hw

variable [WellFoundedLT ν]

/-- Definition 3.3: Transfinite recursion along `ν` defining the distinguished sets `W_α`. -/
noncomputable def Wset (c : NuCollapse ν D.toPredilator X) : ν → Set X :=
  WellFoundedLT.fix fun α rec =>
    let Mα : Set X := { t : X | t ∈ Xle c α ∧ ∀ γ (h : γ < α), ∀ r ∈ ED c γ t, r ∈ rec γ h }
    { t : X | t ∈ Mα ∧ Acc (fun s u => s ∈ Mα ∧ u ∈ Mα ∧ s < u) t }

/-- Definition 3.3: `M_α := { t ∈ X_α | ∀ γ < α, E_γ^D(t) ⊆ W_γ }`. -/
def Mset (c : NuCollapse ν D.toPredilator X) (α : ν) : Set X :=
  { t : X | t ∈ Xle c α ∧ ∀ γ < α, ∀ r ∈ ED c γ t, r ∈ Wset c γ }

/-- Definition 3.3: `W := ⋃_α W_α`. -/
def Wall (c : NuCollapse ν D.toPredilator X) : Set X :=
  { t : X | ∃ α : ν, t ∈ Wset c α }

theorem Wset_eq (c : NuCollapse ν D.toPredilator X) (α : ν) :
    Wset c α = { t : X | t ∈ Mset c α ∧ Acc (fun s u => s ∈ Mset c α ∧ u ∈ Mset c α ∧ s < u) t } := by
  conv_lhs => unfold Wset
  rw [WellFoundedLT.fix_eq]
  rfl

theorem Wset_subset_Mset (c : NuCollapse ν D.toPredilator X) (α : ν) :
    Wset c α ⊆ Mset c α := fun _ ht => by
  rw [Wset_eq] at ht; exact ht.1

theorem Wset_subset_Xle (c : NuCollapse ν D.toPredilator X) (α : ν) :
    Wset c α ⊆ Xle c α := fun _ ht => (Wset_subset_Mset c α ht).1

theorem mem_Wset_of_forall_lt (c : NuCollapse ν D.toPredilator X) {α : ν} {t : X}
    (ht : t ∈ Mset c α) (h : ∀ s ∈ Mset c α, s < t → s ∈ Wset c α) : t ∈ Wset c α := by
  rw [Wset_eq]
  refine ⟨ht, Acc.intro t fun s hs => ?_⟩
  have hsW := h s hs.1 hs.2.2
  rw [Wset_eq] at hsW
  exact hsW.2

theorem lt_mem_Wset (c : NuCollapse ν D.toPredilator X) {α : ν} {s t : X}
    (ht : t ∈ Wset c α) (hs : s ∈ Mset c α) (hst : s < t) : s ∈ Wset c α := by
  rw [Wset_eq] at ht ⊢
  exact ⟨hs, ht.2.inv ⟨hs, ht.1, hst⟩⟩

/-- **Lemma 3.4 (Freund & Rathjen 2021):** For `α ≤ β`, `W_α = W_β ∩ X_α = W ∩ X_α`. -/
theorem lemma_3_4_pair (c : NuCollapse ν D.toPredilator X) :
    ∀ β : ν, ∀ α ≤ β, Wset c α = Wset c β ∩ Xle c α := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro α hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · ext t
      exact ⟨fun ht => ⟨ht, Wset_subset_Xle c α ht⟩, fun ht => ht.1⟩
    · ext t
      constructor
      · intro ht
        have htX : t ∈ Xle c α := Wset_subset_Xle c α ht
        refine ⟨?_, htX⟩
        -- Prove ∀ u ∈ Wset c α, u ∈ Wset c β by Acc induction in Mset c α.
        have hsubM : Wset c α ⊆ Mset c β := by
          intro u hu
          have huX : u ∈ Xle c α := Wset_subset_Xle c α hu
          refine ⟨le_trans huX hαβ, fun γ hγβ r hr => ?_⟩
          rcases lt_or_ge γ α with hγα | hαγ
          · exact (Wset_subset_Mset c α hu).2 γ hγα r hr
          · rw [ED_of_le c (le_trans huX hαγ)] at hr
            rw [Finset.mem_singleton.mp hr]
            have := ih γ hγβ α hαγ
            have : u ∈ Wset c γ ∩ Xle c α := this ▸ hu
            exact this.1
        have hMβXα : Mset c β ∩ Xle c α ⊆ Mset c α := fun u hu =>
          ⟨hu.2, fun γ hγα r hr => hu.1.2 γ (lt_trans hγα hlt) r hr⟩
        have hacc : ∀ u, Acc (fun s v => s ∈ Mset c α ∧ v ∈ Mset c α ∧ s < v) u →
            u ∈ Wset c α → u ∈ Wset c β := by
          intro u hacc_u
          induction hacc_u with
          | intro u _ ihu =>
            intro huW
            apply mem_Wset_of_forall_lt c (hsubM huW)
            intro s hsM hsu
            have hsX : s ∈ Xle c α := Xle_downward c (Wset_subset_Xle c α huW) hsu.le
            have hsMα : s ∈ Mset c α := hMβXα ⟨hsM, hsX⟩
            have hsWα : s ∈ Wset c α := lt_mem_Wset c huW hsMα hsu
            exact ihu s ⟨hsMα, Wset_subset_Mset c α huW, hsu⟩ hsWα
        rw [Wset_eq] at ht
        exact hacc t ht.2 (by rw [Wset_eq]; exact ht)
      · rintro ⟨htβ, htX⟩
        have hED : ∀ r ∈ ED c α t, r ∈ Wset c α := (Wset_subset_Mset c β htβ).2 α hlt
        rw [ED_of_le c htX] at hED
        exact hED t (Finset.mem_singleton_self t)

theorem lemma_3_4_wall (c : NuCollapse ν D.toPredilator X) (α : ν) :
    Wset c α = Wall c ∩ Xle c α := by
  ext t
  constructor
  · intro ht
    exact ⟨⟨α, ht⟩, Wset_subset_Xle c α ht⟩
  · rintro ⟨⟨β, htβ⟩, htX⟩
    rcases le_total α β with hαβ | hβα
    · rw [lemma_3_4_pair c β α hαβ]
      exact ⟨htβ, htX⟩
    · have := lemma_3_4_pair c α β hβα
      have : t ∈ Wset c α ∩ Xle c β := this ▸ htβ
      exact this.1

/-- **Corollary 3.5 (Freund & Rathjen 2021):** The suborder `W ⊆ X` is well-founded. -/
theorem cor_3_5 (c : NuCollapse ν D.toPredilator X) :
    WellFounded (fun s t : Wall c => s < t) := by
  refine ⟨fun x => ?_⟩
  rcases x with ⟨t, α, htα⟩
  have hacc_in : ∀ u, Acc (fun s v => s ∈ Mset c α ∧ v ∈ Mset c α ∧ s < v) u →
      ∀ (huW : u ∈ Wall c), u ∈ Wset c α → Acc (fun s v : Wall c => s < v) ⟨u, huW⟩ := by
    intro u hacc_u
    induction hacc_u with
    | intro u _ ihu =>
      intro huW huα
      refine Acc.intro (⟨u, huW⟩ : Wall c) fun s_sub hsu => ?_
      rcases s_sub with ⟨s, hsW⟩
      have hsX : s ∈ Xle c α := Xle_downward c (Wset_subset_Xle c α huα) (le_of_lt hsu)
      have hsα : s ∈ Wset c α := (lemma_3_4_wall c α).symm ▸ ⟨hsW, hsX⟩
      exact ihu s ⟨Wset_subset_Mset c α hsα, Wset_subset_Mset c α huα, hsu⟩ hsW hsα
  have ht_acc : Acc (fun s v => s ∈ Mset c α ∧ v ∈ Mset c α ∧ s < v) t := by
    rw [Wset_eq] at htα; exact htα.2
  exact hacc_in t ht_acc ⟨α, htα⟩ htα

omit [WellFoundedLT ν] in
/-- **Lemma 3.6(a) (Freund & Rathjen 2021):** If `s ∈ E_β^D(t)` and `α ≤ β`, then `E_α^D(s) ⊆ E_α^D(t)`. -/
theorem lemma_3_6a_ED (c : NuCollapse ν D.toPredilator X) {α β : ν} (hαβ : α ≤ β) :
    ∀ t : X, ∀ s ∈ ED c β t, ED c α s ⊆ ED c α t := by
  intro t
  induction t using c.wf_subterm.induction with
  | h t ih =>
    intro s hs
    rw [ED_eq] at hs
    split_ifs at hs with hle
    · rw [Finset.mem_singleton.mp hs]
    · have hgt : α < c.piFst t := lt_of_le_of_lt hαβ (not_le.mp hle)
      rw [ED_of_gt c hgt]
      obtain ⟨r, hr, hsr⟩ := (mem_E_iff c β (c.piSnd t) s).mp hs
      intro u hu
      exact (mem_E_iff c α (c.piSnd t) u).mpr ⟨r, hr, ih r hr s hsr hu⟩

omit [WellFoundedLT ν] in
theorem lemma_3_6a_E (c : NuCollapse ν D.toPredilator X) {α β : ν} (hαβ : α ≤ β)
    {τ : D.obj X} {s : X} (hs : s ∈ E c β τ) : ED c α s ⊆ E c α τ := by
  obtain ⟨t, ht, hst⟩ := (mem_E_iff c β τ s).mp hs
  intro u hu
  exact (mem_E_iff c α τ u).mpr ⟨t, ht, lemma_3_6a_ED c hαβ t s hst hu⟩

omit [WellFoundedLT ν] in
/-- **Lemma 3.6(b) (Freund & Rathjen 2021):** If `π(t) = (α, τ)`, then every `r ∈ E_α(τ)` satisfies `r < t`. -/
theorem lemma_3_6b (c : NuCollapse ν D.toPredilator X) {α : ν} {τ : D.obj X} {t : X}
    (ht : c.pi t = toLex (α, τ)) : ∀ r ∈ E c α τ, r < t := by
  have haux : ∀ s : X, ∀ r ∈ ED c α s, c.piFst r = α → c.piSnd r ∈ c.GD α s := by
    intro s
    induction s using c.wf_subterm.induction with
    | h s ih =>
      intro r hr hr_fst
      have hs_ge : α ≤ c.piFst s := by
        by_contra hlt
        push Not at hlt
        rw [ED_of_le c hlt.le] at hr
        rw [← Finset.mem_singleton.mp hr] at hlt
        exact hlt.ne hr_fst
      rw [NuCollapseData.GD_eq, if_pos hs_ge]
      rw [ED_eq] at hr
      split_ifs at hr with hle
      · rw [Finset.mem_singleton.mp hr]
        exact Finset.mem_insert_self ..
      · obtain ⟨s', hs', hrs'⟩ := (mem_E_iff c α (c.piSnd s) r).mp hr
        exact Finset.mem_insert_of_mem (c.mem_G_iff.mpr ⟨s', hs', ih s' hs' r hrs' hr_fst⟩)
  intro r hr
  have hr_le : c.piFst r ≤ α := E_subset_Xle c α τ r hr
  rw [← c.pi.lt_iff_lt, c.pi_eq r, ht, Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  rcases lt_or_eq_of_le hr_le with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    obtain ⟨s, hs, hrs⟩ := (mem_E_iff c α τ r).mp hr
    have hmem : c.piSnd r ∈ c.G α τ :=
      c.mem_G_iff.mpr ⟨s, hs, haux s r hrs heq⟩
    exact ((c.range_pi α τ).mp ⟨t, ht⟩) (c.piSnd r) hmem

omit [WellFoundedLT ν] in
/-- **Lemma 3.6(c) (Freund & Rathjen 2021):** If `(α, τ) ∈ rng(π)` and `α ≤ β`, then `(β, τ) ∈ rng(π)`. -/
theorem lemma_3_6c (c : NuCollapse ν D.toPredilator X) {α β : ν} {τ : D.obj X}
    (hαβ : α ≤ β) (h : ∃ t : X, c.pi t = toLex (α, τ)) : ∃ t : X, c.pi t = toLex (β, τ) := by
  have hGD_mono : ∀ s : X, c.GD β s ⊆ c.GD α s := by
    intro s
    induction s using c.wf_subterm.induction with
    | h s ih =>
      intro σ hσ
      rw [NuCollapseData.GD_eq] at hσ ⊢
      split_ifs at hσ with hβ
      · rw [if_pos (le_trans hαβ hβ)]
        rcases Finset.mem_insert.mp hσ with rfl | hG
        · exact Finset.mem_insert_self ..
        · obtain ⟨s', hs', hσ'⟩ := c.mem_G_iff.mp hG
          exact Finset.mem_insert_of_mem (c.mem_G_iff.mpr ⟨s', hs', ih s' hs' hσ'⟩)
      · exact absurd hσ (Finset.notMem_empty _)
  rw [c.range_pi] at h ⊢
  intro σ hσ
  obtain ⟨s, hs, hσ'⟩ := c.mem_G_iff.mp hσ
  exact h σ (c.mem_G_iff.mpr ⟨s, hs, hGD_mono s hσ'⟩)

/-- Definition 3.7: `B` and `M` subsets of `D(X)`. -/
def Bset (c : NuCollapse ν D.toPredilator X) : Set (D.obj X) :=
  { τ : D.obj X | ∀ (α : ν) (t : X), c.pi t = toLex (α, τ) → t ∈ Wall c }

def Mobj (c : NuCollapse ν D.toPredilator X) : Set (D.obj X) :=
  { τ : D.obj X | ∀ γ : ν, ∀ r ∈ E c γ τ, r ∈ Wall c }

/-- **Lemma 3.8 (Freund & Rathjen 2021):** `M ⊆ D(X)` is well-founded.
(This is the unique place in Section 3 where `D.preserves_wf` is used!) -/
theorem lemma_3_8 (c : NuCollapse ν D.toPredilator X) :
    WellFounded (fun σ τ : Mobj c => σ < τ) := by
  have hwfD : WellFounded ((· < ·) : D.obj (Wall c) → D.obj (Wall c) → Prop) :=
    D.preserves_wf (cor_3_5 c)
  let ι : Wall c ↪o X := OrderEmbedding.subtype (Wall c)
  have hin : ∀ τ : Mobj c, ∃ τ₀ : D.obj (Wall c), D.map ι τ₀ = τ.1 := by
    intro ⟨τ, hτ⟩
    apply D.supp_cond ι τ
    intro s hs
    have hne : (D.supp τ).Nonempty := ⟨s, hs⟩
    let γ : ν := (D.supp τ).sup' hne c.piFst
    have hs_le : c.piFst s ≤ γ := Finset.le_sup' c.piFst hs
    have hs_in_E : s ∈ E c γ τ :=
      (mem_E_iff c γ τ s).mpr ⟨s, hs, by rw [ED_of_le c hs_le]; exact Finset.mem_singleton_self s⟩
    exact ⟨⟨s, hτ γ s hs_in_E⟩, rfl⟩
  let f : Mobj c → D.obj (Wall c) := fun τ => (hin τ).choose
  refine Subrelation.wf (r := InvImage (· < ·) f) ?_ (InvImage.wf f hwfD)
  intro σ τ hστ
  change f σ < f τ
  rw [← (D.map ι).lt_iff_lt, (hin σ).choose_spec, (hin τ).choose_spec]
  exact hστ

/-- **Proposition 3.9 (Freund & Rathjen 2021):** `M ⊆ B`. -/
theorem prop_3_9 (c : NuCollapse ν D.toPredilator X) :
    Mobj c ⊆ Bset c := by
  -- Main induction over the well-founded suborder Mobj c (Lemma 3.8):
  have hmain : ∀ τ : Mobj c, τ.1 ∈ Bset c := by
    intro τ
    induction τ using (lemma_3_8 c).induction with
    | h τ ih_main =>
      intro α t ht
      -- First, t ∈ Mset c α:
      have ht_fst : c.piFst t = α := by
        simpa [NuCollapseData.piFst] using congrArg (fun p => (ofLex p).1) ht
      have ht_snd : c.piSnd t = τ.1 := by
        simpa [NuCollapseData.piSnd] using congrArg (fun p => (ofLex p).2) ht
      have htM : t ∈ Mset c α := by
        refine ⟨ht_fst.le, fun γ hγα r hr => ?_⟩
        rw [ED_of_gt c (ht_fst.symm ▸ hγα), ht_snd] at hr
        exact (lemma_3_4_wall c γ).symm ▸ ⟨τ.2 γ r hr, E_subset_Xle c γ τ.1 r hr⟩
      -- Claim: for ANY β : ν, t' : X with π(t') = (β, τ.1), and s ∈ Mset c β with s < t', s ∈ Wset c β.
      have hclaim : ∀ s : X, ∀ (β : ν) (t' : X), c.pi t' = toLex (β, τ.1) →
          s ∈ Mset c β → s < t' → s ∈ Wset c β := by
        intro s
        induction s using c.wf_subterm.transGen.induction with
        | h s ih_side =>
          intro β t' ht' hsM hst'
          -- Case 1: c.piFst s < β
          rcases lt_or_eq_of_le hsM.1 with hlt_β | heq_β
          · have hsW : s ∈ Wset c (c.piFst s) := by
              have := hsM.2 (c.piFst s) hlt_β s (by rw [ED_of_le c le_rfl]; exact Finset.mem_singleton_self s)
              exact this
            have := lemma_3_4_pair c β (c.piFst s) hlt_β.le
            have : s ∈ Wset c β ∩ Xle c (c.piFst s) := this ▸ hsW
            exact this.1
          · -- Case 2: c.piFst s = β, so π(s) = (β, σ) with σ < τ.1
            let σ := c.piSnd s
            have hs_pi : c.pi s = toLex (β, σ) := by
              rw [← heq_β]; exact c.pi_eq s
            have hστ : σ < τ.1 := by
              have hpi_lt := c.pi.lt_iff_lt.mpr hst'
              rw [hs_pi, ht', Prod.Lex.lt_iff] at hpi_lt
              simp only [ofLex_toLex] at hpi_lt
              rcases hpi_lt with hlt | ⟨_, hσlt⟩
              · exact absurd hlt (lt_irrefl β)
              · exact hσlt
            -- Auxiliary induction on γ : ν to show σ ∈ Mobj c:
            have hσM : σ ∈ Mobj c := by
              intro γ
              induction γ using WellFoundedLT.induction with
              | ind γ ih_aux =>
                rcases lt_trichotomy γ β with hγβ | hγβ | hβγ
                · -- γ < β: E_γ(σ) = E_γ^D(s) ⊆ W_γ ⊆ W
                  intro r hr
                  have hr' : r ∈ ED c γ s := by
                    rw [ED_of_gt c (heq_β.symm ▸ hγβ)]; exact hr
                  exact ⟨γ, hsM.2 γ hγβ r hr'⟩
                · -- γ = β: E_β(σ) ⊆ M_β and E_β(σ) < s < t', so side IH applies!
                  subst hγβ
                  intro r hr
                  have hrM : r ∈ Mset c γ := by
                    refine ⟨E_subset_Xle c γ σ r hr, fun δ hδγ u hu => ?_⟩
                    have huE : u ∈ E c δ σ := lemma_3_6a_E c hδγ.le hr hu
                    exact (lemma_3_4_wall c δ).symm ▸ ⟨ih_aux δ hδγ u huE, E_subset_Xle c δ σ u huE⟩
                  have hrs : r < s := lemma_3_6b c hs_pi r hr
                  have htr : Relation.TransGen c.subterm r s := E_sub_transGen c γ r hr
                  exact ⟨γ, ih_side r htr γ t' ht' hrM (lt_trans hrs hst')⟩
                · -- γ > β: lift s, t' to s', t'' at level γ via Lemma 3.6(c), then side IH!
                  intro r hr
                  have hrM : r ∈ Mset c γ := by
                    refine ⟨E_subset_Xle c γ σ r hr, fun δ hδγ u hu => ?_⟩
                    have huE : u ∈ E c δ σ := lemma_3_6a_E c hδγ.le hr hu
                    exact (lemma_3_4_wall c δ).symm ▸ ⟨ih_aux δ hδγ u huE, E_subset_Xle c δ σ u huE⟩
                  obtain ⟨s', hs'⟩ := lemma_3_6c c hβγ.le ⟨s, hs_pi⟩
                  obtain ⟨t'', ht''⟩ := lemma_3_6c c hβγ.le ⟨t', ht'⟩
                  have hrs' : r < s' := lemma_3_6b c hs' r hr
                  have hs't'' : s' < t'' := by
                    rw [← c.pi.lt_iff_lt, hs', ht'', Prod.Lex.lt_iff]
                    simp only [ofLex_toLex]
                    exact Or.inr ⟨trivial, hστ⟩
                  have htr : Relation.TransGen c.subterm r s := E_sub_transGen c γ r hr
                  exact ⟨γ, ih_side r htr γ t'' ht'' hrM (lt_trans hrs' hs't'')⟩
            -- Now apply main IH to ⟨σ, hσM⟩ < τ!
            have hsWall : s ∈ Wall c := ih_main ⟨σ, hσM⟩ hστ β s hs_pi
            exact (lemma_3_4_wall c β).symm ▸ ⟨hsWall, hsM.1⟩
      exact ⟨α, mem_Wset_of_forall_lt c htM fun s hsM hst => hclaim s α t ht hsM hst⟩
  exact fun τ hτ => hmain ⟨τ, hτ⟩

/-- Definition 3.10: `V ⊆ W` inductively generated along `⊳`. -/
noncomputable def Vset (c : NuCollapse ν D.toPredilator X) : Set X :=
  WellFounded.fix c.wf_subterm fun t rec =>
    t ∈ Wall c ∧ ∀ s (hs : c.subterm s t), rec s hs

theorem mem_Vset_iff (c : NuCollapse ν D.toPredilator X) (t : X) :
    t ∈ Vset c ↔ t ∈ Wall c ∧ ∀ s, c.subterm s t → s ∈ Vset c := by
  change Vset c t ↔ _
  conv_lhs => unfold Vset
  rw [WellFounded.fix_eq]
  rfl

theorem Vset_subset_Wall (c : NuCollapse ν D.toPredilator X) : Vset c ⊆ Wall c :=
  fun t ht => ((mem_Vset_iff c t).mp ht).1

/-- **Corollary 3.11 (Freund & Rathjen 2021):** `t ∈ V ↔ supp_X(π₂(t)) ⊆ V`. -/
theorem cor_3_11 (c : NuCollapse ν D.toPredilator X) (t : X) :
    t ∈ Vset c ↔ ∀ s ∈ D.supp (c.piSnd t), s ∈ Vset c := by
  constructor
  · exact fun ht => ((mem_Vset_iff c t).mp ht).2
  · intro hsupp
    rw [mem_Vset_iff]
    refine ⟨?_, hsupp⟩
    -- Show ∀ s ∈ V, E_γ^D(s) ⊆ V by ⊳-induction.
    have hED_V : ∀ (γ : ν) (s : X), s ∈ Vset c → ∀ r ∈ ED c γ s, r ∈ Vset c := by
      intro γ s
      induction s using c.wf_subterm.induction with
      | h s ih =>
        intro hsV r hr
        rw [ED_eq] at hr
        split_ifs at hr with hle
        · rw [Finset.mem_singleton.mp hr]; exact hsV
        · obtain ⟨w, hw, hrw⟩ := (mem_E_iff c γ (c.piSnd s) r).mp hr
          exact ih w hw (((mem_Vset_iff c s).mp hsV).2 w hw) r hrw
    have hM : c.piSnd t ∈ Mobj c := by
      intro γ r hr
      obtain ⟨s, hs, hrs⟩ := (mem_E_iff c γ (c.piSnd t) r).mp hr
      exact Vset_subset_Wall c (hED_V γ s (hsupp s hs) r hrs)
    exact prop_3_9 c hM (c.piFst t) t (c.pi_eq t)

/-- **Theorem 3.12 (Freund & Rathjen 2021):** Every `ν`-fixed point `X` of a dilator `D`
(for a well-order `ν`) is unconditionally well-founded. -/
theorem thm_3_12 (c : NuCollapse ν D.toPredilator X) : WellFoundedLT X := by
  -- Construct a ν-collapse on Vset c, then invoke Corollary 2.2 + Corollary 3.5!
  let ι : Vset c ↪o X := OrderEmbedding.subtype (Vset c)
  have hex : ∀ t : Vset c, ∃ τ₀ : D.obj (Vset c), D.map ι τ₀ = c.piSnd t.1 := fun t =>
    D.supp_cond ι (c.piSnd t.1) fun s hs => ⟨⟨s, (cor_3_11 c t.1).mp t.2 s hs⟩, rfl⟩
  let piFun : Vset c → ν ×ₗ D.obj (Vset c) := fun t => toLex (c.piFst t.1, (hex t).choose)
  have hcomm : ∀ t : Vset c, prodLexEmb (idEmb ν) (D.map ι) (piFun t) = c.pi t.1 := fun t => by
    simp only [piFun, prodLexEmb_apply, ofLex_toLex, idEmb_apply, (hex t).choose_spec, c.pi_eq]
  let piEmb : Vset c ↪o (ν ×ₗ D.obj (Vset c)) :=
    ⟨⟨piFun, fun s t hst => Subtype.ext (c.pi.injective (by rw [← hcomm s, ← hcomm t, hst]))⟩,
     fun {s t} => by
       have := (prodLexEmb (idEmb ν) (D.map ι)).le_iff_le (a := piFun s) (b := piFun t)
       rw [hcomm s, hcomm t, c.pi.le_iff_le] at this
       exact this.symm⟩
  have hfst : ∀ t : Vset c, (ofLex (piEmb t)).1 = c.piFst t.1 := fun t => by
    change (ofLex (piFun t)).1 = c.piFst t.1
    have := congrArg (fun p => (ofLex p).1) (hcomm t)
    simpa [prodLexEmb_apply, idEmb_apply, NuCollapseData.piFst] using this
  have hsnd : ∀ t : Vset c, D.map ι (ofLex (piEmb t)).2 = c.piSnd t.1 := fun t => by
    change D.map ι (ofLex (piFun t)).2 = c.piSnd t.1
    have := congrArg (fun p => (ofLex p).2) (hcomm t)
    simpa [prodLexEmb_apply, NuCollapseData.piSnd] using this
  let cVData : NuCollapseData ν D.toPredilator (Vset c) :=
    { pi := piEmb
      wf_subterm := by
        refine Subrelation.wf (r := InvImage c.subterm Subtype.val) ?_
          (InvImage.wf Subtype.val c.wf_subterm)
        intro s t hs
        change c.subterm s.1 t.1
        unfold NuCollapseData.subterm
        rw [← hsnd t, D.supp_natural]
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩ }
  have hGD : ∀ (γ : ν) (t : Vset c), (cVData.GD γ t).image (D.map ι) = c.GD γ t.1 := by
    intro γ t
    induction t using cVData.wf_subterm.induction with
    | h t ih =>
      rw [NuCollapseData.GD_eq, NuCollapseData.GD_eq]
      change Finset.image (D.map ι) (if γ ≤ (ofLex (piEmb t)).1 then _ else ∅) = _
      rw [hfst t]
      split_ifs with hγ
      · rw [Finset.image_insert]
        have hsnd_t : D.map ι (cVData.piSnd t) = c.piSnd t.1 := hsnd t
        rw [hsnd_t]
        congr 1
        ext σ
        simp only [Finset.mem_image, NuCollapseData.mem_G_iff]
        constructor
        · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
          refine ⟨s.1, ?_, ?_⟩
          · rw [← hsnd_t, D.supp_natural]; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
          · rw [← ih s hs]; exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
        · rintro ⟨s, hs, hσ⟩
          rw [← hsnd_t, D.supp_natural] at hs
          obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
          change σ ∈ c.GD γ s'.1 at hσ
          rw [← ih s' hs'] at hσ
          obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
          exact ⟨σ₀, ⟨s', hs', hσ₀⟩, rfl⟩
      · simp
  have hG : ∀ (γ : ν) (τ : D.obj (Vset c)),
      (cVData.G γ τ).image (D.map ι) = c.G γ (D.map ι τ) := by
    intro γ τ
    ext σ
    simp only [Finset.mem_image, NuCollapseData.mem_G_iff, D.supp_natural]
    constructor
    · rintro ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
      refine ⟨s.1, ⟨s, hs, rfl⟩, ?_⟩
      rw [← hGD γ s]
      exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hσ⟩
      change σ ∈ c.GD γ s.1 at hσ
      rw [← hGD γ s] at hσ
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
      exact ⟨σ₀, ⟨s, hs, hσ₀⟩, rfl⟩
  let cV : NuCollapse ν D.toPredilator (Vset c) :=
    { toNuCollapseData := cVData
      range_pi := fun α τ => by
        constructor
        · rintro ⟨t, ht⟩ σ₀ hσ₀
          rw [← (D.map ι).lt_iff_lt]
          have hpi_eq : c.pi t.1 = toLex (α, D.map ι τ) := by
            rw [← hcomm t]
            change prodLexEmb (idEmb ν) (D.map ι) (piEmb t) = _
            rw [ht, prodLexEmb_apply, ofLex_toLex, idEmb_apply]
          apply ((c.range_pi α (D.map ι τ)).mp ⟨t.1, hpi_eq⟩)
          rw [← hG α τ]
          exact Finset.mem_image.mpr ⟨σ₀, hσ₀, rfl⟩
        · intro hlt
          have hrangeX : ∃ t : X, c.pi t = toLex (α, D.map ι τ) := by
            rw [c.range_pi]
            intro σ hσ
            rw [← hG α τ] at hσ
            obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
            exact (D.map ι).lt_iff_lt.mpr (hlt σ₀ hσ₀)
          obtain ⟨t, ht⟩ := hrangeX
          have ht_snd : c.piSnd t = D.map ι τ := by
            simpa [NuCollapseData.piSnd] using congrArg (fun p => (ofLex p).2) ht
          have htV : t ∈ Vset c := by
            rw [cor_3_11]
            intro s hs
            rw [ht_snd, D.supp_natural] at hs
            obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs
            exact s'.2
          refine ⟨⟨t, htV⟩, ?_⟩
          apply (prodLexEmb (idEmb ν) (D.map ι)).injective
          change prodLexEmb (idEmb ν) (D.map ι) (piEmb ⟨t, htV⟩) = _
          rw [show prodLexEmb (idEmb ν) (D.map ι) (piEmb ⟨t, htV⟩) = c.pi t from hcomm ⟨t, htV⟩,
              ht, prodLexEmb_apply, ofLex_toLex, idEmb_apply] }
  -- By Corollary 2.2, X ≃o Vset c, and Vset c ⊆ Wall c is well-founded (Corollary 3.5)!
  let e : X ≃o Vset c := cor_2_2 c cV
  let emb : X → Wall c := fun t => ⟨(e t).1, Vset_subset_Wall c (e t).2⟩
  refine ⟨Subrelation.wf (r := InvImage (· < ·) emb) ?_ (InvImage.wf emb (cor_3_5 c))⟩
  intro s t hst
  exact e.lt_iff_lt.mpr hst

/-- Unconditional well-foundedness of the explicit term system `Ψ_ν(D)` for every well-order `ν`
and every dilator `D`. -/
theorem psi_wellFounded (ν : Type) [LinearOrder ν] [WellFoundedLT ν] (D : Dilator) :
    WellFoundedLT (Psi ν D.toPredilator) :=
  thm_3_12 (thm_2_9 ν D.toPredilator)

end WellFoundedness

/-! ## Section 4: Booting Up, Cantor Normal Form Dilator `ω(·)`, and Theorem 4.2 / Prop. 4.3

Formalizes Section 4 & Example 1.5 of Freund & Rathjen (2021):
1. `prop_4_1`: Extracting a `1`-fixed point `X ⊆ Z` from a surjective, well-founded
   Bachmann–Howard fixed point `Z` of a predilator `D` (Proposition 4.1).
2. `CNF` & `omegaDilator`: The Cantor normal form dilator `ω(·)` (Example 1.5), with an
   unconditional proof of `preserves_wf`.
3. `compPredilator` & `compDilator`: Composition `E ∘ D` of predilators and dilators.
4. `thm_4_2`: Every `1`-fixed point of `ω ∘ D` is a Bachmann–Howard fixed point of `D` (Theorem 4.2).
5. `prop_4_3`: For any linear order `Y`, `ω(Y)` is a `1`-fixed point of `X ↦ 1 + Y × X` (Prop. 4.3).
6. Concrete unconditional well-foundedness corollaries for `Ψ_1(ω)` (`ε₀`) and
   `Ψ_{ω+1}(ω)` (Buchholz's `OT`, `1^∞ = ψ(Ω_ω)`).
-/

section Section4

/-! ### 4.1 Proposition 4.1: From a Bachmann–Howard fixed point to a `1`-fixed point -/

/-- Every Bachmann–Howard collapse `ϑ : D(Z) → Z` is injective. -/
theorem BHCollapse.theta_injective {D : Predilator} {Z : Type} [LinearOrder Z]
    (bh : BHCollapse D Z) : Function.Injective bh.theta := by
  intro σ τ h
  by_contra hne
  have hlt_imp : ∀ a b : D.obj Z, a < b → bh.theta a ≠ bh.theta b := by
    intro a b hab heq
    by_cases hsupp : ∀ r ∈ D.supp a, r < bh.theta b
    · exact (ne_of_lt (bh.mono a b hab hsupp)) heq
    · push Not at hsupp
      obtain ⟨r, hr, hge⟩ := hsupp
      have hlt := bh.supp_lt a r hr
      rw [heq] at hlt
      exact not_lt_of_ge hge hlt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_imp σ τ hlt h
  · exact hlt_imp τ σ hgt h.symm

/-- **Proposition 4.1 (Freund & Rathjen 2021):**
Assume `Z` is a Bachmann–Howard fixed point of a predilator `D` whose collapse `ϑ : D(Z) → Z`
is surjective and whose subterm relation `s ⊳ ϑ(τ) ↔ s ∈ supp_Z(τ)` is well-founded
(as holds for the minimal Bachmann–Howard fixed point `ϑ(D)`). Then some suborder `X ⊆ Z`
is a `1`-fixed point of `D`. -/
theorem prop_4_1 {D : Predilator} {Z : Type} [LinearOrder Z]
    (bh : BHCollapse D Z)
    (hsurj : Function.Surjective bh.theta)
    (hwf : WellFounded (fun s t : Z => ∃ τ, bh.theta τ = t ∧ s ∈ D.supp τ)) :
    ∃ (X : Set Z), Nonempty (NuCollapse (Fin 1) D X) := by
  classical
  -- Unique inverse `inv : Z → D.obj Z` of `bh.theta`
  let inv : Z → D.obj Z := fun z => Classical.choose (hsurj z)
  have htheta_inv : ∀ z : Z, bh.theta (inv z) = z := fun z => Classical.choose_spec (hsurj z)
  have hinv_theta : ∀ τ : D.obj Z, inv (bh.theta τ) = τ :=
    fun τ => bh.theta_injective (htheta_inv (bh.theta τ))
  let sub : Z → Z → Prop := fun s t => s ∈ D.supp (inv t)
  have hwf_sub : WellFounded sub := by
    refine Subrelation.wf (r := fun s t : Z => ∃ τ, bh.theta τ = t ∧ s ∈ D.supp τ) ?_ hwf
    intro s t hst
    exact ⟨inv t, htheta_inv t, hst⟩
  -- Recursive `GD_bh : Z → Finset (D.obj Z)` and `G_bh : D.obj Z → Finset (D.obj Z)`
  let GD_bh : Z → Finset (D.obj Z) :=
    hwf_sub.fix fun t rec =>
      insert (inv t) ((D.supp (inv t)).attach.biUnion fun s => rec s.1 s.2)
  have hGD_eq : ∀ t : Z,
      GD_bh t = insert (inv t) ((D.supp (inv t)).biUnion GD_bh) := by
    intro t
    change hwf_sub.fix _ t = _
    rw [WellFounded.fix_eq]
    congr 1
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hρ⟩; exact ⟨a, ha, hρ⟩
    · rintro ⟨a, ha, hρ⟩; exact ⟨a, ha, hρ⟩
  let G_bh : D.obj Z → Finset (D.obj Z) := fun τ => (D.supp τ).biUnion GD_bh
  -- Key implication: `GD_bh s ⊆_{D(Z)} τ → s < ϑ(τ)`
  have himp : ∀ s : Z, ∀ τ : D.obj Z, (∀ ρ ∈ GD_bh s, ρ < τ) → s < bh.theta τ := by
    intro s
    induction s using hwf_sub.induction with
    | h s ih =>
      intro τ hlt
      have hinv_lt : inv s < τ := hlt (inv s) (by rw [hGD_eq]; exact Finset.mem_insert_self ..)
      have hsupp_lt : ∀ r ∈ D.supp (inv s), r < bh.theta τ := by
        intro r hr
        apply ih r hr τ
        intro ρ hρ
        apply hlt ρ
        rw [hGD_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, hρ⟩)
      simpa [htheta_inv s] using bh.mono (inv s) τ hinv_lt hsupp_lt
  -- Suborder `Y` and its `sub`-downward closure `X`
  let Y : Set Z := { s : Z | ∀ ρ ∈ G_bh (inv s), ρ < inv s }
  let X : Set Z := { t : Z | ∀ u, Relation.ReflTransGen sub u t → u ∈ Y }
  have hX_iff : ∀ t : Z, t ∈ X ↔ t ∈ Y ∧ ∀ s ∈ D.supp (inv t), s ∈ X := by
    intro t
    constructor
    · intro ht
      refine ⟨ht t Relation.ReflTransGen.refl, fun s hs u hus => ?_⟩
      exact ht u (Relation.ReflTransGen.tail hus hs)
    · rintro ⟨htY, hsub⟩ u hut
      cases hut with
      | refl => exact htY
      | tail h1 h2 => exact hsub _ h2 u h1
  -- Inclusion `ι : X ↪o Z`
  let ι : X ↪o Z := subtypeEmb X
  -- For `t : X`, `inv t.1` lies in the range of `D.map ι`
  have hpre : ∀ t : X, ∃ σ : D.obj X, D.map ι σ = inv t.1 := by
    intro t
    apply D.supp_cond ι (inv t.1)
    intro s hs
    have hsX : s ∈ X := ((hX_iff t.1).mp t.2).2 s hs
    exact ⟨⟨s, hsX⟩, rfl⟩
  let piSndFun : X → D.obj X := fun t => Classical.choose (hpre t)
  have hpiSnd_spec : ∀ t : X, D.map ι (piSndFun t) = inv t.1 :=
    fun t => Classical.choose_spec (hpre t)
  -- `piSndFun` is strictly monotone (hence order embedding into `Fin 1 ×ₗ D.obj X`)
  have hpiSnd_reflect : ∀ s t : X, piSndFun s < piSndFun t → s < t := by
    intro s t hst
    have hinv_lt : inv s.1 < inv t.1 := by
      rw [← hpiSnd_spec s, ← hpiSnd_spec t]
      exact (D.map ι).lt_iff_lt.mpr hst
    have hsY : s.1 ∈ Y := ((hX_iff s.1).mp s.2).1
    have hGD_lt : ∀ ρ ∈ GD_bh s.1, ρ < inv t.1 := by
      intro ρ hρ
      rw [hGD_eq] at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hG
      · exact hinv_lt
      · exact lt_trans (hsY ρ hG) hinv_lt
    have hlt := himp s.1 (inv t.1) hGD_lt
    simpa [htheta_inv t.1] using hlt
  have hpiSnd_inj : Function.Injective piSndFun := by
    intro s t hst
    have hinv_eq : inv s.1 = inv t.1 := by rw [← hpiSnd_spec s, ← hpiSnd_spec t, hst]
    apply Subtype.ext
    rw [← htheta_inv s.1, ← htheta_inv t.1, hinv_eq]
  have hpiSnd_strict : StrictMono piSndFun := by
    intro s t hst
    rcases lt_trichotomy (piSndFun s) (piSndFun t) with h | h | h
    · exact h
    · exact absurd (hpiSnd_inj h) (ne_of_lt hst)
    · exact absurd (lt_trans hst (hpiSnd_reflect t s h)) (lt_irrefl s)
  let piEmb : X ↪o (Fin 1 ×ₗ D.obj X) :=
    OrderEmbedding.ofStrictMono (fun t => toLex ((0 : Fin 1), piSndFun t)) fun s t hst => by
      rw [Prod.Lex.lt_iff]
      simp only [ofLex_toLex]
      exact Or.inr ⟨trivial, hpiSnd_strict hst⟩
  -- Build `NuCollapse (Fin 1) D X`
  have hsub_iff : ∀ s t : X, s ∈ D.supp (ofLex (piEmb t)).2 ↔ sub s.1 t.1 := by
    intro s t
    change s ∈ D.supp (piSndFun t) ↔ s.1 ∈ D.supp (inv t.1)
    rw [← hpiSnd_spec t, D.supp_natural, Finset.mem_image]
    constructor
    · intro hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s', hs', heq⟩
      have : s' = s := Subtype.ext heq
      exact this ▸ hs'
  have hwf_X : WellFounded (fun s t : X => s ∈ D.supp (ofLex (piEmb t)).2) := by
    refine Subrelation.wf (r := InvImage sub Subtype.val) ?_ (InvImage.wf Subtype.val hwf_sub)
    intro s t hst
    exact (hsub_iff s t).mp hst
  let data : NuCollapseData (Fin 1) D X := { pi := piEmb, wf_subterm := hwf_X }
  -- Relate `data.GD 0 t` to `GD_bh t.1` via `D.map ι`
  have hGD_map : ∀ t : X, (data.GD 0 t).image (D.map ι) = GD_bh t.1 := by
    intro t
    induction t using data.wf_subterm.induction with
    | h t ih =>
      rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (data.piFst t)).le, hGD_eq,
        Finset.image_insert]
      have hfst : data.piSnd t = piSndFun t := rfl
      rw [hfst, hpiSnd_spec t]
      congr 1
      ext ρ
      simp only [Finset.mem_image, NuCollapseData.mem_G_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨σ, ⟨s, hs, hσ⟩, rfl⟩
        have hs' : s.1 ∈ D.supp (inv t.1) := (hsub_iff s t).mp hs
        exact ⟨s.1, hs', by rw [← ih s hs]; exact Finset.mem_image_of_mem _ hσ⟩
      · rintro ⟨r, hr, hρ⟩
        have hrX : r ∈ X := ((hX_iff t.1).mp t.2).2 r hr
        have hr_sub : (⟨r, hrX⟩ : X) ∈ D.supp (data.piSnd t) := (hsub_iff ⟨r, hrX⟩ t).mpr hr
        rw [← ih ⟨r, hrX⟩ hr_sub] at hρ
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
        exact ⟨σ, ⟨⟨r, hrX⟩, hr_sub, hσ⟩, rfl⟩
  have hG_map : ∀ τ : D.obj X, (data.G 0 τ).image (D.map ι) = G_bh (D.map ι τ) := by
    intro τ
    ext ρ
    simp only [G_bh, Finset.mem_image, NuCollapseData.mem_G_iff, Finset.mem_biUnion, D.supp_natural]
    constructor
    · rintro ⟨σ, ⟨s, hs, hσ⟩, rfl⟩
      refine ⟨s.1, ⟨s, hs, rfl⟩, ?_⟩
      rw [← hGD_map s]
      exact Finset.mem_image_of_mem _ hσ
    · rintro ⟨r, ⟨s, hs, rfl⟩, hρ⟩
      change ρ ∈ GD_bh s.1 at hρ
      rw [← hGD_map s] at hρ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
      exact ⟨σ, ⟨s, hs, hσ⟩, rfl⟩
  refine ⟨X, ⟨{ toNuCollapseData := data, range_pi := fun γ τ => ?_ }⟩⟩
  have hγ : γ = 0 := Subsingleton.elim γ 0
  subst hγ
  constructor
  · rintro ⟨t, ht⟩ ρ hρ
    have hτ : piSndFun t = τ := by
      have := congrArg (fun p => (ofLex p).2) ht
      simpa [data, piEmb] using this
    have htY : t.1 ∈ Y := ((hX_iff t.1).mp t.2).1
    have hρ' : D.map ι ρ ∈ G_bh (inv t.1) := by
      rw [← hpiSnd_spec t, hτ, ← hG_map τ]
      exact Finset.mem_image_of_mem _ hρ
    have hlt := htY (D.map ι ρ) hρ'
    rw [← hpiSnd_spec t, hτ] at hlt
    exact (D.map ι).lt_iff_lt.mp hlt
  · intro hlt
    let z : Z := bh.theta (D.map ι τ)
    have hinv_z : inv z = D.map ι τ := hinv_theta (D.map ι τ)
    have hzY : z ∈ Y := by
      intro ρ' hρ'
      rw [hinv_z, ← hG_map τ] at hρ'
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hρ'
      rw [hinv_z]
      exact (D.map ι).lt_iff_lt.mpr (hlt ρ hρ)
    have hzX : z ∈ X := by
      rw [hX_iff]
      refine ⟨hzY, fun r hr => ?_⟩
      rw [hinv_z, D.supp_natural] at hr
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
      exact s.2
    refine ⟨⟨z, hzX⟩, ?_⟩
    have hpi_eq : piSndFun ⟨z, hzX⟩ = τ :=
      (D.map ι).injective (by rw [hpiSnd_spec ⟨z, hzX⟩, hinv_z])
    change toLex ((0 : Fin 1), piSndFun ⟨z, hzX⟩) = toLex (0, τ)
    rw [hpi_eq]

/-! ### 4.2 Example 1.5: The Cantor Normal Form Dilator `ω(·)` -/

/-- `CNF X` is the linear order of finite nonincreasing sequences in `X` (representing Cantor normal
forms `ω^{x₀} + ... + ω^{x_{n-1}}` with `x₀ ≥ ... ≥ x_{n-1}`), ordered lexicographically. -/
def CNF (X : Type) [LinearOrder X] : Type :=
  { l : List X // l.Pairwise (· ≥ ·) }

section CNFOrder
variable {X : Type} [LinearOrder X]

theorem listLex_irrefl : ∀ l : List X, ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: _, .rel h => lt_irrefl _ h
  | _ :: xs, .cons h => listLex_irrefl xs h

theorem listLex_trans : ∀ {a b c : List X},
    List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel hab, .rel hbc => .rel (lt_trans hab hbc)
  | _, _, _, .rel hab, .cons _ => .rel hab
  | _, _, _, .cons _, .rel hbc => .rel hbc
  | _, _, _, .cons hab, .cons hbc => .cons (listLex_trans hab hbc)

theorem listLex_trichotomous : ∀ a b : List X,
    List.Lex (· < ·) a b ∨ a = b ∨ List.Lex (· < ·) b a
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl .nil
  | _ :: _, [] => Or.inr (Or.inr .nil)
  | x :: xs, y :: ys => by
    rcases lt_trichotomy x y with h | rfl | h
    · exact Or.inl (.rel h)
    · rcases listLex_trichotomous xs ys with h | rfl | h
      · exact Or.inl (.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h))
    · exact Or.inr (Or.inr (.rel h))

noncomputable instance instLinearOrderCNF : LinearOrder (CNF X) := by
  classical
  exact
    { le := fun a b => List.Lex (· < ·) a.1 b.1 ∨ a = b
      lt := fun a b => List.Lex (· < ·) a.1 b.1
      le_refl := fun _ => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact Or.inl (listLex_trans hab hbc)
          · exact Or.inl hab
        · exact hbc
      le_antisymm := fun a b hab hba => by
        rcases hab with hab | rfl
        · rcases hba with hba | rfl
          · exact absurd (listLex_trans hab hba) (listLex_irrefl a.1)
          · rfl
        · rfl
      le_total := fun a b => by
        rcases listLex_trichotomous a.1 b.1 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Subtype.ext h))
        · exact Or.inr (Or.inl h)
      toDecidableLE := Classical.decRel _
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro hab
          refine ⟨Or.inl hab, ?_⟩
          rintro (hba | rfl)
          · exact listLex_irrefl a.1 (listLex_trans hab hba)
          · exact listLex_irrefl b.1 hab
        · rintro ⟨hab | rfl, hnot⟩
          · exact hab
          · exact absurd (Or.inr rfl) hnot }

theorem cnf_lt_iff (a b : CNF X) : a < b ↔ List.Lex (· < ·) a.1 b.1 := Iff.rfl

theorem listLex_map {Y : Type} [LinearOrder Y] (f : X ↪o Y) :
    ∀ {a b : List X}, List.Lex (· < ·) a b → List.Lex (· < ·) (a.map f) (b.map f)
  | _, _, .nil => .nil
  | _, _, .rel h => .rel (f.lt_iff_lt.mpr h)
  | _, _, .cons h => .cons (listLex_map f h)

theorem cnf_wf (hwf : WellFounded ((· < ·) : X → X → Prop)) :
    WellFounded ((· < ·) : CNF X → CNF X → Prop) := by
  have hnil : Acc ((· < ·) : CNF X → CNF X → Prop) ⟨[], List.Pairwise.nil⟩ :=
    Acc.intro _ fun m hm => by cases m with | mk ml _ => cases hm
  have hmain : ∀ a : X, ∀ l : CNF X, (∀ z ∈ l.1, z ≤ a) →
      Acc ((· < ·) : CNF X → CNF X → Prop) l := by
    intro a
    induction a using hwf.induction with
    | h a iha =>
      -- Step 1: Any `m` with `a :: m.1` nonincreasing and `Acc m` yields `Acc (a :: m.1)`
      have hcons : ∀ m : CNF X, Acc ((· < ·) : CNF X → CNF X → Prop) m →
          (∀ z ∈ m.1, z ≤ a) →
          ∀ (hl : (a :: m.1).Pairwise (· ≥ ·)),
            Acc ((· < ·) : CNF X → CNF X → Prop) ⟨a :: m.1, hl⟩ := by
        intro m hm
        induction hm with
        | intro m _ ihm =>
          intro hma hl
          refine Acc.intro (⟨a :: m.1, hl⟩ : CNF X) fun k hk => ?_
          rcases k with ⟨kl, hkl⟩
          cases kl with
          | nil => exact hnil
          | cons b bs =>
            cases hk with
            | rel hba =>
              apply iha b hba ⟨b :: bs, hkl⟩
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_refl z
              · exact (List.pairwise_cons.mp hkl).1 z hz'
            | cons hlt =>
              have hbs_pw : bs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hkl).2
              have hbs_le : ∀ z ∈ bs, z ≤ a := fun z hz => (List.pairwise_cons.mp hkl).1 z hz
              exact ihm ⟨bs, hbs_pw⟩ hlt hbs_le hkl
      -- Step 2: By induction on `l.1.length`, every `l` bounded by `a` is `Acc`
      have hlen : ∀ n : ℕ, ∀ l : CNF X, l.1.length = n → (∀ z ∈ l.1, z ≤ a) →
          Acc ((· < ·) : CNF X → CNF X → Prop) l := by
        intro n
        induction n with
        | zero =>
          intro l hlen _
          have : l.1 = [] := List.eq_nil_of_length_eq_zero hlen
          rcases l with ⟨ll, hll⟩
          subst this
          exact hnil
        | succ n ihn =>
          intro l hlen hla
          rcases l with ⟨ll, hll⟩
          cases ll with
          | nil => simp at hlen
          | cons b bs =>
            have hba : b ≤ a := hla b (List.mem_cons_self ..)
            rcases lt_or_eq_of_le hba with hlt | rfl
            · apply iha b hlt ⟨b :: bs, hll⟩
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_refl z
              · exact (List.pairwise_cons.mp hll).1 z hz'
            · have hbs_pw : bs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hll).2
              have hbs_le : ∀ z ∈ bs, z ≤ b := fun z hz => (List.pairwise_cons.mp hll).1 z hz
              have hbs_len : bs.length = n := by simpa using hlen
              exact hcons ⟨bs, hbs_pw⟩ (ihn ⟨bs, hbs_pw⟩ hbs_len hbs_le) hbs_le hll
      intro l hla
      exact hlen l.1.length l rfl hla
  refine ⟨fun l => ?_⟩
  rcases l with ⟨ll, hll⟩
  cases ll with
  | nil => exact hnil
  | cons a as =>
    apply hmain a ⟨a :: as, hll⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_refl z
    · exact (List.pairwise_cons.mp hll).1 z hz'

end CNFOrder

/-- **Example 1.5 (Freund & Rathjen 2021):** The Cantor normal form dilator `ω(·)`. -/
noncomputable def omegaDilator : Dilator where
  obj X _ := CNF X
  lin X _ := instLinearOrderCNF
  map {X Y} _ _ f :=
    OrderEmbedding.ofStrictMono
      (fun l => ⟨l.1.map f, l.2.map f (fun _ _ h => f.monotone h)⟩)
      (fun _ _ h => listLex_map f h)
  map_id {X} _ l := by
    apply Subtype.ext
    simp [idEmb]
  map_comp {X Y Z} _ _ _ g f l := by
    apply Subtype.ext
    simp [compEmb, List.map_map]
  supp {X} _ l := by classical exact l.1.toFinset
  supp_natural {X Y} _ _ f l := by
    ext y
    change y ∈ (l.1.map f).toFinset ↔ y ∈ l.1.toFinset.image f
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  supp_cond {X Y} _ _ f l hsub := by
    let g : ∀ y ∈ l.1, X := fun y hy =>
      Classical.choose (hsub y (List.mem_toFinset.mpr hy))
    have hg : ∀ y (hy : y ∈ l.1), f (g y hy) = y := fun y hy =>
      Classical.choose_spec (hsub y (List.mem_toFinset.mpr hy))
    let l' : List X := l.1.attach.map fun y => g y.1 y.2
    have hmap : l'.map f = l.1 := by
      simp only [l', List.map_map]
      have : (f ∘ fun y : { x // x ∈ l.1 } => g y.1 y.2) = Subtype.val := by
        funext y; exact hg y.1 y.2
      rw [this]
      simp
    have hpw : l'.Pairwise (· ≥ ·) := by
      have hpw_map : (l'.map f).Pairwise (· ≥ ·) := hmap.symm ▸ l.2
      rw [List.pairwise_map] at hpw_map
      exact hpw_map.imp fun h => f.le_iff_le.mp h
    exact ⟨⟨l', hpw⟩, Subtype.ext hmap⟩
  preserves_wf := cnf_wf

/-! ### 4.3 Composition of Predilators and Dilators -/

/-- Composition `E ∘ D` of two predilators (Freund & Rathjen 2021, §4). -/
noncomputable def compPredilator (E D : Predilator) : Predilator where
  obj X _ := E.obj (D.obj X)
  lin X _ := E.lin (D.obj X)
  map {X Y} _ _ f := E.map (D.map f)
  map_id {X} _ x := by
    have hD : D.map (idEmb X) = idEmb (D.obj X) := DFunLike.ext _ _ (D.map_id)
    rw [hD, E.map_id]
  map_comp {X Y Z} _ _ _ g f x := by
    have hD : D.map (compEmb g f) = compEmb (D.map g) (D.map f) :=
      DFunLike.ext _ _ (D.map_comp g f)
    rw [hD, E.map_comp]
  supp {X} _ σ := by classical exact (E.supp σ).biUnion D.supp
  supp_natural {X Y} _ _ f σ := by
    classical
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, E.supp_natural]
    constructor
    · rintro ⟨ρ', ⟨ρ, hρ, rfl⟩, hy⟩
      rw [D.supp_natural] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, ⟨ρ, hρ, hx⟩, rfl⟩
    · rintro ⟨x, ⟨ρ, hρ, hx⟩, rfl⟩
      refine ⟨D.map f ρ, ⟨ρ, hρ, rfl⟩, ?_⟩
      rw [D.supp_natural]
      exact Finset.mem_image_of_mem _ hx
  supp_cond {X Y} _ _ f σ hsub := by
    classical
    have hE : ∀ ρ ∈ E.supp σ, ρ ∈ Set.range (D.map f) := by
      intro ρ hρ
      apply D.supp_cond f ρ
      intro y hy
      exact hsub y (Finset.mem_biUnion.mpr ⟨ρ, hρ, hy⟩)
    exact E.supp_cond (D.map f) σ hE

/-- Composition `E ∘ D` of two dilators is a dilator. -/
noncomputable def compDilator (E D : Dilator) : Dilator where
  toPredilator := compPredilator E.toPredilator D.toPredilator
  preserves_wf h := E.preserves_wf (D.preserves_wf h)

/-! ### 4.4 Theorem 4.2: Any `1`-fixed point of `ω ∘ D` is a Bachmann–Howard fixed point of `D` -/

section Thm42

theorem mem_takeWhile_true {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.takeWhile_cons] at h
    cases hpa : p a with
    | false => simp [hpa] at h
    | true =>
      simp only [hpa, ite_true, List.mem_cons] at h
      rcases h with rfl | h'
      · exact hpa
      · exact mem_takeWhile_true h'

/-- Helper: `l + ω^σ` in `CNF Y`, defined as `l.takeWhile (· ≥ σ) ++ [σ]`. -/
noncomputable def cnfAddSingle {Y : Type} [LinearOrder Y] (l : CNF Y) (σ : Y) : CNF Y := by
  refine ⟨l.1.takeWhile (fun x => decide (σ ≤ x)) ++ [σ], ?_⟩
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · exact l.2.sublist (List.takeWhile_prefix _).sublist
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact of_decide_eq_true (mem_takeWhile_true (p := fun z => decide (σ ≤ z)) hx)

theorem cnf_lt_addSingle {Y : Type} [LinearOrder Y] (l : CNF Y) (σ : Y) :
    l < cnfAddSingle l σ := by
  rw [cnf_lt_iff]
  simp only [cnfAddSingle]
  have hsplit : ∀ (p r : List Y),
      (∀ x ∈ p, σ ≤ x) → (∀ x xs, r = x :: xs → x < σ) →
      List.Lex (· < ·) (p ++ r) (p ++ [σ]) := by
    intro p r hp hr
    induction p with
    | nil =>
      cases r with
      | nil => exact .nil
      | cons x xs => exact .rel (hr x xs rfl)
    | cons a as ih =>
      exact .cons (ih fun x hx => hp x (List.mem_cons_of_mem a hx))
  have hdecomp := List.takeWhile_append_dropWhile (p := fun x => decide (σ ≤ x)) (l := l.1)
  conv_lhs => rw [← hdecomp]
  apply hsplit
  · intro x hx
    exact of_decide_eq_true (mem_takeWhile_true (p := fun z => decide (σ ≤ z)) hx)
  · intro x xs hdrop
    have hfalse : decide (σ ≤ x) = false := by
      by_contra htrue
      have hdec : decide (σ ≤ x) = true := Bool.eq_true_of_not_eq_false htrue
      have hne : l.1.dropWhile (fun x => decide (σ ≤ x)) ≠ [] := by rw [hdrop]; simp
      have hhead := List.head_dropWhile_not (p := fun x => decide (σ ≤ x)) (l := l.1) hne
      simp [hdrop, hdec] at hhead
    exact lt_of_not_ge (of_decide_eq_false hfalse)

theorem cnfAddSingle_mono {Y : Type} [LinearOrder Y] {l₁ l₂ : CNF Y} {σ τ : Y}
    (hστ : σ < τ) (hlt : l₁ < cnfAddSingle l₂ τ) :
    cnfAddSingle l₁ σ < cnfAddSingle l₂ τ := by
  rw [cnf_lt_iff] at hlt ⊢
  simp only [cnfAddSingle] at hlt ⊢
  have hmain : ∀ (p₁ p₂ r₁ : List Y),
      (∀ y ∈ p₂, τ ≤ y) →
      List.Lex (· < ·) (p₁ ++ r₁) (p₂ ++ [τ]) →
      List.Lex (· < ·) (p₁ ++ [σ]) (p₂ ++ [τ]) := by
    intro p₁
    induction p₁ with
    | nil =>
      intro p₂ r₁ hp₂ _
      cases p₂ with
      | nil => exact .rel hστ
      | cons y ys => exact .rel (lt_of_lt_of_le hστ (hp₂ y (List.mem_cons_self ..)))
    | cons x xs ih =>
      intro p₂ r₁ hp₂ hlex
      cases p₂ with
      | nil =>
        cases hlex with
        | rel hxt => exact .rel hxt
        | cons htail =>
          exact absurd htail ((fun (u : List Y) (h : List.Lex (· < ·) u []) => by cases h) _)
      | cons y ys =>
        cases hlex with
        | rel hxy => exact .rel hxy
        | cons htail =>
          exact .cons (ih ys r₁ (fun z hz => hp₂ z (List.mem_cons_of_mem _ hz)) htail)
  have hdecomp := List.takeWhile_append_dropWhile (p := fun x => decide (σ ≤ x)) (l := l₁.1)
  apply hmain _ _ (l₁.1.dropWhile (fun x => decide (σ ≤ x)))
  · intro y hy
    exact of_decide_eq_true (mem_takeWhile_true (p := fun z => decide (τ ≤ z)) hy)
  · rw [hdecomp]
    exact hlt

/-- **Theorem 4.2 (Freund & Rathjen 2021):**
Every `1`-fixed point `X` of `ω ∘ D` is a Bachmann–Howard fixed point of `D`. -/
noncomputable def thm_4_2 {D : Predilator} {X : Type} [LinearOrder X]
    (c : NuCollapse (Fin 1) (compPredilator omegaDilator.toPredilator D) X) :
    BHCollapse D X := by
  classical
  let E := compPredilator omegaDilator.toPredilator D
  let nilCNF : CNF (D.obj X) := ⟨[], List.Pairwise.nil⟩
  let singleCNF : D.obj X → CNF (D.obj X) := fun σ => ⟨[σ], List.pairwise_singleton _ _⟩
  -- For `1`-collapse, `G_0(ρ) ⊆ GD_0(s)` whenever `ρ ∈ GD_0(s)`
  have hG_sub_GD : ∀ s : X, ∀ ρ ∈ c.GD 0 s, c.G 0 ρ ⊆ c.GD 0 s := by
    intro s
    induction s using c.wf_subterm.induction with
    | h s ih =>
      intro ρ hρ
      rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst s)).le] at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hG
      · intro u hu
        rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst s)).le]
        exact Finset.mem_insert_of_mem hu
      · obtain ⟨r, hr, hρr⟩ := c.mem_G_iff.mp hG
        intro u hu
        have hur : u ∈ c.GD 0 r := ih r hr ρ hρr hu
        rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst s)).le]
        exact Finset.mem_insert_of_mem (c.mem_G_iff.mpr ⟨r, hr, hur⟩)
  -- Also `ρ ∈ GD_0(t) → ρ ≤ piSnd t`
  have hGD_le : ∀ t : X, ∀ ρ ∈ c.GD 0 t, ρ ≤ c.piSnd t := by
    intro t
    induction t using c.wf_subterm.induction with
    | h t ih =>
      intro ρ hρ
      rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst t)).le] at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hG
      · exact le_refl _
      · obtain ⟨r, hr, hρr⟩ := c.mem_G_iff.mp hG
        have h1 : ρ ≤ c.piSnd r := ih r hr ρ hρr
        have h2 : c.piSnd r ∈ c.G 0 (c.piSnd t) := by
          apply c.mem_G_iff.mpr
          refine ⟨r, hr, ?_⟩
          rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst r)).le]
          exact Finset.mem_insert_self ..
        have h3 : c.piSnd r < c.piSnd t := by
          have ht_pi : c.pi t = toLex ((0 : Fin 1), c.piSnd t) := by
            rw [c.pi_eq t, Subsingleton.elim (c.piFst t) 0]
          exact ((c.range_pi 0 (c.piSnd t)).mp ⟨t, ht_pi⟩) (c.piSnd r) h2
        exact le_of_lt (lt_of_le_of_lt h1 h3)
  -- Define `σ⋆ := max ({[]} ∪ G_0([σ]))` and `σ⁺ := cnfAddSingle σ⋆ σ`
  let star : D.obj X → E.obj X := fun σ =>
    (insert (nilCNF : E.obj X) (c.G 0 (singleCNF σ : E.obj X))).max' (Finset.insert_nonempty _ _)
  let plus : D.obj X → E.obj X := fun σ => cnfAddSingle (star σ) σ
  -- Support of `singleCNF σ` in `E` is `D.supp σ`
  have hsupp_single : ∀ σ : D.obj X, E.supp (singleCNF σ) = D.supp σ := by
    intro σ
    ext x
    simp [E, compPredilator, omegaDilator, singleCNF]
  -- Support of `plus σ` is contained in `E.supp (star σ) ∪ E.supp (singleCNF σ)`
  have hsupp_plus : ∀ σ : D.obj X, E.supp (plus σ) ⊆ E.supp (star σ) ∪ E.supp (singleCNF σ) := by
    intro σ x hx
    simp only [E, compPredilator, omegaDilator, Finset.mem_biUnion, List.mem_toFinset] at hx
    obtain ⟨ρ, hρ, hxρ⟩ := hx
    have hρ' : ρ ∈ (star σ).1.takeWhile (fun z => decide (σ ≤ z)) ∨ ρ = σ := by
      simpa [plus, cnfAddSingle] using hρ
    rw [Finset.mem_union]
    rcases hρ' with htake | rfl
    · left
      simp only [E, compPredilator, omegaDilator, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨ρ, (List.takeWhile_prefix _).sublist.subset htake, hxρ⟩
    · right
      rw [hsupp_single]
      exact hxρ
  -- Show `(0, plus σ) ∈ rng(c.pi)`
  have hplus_range : ∀ σ : D.obj X, ∃ t : X, c.pi t = toLex ((0 : Fin 1), plus σ) := by
    intro σ
    rw [c.range_pi 0 (plus σ)]
    intro ρ hρ
    -- `ρ ∈ G_0(plus σ) ⊆ G_0(star σ) ∪ G_0(singleCNF σ)`
    obtain ⟨r, hr, hρr⟩ := c.mem_G_iff.mp hρ
    have hρ_in : ρ ∈ c.G 0 (singleCNF σ) := by
      rcases Finset.mem_union.mp (hsupp_plus σ hr) with hr_star | hr_sing
      · have hρ_star : ρ ∈ c.G 0 (star σ) := c.mem_G_iff.mpr ⟨r, hr_star, hρr⟩
        have hstar_mem : star σ ∈ insert (nilCNF : E.obj X) (c.G 0 (singleCNF σ)) :=
          Finset.max'_mem _ _
        rcases Finset.mem_insert.mp hstar_mem with hnil | hmemG
        · -- `star σ = nilCNF`, so `G_0(nilCNF) = ∅`
          rw [hnil] at hρ_star
          obtain ⟨s, hs, _⟩ := c.mem_G_iff.mp hρ_star
          simp [compPredilator, omegaDilator, nilCNF] at hs
        · obtain ⟨s, hs, hstar_s⟩ := c.mem_G_iff.mp hmemG
          exact c.mem_G_iff.mpr ⟨s, hs, hG_sub_GD s (star σ) hstar_s hρ_star⟩
      · exact c.mem_G_iff.mpr ⟨r, hr_sing, hρr⟩
    have hle_star : ρ ≤ star σ :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem hρ_in)
    exact lt_of_le_of_lt hle_star (cnf_lt_addSingle (star σ) σ)
  -- Define `ϑ : D.obj X → X`
  let theta : D.obj X → X := fun σ => Classical.choose (hplus_range σ)
  have htheta_spec : ∀ σ : D.obj X, c.pi (theta σ) = toLex ((0 : Fin 1), plus σ) :=
    fun σ => Classical.choose_spec (hplus_range σ)
  refine
    { theta := theta
      mono := fun σ τ hστ hsupp => by
        -- Show `star σ < plus τ`
        have hstar_lt : star σ < plus τ := by
          have hmem : star σ ∈ insert (nilCNF : E.obj X) (c.G 0 (singleCNF σ)) :=
            Finset.max'_mem _ _
          rcases Finset.mem_insert.mp hmem with hnil | hG
          · -- `star σ = nilCNF < plus τ`
            rw [hnil]
            have h0le : (nilCNF : E.obj X) ≤ star τ :=
              Finset.le_max' _ _ (Finset.mem_insert_self _ _)
            exact lt_of_le_of_lt h0le (cnf_lt_addSingle (star τ) τ)
          · obtain ⟨r, hr, hρr⟩ := c.mem_G_iff.mp hG
            rw [hsupp_single] at hr
            have hr_lt : r < theta τ := hsupp r hr
            have hr_pi : c.piSnd r < plus τ := by
              have hlt_pi := c.pi.lt_iff_lt.mpr hr_lt
              rw [c.pi_eq r, htheta_spec τ, Prod.Lex.lt_iff] at hlt_pi
              simp only [ofLex_toLex] at hlt_pi
              rcases hlt_pi with hlt0 | ⟨_, hlt2⟩
              · exact absurd (Subsingleton.elim (c.piFst r) 0 ▸ hlt0) (lt_irrefl 0)
              · exact hlt2
            exact lt_of_le_of_lt (hGD_le r (star σ) hρr) hr_pi
        have hplus_lt : plus σ < plus τ := cnfAddSingle_mono hστ hstar_lt
        rw [← c.pi.lt_iff_lt, htheta_spec σ, htheta_spec τ, Prod.Lex.lt_iff]
        simp only [ofLex_toLex]
        exact Or.inr ⟨trivial, hplus_lt⟩
      supp_lt := fun σ r hr => by
        have hrE : r ∈ E.supp (singleCNF σ) := (hsupp_single σ).symm ▸ hr
        have hpi_mem : c.piSnd r ∈ c.G 0 (singleCNF σ) := by
          apply c.mem_G_iff.mpr
          refine ⟨r, hrE, ?_⟩
          rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (c.piFst r)).le]
          exact Finset.mem_insert_self ..
        have hle_star : c.piSnd r ≤ star σ :=
          Finset.le_max' _ _ (Finset.mem_insert_of_mem hpi_mem)
        have hlt_plus : c.piSnd r < plus σ :=
          lt_of_le_of_lt hle_star (cnf_lt_addSingle (star σ) σ)
        rw [← c.pi.lt_iff_lt, c.pi_eq r, htheta_spec σ, Prod.Lex.lt_iff]
        simp only [ofLex_toLex]
        exact Or.inr ⟨Subsingleton.elim (c.piFst r) 0, hlt_plus⟩ }

end Thm42

/-! ### 4.5 Proposition 4.3: `ω(Y)` is a `1`-fixed point of `X ↦ 1 + Y × X` -/

section Prop43

/-- The predilator `X ↦ 1 + (Y ×ₗ X)` (Freund & Rathjen 2021, Proposition 4.3). -/
noncomputable def onePlusMulPredilator (Y : Type) [LinearOrder Y] : Predilator where
  obj X _ := Unit ⊕ₗ (Y ×ₗ X)
  lin X _ := inferInstance
  map {X₁ X₂} _ _ f :=
    OrderEmbedding.ofStrictMono
      (fun u => match u with
        | Sum.inl () => Sum.inl ()
        | Sum.inr p => Sum.inr (toLex ((ofLex p).1, f (ofLex p).2)))
      (fun a b hab => by
        rcases a with u₁ | p₁
        · rcases b with u₂ | p₂
          · have : u₁ = u₂ := Subsingleton.elim u₁ u₂
            subst this; exact absurd hab (lt_irrefl _)
          · exact Sum.Lex.sep _ _
        · rcases b with u₂ | p₂
          · cases hab
          · cases hab with
            | inr hp =>
              apply Sum.Lex.inr
              rw [Prod.Lex.lt_iff] at hp ⊢
              simp only [ofLex_toLex]
              rcases hp with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, f.lt_iff_lt.mpr h2⟩)
  map_id {X} _ u := by
    rcases u with ⟨⟩ | p <;> rfl
  map_comp {X₁ X₂ X₃} _ _ _ g f u := by
    rcases u with ⟨⟩ | p <;> rfl
  supp {X} _ u :=
    match u with
    | Sum.inl () => ∅
    | Sum.inr p => {(ofLex p).2}
  supp_natural {X₁ X₂} _ _ f u := by
    rcases u with ⟨⟩ | p <;> simp
  supp_cond {X₁ X₂} _ _ f u hsub := by
    rcases u with ⟨⟩ | p
    · exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨x, hx⟩ := hsub (ofLex p).2 (Finset.mem_singleton_self _)
      refine ⟨Sum.inr (toLex ((ofLex p).1, x)), ?_⟩
      change Sum.inr (toLex ((ofLex p).1, f x)) = Sum.inr p
      rw [hx]
      rfl

theorem cnf_tail_lt_cons {Y : Type} [LinearOrder Y] :
    ∀ (y : Y) (ys : List Y), (y :: ys).Pairwise (· ≥ ·) → List.Lex (· < ·) ys (y :: ys) := by
  intro y ys
  induction ys generalizing y with
  | nil => intro _; exact .nil
  | cons z zs ih =>
    intro hpw
    have hzy : z ≤ y := (List.pairwise_cons.mp hpw).1 z (List.mem_cons_self ..)
    rcases lt_or_eq_of_le hzy with hlt | rfl
    · exact .rel hlt
    · exact .cons (ih z (List.pairwise_cons.mp hpw).2)

/-- **Proposition 4.3 (Freund & Rathjen 2021):**
For any linear order `Y`, the Cantor normal form order `ω(Y) = CNF Y` is a `1`-fixed point
of the predilator `X ↦ 1 + (Y ×ₗ X)`. -/
noncomputable def prop_4_3 (Y : Type) [LinearOrder Y] :
    NuCollapse (Fin 1) (onePlusMulPredilator Y) (CNF Y) := by
  let D := onePlusMulPredilator Y
  let piSndFun : CNF Y → D.obj (CNF Y) := fun l =>
    match l with
    | ⟨[], _⟩ => Sum.inl ()
    | ⟨y :: ys, hpw⟩ => Sum.inr (toLex (y, ⟨ys, (List.pairwise_cons.mp hpw).2⟩))
  have hpiSnd_strict : StrictMono piSndFun := by
    intro a b hab
    rcases a with ⟨al, hal⟩
    rcases b with ⟨bl, hbl⟩
    cases al with
    | nil =>
      cases bl with
      | nil => cases hab
      | cons y ys => exact Sum.Lex.sep _ _
    | cons x xs =>
      cases bl with
      | nil => cases hab
      | cons y ys =>
        apply Sum.Lex.inr
        rw [Prod.Lex.lt_iff]
        simp only [ofLex_toLex]
        cases hab with
        | rel hxy => exact Or.inl hxy
        | cons htail => exact Or.inr ⟨rfl, htail⟩
  let piEmb : CNF Y ↪o (Fin 1 ×ₗ D.obj (CNF Y)) :=
    OrderEmbedding.ofStrictMono (fun l => toLex ((0 : Fin 1), piSndFun l)) fun a b hab => by
      rw [Prod.Lex.lt_iff]
      simp only [ofLex_toLex]
      exact Or.inr ⟨trivial, hpiSnd_strict hab⟩
  have hpiEmb_snd : ∀ l : CNF Y, (ofLex (piEmb l)).2 = piSndFun l := fun _ => rfl
  have hwf_sub : WellFounded (fun s t : CNF Y => s ∈ D.supp (ofLex (piEmb t)).2) := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun l : CNF Y => l.1.length)) ?_
      (InvImage.wf (fun l : CNF Y => l.1.length) Nat.lt_wfRel.wf)
    intro s t hst
    rw [hpiEmb_snd t] at hst
    rcases t with ⟨tl, htl⟩
    cases tl with
    | nil => exact absurd hst (by simp [piSndFun, D, onePlusMulPredilator])
    | cons y ys =>
      have hs_eq : s = ⟨ys, (List.pairwise_cons.mp htl).2⟩ := by
        simpa [piSndFun, D, onePlusMulPredilator] using hst
      rw [hs_eq]
      exact Nat.lt_succ_self ys.length
  let data : NuCollapseData (Fin 1) D (CNF Y) := { pi := piEmb, wf_subterm := hwf_sub }
  -- Every element of `data.GD 0 l` is `≤ piSndFun l`, and `piSndFun l ∈ data.GD 0 l`
  have hGD_le_self : ∀ l : CNF Y, ∀ ρ ∈ data.GD 0 l, ρ ≤ piSndFun l := by
    intro l
    induction l using data.wf_subterm.induction with
    | h l ih =>
      intro ρ hρ
      rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (data.piFst l)).le] at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hG
      · exact le_refl _
      · obtain ⟨s, hs, hρs⟩ := data.mem_G_iff.mp hG
        have h1 : ρ ≤ piSndFun s := ih s hs ρ hρs
        change s ∈ D.supp (piSndFun l) at hs
        rcases l with ⟨ll, hll⟩
        cases ll with
        | nil => exact absurd hs (by simp [piSndFun, D, onePlusMulPredilator])
        | cons y ys =>
          have hs_eq : s = ⟨ys, (List.pairwise_cons.mp hll).2⟩ := by
            simpa [piSndFun, D, onePlusMulPredilator] using hs
          subst hs_eq
          have h2 : piSndFun ⟨ys, (List.pairwise_cons.mp hll).2⟩ < piSndFun ⟨y :: ys, hll⟩ :=
            @hpiSnd_strict ⟨ys, (List.pairwise_cons.mp hll).2⟩ ⟨y :: ys, hll⟩
              (cnf_tail_lt_cons y ys hll)
          exact le_of_lt (lt_of_le_of_lt h1 h2)
  refine { toNuCollapseData := data, range_pi := fun γ τ => ?_ }
  have hγ : γ = 0 := Subsingleton.elim γ 0
  subst hγ
  rcases τ with u | p
  · have hu : u = () := Subsingleton.elim u ()
    subst hu
    constructor
    · intro _ ρ hρ
      obtain ⟨s, hs, _⟩ := data.mem_G_iff.mp hρ
      simp [D, onePlusMulPredilator] at hs
    · intro _
      exact ⟨⟨[], List.Pairwise.nil⟩, rfl⟩
  · rcases hp_def : ofLex p with ⟨y₀, ys⟩
    have hp_eq : p = toLex (y₀, ys) := by rw [← hp_def]; rfl
    have hG_eq : data.G 0 (Sum.inr (toLex (y₀, ys))) = data.GD 0 ys := by
      ext ρ
      rw [data.mem_G_iff]
      simp [D, onePlusMulPredilator]
    have hpi_mem : piSndFun ys ∈ data.GD 0 ys := by
      rw [NuCollapseData.GD_eq, if_pos (Subsingleton.elim 0 (data.piFst ys)).le]
      exact Finset.mem_insert_self ..
    -- Helper: `(∀ ρ ∈ GD 0 ys, ρ < inr (y₀, ys)) ↔ (y₀ :: ys.1).Pairwise (· ≥ ·)`
    have hcond_iff : (∀ ρ ∈ data.GD 0 ys, ρ < Sum.inr (toLex (y₀, ys))) ↔
        (y₀ :: ys.1).Pairwise (· ≥ ·) := by
      constructor
      · intro hlt
        have hself := hlt (piSndFun ys) hpi_mem
        rcases ys with ⟨ysl, hysl⟩
        cases ysl with
        | nil => exact List.pairwise_singleton _ _
        | cons y₁ ys' =>
          rw [List.pairwise_cons]
          refine ⟨?_, hysl⟩
          have hy10 : y₁ ≤ y₀ := by
            cases hself with
            | inr hp =>
              rw [Prod.Lex.lt_iff] at hp
              simp only [ofLex_toLex] at hp
              rcases hp with hlt1 | ⟨heq1, _⟩
              · exact le_of_lt hlt1
              · exact le_of_eq heq1
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy10
          · exact le_trans ((List.pairwise_cons.mp hysl).1 z hz') hy10
      · intro hpw ρ hρ
        have h1 : ρ ≤ piSndFun ys := hGD_le_self ys ρ hρ
        have h2 : piSndFun ys < Sum.inr (toLex (y₀, ys)) := by
          rcases ys with ⟨ysl, hysl⟩
          cases ysl with
          | nil => exact Sum.Lex.sep _ _
          | cons y₁ ys' =>
            apply Sum.Lex.inr
            rw [Prod.Lex.lt_iff]
            simp only [ofLex_toLex]
            have hy10 : y₁ ≤ y₀ := (List.pairwise_cons.mp hpw).1 y₁ (List.mem_cons_self ..)
            rcases lt_or_eq_of_le hy10 with hlt1 | rfl
            · exact Or.inl hlt1
            · exact Or.inr ⟨rfl, cnf_tail_lt_cons y₁ ys' hysl⟩
        exact lt_of_le_of_lt h1 h2
    rw [hp_eq, hG_eq, hcond_iff]
    constructor
    · rintro ⟨l, hl⟩
      have hl_snd : piSndFun l = Sum.inr (toLex (y₀, ys)) := by
        simpa [data, piEmb] using congrArg (fun q => (ofLex q).2) hl
      rcases l with ⟨ll, hll⟩
      cases ll with
      | nil => cases hl_snd
      | cons y' ys' =>
        have hp_eq2 := Sum.inr.inj hl_snd
        have hy_eq : y' = y₀ := congrArg (fun q => (ofLex q).1) hp_eq2
        have hys_eq : (⟨ys', (List.pairwise_cons.mp hll).2⟩ : CNF Y) = ys :=
          congrArg (fun q => (ofLex q).2) hp_eq2
        have hys_val : ys' = ys.1 := congrArg Subtype.val hys_eq
        subst hy_eq; subst hys_val
        exact hll
    · intro hpw
      exact ⟨⟨y₀ :: ys.1, hpw⟩, rfl⟩

end Prop43

/-! ### 4.6 Concrete Unconditional Well-Foundedness Corollaries (`ε₀` and Buchholz's `OT = ψ(Ω_ω)`) -/

/-- Unconditional well-foundedness of `Ψ_1(ω)` (order type `ε₀`). -/
theorem psi_omega_one_wf : WellFoundedLT (Psi (Fin 1) omegaDilator.toPredilator) :=
  psi_wellFounded (Fin 1) omegaDilator

/-- Unconditional well-foundedness of `Ψ_{ω+1}(ω)` (order type `1^∞ = ψ(Ω_ω)`, Buchholz's `OT`). -/
theorem psi_omega_omegaSucc_wf : WellFoundedLT (Psi (WithTop ℕ) omegaDilator.toPredilator) :=
  psi_wellFounded (WithTop ℕ) omegaDilator

end Section4

/-! ## Axiom Audit -/

#print axioms prop_2_1
#print axioms cor_2_2
#print axioms normalForm_exists_unique
#print axioms thm_2_9
#print axioms cor_2_10
#print axioms thm_3_12
#print axioms psi_wellFounded
#print axioms prop_4_1
#print axioms thm_4_2
#print axioms prop_4_3
#print axioms psi_omega_one_wf
#print axioms psi_omega_omegaSucc_wf

end LogicUnity.CrossRepo.RnDilatorIteratedCollapse
