import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.ENat.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness

/-!
# Arity-3 Embedding Reconstruction, Binary Duplicated-Seed Counterexample, and Top-Arity Marginal Criterion

Formalizes Component 2 of the I-1 programme (`I1-FRONTIER.md`, `R10-I-1.md`,
`notes/opus-wind-down-review-2026-11-18.md`) unconditionally in Lean/ZFC:

1. **Finite-arity powerset APIs (`ArityAPI`, `OrdinalAPI`, `SatisfiesComp`)**:
   - Exact formalization of (T1)–(T6) for arities `1 ≤ n ≤ N` (`N : ℕ∞`, covering both finite `N`
     and all-arity `N = ⊤`) and the binary relational composition law (T7).
2. **Lemma B0 (`comp_of_arity_three`)**:
   - Every `ArityAPI` of arity `N ≥ 3` automatically satisfies binary relational composition (T7).
3. **Theorem B (`reconstructAPI`, `reconstruct_agree_one`, `reconstruct_agree_two`,
   `agree_below_top`, `all_arity_unique`)**:
   - Over any domain `α` with a pairing bijection `p : α × α ≃ α` (including `Set.Iio κ` for every
     infinite cardinal `κ` via `exists_pairing_Iio_cardinal`), every binary API satisfying (T7)
     extends via coded pairing `J^c` to an all-arity API (`N = ⊤`) satisfying (T1)–(T6) at every
     `n ≥ 1`, recovering `J₁` and `J₂` exactly.
   - Every arity-`N` API with `N ≥ 3` agrees with `J^c` at every arity `1 ≤ n` with `n + 1 ≤ N`.
   - Every all-arity API (`N = ⊤`) is uniquely determined by its binary part `J₂`.
4. **Theorem A (`duplicatedSeedBinaryAPI`, `duplicatedSeed_unary_not_arity_three`,
   `duplicatedSeed_not_comp`, `duplicatedSeed_no_arity_three_ext`)**:
   - Given any all-arity `OrdinalAPI κ λ ⊤` with `κ + ω ≤ λ`, duplicating the seed `κ` via a new
     point `κ* ∈ (κ, κ + 1)` with ordered-product ultrafilter `U ⊗ U` yields a binary
     `OrdinalAPI κ λ 2` satisfying (T1)–(T6) whose unary part `J'₁` cannot be the unary part of
     *any* arity-3 `OrdinalAPI κ λ 3` (by ordinal even/odd parity alternation), whose binary part
     `J'₂` violates (T7) on the predecessor graph `P_r`, and which has no arity-3 extension.
5. **Theorem C (`unique_of_isGenerated`, `exists_ne_of_not_isGenerated`,
   `not_isGenerated_of_nongenuine_top`, `exists_nongenuine_top_api`)**:
   - Exact `(N - 1)`-marginal generation / Zorn splitting characterization of top-arity
     non-genuineness and non-extendability for `N ≥ 3`.
6. **`R1Calculator` checks below `ε₀`** (`by decide`).
-/

namespace LogicUnity.CrossRepo.EmbeddingArityReconstruction

open Classical Set Filter
open scoped Ordinal

/-! ### §1. Pullbacks, Projections, Relation Algebra, and `ArityAPI` -/

/-- Pullback of an `n`-ary relation along `σ : Fin n → Fin m`. -/
def pullback {α : Type*} {n m : ℕ} (σ : Fin n → Fin m) (X : Set (Fin n → α)) :
    Set (Fin m → α) :=
  {v | (v ∘ σ) ∈ X}

/-- Projection deleting the last coordinate of an `(n + 1)`-ary relation. -/
def proj {α : Type*} {n : ℕ} (X : Set (Fin (n + 1) → α)) : Set (Fin n → α) :=
  {v | ∃ x : α, Fin.snoc v x ∈ X}

/-- Convert a unary set `Y : Set α` to `Set (Fin 1 → α)`. -/
def toUn {α : Type*} (Y : Set α) : Set (Fin 1 → α) :=
  {v | v 0 ∈ Y}

/-- Convert `Set (Fin 1 → α)` back to `Set α`. -/
def fromUn {α : Type*} (X : Set (Fin 1 → α)) : Set α :=
  {x | (fun _ : Fin 1 => x) ∈ X}

/-- Convert a binary relation `R : Set (α × α)` to `Set (Fin 2 → α)`. -/
def toBin {α : Type*} (R : Set (α × α)) : Set (Fin 2 → α) :=
  {v | (v 0, v 1) ∈ R}

/-- Convert `Set (Fin 2 → α)` back to `Set (α × α)`. -/
def fromBin {α : Type*} (X : Set (Fin 2 → α)) : Set (α × α) :=
  {p | ![p.1, p.2] ∈ X}

/-- Relational composition `R ; S = {(x, z) | ∃ y, (x, y) ∈ R ∧ (y, z) ∈ S}`. -/
def relComp {α : Type*} (R S : Set (α × α)) : Set (α × α) :=
  {p | ∃ y : α, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- Relational converse / transpose `R˘ = {(x, y) | (y, x) ∈ R}`. -/
def relConv {α : Type*} (R : Set (α × α)) : Set (α × α) :=
  {p | (p.2, p.1) ∈ R}

/-- Identity relation `Id = {(x, y) | x = y}`. -/
def relId (α : Type*) : Set (α × α) :=
  {p | p.1 = p.2}

/-- Strict order relation `< = {(x, y) | x < y}`. -/
def relLt (α : Type*) [LT α] : Set (α × α) :=
  {p | p.1 < p.2}

/-- Diagonal restriction `Δ_Y = {(x, y) | x = y ∧ x ∈ Y}`. -/
def relDiag {α : Type*} (Y : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ Y}

/-- Graph of a function `h : α → α`: `{(x, y) | h x = y}`. -/
def relGraph {α : Type*} (h : α → α) : Set (α × α) :=
  {p | h p.1 = p.2}

@[simp] theorem fromUn_toUn {α : Type*} (Y : Set α) : fromUn (toUn Y) = Y := by
  ext x; simp [fromUn, toUn]

@[simp] theorem toUn_fromUn {α : Type*} (X : Set (Fin 1 → α)) : toUn (fromUn X) = X := by
  ext v
  simp only [toUn, fromUn, mem_setOf_eq]
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext i; fin_cases i; rfl
  rw [hv]

@[simp] theorem fromBin_toBin {α : Type*} (R : Set (α × α)) : fromBin (toBin R) = R := by
  ext ⟨x, y⟩; simp [fromBin, toBin]

@[simp] theorem toBin_fromBin {α : Type*} (X : Set (Fin 2 → α)) : toBin (fromBin X) = X := by
  ext v
  simp only [toBin, fromBin, mem_setOf_eq]
  have hv : ![v 0, v 1] = v := by
    funext i; fin_cases i <;> rfl
  rw [hv]

/-- An Arity-`N` powerset API (`1 ≤ N ≤ ⊤`) satisfying laws (T1)–(T5). -/
structure ArityAPI (α β : Type*) [LinearOrder α] [LinearOrder β] (N : ℕ∞) where
  J : ∀ (n : ℕ), 1 ≤ n → (n : ℕ∞) ≤ N → Set (Fin n → α) → Set (Fin n → β)
  map_univ : ∀ n hn1 hnN, J n hn1 hnN univ = univ
  map_compl : ∀ n hn1 hnN X, J n hn1 hnN Xᶜ = (J n hn1 hnN X)ᶜ
  map_union : ∀ n hn1 hnN X Y, J n hn1 hnN (X ∪ Y) = J n hn1 hnN X ∪ J n hn1 hnN Y
  map_pullback : ∀ {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hnN : (n : ℕ∞) ≤ N) (hmN : (m : ℕ∞) ≤ N)
    (σ : Fin n → Fin m) (X : Set (Fin n → α)),
    J m hm1 hmN (pullback σ X) = pullback σ (J n hn1 hnN X)
  map_id : ∀ (h2 : (2 : ℕ∞) ≤ N), J 2 (by omega) h2 (toBin (relId α)) = toBin (relId β)
  map_proj : ∀ {n : ℕ} (hn1 : 1 ≤ n) (hn1N : ((n + 1 : ℕ) : ℕ∞) ≤ N) (X : Set (Fin (n + 1) → α)),
    J n hn1 (le_trans (by norm_cast; omega) hn1N) (proj X) = proj (J (n + 1) (by omega) hn1N X)
  map_lt : ∀ (h2 : (2 : ℕ∞) ≤ N), J 2 (by omega) h2 (toBin (relLt α)) = toBin (relLt β)

namespace ArityAPI

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {N : ℕ∞} (A : ArityAPI α β N)

/-- Unary action `J₁ : Set α → Set β`. -/
def J1 (h1 : (1 : ℕ∞) ≤ N) (Y : Set α) : Set β :=
  fromUn (A.J 1 le_rfl h1 (toUn Y))

/-- Binary action `J₂ : Set (α × α) → Set (β × β)`. -/
def J2 (h2 : (2 : ℕ∞) ≤ N) (R : Set (α × α)) : Set (β × β) :=
  fromBin (A.J 2 (by omega) h2 (toBin R))

/-- The composition law (T7) for a binary (or higher) API. -/
def SatisfiesComp (h2 : (2 : ℕ∞) ≤ N) : Prop :=
  ∀ R S : Set (α × α), A.J2 h2 (relComp R S) = relComp (A.J2 h2 R) (A.J2 h2 S)

theorem map_empty (n : ℕ) (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ N) :
    A.J n hn1 hnN ∅ = ∅ := by
  rw [← compl_univ, A.map_compl, A.map_univ, compl_univ]

theorem map_inter (n : ℕ) (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ N) (X Y : Set (Fin n → α)) :
    A.J n hn1 hnN (X ∩ Y) = A.J n hn1 hnN X ∩ A.J n hn1 hnN Y := by
  have h : X ∩ Y = (Xᶜ ∪ Yᶜ)ᶜ := by rw [compl_union, compl_compl, compl_compl]
  rw [h, A.map_compl, A.map_union, A.map_compl, A.map_compl, compl_union, compl_compl, compl_compl]

theorem map_mono {n : ℕ} {hn1 : 1 ≤ n} {hnN : (n : ℕ∞) ≤ N} {X Y : Set (Fin n → α)}
    (hXY : X ⊆ Y) : A.J n hn1 hnN X ⊆ A.J n hn1 hnN Y := by
  have h : X ∪ Y = Y := union_eq_right.2 hXY
  have h' := A.map_union n hn1 hnN X Y
  rw [h] at h'
  exact subset_union_left.trans h'.symm.subset

theorem J1_univ (h1 : (1 : ℕ∞) ≤ N) : A.J1 h1 univ = univ := by
  ext x; simp [J1, toUn, fromUn, A.map_univ]

theorem J1_compl (h1 : (1 : ℕ∞) ≤ N) (Y : Set α) : A.J1 h1 Yᶜ = (A.J1 h1 Y)ᶜ := by
  ext x
  have h : toUn Yᶜ = (toUn Y)ᶜ := rfl
  simp [J1, fromUn, h, A.map_compl]

theorem J1_union (h1 : (1 : ℕ∞) ≤ N) (Y Z : Set α) :
    A.J1 h1 (Y ∪ Z) = A.J1 h1 Y ∪ A.J1 h1 Z := by
  ext x
  have h : toUn (Y ∪ Z) = toUn Y ∪ toUn Z := rfl
  simp [J1, fromUn, h, A.map_union]

theorem J1_inter (h1 : (1 : ℕ∞) ≤ N) (Y Z : Set α) :
    A.J1 h1 (Y ∩ Z) = A.J1 h1 Y ∩ A.J1 h1 Z := by
  ext x
  have h : toUn (Y ∩ Z) = toUn Y ∩ toUn Z := rfl
  simp [J1, fromUn, h, A.map_inter]

theorem J1_empty (h1 : (1 : ℕ∞) ≤ N) : A.J1 h1 ∅ = ∅ := by
  rw [← compl_univ, A.J1_compl, A.J1_univ, compl_univ]

theorem J1_mono {h1 : (1 : ℕ∞) ≤ N} {Y Z : Set α} (h : Y ⊆ Z) :
    A.J1 h1 Y ⊆ A.J1 h1 Z := by
  intro x hx
  exact A.map_mono (show toUn Y ⊆ toUn Z from fun v hv => h hv) hx

theorem J2_univ (h2 : (2 : ℕ∞) ≤ N) : A.J2 h2 univ = univ := by
  ext ⟨x, y⟩; simp [J2, toBin, fromBin, A.map_univ]

theorem J2_compl (h2 : (2 : ℕ∞) ≤ N) (R : Set (α × α)) : A.J2 h2 Rᶜ = (A.J2 h2 R)ᶜ := by
  ext ⟨x, y⟩
  have h : toBin Rᶜ = (toBin R)ᶜ := rfl
  simp [J2, fromBin, h, A.map_compl]

theorem J2_union (h2 : (2 : ℕ∞) ≤ N) (R S : Set (α × α)) :
    A.J2 h2 (R ∪ S) = A.J2 h2 R ∪ A.J2 h2 S := by
  ext ⟨x, y⟩
  have h : toBin (R ∪ S) = toBin R ∪ toBin S := rfl
  simp [J2, fromBin, h, A.map_union]

theorem J2_inter (h2 : (2 : ℕ∞) ≤ N) (R S : Set (α × α)) :
    A.J2 h2 (R ∩ S) = A.J2 h2 R ∩ A.J2 h2 S := by
  ext ⟨x, y⟩
  have h : toBin (R ∩ S) = toBin R ∩ toBin S := rfl
  simp [J2, fromBin, h, A.map_inter]

theorem J2_empty (h2 : (2 : ℕ∞) ≤ N) : A.J2 h2 ∅ = ∅ := by
  rw [← compl_univ, A.J2_compl, A.J2_univ, compl_univ]

theorem J2_mono {h2 : (2 : ℕ∞) ≤ N} {R S : Set (α × α)} (h : R ⊆ S) :
    A.J2 h2 R ⊆ A.J2 h2 S := by
  intro p hp
  exact A.map_mono (show toBin R ⊆ toBin S from fun v hv => h hv) hp

theorem J2_id (h2 : (2 : ℕ∞) ≤ N) : A.J2 h2 (relId α) = relId β := by
  simp [J2, A.map_id h2]

theorem J2_lt (h2 : (2 : ℕ∞) ≤ N) : A.J2 h2 (relLt α) = relLt β := by
  simp [J2, A.map_lt h2]

theorem J2_conv (h2 : (2 : ℕ∞) ≤ N) (R : Set (α × α)) :
    A.J2 h2 (relConv R) = relConv (A.J2 h2 R) := by
  let swap : Fin 2 → Fin 2 := ![1, 0]
  have h1 : toBin (relConv R) = pullback swap (toBin R) := by
    ext v; simp [toBin, relConv, pullback, swap]
  ext ⟨x, y⟩
  simp only [J2, fromBin, mem_setOf_eq]
  rw [h1, A.map_pullback (n := 2) (m := 2) (by omega) (by omega) h2 h2 swap]
  simp only [pullback, relConv, mem_setOf_eq]
  have hv : (![x, y] ∘ swap) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [hv]

theorem J2_diag (h2 : (2 : ℕ∞) ≤ N) (Y : Set α) :
    A.J2 h2 (relDiag Y) = relDiag (A.J1 (le_trans (by decide) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by decide) h2
  let fst : Fin 1 → Fin 2 := fun _ => 0
  have hdiag : toBin (relDiag Y) = toBin (relId α) ∩ pullback fst (toUn Y) := by
    ext v; simp [toBin, relDiag, relId, pullback, fst, toUn]
  ext ⟨x, y⟩
  simp only [J2, fromBin, mem_setOf_eq]
  rw [hdiag, A.map_inter, A.map_id h2,
    A.map_pullback (n := 1) (m := 2) le_rfl (by omega) h1 h2 fst]
  simp only [mem_inter_iff, toBin, relId, pullback, relDiag, J1, fromUn, mem_setOf_eq, fst]
  constructor
  · rintro ⟨hxy, hx⟩
    refine ⟨hxy, ?_⟩
    have hv : (fun _ : Fin 1 => x) = (![x, y] ∘ fun _ : Fin 1 => (0 : Fin 2)) := by
      funext i; fin_cases i; rfl
    rwa [hv]
  · rintro ⟨hxy, hx⟩
    refine ⟨hxy, ?_⟩
    have hv : (![x, y] ∘ fun _ : Fin 1 => (0 : Fin 2)) = (fun _ : Fin 1 => x) := by
      funext i; fin_cases i; rfl
    rwa [hv]

/-! ### §2. Lemma B0: Arity `N ≥ 3` implies composition (T7) -/

/-- **Lemma B0 (`R10-I-1.md` §5):** Every arity-`N` API with `N ≥ 3` satisfies binary
relational composition (T7): `J₂ (R ; S) = J₂ R ; J₂ S`. -/
theorem comp_of_arity_three (h3 : (3 : ℕ∞) ≤ N) :
    A.SatisfiesComp (le_trans (by decide) h3) := by
  have h2 : (2 : ℕ∞) ≤ N := le_trans (by decide) h3
  intro R S
  let αm : Fin 2 → Fin 3 := ![0, 2]
  let βm : Fin 2 → Fin 3 := ![2, 1]
  let T : Set (Fin 3 → α) := pullback αm (toBin R) ∩ pullback βm (toBin S)
  have hproj : proj T = toBin (relComp R S) := by
    ext v
    simp only [proj, T, mem_setOf_eq, mem_inter_iff, pullback, toBin, relComp, Function.comp_apply]
    constructor
    · rintro ⟨y, hR, hS⟩
      exact ⟨y, by simpa [αm, Fin.snoc] using hR, by simpa [βm, Fin.snoc] using hS⟩
    · rintro ⟨y, hR, hS⟩
      exact ⟨y, by simpa [αm, Fin.snoc] using hR, by simpa [βm, Fin.snoc] using hS⟩
  have hJ : A.J 2 (by omega) h2 (toBin (relComp R S)) =
      proj (pullback αm (A.J 2 (by omega) h2 (toBin R)) ∩
            pullback βm (A.J 2 (by omega) h2 (toBin S))) := by
    rw [← hproj, A.map_proj (n := 2) (by omega) h3 T]
    simp only [T, A.map_inter, A.map_pullback (n := 2) (m := 3) (by omega) (by omega) h2 h3 αm,
      A.map_pullback (n := 2) (m := 3) (by omega) (by omega) h2 h3 βm]
  ext ⟨x, z⟩
  simp only [J2, fromBin, mem_setOf_eq]
  rw [hJ]
  simp only [proj, mem_inter_iff, pullback, relComp, mem_setOf_eq]
  constructor
  · rintro ⟨y, hR, hS⟩
    refine ⟨y, ?_, ?_⟩
    · have hv : ![x, y] = Fin.snoc ![x, z] y ∘ αm := by
        funext i; fin_cases i <;> rfl
      rwa [hv]
    · have hv : ![y, z] = Fin.snoc ![x, z] y ∘ βm := by
        funext i; fin_cases i <;> rfl
      rwa [hv]
  · rintro ⟨y, hR, hS⟩
    refine ⟨y, ?_, ?_⟩
    · have hv : Fin.snoc ![x, z] y ∘ αm = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rwa [hv]
    · have hv : Fin.snoc ![x, z] y ∘ βm = ![y, z] := by
        funext i; fin_cases i <;> rfl
      rwa [hv]

/-! ### §3. Theorem B: Binary API + (T7) + Pairing ⇒ Unique All-Arity Reconstruction -/

section Reconstruction

variable {A} (h2 : (2 : ℕ∞) ≤ N) (hcomp : A.SatisfiesComp h2)
include hcomp

/-- Every total function `h : α → α` has a functional, total `J₂`-image graph. -/
theorem J2_graph_existsUnique (h : α → α) (x : β) :
    ∃! y : β, (x, y) ∈ A.J2 h2 (relGraph h) := by
  have htot : relId α ⊆ relComp (relGraph h) (relConv (relGraph h)) := by
    rintro ⟨a, b⟩ hab
    dsimp [relId] at hab
    subst hab
    exact ⟨h a, rfl, rfl⟩
  have hfun : relComp (relConv (relGraph h)) (relGraph h) ⊆ relId α := by
    rintro ⟨a, b⟩ ⟨z, hz1, hz2⟩
    exact hz1.symm.trans hz2
  have htot' := A.J2_mono (h2 := h2) htot
  rw [A.J2_id h2, hcomp, A.J2_conv h2] at htot'
  have hfun' := A.J2_mono (h2 := h2) hfun
  rw [hcomp, A.J2_conv h2, A.J2_id h2] at hfun'
  obtain ⟨y, hy, _⟩ := htot' (show (x, x) ∈ relId β from rfl)
  refine ⟨y, hy, fun y' hy' => ?_⟩
  have hrel : (y, y') ∈ relComp (relConv (A.J2 h2 (relGraph h))) (A.J2 h2 (relGraph h)) :=
    ⟨x, hy, hy'⟩
  exact (hfun' hrel).symm

/-- The lifted function `h̃ : β → β` whose graph is `J₂ (graph h)`. -/
noncomputable def liftFun (h : α → α) (x : β) : β :=
  (J2_graph_existsUnique h2 hcomp h x).choose

theorem liftFun_spec (h : α → α) (x y : β) :
    (x, y) ∈ A.J2 h2 (relGraph h) ↔ liftFun h2 hcomp h x = y := by
  have hspec := (J2_graph_existsUnique h2 hcomp h x).choose_spec
  constructor
  · intro hy; exact (hspec.2 y hy).symm
  · rintro rfl; exact hspec.1

theorem liftFun_id : liftFun h2 hcomp id = id := by
  funext x
  dsimp
  rw [← liftFun_spec h2 hcomp id x x]
  have hid : relGraph (id : α → α) = relId α := rfl
  rw [hid, A.J2_id h2]
  rfl

theorem liftFun_comp (g h : α → α) :
    liftFun h2 hcomp (g ∘ h) = liftFun h2 hcomp g ∘ liftFun h2 hcomp h := by
  funext x
  rw [← liftFun_spec h2 hcomp (g ∘ h)]
  have hgc : relGraph (g ∘ h) = relComp (relGraph h) (relGraph g) := by
    ext ⟨a, c⟩
    simp only [relGraph, relComp, mem_setOf_eq, Function.comp_apply]
    constructor
    · intro hac; exact ⟨h a, rfl, hac⟩
    · rintro ⟨b, rfl, hbc⟩; exact hbc
  rw [hgc, hcomp]
  exact ⟨liftFun h2 hcomp h x,
    (liftFun_spec h2 hcomp h _ _).2 rfl,
    (liftFun_spec h2 hcomp g _ _).2 rfl⟩

/-- **B.3 (Preimages):** `J₁ (h⁻¹ Y) = h̃⁻¹ (J₁ Y)`. -/
theorem J1_preimage (h : α → α) (Y : Set α) :
    A.J1 (le_trans (by decide) h2) (h ⁻¹' Y) =
      (liftFun h2 hcomp h) ⁻¹' (A.J1 (le_trans (by decide) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by decide) h2
  have hdiag : relDiag (h ⁻¹' Y) =
      relId α ∩ relComp (relGraph h) (relComp (relDiag Y) (relConv (relGraph h))) := by
    ext ⟨a, b⟩
    simp only [relDiag, relId, relComp, relGraph, relConv, mem_inter_iff, mem_setOf_eq, mem_preimage]
    constructor
    · rintro ⟨rfl, ha⟩
      exact ⟨rfl, h a, rfl, h a, ⟨rfl, ha⟩, rfl⟩
    · rintro ⟨rfl, y, rfl, z, ⟨rfl, hy⟩, _⟩
      exact ⟨rfl, hy⟩
  have hJ := congrArg (A.J2 h2) hdiag
  rw [A.J2_diag h2, A.J2_inter h2, A.J2_id h2, hcomp, hcomp, A.J2_diag h2, A.J2_conv h2] at hJ
  ext x
  have hx := Set.ext_iff.1 hJ (x, x)
  simp only [relDiag, relId, relComp, relConv, mem_inter_iff, mem_setOf_eq, true_and,
    liftFun_spec h2 hcomp h] at hx
  rw [hx]
  constructor
  · rintro ⟨y, rfl, z, ⟨rfl, hy⟩, _⟩; exact hy
  · intro hx'; exact ⟨liftFun h2 hcomp h x, rfl, liftFun h2 hcomp h x, ⟨rfl, hx'⟩, rfl⟩

/-- **B.3 (Images):** `J₁ (h '' Y) = h̃ '' (J₁ Y)`. -/
theorem J1_image (h : α → α) (Y : Set α) :
    A.J1 (le_trans (by decide) h2) (h '' Y) =
      (liftFun h2 hcomp h) '' (A.J1 (le_trans (by decide) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by decide) h2
  have hdiag : relDiag (h '' Y) =
      relId α ∩ relComp (relConv (relGraph h)) (relComp (relDiag Y) (relGraph h)) := by
    ext ⟨a, b⟩
    simp only [relDiag, relId, relComp, relGraph, relConv, mem_inter_iff, mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨rfl, x, hx, rfl⟩
      exact ⟨rfl, x, rfl, x, ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨rfl, x, hxa, z, ⟨rfl, hx⟩, _⟩
      exact ⟨rfl, x, hx, hxa⟩
  have hJ := congrArg (A.J2 h2) hdiag
  rw [A.J2_diag h2, A.J2_inter h2, A.J2_id h2, hcomp, hcomp, A.J2_diag h2, A.J2_conv h2] at hJ
  ext y
  have hy := Set.ext_iff.1 hJ (y, y)
  simp only [relDiag, relId, relComp, relConv, mem_inter_iff, mem_setOf_eq, true_and,
    liftFun_spec h2 hcomp h] at hy
  rw [hy]
  constructor
  · rintro ⟨x, hxy, z, ⟨rfl, hx⟩, _⟩; exact ⟨x, hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, x, ⟨rfl, hx⟩, rfl⟩

/-- **B.2 (Pairing transfer):** Given a pairing bijection `p : α × α ≃ α`, the lifted coordinate
projections `π̃₁, π̃₂` form a bijection `β ≃ β × β`, whose inverse is `liftPair : β × β ≃ β`. -/
noncomputable def liftPair (p : α × α ≃ α) : β × β ≃ β := by
  let π₁ : α → α := Prod.fst ∘ p.symm
  let π₂ : α → α := Prod.snd ∘ p.symm
  have hinj : relComp (relGraph π₁) (relConv (relGraph π₁)) ∩
      relComp (relGraph π₂) (relConv (relGraph π₂)) ⊆ relId α := by
    rintro ⟨a, b⟩ ⟨⟨x, h1a, h1b⟩, ⟨y, h2a, h2b⟩⟩
    have heq : p.symm a = p.symm b := Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)
    exact p.symm.injective heq
  have hsurj : univ ⊆ relComp (relConv (relGraph π₁)) (relGraph π₂) := by
    rintro ⟨x, y⟩ _
    exact ⟨p (x, y), by simp [relConv, relGraph, π₁], by simp [relGraph, π₂]⟩
  have hinj' := A.J2_mono (h2 := h2) hinj
  rw [A.J2_inter h2, hcomp, hcomp, A.J2_conv h2, A.J2_conv h2, A.J2_id h2] at hinj'
  have hsurj' := A.J2_mono (h2 := h2) hsurj
  rw [A.J2_univ h2, hcomp, A.J2_conv h2] at hsurj'
  have hbij : Function.Bijective (fun z : β => (liftFun h2 hcomp π₁ z, liftFun h2 hcomp π₂ z)) := by
    constructor
    · intro a b hab
      have h1 : liftFun h2 hcomp π₁ a = liftFun h2 hcomp π₁ b := congrArg Prod.fst hab
      have h2' : liftFun h2 hcomp π₂ a = liftFun h2 hcomp π₂ b := congrArg Prod.snd hab
      have hmem : (a, b) ∈ relComp (A.J2 h2 (relGraph π₁)) (relConv (A.J2 h2 (relGraph π₁))) ∩
          relComp (A.J2 h2 (relGraph π₂)) (relConv (A.J2 h2 (relGraph π₂))) :=
        ⟨⟨liftFun h2 hcomp π₁ a, (liftFun_spec h2 hcomp π₁ a _).2 rfl,
            (liftFun_spec h2 hcomp π₁ b _).2 h1.symm⟩,
          ⟨liftFun h2 hcomp π₂ a, (liftFun_spec h2 hcomp π₂ a _).2 rfl,
            (liftFun_spec h2 hcomp π₂ b _).2 h2'.symm⟩⟩
      exact hinj' hmem
    · rintro ⟨x, y⟩
      obtain ⟨z, hz1, hz2⟩ := hsurj' (mem_univ (x, y))
      exact ⟨z, Prod.ext ((liftFun_spec h2 hcomp π₁ z x).1 hz1)
        ((liftFun_spec h2 hcomp π₂ z y).1 hz2)⟩
  exact (Equiv.ofBijective _ hbij).symm

@[simp] theorem liftPair_symm_fst (p : α × α ≃ α) (z : β) :
    ((liftPair h2 hcomp p).symm z).1 = liftFun h2 hcomp (Prod.fst ∘ p.symm) z := rfl

@[simp] theorem liftPair_symm_snd (p : α × α ≃ α) (z : β) :
    ((liftPair h2 hcomp p).symm z).2 = liftFun h2 hcomp (Prod.snd ∘ p.symm) z := rfl

/-- **B.2 (Tuple pairing):** `⟨g₁, g₂⟩~ z = p̃ (g̃₁ z, g̃₂ z)`. -/
theorem liftFun_pair (p : α × α ≃ α) (g₁ g₂ : α → α) (z : β) :
    liftFun h2 hcomp (fun x => p (g₁ x, g₂ x)) z =
      liftPair h2 hcomp p (liftFun h2 hcomp g₁ z, liftFun h2 hcomp g₂ z) := by
  let π₁ : α → α := Prod.fst ∘ p.symm
  let π₂ : α → α := Prod.snd ∘ p.symm
  let g : α → α := fun x => p (g₁ x, g₂ x)
  have h1 : π₁ ∘ g = g₁ := by funext x; simp [π₁, g]
  have h2' : π₂ ∘ g = g₂ := by funext x; simp [π₂, g]
  apply (liftPair h2 hcomp p).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · rw [liftPair_symm_fst, ← Function.comp_apply (f := liftFun h2 hcomp π₁),
      ← liftFun_comp h2 hcomp π₁ g, h1]
  · rw [liftPair_symm_snd, ← Function.comp_apply (f := liftFun h2 hcomp π₂),
      ← liftFun_comp h2 hcomp π₂ g, h2']

end Reconstruction

/-- Iterated tuple coding `(Fin (k + 1) → γ) ≃ γ` from a pairing bijection `p : γ × γ ≃ γ`,
peeling off the last coordinate via `Fin.init` / `Fin.last` / `Fin.snoc`. -/
def encodeEquiv {γ : Type*} (p : γ × γ ≃ γ) : ∀ (k : ℕ), (Fin (k + 1) → γ) ≃ γ
  | 0 =>
    { toFun := fun v => v 0
      invFun := fun x _ => x
      left_inv := fun v => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  | k + 1 =>
    { toFun := fun v => p (encodeEquiv p k (Fin.init v), v (Fin.last (k + 1)))
      invFun := fun z =>
        Fin.snoc (α := fun _ => γ) ((encodeEquiv p k).symm (p.symm z).1) (p.symm z).2
      left_inv := fun v => by
        simp only [Equiv.symm_apply_apply]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last _ _
        · rw [Fin.snoc_castSucc]; rfl
      right_inv := fun z => by
        have hinit : Fin.init (Fin.snoc (α := fun _ => γ)
            ((encodeEquiv p k).symm (p.symm z).1) (p.symm z).2) =
            (encodeEquiv p k).symm (p.symm z).1 := by
          funext j; exact Fin.snoc_castSucc _ _ j
        have hlast : Fin.snoc (α := fun _ => γ)
            ((encodeEquiv p k).symm (p.symm z).1) (p.symm z).2 (Fin.last (k + 1)) =
            (p.symm z).2 := Fin.snoc_last _ _
        simp only [hinit, hlast, Equiv.apply_symm_apply, Prod.mk.eta] }

/-- Coordinate decoding function `z ↦ (encodeEquiv p k)⁻¹(z)(i)`. -/
def coordProj {γ : Type*} (p : γ × γ ≃ γ) (k : ℕ) (i : Fin (k + 1)) (z : γ) : γ :=
  (encodeEquiv p k).symm z i

@[simp] theorem encodeEquiv_snoc {γ : Type*} (p : γ × γ ≃ γ) (k : ℕ)
    (v : Fin (k + 1) → γ) (x : γ) :
    encodeEquiv p (k + 1) (Fin.snoc (α := fun _ => γ) v x) = p (encodeEquiv p k v, x) := by
  have hinit : Fin.init (Fin.snoc (α := fun _ => γ) v x) = v := by
    funext j; exact Fin.snoc_castSucc _ _ j
  have hlast : Fin.snoc (α := fun _ => γ) v x (Fin.last (k + 1)) = x := Fin.snoc_last _ _
  change p (encodeEquiv p k (Fin.init (Fin.snoc (α := fun _ => γ) v x)),
    Fin.snoc (α := fun _ => γ) v x (Fin.last (k + 1))) = _
  rw [hinit, hlast]

/-- Coordinate re-encoding map `h_σ : γ → γ` induced by `σ : Fin (n + 1) → Fin (m + 1)`. -/
def reCode {γ : Type*} (p : γ × γ ≃ γ) {n m : ℕ} (σ : Fin (n + 1) → Fin (m + 1)) (z : γ) : γ :=
  encodeEquiv p n (fun i => coordProj p m (σ i) z)

theorem reCode_encode {γ : Type*} (p : γ × γ ≃ γ) {n m : ℕ}
    (σ : Fin (n + 1) → Fin (m + 1)) (v : Fin (m + 1) → γ) :
    reCode p σ (encodeEquiv p m v) = encodeEquiv p n (v ∘ σ) := by
  simp only [reCode, coordProj, Equiv.symm_apply_apply]
  rfl

/-- Helper: `A.J` commutes with finite intersections indexed by `Fin m`. -/
theorem map_iInter_fin {n : ℕ} (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ N) :
    ∀ (m : ℕ) (F : Fin m → Set (Fin n → α)),
      A.J n hn1 hnN (⋂ i : Fin m, F i) = ⋂ i : Fin m, A.J n hn1 hnN (F i)
  | 0, F => by simp [A.map_univ]
  | m + 1, F => by
    have hsplitL : (⋂ i : Fin (m + 1), F i) = F 0 ∩ ⋂ i : Fin m, F i.succ := by
      ext v; simp [Fin.forall_fin_succ]
    have hsplitR : (⋂ i : Fin (m + 1), A.J n hn1 hnN (F i)) =
        A.J n hn1 hnN (F 0) ∩ ⋂ i : Fin m, A.J n hn1 hnN (F i.succ) := by
      ext v; simp [Fin.forall_fin_succ]
    rw [hsplitL, hsplitR, A.map_inter, map_iInter_fin hn1 hnN m (fun i => F i.succ)]

section Reconstruction2

variable {A} (h2 : (2 : ℕ∞) ≤ N) (hcomp : A.SatisfiesComp h2)
include hcomp

theorem liftFun_coordProj (p : α × α ≃ α) : ∀ (k : ℕ) (i : Fin (k + 1)),
    liftFun h2 hcomp (coordProj p k i) = coordProj (liftPair h2 hcomp p) k i
  | 0, i => by
    have h0 : coordProj p 0 i = id := rfl
    have h0' : coordProj (liftPair h2 hcomp p) 0 i = id := rfl
    rw [h0, h0', liftFun_id h2 hcomp]
  | k + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hl : coordProj p (k + 1) (Fin.last (k + 1)) = Prod.snd ∘ p.symm := by
        funext z; exact Fin.snoc_last (α := fun _ => α) _ _
      have hl' : coordProj (liftPair h2 hcomp p) (k + 1) (Fin.last (k + 1)) =
          Prod.snd ∘ (liftPair h2 hcomp p).symm := by
        funext z; exact Fin.snoc_last (α := fun _ => β) _ _
      rw [hl, hl']
      funext z; exact (liftPair_symm_snd h2 hcomp p z).symm
    · have hc : coordProj p (k + 1) j.castSucc = coordProj p k j ∘ (Prod.fst ∘ p.symm) := by
        funext z; exact Fin.snoc_castSucc (α := fun _ => α) _ _ j
      have hc' : coordProj (liftPair h2 hcomp p) (k + 1) j.castSucc =
          coordProj (liftPair h2 hcomp p) k j ∘ (Prod.fst ∘ (liftPair h2 hcomp p).symm) := by
        funext z; exact Fin.snoc_castSucc (α := fun _ => β) _ _ j
      rw [hc, hc', liftFun_comp h2 hcomp, liftFun_coordProj p k j]
      funext z; simp [liftPair_symm_fst]

theorem liftFun_encodeTuple (p : α × α ≃ α) : ∀ (k : ℕ) (g : Fin (k + 1) → α → α) (z : β),
    liftFun h2 hcomp (fun x => encodeEquiv p k (fun i => g i x)) z =
      encodeEquiv (liftPair h2 hcomp p) k (fun i => liftFun h2 hcomp (g i) z)
  | 0, g, z => rfl
  | k + 1, g, z => by
    change liftFun h2 hcomp
      (fun x => p (encodeEquiv p k (fun j => g j.castSucc x), g (Fin.last (k + 1)) x)) z = _
    rw [liftFun_pair h2 hcomp p _ (g (Fin.last (k + 1))) z,
      liftFun_encodeTuple p k (fun j => g j.castSucc) z]
    rfl

theorem liftFun_reCode (p : α × α ≃ α) {n m : ℕ} (σ : Fin (n + 1) → Fin (m + 1)) :
    liftFun h2 hcomp (reCode p σ) = reCode (liftPair h2 hcomp p) σ := by
  funext z
  unfold reCode
  rw [liftFun_encodeTuple h2 hcomp p n (fun i => coordProj p m (σ i)) z]
  congr 1; funext i
  exact congrFun (liftFun_coordProj h2 hcomp p m (σ i)) z

/-- Coded `n`-ary map `J^c_n(X) = {v | p̃_n(v) ∈ J₁ (p_n '' X)}` for `n ≥ 1`. -/
def codedJ (p : α × α ≃ α) (n : ℕ) (hn1 : 1 ≤ n) (X : Set (Fin n → α)) : Set (Fin n → β) :=
  match n, hn1, X with
  | k + 1, _, X =>
    (encodeEquiv (liftPair h2 hcomp p) k) ⁻¹'
      (A.J1 (le_trans (by decide) h2) (encodeEquiv p k '' X))

/-- **B.4 (Agreement at arity 1):** `J^c₁ = J₁`. -/
theorem codedJ_one (p : α × α ≃ α) (X : Set (Fin 1 → α)) :
    codedJ h2 hcomp p 1 le_rfl X = A.J 1 le_rfl (le_trans (by decide) h2) X := by
  have him : encodeEquiv p 0 '' X = fromUn X := by
    ext x
    simp only [mem_image, fromUn, mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have heq : (fun _ : Fin 1 => encodeEquiv p 0 v) = v := by funext i; fin_cases i; rfl
      rwa [heq]
    · intro hx; exact ⟨fun _ => x, hx, rfl⟩
  ext v
  simp only [codedJ, mem_preimage, him, J1]
  rw [toUn_fromUn]
  simp only [fromUn, mem_setOf_eq]
  have hv : (fun _ : Fin 1 => encodeEquiv (liftPair h2 hcomp p) 0 v) = v := by
    funext i; fin_cases i; rfl
  rw [hv]

/-- **B.4 (Agreement at arity 2):** `J^c₂ = J₂`. -/
theorem codedJ_two (p : α × α ≃ α) (X : Set (Fin 2 → α)) :
    codedJ h2 hcomp p 2 (by omega) X = A.J 2 (by omega) h2 X := by
  let R : Set (α × α) := fromBin X
  let π₁ : α → α := Prod.fst ∘ p.symm
  let π₂ : α → α := Prod.snd ∘ p.symm
  have hX : toBin R = X := toBin_fromBin X
  have him : encodeEquiv p 1 '' X = p '' R := by
    ext z
    simp only [mem_image, R, fromBin, mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(v 0, v 1), ?_, rfl⟩
      have hv' : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      rwa [hv']
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨![a, b], hab, rfl⟩
  have hR : R = relComp (relConv (relGraph π₁)) (relComp (relDiag (p '' R)) (relGraph π₂)) := by
    ext ⟨a, b⟩
    simp only [relComp, relConv, relGraph, relDiag, mem_setOf_eq, mem_image, π₁, π₂,
      Function.comp_apply]
    constructor
    · intro hab
      exact ⟨p (a, b), by simp, p (a, b), ⟨rfl, ⟨(a, b), hab, rfl⟩⟩, by simp⟩
    · rintro ⟨z, hz1, w, ⟨rfl, ⟨⟨a', b'⟩, hab', rfl⟩⟩, hz2⟩
      simp only [Equiv.symm_apply_apply] at hz1 hz2
      subst hz1; subst hz2; exact hab'
  have hJ := congrArg (A.J2 h2) hR
  rw [hcomp, hcomp, A.J2_conv h2, A.J2_diag h2] at hJ
  ext v
  have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have hmem := Set.ext_iff.1 hJ (v 0, v 1)
  simp only [relComp, relConv, relDiag, mem_setOf_eq, liftFun_spec h2 hcomp] at hmem
  have hlhs : (v 0, v 1) ∈ A.J2 h2 R ↔ v ∈ A.J 2 (by omega) h2 X := by
    simp only [J2, fromBin, mem_setOf_eq, hX, hv]
  rw [hlhs] at hmem
  simp only [codedJ, mem_preimage, him]
  rw [hmem]
  have henc : encodeEquiv (liftPair h2 hcomp p) 1 v = liftPair h2 hcomp p (v 0, v 1) := rfl
  rw [henc]
  constructor
  · intro hv'
    refine ⟨liftPair h2 hcomp p (v 0, v 1), ?_, liftPair h2 hcomp p (v 0, v 1), ⟨rfl, hv'⟩, ?_⟩
    · rw [← liftPair_symm_fst h2 hcomp p]; simp
    · rw [← liftPair_symm_snd h2 hcomp p]; simp
  · rintro ⟨z, hz1, w, ⟨rfl, hz⟩, hz2⟩
    have hz_eq : z = liftPair h2 hcomp p (v 0, v 1) := by
      apply (liftPair h2 hcomp p).symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext (by rw [liftPair_symm_fst]; exact hz1)
        (by rw [liftPair_symm_snd]; exact hz2)
    rw [← hz_eq]; exact hz

/-- **Theorem B (Part 1, `R10-I-1.md` §5):** Given any binary API satisfying (T7) and a pairing
bijection `p : α × α ≃ α`, the coded family `J^c` is an all-arity API (`N = ⊤`) satisfying
(T1)–(T5) at every arity `n ≥ 1`. -/
noncomputable def reconstructAPI (p : α × α ≃ α) : ArityAPI α β ⊤ where
  J n hn1 _ X := codedJ h2 hcomp p n hn1 X
  map_univ n hn1 _ := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [codedJ, Equiv.image_eq_preimage_symm, preimage_univ,
        A.J1_univ (le_trans (by decide) h2)]
  map_compl n hn1 _ X := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [codedJ, Equiv.image_compl, A.J1_compl (le_trans (by decide) h2), preimage_compl]
  map_union n hn1 _ X Y := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [codedJ, image_union, A.J1_union (le_trans (by decide) h2), preimage_union]
  map_pullback {n m} hn1 hm1 _ _ σ X := by
    cases n with
    | zero => omega
    | succ k =>
      cases m with
      | zero => omega
      | succ l =>
        have hpre : encodeEquiv p l '' pullback σ X =
            (reCode p σ) ⁻¹' (encodeEquiv p k '' X) := by
          ext z
          simp only [mem_image, pullback, mem_setOf_eq, mem_preimage]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨v ∘ σ, hv, (reCode_encode p σ v).symm⟩
          · rintro ⟨u, hu, heq⟩
            refine ⟨(encodeEquiv p l).symm z, ?_, Equiv.apply_symm_apply _ _⟩
            have h1 : encodeEquiv p k ((encodeEquiv p l).symm z ∘ σ) = encodeEquiv p k u := by
              rw [← reCode_encode p σ ((encodeEquiv p l).symm z), Equiv.apply_symm_apply]
              exact heq.symm
            rw [(encodeEquiv p k).injective h1]; exact hu
        ext v
        simp only [codedJ, mem_preimage]
        rw [hpre, J1_preimage h2 hcomp (reCode p σ), liftFun_reCode h2 hcomp p σ]
        simp only [mem_preimage, pullback, mem_setOf_eq,
          reCode_encode (liftPair h2 hcomp p) σ v]
  map_id _ := by
    rw [codedJ_two h2 hcomp p, A.map_id h2]
  map_proj {n} hn1 _ X := by
    cases n with
    | zero => omega
    | succ k =>
      have him : encodeEquiv p k '' proj X =
          (Prod.fst ∘ p.symm) '' (encodeEquiv p (k + 1) '' X) := by
        ext a
        simp only [mem_image, proj, mem_setOf_eq, Function.comp_apply]
        constructor
        · rintro ⟨v, ⟨x, hvx⟩, rfl⟩
          refine ⟨encodeEquiv p (k + 1) (Fin.snoc (α := fun _ => α) v x),
            ⟨Fin.snoc (α := fun _ => α) v x, hvx, rfl⟩, ?_⟩
          rw [encodeEquiv_snoc, Equiv.symm_apply_apply]
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨Fin.init w, ⟨w (Fin.last (k + 1)), ?_⟩, ?_⟩
          · have hw' : Fin.snoc (α := fun _ => α) (Fin.init w) (w (Fin.last (k + 1))) = w := by
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · exact Fin.snoc_last _ _
              · rw [Fin.snoc_castSucc]; rfl
            rwa [hw']
          · change encodeEquiv p k (Fin.init w) =
              (p.symm (p (encodeEquiv p k (Fin.init w), w (Fin.last (k + 1))))).1
            rw [Equiv.symm_apply_apply]
      ext v
      simp only [codedJ, mem_preimage]
      rw [him, J1_image h2 hcomp (Prod.fst ∘ p.symm)]
      simp only [proj, mem_setOf_eq, mem_image]
      constructor
      · rintro ⟨z, hz, hzv⟩
        refine ⟨((liftPair h2 hcomp p).symm z).2, ?_⟩
        rw [mem_preimage, encodeEquiv_snoc, ← hzv, ← liftPair_symm_fst h2 hcomp p z, Prod.mk.eta,
          Equiv.apply_symm_apply]
        exact hz
      · rintro ⟨x, hx⟩
        refine ⟨encodeEquiv (liftPair h2 hcomp p) (k + 1) (Fin.snoc (α := fun _ => β) v x), hx, ?_⟩
        rw [← liftPair_symm_fst h2 hcomp p, encodeEquiv_snoc, Equiv.symm_apply_apply]
  map_lt _ := by
    rw [codedJ_two h2 hcomp p, A.map_lt h2]

theorem reconstruct_agree_one (p : α × α ≃ α) :
    (reconstructAPI h2 hcomp p).J1 (by decide) = A.J1 (le_trans (by decide) h2) := by
  ext Y x
  simp only [J1, fromUn, mem_setOf_eq, reconstructAPI, codedJ_one h2 hcomp p]

theorem reconstruct_agree_two (p : α × α ≃ α) :
    (reconstructAPI h2 hcomp p).J2 (by decide) = A.J2 h2 := by
  ext R ⟨x, y⟩
  simp only [J2, fromBin, mem_setOf_eq, reconstructAPI, codedJ_two h2 hcomp p]

end Reconstruction2

/-- **Theorem B (Part 2, `R10-I-1.md` §5):** For any arity-`N` API `A` with `3 ≤ N` and any
arity `1 ≤ n` with `n + 1 ≤ N`, `A.J n` coincides identically with the reconstructed coded map
`(reconstructAPI ...).J n`. -/
theorem agree_below_top (h3 : (3 : ℕ∞) ≤ N) (p : α × α ≃ α)
    {n : ℕ} (hn1 : 1 ≤ n) (hn1N : ((n + 1 : ℕ) : ℕ∞) ≤ N) (X : Set (Fin n → α)) :
    A.J n hn1 (le_trans (by norm_cast; omega) hn1N) X =
      (reconstructAPI (le_trans (by decide) h3) (A.comp_of_arity_three h3) p).J n hn1 le_top X := by
  have h2' : (2 : ℕ∞) ≤ N := le_trans (by decide) h3
  have h1' : (1 : ℕ∞) ≤ N := le_trans (by decide) h2'
  have hcomp' : A.SatisfiesComp h2' := A.comp_of_arity_three h3
  cases n with
  | zero => omega
  | succ k =>
    let σ : Fin (k + 1) → Fin 2 → Fin (k + 2) := fun i => ![Fin.last (k + 1), i.castSucc]
    let Gα : Set (Fin (k + 2) → α) :=
      ⋂ i : Fin (k + 1), pullback (σ i) (toBin (relGraph (coordProj p k i)))
    let Gβ : Set (Fin (k + 2) → β) :=
      ⋂ i : Fin (k + 1), pullback (σ i) (toBin (relGraph (coordProj (liftPair h2' hcomp' p) k i)))
    have hGα : ∀ w : Fin (k + 2) → α, w ∈ Gα ↔ encodeEquiv p k (Fin.init w) = w (Fin.last (k + 1)) := by
      intro w
      simp only [Gα, mem_iInter, pullback, toBin, relGraph, mem_setOf_eq, σ, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, coordProj]
      constructor
      · intro hw
        apply (encodeEquiv p k).symm.injective
        rw [Equiv.symm_apply_apply]
        funext i; exact (hw i).symm
      · intro hw i
        rw [← hw, Equiv.symm_apply_apply]; rfl
    have hGβ : ∀ w : Fin (k + 2) → β, w ∈ Gβ ↔
        encodeEquiv (liftPair h2' hcomp' p) k (Fin.init w) = w (Fin.last (k + 1)) := by
      intro w
      simp only [Gβ, mem_iInter, pullback, toBin, relGraph, mem_setOf_eq, σ, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, coordProj]
      constructor
      · intro hw
        apply (encodeEquiv (liftPair h2' hcomp' p) k).symm.injective
        rw [Equiv.symm_apply_apply]
        funext i; exact (hw i).symm
      · intro hw i
        rw [← hw, Equiv.symm_apply_apply]; rfl
    have hJG : A.J (k + 2) (by omega) hn1N Gα = Gβ := by
      simp only [Gα, Gβ]
      rw [A.map_iInter_fin (by omega) hn1N]
      congr 1; funext i
      rw [A.map_pullback (n := 2) (m := k + 2) (by omega) (by omega) h2' hn1N (σ i)]
      congr 1
      ext u
      have hu : ![u 0, u 1] = u := by funext j; fin_cases j <;> rfl
      have hspec := liftFun_spec h2' hcomp' (coordProj p k i) (u 0) (u 1)
      rw [liftFun_coordProj h2' hcomp' p k i] at hspec
      simp only [J2, fromBin, mem_setOf_eq, hu] at hspec
      simpa [toBin, relGraph] using hspec
    let last1 : Fin 1 → Fin (k + 2) := fun _ => Fin.last (k + 1)
    have hXproj : proj (Gα ∩ pullback last1 (toUn (encodeEquiv p k '' X))) = X := by
      ext v
      simp only [proj, mem_inter_iff, mem_setOf_eq, hGα, pullback, toUn, last1, Function.comp_apply]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        have hinit : Fin.init (Fin.snoc (α := fun _ => α) v z) = v := by
          funext j; exact Fin.snoc_castSucc _ _ j
        have hlast : Fin.snoc (α := fun _ => α) v z (Fin.last (k + 1)) = z := Fin.snoc_last _ _
        rw [hinit, hlast] at hz1
        rw [hlast] at hz2
        obtain ⟨u, hu, huz⟩ := hz2
        have hvu : u = v := (encodeEquiv p k).injective (huz.trans hz1.symm)
        rwa [← hvu]
      · intro hv
        refine ⟨encodeEquiv p k v, ?_, ?_⟩
        · have hinit : Fin.init (Fin.snoc (α := fun _ => α) v (encodeEquiv p k v)) = v := by
            funext j; exact Fin.snoc_castSucc _ _ j
          rw [hinit, Fin.snoc_last]
        · rw [Fin.snoc_last]; exact ⟨v, hv, rfl⟩
    have hstep := congrArg (A.J (k + 1) (by omega) (le_trans (by norm_cast; omega) hn1N)) hXproj.symm
    rw [A.map_proj (n := k + 1) (by omega) hn1N, A.map_inter, hJG,
      A.map_pullback (n := 1) (m := k + 2) le_rfl (by omega) h1' hn1N last1] at hstep
    rw [hstep]
    ext v
    simp only [proj, mem_inter_iff, mem_setOf_eq, hGβ, pullback, last1, reconstructAPI, codedJ,
      mem_preimage, J1, fromUn]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have hinit : Fin.init (Fin.snoc (α := fun _ => β) v z) = v := by
        funext j; exact Fin.snoc_castSucc _ _ j
      have hlast : Fin.snoc (α := fun _ => β) v z (Fin.last (k + 1)) = z := Fin.snoc_last _ _
      rw [hinit, hlast] at hz1
      have hfun : (fun _ : Fin 1 => encodeEquiv (liftPair h2' hcomp' p) k v) =
          (Fin.snoc (α := fun _ => β) v z ∘ fun _ : Fin 1 => Fin.last (k + 1)) := by
        funext j; change encodeEquiv (liftPair h2' hcomp' p) k v =
          Fin.snoc (α := fun _ => β) v z (Fin.last (k + 1))
        rw [hlast, hz1]
      rwa [hfun]
    · intro hv
      refine ⟨encodeEquiv (liftPair h2' hcomp' p) k v, ?_, ?_⟩
      · have hinit : Fin.init (Fin.snoc (α := fun _ => β) v
            (encodeEquiv (liftPair h2' hcomp' p) k v)) = v := by
          funext j; exact Fin.snoc_castSucc _ _ j
        rw [hinit, Fin.snoc_last]
      · have hfun : (Fin.snoc (α := fun _ => β) v (encodeEquiv (liftPair h2' hcomp' p) k v) ∘
            fun _ : Fin 1 => Fin.last (k + 1)) =
            (fun _ : Fin 1 => encodeEquiv (liftPair h2' hcomp' p) k v) := by
          funext j; exact Fin.snoc_last _ _
        rwa [hfun]

/-- **Theorem B (Part 3, `R10-I-1.md` §5):** An all-arity API (`N = ⊤`) over a domain with
pairing is uniquely determined at every arity `n ≥ 1` by its binary part `J₂`. -/
theorem all_arity_unique (p : α × α ≃ α) (A₁ A₂ : ArityAPI α β ⊤)
    (hJ2 : A₁.J2 (by decide) = A₂.J2 (by decide))
    {n : ℕ} (hn1 : 1 ≤ n) (X : Set (Fin n → α)) :
    A₁.J n hn1 le_top X = A₂.J n hn1 le_top X := by
  have h1 := A₁.agree_below_top (by decide) p hn1 le_top X
  have h2 := A₂.agree_below_top (by decide) p hn1 le_top X
  rw [h1, h2]
  have hJ1 : A₁.J1 (by decide) = A₂.J1 (by decide) := by
    ext Y x
    have hd := congrArg (fun f => (x, x) ∈ f (relDiag Y)) hJ2
    rw [A₁.J2_diag (by decide), A₂.J2_diag (by decide)] at hd
    simpa [relDiag] using hd
  cases n with
  | zero => omega
  | succ k =>
    have h2top : (2 : ℕ∞) ≤ ⊤ := le_top
    have hc1 : A₁.SatisfiesComp h2top := A₁.comp_of_arity_three (by decide)
    have hc2 : A₂.SatisfiesComp h2top := A₂.comp_of_arity_three (by decide)
    have hl : ∀ h : α → α, liftFun h2top hc1 h = liftFun h2top hc2 h := by
      intro h; funext x
      rw [← liftFun_spec h2top hc1 h x, hJ2, liftFun_spec h2top hc2 h x]
    have hp : liftPair h2top hc1 p = liftPair h2top hc2 p := by
      apply Equiv.symm_bijective.injective
      ext z
      · exact congrFun (hl (Prod.fst ∘ p.symm)) z
      · exact congrFun (hl (Prod.snd ∘ p.symm)) z
    simp only [reconstructAPI, codedJ, hp, hJ1]

end ArityAPI

/-- An Arity-`N` ordinal powerset API on `Set.Iio κ → Set.Iio μ`, adding `(T6)` (initial
segments fixed: `J₁ (Iio β) = Iio β` for `β < κ`). -/
structure OrdinalAPI (κ μ : Ordinal.{0}) (N : ℕ∞) extends ArityAPI (Set.Iio κ) (Set.Iio μ) N where
  map_init : ∀ (h1 : (1 : ℕ∞) ≤ N) (β : Set.Iio κ),
    toArityAPI.J1 h1 {x : Set.Iio κ | x.1 < β.1} = {y : Set.Iio μ | y.1 < β.1}

/-- Every infinite cardinal `κ` admits a pairing bijection on `Set.Iio κ` (via `κ * κ = κ`). -/
theorem exists_pairing_Iio_cardinal {κ : Ordinal.{0}} (hinf : Cardinal.aleph0.{0} ≤ κ.card) :
    Nonempty (Set.Iio κ × Set.Iio κ ≃ Set.Iio κ) := by
  have hmk : Cardinal.mk (Set.Iio κ) = Cardinal.lift.{1, 0} κ.card := Cardinal.mk_Iio_ordinal κ
  have hinf' : Cardinal.aleph0.{1} ≤ Cardinal.lift.{1, 0} κ.card := by
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.2 hinf
  have hprod : Cardinal.mk (Set.Iio κ × Set.Iio κ) = Cardinal.mk (Set.Iio κ) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hmk, Cardinal.mul_eq_self hinf']
  exact Cardinal.eq.1 hprod

/-! ### §4. Theorem A: Binary Duplicated-Seed Counterexample (`R10-I-1.md` §4) -/

section DuplicatedSeed

/-- The successor graph `{(x, y) | y = x + 1}` on `Set.Iio γ`. -/
def succRel (γ : Ordinal.{0}) : Set (Set.Iio γ × Set.Iio γ) :=
  {p | p.2.1 = p.1.1 + 1}

/-- Characterizing `y = x + 1` in `Set.Iio γ` as `x < y ∧ ¬∃ z < γ, x < z ∧ z < y`. -/
theorem succRel_eq_inter_compl_comp (γ : Ordinal.{0}) :
    succRel γ = relLt (Set.Iio γ) ∩ (relComp (relLt (Set.Iio γ)) (relLt (Set.Iio γ)))ᶜ := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [succRel, relLt, relComp, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
  constructor
  · intro h
    refine ⟨show x < y by rw [h]; exact Order.lt_succ x, ?_⟩
    rintro ⟨⟨z, hz⟩, hxz, hzy⟩
    have hxz' : x < z := hxz
    have hzy' : z < y := hzy
    rw [h] at hzy'
    exact not_lt_of_ge (Order.succ_le_of_lt hxz') hzy'
  · rintro ⟨hxy, hno⟩
    have hxy' : x < y := hxy
    have hle : x + 1 ≤ y := Order.succ_le_of_lt hxy'
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h.symm
    · exfalso
      exact hno ⟨⟨x + 1, lt_trans hlt hy⟩, Order.lt_succ x, hlt⟩

/-- **Arity-3 definability of successor:** Every arity-`N` API (`N ≥ 3`) on ordinals sends the
successor graph `succRel κ` to `succRel μ`. -/
theorem arity_three_preserves_succ {κ μ : Ordinal.{0}} {N : ℕ∞}
    (A : ArityAPI (Set.Iio κ) (Set.Iio μ) N) (h3 : (3 : ℕ∞) ≤ N) :
    A.J2 (le_trans (by decide) h3) (succRel κ) = succRel μ := by
  have h2 : (2 : ℕ∞) ≤ N := le_trans (by decide) h3
  rw [succRel_eq_inter_compl_comp κ, A.J2_inter h2, A.J2_compl h2,
    A.comp_of_arity_three h3, A.J2_lt h2, ← succRel_eq_inter_compl_comp μ]

/-- Ordinal even/odd parity: `0` and limit ordinals are even (`true`), successors flip parity. -/
noncomputable def ordParity : Ordinal.{0} → Bool :=
  fun o => Ordinal.limitRecOn o true (fun _ ih => !ih) (fun _ _ _ => true)

theorem ordParity_succ (o : Ordinal.{0}) : ordParity (o + 1) = !(ordParity o) := by
  unfold ordParity
  exact Ordinal.limitRecOn_add_one _ _ _ _

/-- The set of even ordinals below `κ`. -/
def evenSet (κ : Ordinal.{0}) : Set (Set.Iio κ) :=
  {x | ordParity x.1 = true}

/-- In any arity-`N` API (`N ≥ 3`) on ordinals with `κ` closed under `+ 1`, `J₁` alternates
membership of `evenSet κ` across every successor pair `(x, x + 1)` below `μ`. -/
theorem arity_three_evenSet_alternates {κ μ : Ordinal.{0}} {N : ℕ∞}
    (A : ArityAPI (Set.Iio κ) (Set.Iio μ) N) (h3 : (3 : ℕ∞) ≤ N)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (x : Set.Iio μ) (hx1 : x.1 + 1 < μ) :
    x ∈ A.J1 (le_trans (by decide) h3) (evenSet κ) ↔
      ⟨x.1 + 1, hx1⟩ ∉ A.J1 (le_trans (by decide) h3) (evenSet κ) := by
  have h2 : (2 : ℕ∞) ≤ N := le_trans (by decide) h3
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by decide) h2
  have hcomp : A.SatisfiesComp h2 := A.comp_of_arity_three h3
  let s : Set.Iio κ → Set.Iio κ := fun a => ⟨a.1 + 1, hκ_succ a.1 a.2⟩
  have hs_graph : relGraph s = succRel κ := by
    ext ⟨a, b⟩
    simp only [relGraph, succRel, mem_setOf_eq, s, Subtype.ext_iff]
    exact eq_comm
  have hs_lift : ArityAPI.liftFun h2 hcomp s x = ⟨x.1 + 1, hx1⟩ := by
    rw [← ArityAPI.liftFun_spec h2 hcomp s x ⟨x.1 + 1, hx1⟩, hs_graph,
      arity_three_preserves_succ A h3]
    rfl
  have hpre : s ⁻¹' evenSet κ = (evenSet κ)ᶜ := by
    ext a
    simp only [mem_preimage, evenSet, mem_compl_iff, mem_setOf_eq, s, ordParity_succ]
    cases ordParity a.1 <;> simp
  have hJ := ArityAPI.J1_preimage (A := A) h2 hcomp s (evenSet κ)
  rw [hpre, A.J1_compl h1] at hJ
  have hx := Set.ext_iff.1 hJ x
  simp only [mem_compl_iff, mem_preimage, hs_lift] at hx
  exact ⟨fun h1 h2 => hx.2 h2 h1, fun h1 => by_contra fun h2 => h1 (hx.1 h2)⟩

/-- Collapse map `π : Set.Iio μ → Set.Iio μ` implementing `ρ ∘ θ⁻¹` for the duplicated-seed
construction: sends `κ + (n + 1) ↦ κ + n` for `n : ℕ` and fixes all other ordinals `< μ`. -/
noncomputable def dupCollapse {κ μ : Ordinal.{0}} (y : Set.Iio μ) : Set.Iio μ :=
  if h : ∃ n : ℕ, y.1 = κ + ((n : Ordinal.{0}) + 1) then
    ⟨κ + (h.choose : Ordinal.{0}), by
      have hy : y.1 = κ + ((h.choose : Ordinal.{0}) + 1) := h.choose_spec
      calc κ + (h.choose : Ordinal.{0}) < κ + ((h.choose : Ordinal.{0}) + 1) := by
            rw [← add_assoc]; exact Order.lt_succ _
        _ = y.1 := hy.symm
        _ < μ := y.2⟩
  else y

theorem dupCollapse_of_le {κ μ : Ordinal.{0}} {y : Set.Iio μ} (hy : y.1 ≤ κ) :
    dupCollapse (κ := κ) y = y := by
  unfold dupCollapse
  rw [dif_neg]
  rintro ⟨n, hn⟩
  have hpos : (0 : Ordinal.{0}) < (n : Ordinal.{0}) + 1 :=
    lt_of_le_of_lt zero_le (Order.lt_succ _)
  have hlt : κ < κ + ((n : Ordinal.{0}) + 1) := by
    simp [hpos]
  exact not_lt_of_ge hy (hn ▸ hlt)

theorem dupCollapse_of_add_succ {κ μ : Ordinal.{0}} (n : ℕ)
    (hn : κ + ((n : Ordinal.{0}) + 1) < μ) :
    (dupCollapse (κ := κ) ⟨κ + ((n : Ordinal.{0}) + 1), hn⟩).1 = κ + (n : Ordinal.{0}) := by
  unfold dupCollapse
  have hex : ∃ m : ℕ, κ + ((n : Ordinal.{0}) + 1) = κ + ((m : Ordinal.{0}) + 1) := ⟨n, rfl⟩
  rw [dif_pos hex]
  dsimp only
  have hspec := hex.choose_spec
  have h1 : (n : Ordinal.{0}) + 1 = (hex.choose : Ordinal.{0}) + 1 := add_left_cancel hspec
  have h2 : (n : Ordinal.{0}) = (hex.choose : Ordinal.{0}) := Order.succ_eq_succ_iff.1 h1
  rw [← h2]

theorem dupCollapse_of_ge_omega {κ μ : Ordinal.{0}} {y : Set.Iio μ} (hy : κ + ω ≤ y.1) :
    dupCollapse (κ := κ) y = y := by
  unfold dupCollapse
  rw [dif_neg]
  rintro ⟨n, hn⟩
  have hlt : κ + ((n : Ordinal.{0}) + 1) < κ + ω :=
    (add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1))
  exact not_lt_of_ge hy (hn ▸ hlt)

theorem dupCollapse_trichotomy {κ μ : Ordinal.{0}} (z : Set.Iio μ) :
    z.1 ≤ κ ∨ (∃ n : ℕ, z.1 = κ + ((n : Ordinal.{0}) + 1)) ∨ κ + ω ≤ z.1 := by
  by_cases h1 : z.1 ≤ κ
  · exact Or.inl h1
  · push Not at h1
    by_cases h2 : κ + ω ≤ z.1
    · exact Or.inr (Or.inr h2)
    · push Not at h2
      have hd : κ + (z.1 - κ) = z.1 := Ordinal.add_sub_cancel_of_le (le_of_lt h1)
      have hd_pos : 0 < z.1 - κ := by
        by_contra h0
        have hd0 : z.1 - κ = 0 := le_antisymm (not_lt.1 h0) zero_le
        rw [hd0, add_zero] at hd
        exact ne_of_gt h1 hd.symm
      have hd_lt : z.1 - κ < ω := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge ((add_le_add_iff_left κ).2 hge) (hd.symm ▸ h2)
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hd_lt
      cases m with
      | zero => rw [hm] at hd_pos; simp at hd_pos
      | succ n =>
        refine Or.inr (Or.inl ⟨n, ?_⟩)
        rw [← hd, hm]; push_cast; rfl

theorem dupCollapse_lt_iff {κ μ : Ordinal.{0}} (x y : Set.Iio μ)
    (hnot : ¬(x.1 = κ ∧ y.1 = κ + 1)) :
    (dupCollapse (κ := κ) x).1 < (dupCollapse (κ := κ) y).1 ↔ x.1 < y.1 := by
  rcases dupCollapse_trichotomy (κ := κ) x with hx1 | ⟨m, hxm⟩ | hx3 <;>
    rcases dupCollapse_trichotomy (κ := κ) y with hy1 | ⟨n, hyn⟩ | hy3
  · rw [dupCollapse_of_le hx1, dupCollapse_of_le hy1]
  · have hy' : y = ⟨κ + ((n : Ordinal.{0}) + 1), hyn ▸ y.2⟩ := Subtype.ext hyn
    rw [dupCollapse_of_le hx1, hy', dupCollapse_of_add_succ]
    have hxy : x.1 < κ + ((n : Ordinal.{0}) + 1) :=
      lt_of_le_of_lt hx1 (by
        have hpos : (0 : Ordinal.{0}) < (n : Ordinal.{0}) + 1 :=
          lt_of_le_of_lt zero_le (Order.lt_succ _)
        simp [hpos])
    simp only [hxy, iff_true]
    rcases eq_or_lt_of_le hx1 with hxk | hxk
    · cases n with
      | zero =>
        exfalso; apply hnot; exact ⟨hxk, by simpa using hyn⟩
      | succ n' =>
        rw [hxk]
        have hpos : (0 : Ordinal.{0}) < ((n' + 1 : ℕ) : Ordinal.{0}) := by
          exact_mod_cast Nat.succ_pos n'
        simp
    · exact lt_of_lt_of_le hxk le_self_add
  · rw [dupCollapse_of_le hx1, dupCollapse_of_ge_omega hy3]
  · have hx' : x = ⟨κ + ((m : Ordinal.{0}) + 1), hxm ▸ x.2⟩ := Subtype.ext hxm
    rw [hx', dupCollapse_of_add_succ, dupCollapse_of_le hy1]
    have h1 : ¬(κ + (m : Ordinal.{0}) < y.1) := not_lt_of_ge (le_trans hy1 le_self_add)
    have h2 : ¬(κ + ((m : Ordinal.{0}) + 1) < y.1) := not_lt_of_ge (le_trans hy1 le_self_add)
    simp [h1, h2]
  · have hx' : x = ⟨κ + ((m : Ordinal.{0}) + 1), hxm ▸ x.2⟩ := Subtype.ext hxm
    have hy' : y = ⟨κ + ((n : Ordinal.{0}) + 1), hyn ▸ y.2⟩ := Subtype.ext hyn
    rw [hx', hy', dupCollapse_of_add_succ, dupCollapse_of_add_succ]
    simp only [add_lt_add_iff_left]
    constructor
    · intro h
      have hmn : m < n := Nat.cast_lt.1 h
      have : (m + 1 : ℕ) < (n + 1 : ℕ) := Nat.succ_lt_succ hmn
      exact_mod_cast this
    · intro h
      have h' : ((m + 1 : ℕ) : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by
        simpa [Nat.cast_succ] using h
      have hmn : m < n := Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 h')
      exact_mod_cast hmn
  · have hx' : x = ⟨κ + ((m : Ordinal.{0}) + 1), hxm ▸ x.2⟩ := Subtype.ext hxm
    rw [hx', dupCollapse_of_add_succ, dupCollapse_of_ge_omega hy3]
    have h1 : κ + (m : Ordinal.{0}) < y.1 :=
      lt_of_lt_of_le ((add_lt_add_iff_left κ).2 (Ordinal.natCast_lt_omega0 m)) hy3
    have h2 : κ + ((m : Ordinal.{0}) + 1) < y.1 :=
      lt_of_lt_of_le ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 (m + 1))) hy3
    simp [h1, h2]
  · rw [dupCollapse_of_ge_omega hx3, dupCollapse_of_le hy1]
  · have hy' : y = ⟨κ + ((n : Ordinal.{0}) + 1), hyn ▸ y.2⟩ := Subtype.ext hyn
    rw [dupCollapse_of_ge_omega hx3, hy', dupCollapse_of_add_succ]
    have h1 : ¬(x.1 < κ + (n : Ordinal.{0})) :=
      not_lt_of_ge (le_trans (le_of_lt ((add_lt_add_iff_left κ).2 (Ordinal.natCast_lt_omega0 n))) hx3)
    have h2 : ¬(x.1 < κ + ((n : Ordinal.{0}) + 1)) :=
      not_lt_of_ge (le_trans (le_of_lt ((add_lt_add_iff_left κ).2
        (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)))) hx3)
    simp [h1, h2]
  · rw [dupCollapse_of_ge_omega hx3, dupCollapse_of_ge_omega hy3]

theorem dupCollapse_eq_iff {κ μ : Ordinal.{0}} (x y : Set.Iio μ)
    (hnot1 : ¬(x.1 = κ ∧ y.1 = κ + 1)) (hnot2 : ¬(x.1 = κ + 1 ∧ y.1 = κ)) :
    dupCollapse (κ := κ) x = dupCollapse (κ := κ) y ↔ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have hlt' := (dupCollapse_lt_iff x y hnot1).2 hlt
      rw [h] at hlt'; exact (lt_irrefl _ hlt').elim
    · exact Subtype.ext heq
    · have hgt' := (dupCollapse_lt_iff y x (fun ⟨h1, h2⟩ => hnot2 ⟨h2, h1⟩)).2 hgt
      rw [h] at hgt'; exact (lt_irrefl _ hgt').elim
  · rintro rfl; rfl

theorem dupCollapse_surjective {κ μ : Ordinal.{0}} (hκμ : κ + ω ≤ μ) (z : Set.Iio μ) :
    ∃ y : Set.Iio μ, dupCollapse (κ := κ) y = z := by
  by_cases h1 : z.1 < κ
  · exact ⟨z, dupCollapse_of_le (le_of_lt h1)⟩
  · push Not at h1
    by_cases h2 : κ + ω ≤ z.1
    · exact ⟨z, dupCollapse_of_ge_omega h2⟩
    · push Not at h2
      have hd : κ + (z.1 - κ) = z.1 := Ordinal.add_sub_cancel_of_le h1
      have hd_lt : z.1 - κ < ω := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge ((add_le_add_iff_left κ).2 hge) (hd.symm ▸ h2)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hd_lt
      have hn1 : κ + ((n : Ordinal.{0}) + 1) < μ :=
        lt_of_lt_of_le ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1))) hκμ
      refine ⟨⟨κ + ((n : Ordinal.{0}) + 1), hn1⟩, Subtype.ext ?_⟩
      rw [dupCollapse_of_add_succ, ← hn, hd]

/-- Ordered-product quantifier `(U ⊗ U)(R) := {x | {y | (x, y) ∈ R} ∈ U} ∈ U` for the ultrafilter
`U = {X | κ ∈ G.J1 X}` extracted from `G : OrdinalAPI κ μ ⊤`. -/
def seedProdU {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤) (hκμ : κ < μ)
    (R : Set (Set.Iio κ × Set.Iio κ)) : Prop :=
  ⟨κ, hκμ⟩ ∈ G.toArityAPI.J1 (by decide)
    {x : Set.Iio κ | ⟨κ, hκμ⟩ ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ R}}

/-- **Theorem A (Construction, `R10-I-1.md` §4):** Given any all-arity `OrdinalAPI κ μ ⊤` with
`κ` closed under `+ 1` and `κ + ω ≤ μ`, duplicating the seed `κ` at `κ + 1` with ordered-product
type `U ⊗ U` produces a genuine binary `OrdinalAPI κ μ 2` satisfying (T1)–(T6). -/
noncomputable def duplicatedSeedBinaryAPI {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ) : OrdinalAPI κ μ 2 := by
  have hκlt : κ < μ := lt_of_lt_of_le (by simp [Ordinal.omega0_pos]) hκμ
  have hκ1lt : κ + 1 < μ := lt_of_lt_of_le
    ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 1)) hκμ
  let κ0 : Set.Iio μ := ⟨κ, hκlt⟩
  let κ1 : Set.Iio μ := ⟨κ + 1, hκ1lt⟩
  have hκ01 : κ0 ≠ κ1 := by
    intro h; exact ne_of_lt (Order.lt_succ κ) (congrArg Subtype.val h)
  have hπ0 : dupCollapse (κ := κ) κ0 = κ0 := dupCollapse_of_le le_rfl
  have hπ1 : dupCollapse (κ := κ) κ1 = κ0 := Subtype.ext (by
    simpa [κ1, κ0] using dupCollapse_of_add_succ (κ := κ) (μ := μ) 0 (by simpa using hκ1lt))
  have hU_empty : κ0 ∉ G.toArityAPI.J1 (by decide) ∅ := by
    rw [G.toArityAPI.J1_empty]; exact Set.notMem_empty _
  have hU_compl : ∀ X, κ0 ∈ G.toArityAPI.J1 (by decide) Xᶜ ↔ κ0 ∉ G.toArityAPI.J1 (by decide) X := by
    intro X; rw [G.toArityAPI.J1_compl]; rfl
  have hU_union : ∀ X Y, κ0 ∈ G.toArityAPI.J1 (by decide) (X ∪ Y) ↔
      κ0 ∈ G.toArityAPI.J1 (by decide) X ∨ κ0 ∈ G.toArityAPI.J1 (by decide) Y := by
    intro X Y; rw [G.toArityAPI.J1_union]; rfl
  have hU_Iio : ∀ β : Set.Iio κ, κ0 ∉ G.toArityAPI.J1 (by decide) {x : Set.Iio κ | x.1 < β.1} := by
    intro β
    rw [G.map_init (by decide) β]
    exact not_lt_of_ge (le_of_lt (show β.1 < κ from β.2))
  have hprod_lt : seedProdU G hκlt (relLt (Set.Iio κ)) := by
    unfold seedProdU
    have heq : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ relLt (Set.Iio κ)}} =
        univ := by
      ext x
      simp only [mem_setOf_eq, mem_univ, iff_true]
      have hset : {y : Set.Iio κ | (x, y) ∈ relLt (Set.Iio κ)} =
          {y : Set.Iio κ | y.1 < x.1 + 1}ᶜ := by
        ext y; simp only [relLt, mem_setOf_eq, mem_compl_iff]
        exact ⟨fun h => not_lt_of_ge (Order.succ_le_of_lt (show x.1 < y.1 from h)),
          fun h => Order.succ_le_iff (a := x.1) (b := y.1) |>.1 (not_lt.1 h)⟩
      rw [hset, hU_compl]
      exact hU_Iio ⟨x.1 + 1, hκ_succ x.1 x.2⟩
    change κ0 ∈ G.toArityAPI.J1 (by decide) _
    rw [heq, G.toArityAPI.J1_univ]; trivial
  have hprod_id : ¬seedProdU G hκlt (relId (Set.Iio κ)) := by
    unfold seedProdU
    have heq : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ relId (Set.Iio κ)}} =
        ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hmem
      have hsub : {y : Set.Iio κ | (x, y) ∈ relId (Set.Iio κ)} ⊆ {y : Set.Iio κ | y.1 < x.1 + 1} := by
        intro y hy
        have hxy : x.1 = y.1 := congrArg Subtype.val hy
        change y.1 < x.1 + 1
        rw [← hxy]; exact Order.lt_succ x.1
      exact hU_Iio ⟨x.1 + 1, hκ_succ x.1 x.2⟩ (G.toArityAPI.J1_mono hsub hmem)
    change κ0 ∉ G.toArityAPI.J1 (by decide) _
    rw [heq]; exact hU_empty
  have hprod_compl : ∀ R, seedProdU G hκlt Rᶜ ↔ ¬seedProdU G hκlt R := by
    intro R
    unfold seedProdU
    have heq : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ Rᶜ}} =
        {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ R}}ᶜ := by
      ext x
      have hc : {y : Set.Iio κ | (x, y) ∈ Rᶜ} = {y : Set.Iio κ | (x, y) ∈ R}ᶜ := rfl
      change κ0 ∈ G.toArityAPI.J1 (by decide) {y | (x, y) ∈ Rᶜ} ↔
        κ0 ∉ G.toArityAPI.J1 (by decide) {y | (x, y) ∈ R}
      rw [hc, hU_compl]
    change κ0 ∈ G.toArityAPI.J1 (by decide) _ ↔ κ0 ∉ G.toArityAPI.J1 (by decide) _
    rw [heq, hU_compl]
  have hprod_union : ∀ R S, seedProdU G hκlt (R ∪ S) ↔ seedProdU G hκlt R ∨ seedProdU G hκlt S := by
    intro R S
    unfold seedProdU
    have heq : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ R ∪ S}} =
        {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ R}} ∪
        {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ S}} := by
      ext x
      have hu : {y : Set.Iio κ | (x, y) ∈ R ∪ S} =
          {y : Set.Iio κ | (x, y) ∈ R} ∪ {y : Set.Iio κ | (x, y) ∈ S} := rfl
      change κ0 ∈ G.toArityAPI.J1 (by decide) {y | (x, y) ∈ R ∪ S} ↔ _
      rw [hu, hU_union]; rfl
    change κ0 ∈ G.toArityAPI.J1 (by decide) _ ↔ _
    rw [heq, hU_union]
  have hprod_univ : seedProdU G hκlt univ := by
    unfold seedProdU
    change κ0 ∈ G.toArityAPI.J1 (by decide) {x | κ0 ∈ G.toArityAPI.J1 (by decide) univ}
    have hu : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) univ} = univ := by
      ext x; simp [G.toArityAPI.J1_univ]
    rw [hu, G.toArityAPI.J1_univ]; trivial
  have hprod_fst : ∀ Y : Set (Set.Iio κ),
      seedProdU G hκlt {p | p.1 ∈ Y} ↔ κ0 ∈ G.toArityAPI.J1 (by decide) Y := by
    intro Y
    unfold seedProdU
    have heq : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | (x, y) ∈ {p | p.1 ∈ Y}}} =
        Y := by
      ext x
      change κ0 ∈ G.toArityAPI.J1 (by decide) {y : Set.Iio κ | x ∈ Y} ↔ x ∈ Y
      by_cases hx : x ∈ Y
      · have hs : {y : Set.Iio κ | x ∈ Y} = univ := by ext y; simp [hx]
        rw [hs, G.toArityAPI.J1_univ]; simp [hx]
      · have hs : {y : Set.Iio κ | x ∈ Y} = ∅ := by ext y; simp [hx]
        rw [hs]; simp [hx, hU_empty]
    change κ0 ∈ G.toArityAPI.J1 (by decide) _ ↔ _
    rw [heq]
  have hprod_snd : ∀ Y : Set (Set.Iio κ),
      seedProdU G hκlt {p | p.2 ∈ Y} ↔ κ0 ∈ G.toArityAPI.J1 (by decide) Y := by
    intro Y
    unfold seedProdU
    change κ0 ∈ G.toArityAPI.J1 (by decide) {x | κ0 ∈ G.toArityAPI.J1 (by decide) Y} ↔ _
    by_cases hY : κ0 ∈ G.toArityAPI.J1 (by decide) Y
    · have hs : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) Y} = univ := by
        ext x; simp [hY]
      rw [hs, G.toArityAPI.J1_univ]; simp [hY]
    · have hs : {x : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) Y} = ∅ := by
        ext x; simp [hY]
      rw [hs]; simp [hY, hU_empty]
  let J'1 : Set (Fin 1 → Set.Iio κ) → Set (Fin 1 → Set.Iio μ) :=
    fun X => {v | dupCollapse (κ := κ) (v 0) ∈ G.toArityAPI.J1 (by decide) (fromUn X)}
  let J'2 : Set (Fin 2 → Set.Iio κ) → Set (Fin 2 → Set.Iio μ) :=
    fun X => {v |
      if v 0 = κ0 ∧ v 1 = κ1 then seedProdU G hκlt (fromBin X)
      else if v 0 = κ1 ∧ v 1 = κ0 then seedProdU G hκlt (relConv (fromBin X))
      else (dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)) ∈
        G.toArityAPI.J2 (by decide) (fromBin X)}
  refine
    { J := fun n hn1 hn2 X =>
        match n, hn1, hn2, X with
        | 1, _, _, X => J'1 X
        | 2, _, _, X => J'2 X
        | 0, hn1, _, _ => absurd hn1 (by omega)
        | n + 3, _, hn2, _ => absurd (show n + 3 ≤ 2 from by exact_mod_cast hn2) (by omega)
      map_univ := ?_
      map_compl := ?_
      map_union := ?_
      map_pullback := ?_
      map_id := ?_
      map_proj := ?_
      map_lt := ?_
      map_init := ?_ }
  · intro n hn1 hn2
    match n, hn1, hn2 with
    | 1, _, _ =>
      ext v; simp [J'1, fromUn, G.toArityAPI.J1_univ]
    | 2, _, _ =>
      ext v
      have hu : fromBin (univ : Set (Fin 2 → Set.Iio κ)) = univ := rfl
      have hcu : relConv (univ : Set (Set.Iio κ × Set.Iio κ)) = univ := rfl
      simp only [J'2, mem_setOf_eq, mem_univ, iff_true, hu, hcu, G.toArityAPI.J2_univ]
      split_ifs <;> simp [hprod_univ]
    | 0, hn1, _ => omega
    | n + 3, _, hn2 => exact absurd (show n + 3 ≤ 2 from by exact_mod_cast hn2) (by omega)
  · intro n hn1 hn2 X
    match n, hn1, hn2, X with
    | 1, _, _, X =>
      have hc : fromUn Xᶜ = (fromUn X)ᶜ := rfl
      ext v; simp [J'1, hc, G.toArityAPI.J1_compl]
    | 2, _, _, X =>
      have hc : fromBin Xᶜ = (fromBin X)ᶜ := rfl
      have hcc : relConv (fromBin X)ᶜ = (relConv (fromBin X))ᶜ := rfl
      ext v
      simp only [J'2, mem_compl_iff, mem_setOf_eq, hc, hcc, G.toArityAPI.J2_compl]
      split_ifs <;> simp [hprod_compl]
    | 0, hn1, _, _ => omega
    | n + 3, _, hn2, _ => exact absurd (show n + 3 ≤ 2 from by exact_mod_cast hn2) (by omega)
  · intro n hn1 hn2 X Y
    match n, hn1, hn2, X, Y with
    | 1, _, _, X, Y =>
      have hu : fromUn (X ∪ Y) = fromUn X ∪ fromUn Y := rfl
      ext v; simp [J'1, hu, G.toArityAPI.J1_union]
    | 2, _, _, X, Y =>
      have hu : fromBin (X ∪ Y) = fromBin X ∪ fromBin Y := rfl
      have hcu : relConv (fromBin X ∪ fromBin Y) = relConv (fromBin X) ∪ relConv (fromBin Y) := rfl
      ext v
      simp only [J'2, mem_union, mem_setOf_eq, hu, hcu, G.toArityAPI.J2_union]
      split_ifs <;> simp [hprod_union]
    | 0, hn1, _, _, _ => omega
    | n + 3, _, hn2, _, _ => exact absurd (show n + 3 ≤ 2 from by exact_mod_cast hn2) (by omega)
  · intro n m hn1 hm1 hn2 hm2 σ X
    match n, m, hn1, hm1, hn2, hm2, σ, X with
    | 1, 1, _, _, _, _, σ, X =>
      have hσ : σ = id := by funext i; fin_cases i; exact Fin.eq_zero (σ 0)
      subst hσ; ext v; simp [J'1, pullback]
    | 1, 2, _, _, _, _, σ, X =>
      have hσ_cases : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
      ext v
      change v ∈ J'2 (pullback σ X) ↔ (v ∘ σ) ∈ J'1 X
      simp only [J'2, J'1, mem_setOf_eq, Function.comp_apply]
      rcases hσ_cases with hσ0 | hσ0
      · have hfb : fromBin (pullback σ X) = {p | p.1 ∈ fromUn X} := by
          ext ⟨a, b⟩
          simp only [fromBin, pullback, fromUn, mem_setOf_eq]
          have hv : (![a, b] ∘ σ) = fun _ : Fin 1 => a := by
            funext i; fin_cases i; simp [hσ0]
          rw [hv]
        have hrc : relConv {p : Set.Iio κ × Set.Iio κ | p.1 ∈ fromUn X} = {p | p.2 ∈ fromUn X} := rfl
        rw [hfb, hrc]
        split_ifs with h01 h10
        · rw [hprod_fst, hσ0, h01.1, hπ0]
        · rw [hprod_snd, hσ0, h10.1, hπ1]
        · have hG := G.toArityAPI.map_pullback (n := 1) (m := 2) le_rfl (by omega) le_top le_top σ X
          have hv : ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) ↔
              (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) ∈
              G.toArityAPI.J 1 le_rfl le_top X :=
            Set.ext_iff.1 hG ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)]
          have hl : (dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)) ∈
              G.toArityAPI.J2 (by decide) {p | p.1 ∈ fromUn X} ↔
              ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) := by
            rw [← hfb, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
          rw [hl, hv, hσ0]
          have h1 : (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) =
              fun _ : Fin 1 => dupCollapse (κ := κ) (v 0) := by
            funext i; fin_cases i; simp [hσ0]
          rw [h1, ArityAPI.J1, fromUn, mem_setOf_eq, toUn_fromUn]
      · have hfb : fromBin (pullback σ X) = {p | p.2 ∈ fromUn X} := by
          ext ⟨a, b⟩
          simp only [fromBin, pullback, fromUn, mem_setOf_eq]
          have hv : (![a, b] ∘ σ) = fun _ : Fin 1 => b := by
            funext i; fin_cases i; simp [hσ0]
          rw [hv]
        have hrc : relConv {p : Set.Iio κ × Set.Iio κ | p.2 ∈ fromUn X} = {p | p.1 ∈ fromUn X} := rfl
        rw [hfb, hrc]
        split_ifs with h01 h10
        · rw [hprod_snd, hσ0, h01.2, hπ1]
        · rw [hprod_fst, hσ0, h10.2, hπ0]
        · have hG := G.toArityAPI.map_pullback (n := 1) (m := 2) le_rfl (by omega) le_top le_top σ X
          have hv : ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) ↔
              (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) ∈
              G.toArityAPI.J 1 le_rfl le_top X :=
            Set.ext_iff.1 hG ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)]
          have hl : (dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)) ∈
              G.toArityAPI.J2 (by decide) {p | p.2 ∈ fromUn X} ↔
              ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) := by
            rw [← hfb, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
          rw [hl, hv, hσ0]
          have h1 : (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) =
              fun _ : Fin 1 => dupCollapse (κ := κ) (v 1) := by
            funext i; fin_cases i; simp [hσ0]
          rw [h1, ArityAPI.J1, fromUn, mem_setOf_eq, toUn_fromUn]
    | 2, 1, _, _, _, _, σ, X =>
      have hσ : σ = fun _ => 0 := by funext i; exact Fin.eq_zero (σ i)
      subst hσ
      ext v
      change v ∈ J'1 (pullback (fun _ : Fin 2 => (0 : Fin 1)) X) ↔
        (v ∘ fun _ : Fin 2 => (0 : Fin 1)) ∈ J'2 X
      simp only [J'1, J'2, mem_setOf_eq, Function.comp_apply]
      have hne1 : ¬(v 0 = κ0 ∧ v 0 = κ1) := fun ⟨h1, h2⟩ => hκ01 (h1.symm.trans h2)
      have hne2 : ¬(v 0 = κ1 ∧ v 0 = κ0) := fun ⟨h1, h2⟩ => hκ01 (h2.symm.trans h1)
      rw [if_neg hne1, if_neg hne2]
      have hG := G.toArityAPI.map_pullback (n := 2) (m := 1) (by omega) le_rfl le_top le_top
        (fun _ : Fin 2 => (0 : Fin 1)) X
      have hv : (fun _ : Fin 1 => dupCollapse (κ := κ) (v 0)) ∈
          G.toArityAPI.J 1 le_rfl le_top (pullback (fun _ : Fin 2 => (0 : Fin 1)) X) ↔
          ((fun _ : Fin 1 => dupCollapse (κ := κ) (v 0)) ∘ fun _ : Fin 2 => (0 : Fin 1)) ∈
          G.toArityAPI.J 2 (by omega) le_top X :=
        Set.ext_iff.1 hG (fun _ : Fin 1 => dupCollapse (κ := κ) (v 0))
      have hl : dupCollapse (κ := κ) (v 0) ∈
          G.toArityAPI.J1 (by decide) (fromUn (pullback (fun _ : Fin 2 => (0 : Fin 1)) X)) ↔
          (fun _ : Fin 1 => dupCollapse (κ := κ) (v 0)) ∈
          G.toArityAPI.J 1 le_rfl le_top (pullback (fun _ : Fin 2 => (0 : Fin 1)) X) := by
        rw [ArityAPI.J1, fromUn, mem_setOf_eq, toUn_fromUn]
      rw [hl, hv]
      have h2eq : ((fun _ : Fin 1 => dupCollapse (κ := κ) (v 0)) ∘ fun _ : Fin 2 => (0 : Fin 1)) =
          ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 0)] := by
        funext i; fin_cases i <;> rfl
      rw [h2eq, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
    | 2, 2, _, _, _, _, σ, X =>
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).isLt; omega
      ext v
      change v ∈ J'2 (pullback σ X) ↔ (v ∘ σ) ∈ J'2 X
      simp only [J'2, mem_setOf_eq, Function.comp_apply]
      rcases h0 with hσ0 | hσ0 <;> rcases h1 with hσ1 | hσ1
      · have hdiag_fb : fromBin (pullback σ X) = {p | (p.1, p.1) ∈ fromBin X} := by
          ext ⟨a, b⟩; simp only [fromBin, pullback, mem_setOf_eq]
          have hv : (![a, b] ∘ σ) = ![a, a] := by funext i; fin_cases i <;> simp [hσ0, hσ1]
          rw [hv]
        have hrc : relConv {p : Set.Iio κ × Set.Iio κ | (p.1, p.1) ∈ fromBin X} =
            {p | (p.2, p.2) ∈ fromBin X} := rfl
        have hne1 : ¬(v (σ 0) = κ0 ∧ v (σ 1) = κ1) := by
          rw [hσ0, hσ1]; exact fun ⟨a, b⟩ => hκ01 (a.symm.trans b)
        have hne2 : ¬(v (σ 0) = κ1 ∧ v (σ 1) = κ0) := by
          rw [hσ0, hσ1]; exact fun ⟨a, b⟩ => hκ01 (b.symm.trans a)
        rw [if_neg hne1, if_neg hne2, hdiag_fb, hrc]
        have hdiag_G : κ0 ∈ G.toArityAPI.J1 (by decide) {x : Set.Iio κ | (x, x) ∈ fromBin X} ↔
            (κ0, κ0) ∈ G.toArityAPI.J2 (by decide) (fromBin X) := by
          have hG := G.toArityAPI.J2_diag (by decide) {x : Set.Iio κ | (x, x) ∈ fromBin X}
          have heq : relDiag {x : Set.Iio κ | (x, x) ∈ fromBin X} = relId (Set.Iio κ) ∩ fromBin X := by
            ext ⟨a, b⟩; simp only [relDiag, relId, mem_inter_iff, mem_setOf_eq]
            constructor
            · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
            · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
          rw [heq, G.toArityAPI.J2_inter, G.toArityAPI.J2_id] at hG
          have hmem := Set.ext_iff.1 hG (κ0, κ0)
          simpa [relDiag, relId] using hmem.symm
        split_ifs with h01 h10
        · change seedProdU G hκlt {p | p.1 ∈ {x : Set.Iio κ | (x, x) ∈ fromBin X}} ↔ _
          rw [hprod_fst, hdiag_G, hσ0, hσ1, h01.1, hπ0]
        · change seedProdU G hκlt {p | p.2 ∈ {x : Set.Iio κ | (x, x) ∈ fromBin X}} ↔ _
          rw [hprod_snd, hdiag_G, hσ0, hσ1, h10.1, hπ1]
        · have hG := G.toArityAPI.map_pullback (n := 2) (m := 2) (by omega) (by omega) le_top le_top σ X
          have hv : ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) ↔
              (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) ∈
              G.toArityAPI.J 2 (by omega) le_top X :=
            Set.ext_iff.1 hG ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)]
          have hl : (dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)) ∈
              G.toArityAPI.J2 (by decide) {p | (p.1, p.1) ∈ fromBin X} ↔
              ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) := by
            rw [← hdiag_fb, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
          rw [hl, hv, hσ0, hσ1]
          have h2eq : (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) =
              ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 0)] := by
            funext i; fin_cases i <;> simp [hσ0, hσ1]
          rw [h2eq, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
      · have hσ : σ = id := by funext i; fin_cases i <;> simp [hσ0, hσ1]
        subst hσ; rfl
      · have hfb : fromBin (pullback σ X) = relConv (fromBin X) := by
          ext ⟨a, b⟩; simp only [fromBin, pullback, relConv, mem_setOf_eq]
          have hv : (![a, b] ∘ σ) = ![b, a] := by funext i; fin_cases i <;> simp [hσ0, hσ1]
          rw [hv]
        have hrc : relConv (relConv (fromBin X)) = fromBin X := rfl
        rw [hfb, hrc, hσ0, hσ1]
        by_cases h01 : v 0 = κ0 ∧ v 1 = κ1
        · have h10' : v 1 = κ1 ∧ v 0 = κ0 := ⟨h01.2, h01.1⟩
          have h01' : ¬(v 1 = κ0 ∧ v 0 = κ1) := fun ⟨h, _⟩ => hκ01 (h.symm.trans h01.2)
          rw [if_pos h01, if_neg h01', if_pos h10']
        · by_cases h10 : v 0 = κ1 ∧ v 1 = κ0
          · have h01' : v 1 = κ0 ∧ v 0 = κ1 := ⟨h10.2, h10.1⟩
            rw [if_neg h01, if_pos h10, if_pos h01']
          · have h01' : ¬(v 1 = κ0 ∧ v 0 = κ1) := fun ⟨h1, h2⟩ => h10 ⟨h2, h1⟩
            have h10' : ¬(v 1 = κ1 ∧ v 0 = κ0) := fun ⟨h1, h2⟩ => h01 ⟨h2, h1⟩
            rw [if_neg h01, if_neg h10, if_neg h01', if_neg h10', G.toArityAPI.J2_conv]; rfl
      · have hdiag_fb : fromBin (pullback σ X) = {p | (p.2, p.2) ∈ fromBin X} := by
          ext ⟨a, b⟩; simp only [fromBin, pullback, mem_setOf_eq]
          have hv : (![a, b] ∘ σ) = ![b, b] := by funext i; fin_cases i <;> simp [hσ0, hσ1]
          rw [hv]
        have hrc : relConv {p : Set.Iio κ × Set.Iio κ | (p.2, p.2) ∈ fromBin X} =
            {p | (p.1, p.1) ∈ fromBin X} := rfl
        have hne1 : ¬(v (σ 0) = κ0 ∧ v (σ 1) = κ1) := by
          rw [hσ0, hσ1]; exact fun ⟨a, b⟩ => hκ01 (a.symm.trans b)
        have hne2 : ¬(v (σ 0) = κ1 ∧ v (σ 1) = κ0) := by
          rw [hσ0, hσ1]; exact fun ⟨a, b⟩ => hκ01 (b.symm.trans a)
        rw [if_neg hne1, if_neg hne2, hdiag_fb, hrc]
        have hdiag_G : κ0 ∈ G.toArityAPI.J1 (by decide) {x : Set.Iio κ | (x, x) ∈ fromBin X} ↔
            (κ0, κ0) ∈ G.toArityAPI.J2 (by decide) (fromBin X) := by
          have hG := G.toArityAPI.J2_diag (by decide) {x : Set.Iio κ | (x, x) ∈ fromBin X}
          have heq : relDiag {x : Set.Iio κ | (x, x) ∈ fromBin X} = relId (Set.Iio κ) ∩ fromBin X := by
            ext ⟨a, b⟩; simp only [relDiag, relId, mem_inter_iff, mem_setOf_eq]
            constructor
            · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
            · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
          rw [heq, G.toArityAPI.J2_inter, G.toArityAPI.J2_id] at hG
          have hmem := Set.ext_iff.1 hG (κ0, κ0)
          simpa [relDiag, relId] using hmem.symm
        split_ifs with h01 h10
        · change seedProdU G hκlt {p | p.2 ∈ {x : Set.Iio κ | (x, x) ∈ fromBin X}} ↔ _
          rw [hprod_snd, hdiag_G, hσ0, hσ1, h01.2, hπ1]
        · change seedProdU G hκlt {p | p.1 ∈ {x : Set.Iio κ | (x, x) ∈ fromBin X}} ↔ _
          rw [hprod_fst, hdiag_G, hσ0, hσ1, h10.2, hπ0]
        · have hG := G.toArityAPI.map_pullback (n := 2) (m := 2) (by omega) (by omega) le_top le_top σ X
          have hv : ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) ↔
              (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) ∈
              G.toArityAPI.J 2 (by omega) le_top X :=
            Set.ext_iff.1 hG ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)]
          have hl : (dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)) ∈
              G.toArityAPI.J2 (by decide) {p | (p.2, p.2) ∈ fromBin X} ↔
              ![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∈
              G.toArityAPI.J 2 (by omega) le_top (pullback σ X) := by
            rw [← hdiag_fb, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
          rw [hl, hv, hσ0, hσ1]
          have h2eq : (![dupCollapse (κ := κ) (v 0), dupCollapse (κ := κ) (v 1)] ∘ σ) =
              ![dupCollapse (κ := κ) (v 1), dupCollapse (κ := κ) (v 1)] := by
            funext i; fin_cases i <;> simp [hσ0, hσ1]
          rw [h2eq, ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin]
    | 0, _, hn1, _, _, _, _, _ => omega
    | _, 0, _, hm1, _, _, _, _ => omega
    | n + 3, _, _, _, hn2, _, _, _ => exact absurd (show n + 3 ≤ 2 from by exact_mod_cast hn2) (by omega)
    | _, m + 3, _, _, _, hm2, _, _ => exact absurd (show m + 3 ≤ 2 from by exact_mod_cast hm2) (by omega)
  · intro _
    ext v
    have hfb : fromBin (toBin (relId (Set.Iio κ))) = relId (Set.Iio κ) := fromBin_toBin _
    have hrc : relConv (relId (Set.Iio κ)) = relId (Set.Iio κ) := by ext ⟨a, b⟩; exact eq_comm
    change v ∈ J'2 (toBin (relId (Set.Iio κ))) ↔ v ∈ toBin (relId (Set.Iio μ))
    simp only [J'2, mem_setOf_eq]
    rw [hfb, hrc, G.toArityAPI.J2_id]
    simp only [toBin, relId, mem_setOf_eq]
    split_ifs with h01 h10
    · exact ⟨fun h => absurd h hprod_id, fun h => absurd (h01.1.symm.trans (h.trans h01.2)) hκ01⟩
    · exact ⟨fun h => absurd h hprod_id, fun h => absurd (h10.2.symm.trans (h.symm.trans h10.1)) hκ01⟩
    · exact dupCollapse_eq_iff (v 0) (v 1)
        (fun ⟨a, b⟩ => h01 ⟨Subtype.ext a, Subtype.ext b⟩)
        (fun ⟨a, b⟩ => h10 ⟨Subtype.ext a, Subtype.ext b⟩)
  · intro n hn1 hn12 X
    match n, hn1, hn12, X with
    | 1, _, _, X =>
      have hproj_un : fromUn (proj X) = {a : Set.Iio κ | ∃ b : Set.Iio κ, (a, b) ∈ fromBin X} := by
        ext a
        simp only [fromUn, proj, fromBin, mem_setOf_eq]
        constructor
        · rintro ⟨b, hb⟩
          refine ⟨b, ?_⟩
          have hv : ![a, b] = Fin.snoc (α := fun _ => Set.Iio κ) (fun _ : Fin 1 => a) b := by
            funext i; fin_cases i <;> rfl
          rwa [hv]
        · rintro ⟨b, hb⟩
          refine ⟨b, ?_⟩
          have hv : Fin.snoc (α := fun _ => Set.Iio κ) (fun _ : Fin 1 => a) b = ![a, b] := by
            funext i; fin_cases i <;> rfl
          rwa [hv]
      ext v
      change v ∈ J'1 (proj X) ↔ v ∈ proj (J'2 X)
      simp only [J'1, mem_setOf_eq]
      rw [hproj_un]
      simp only [proj, J'2, mem_setOf_eq]
      have hGproj : ∀ z : Set.Iio μ,
          z ∈ G.toArityAPI.J1 (by decide) {a : Set.Iio κ | ∃ b : Set.Iio κ, (a, b) ∈ fromBin X} ↔
            ∃ y' : Set.Iio μ, (z, y') ∈ G.toArityAPI.J2 (by decide) (fromBin X) := by
        intro z
        have hG := G.toArityAPI.map_proj (n := 1) le_rfl le_top X
        have hz := Set.ext_iff.1 hG (fun _ : Fin 1 => z)
        have hl : z ∈ G.toArityAPI.J1 (by decide) {a | ∃ b, (a, b) ∈ fromBin X} ↔
            (fun _ : Fin 1 => z) ∈ G.toArityAPI.J 1 le_rfl le_top (proj X) := by
          rw [← hproj_un, ArityAPI.J1, fromUn, mem_setOf_eq, toUn_fromUn]
        rw [hl, hz]
        simp only [proj, mem_setOf_eq]
        constructor
        · rintro ⟨y', hy'⟩
          refine ⟨y', ?_⟩
          have hv : ![z, y'] = Fin.snoc (α := fun _ => Set.Iio μ) (fun _ : Fin 1 => z) y' := by
            funext i; fin_cases i <;> rfl
          rw [ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin, hv]
          exact hy'
        · rintro ⟨y', hy'⟩
          refine ⟨y', ?_⟩
          have hv : Fin.snoc (α := fun _ => Set.Iio μ) (fun _ : Fin 1 => z) y' = ![z, y'] := by
            funext i; fin_cases i <;> rfl
          rw [hv]
          rwa [ArityAPI.J2, fromBin, mem_setOf_eq, toBin_fromBin] at hy'
      constructor
      · intro hmem
        obtain ⟨y', hy'⟩ := (hGproj (dupCollapse (κ := κ) (v 0))).1 hmem
        have hex : ∃ y : Set.Iio μ, dupCollapse (κ := κ) y = y' ∧
            ¬(v 0 = κ0 ∧ y = κ1) ∧ ¬(v 0 = κ1 ∧ y = κ0) := by
          by_cases hy0 : y' = κ0
          · subst hy0
            by_cases hv0 : v 0 = κ0
            · exact ⟨κ0, hπ0, fun ⟨_, h⟩ => hκ01 h, fun ⟨h, _⟩ => hκ01 (hv0.symm.trans h)⟩
            · exact ⟨κ1, hπ1, fun ⟨h, _⟩ => hv0 h, fun ⟨_, h⟩ => hκ01.symm h⟩
          · obtain ⟨y, rfl⟩ := dupCollapse_surjective (κ := κ) hκμ y'
            refine ⟨y, rfl, ?_, ?_⟩
            · rintro ⟨_, rfl⟩; exact hy0 hπ1
            · rintro ⟨_, rfl⟩; exact hy0 hπ0
        obtain ⟨y, hyπ, hne1, hne2⟩ := hex
        refine ⟨y, ?_⟩
        have hs0 : Fin.snoc (α := fun _ => Set.Iio μ) v y 0 = v 0 := by simp [Fin.snoc]
        have hs1 : Fin.snoc (α := fun _ => Set.Iio μ) v y 1 = y := by simp [Fin.snoc]
        rw [hs0, hs1, if_neg hne1, if_neg hne2, hyπ]
        exact hy'
      · rintro ⟨y, hy⟩
        have hs0 : Fin.snoc (α := fun _ => Set.Iio μ) v y 0 = v 0 := by simp [Fin.snoc]
        have hs1 : Fin.snoc (α := fun _ => Set.Iio μ) v y 1 = y := by simp [Fin.snoc]
        rw [hs0, hs1] at hy
        split_ifs at hy with h01 h10
        · rw [h01.1, hπ0]
          have hsub : {a : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {b | (a, b) ∈ fromBin X}} ⊆
              {a : Set.Iio κ | ∃ b : Set.Iio κ, (a, b) ∈ fromBin X} := by
            intro a ha
            by_contra hno
            have hemp : {b : Set.Iio κ | (a, b) ∈ fromBin X} = ∅ := by
              ext b; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
              exact fun hb => hno ⟨b, hb⟩
            dsimp only [mem_setOf_eq] at ha
            rw [hemp] at ha; exact hU_empty ha
          exact G.toArityAPI.J1_mono hsub hy
        · rw [h10.1, hπ1]
          have hne : ({b : Set.Iio κ | κ0 ∈ G.toArityAPI.J1 (by decide) {a | (a, b) ∈ fromBin X}}).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hU_empty (hemp ▸ hy)
          obtain ⟨b₀, hb₀⟩ := hne
          have hsub : {a : Set.Iio κ | (a, b₀) ∈ fromBin X} ⊆
              {a : Set.Iio κ | ∃ b : Set.Iio κ, (a, b) ∈ fromBin X} := fun a ha => ⟨b₀, ha⟩
          exact G.toArityAPI.J1_mono hsub hb₀
        · exact (hGproj (dupCollapse (κ := κ) (v 0))).2 ⟨dupCollapse (κ := κ) y, hy⟩
    | 0, hn1, _, _ => omega
    | n + 2, _, hn12, _ => exact absurd (show n + 3 ≤ 2 from by exact_mod_cast hn12) (by omega)
  · intro _
    ext v
    have hfb : fromBin (toBin (relLt (Set.Iio κ))) = relLt (Set.Iio κ) := fromBin_toBin _
    have hprod_gt : ¬seedProdU G hκlt (relConv (relLt (Set.Iio κ))) := by
      intro hgt
      have hdisj : relConv (relLt (Set.Iio κ)) ⊆ (relLt (Set.Iio κ))ᶜ := by
        rintro ⟨a, b⟩ hba hab; exact lt_asymm (show b < a from hba) (show a < b from hab)
      have hsub : seedProdU G hκlt (relConv (relLt (Set.Iio κ))) →
          seedProdU G hκlt (relLt (Set.Iio κ))ᶜ := by
        intro h
        unfold seedProdU at h ⊢
        refine G.toArityAPI.J1_mono (fun x hx => ?_) h
        exact G.toArityAPI.J1_mono (fun y hy => hdisj hy) hx
      exact (hprod_compl _).1 (hsub hgt) hprod_lt
    change v ∈ J'2 (toBin (relLt (Set.Iio κ))) ↔ v ∈ toBin (relLt (Set.Iio μ))
    simp only [J'2, mem_setOf_eq]
    rw [hfb, G.toArityAPI.J2_lt]
    simp only [toBin, relLt, mem_setOf_eq]
    split_ifs with h01 h10
    · exact ⟨fun _ => by rw [h01.1, h01.2]; exact Order.lt_succ κ, fun _ => hprod_lt⟩
    · exact ⟨fun h => absurd h hprod_gt, fun h => by
        rw [h10.1, h10.2] at h; exact absurd h (not_lt_of_ge (le_of_lt (Order.lt_succ κ)))⟩
    · exact dupCollapse_lt_iff (v 0) (v 1) (fun ⟨a, b⟩ => h01 ⟨Subtype.ext a, Subtype.ext b⟩)
  · intro _ β
    ext y
    change dupCollapse (κ := κ) y ∈ G.toArityAPI.J1 (by decide) (fromUn (toUn {x : Set.Iio κ | x.1 < β.1})) ↔
      y.1 < β.1
    rw [fromUn_toUn, G.map_init (by decide) β]
    change (dupCollapse (κ := κ) y).1 < β.1 ↔ y.1 < β.1
    by_cases hy : y.1 ≤ κ
    · rw [dupCollapse_of_le hy]
    · push Not at hy
      have hge : κ ≤ (dupCollapse (κ := κ) y).1 := by
        rcases dupCollapse_trichotomy (κ := κ) y with h1 | ⟨n, hn⟩ | h3
        · exact (not_lt_of_ge h1 hy).elim
        · have hy' : y = ⟨κ + ((n : Ordinal.{0}) + 1), hn ▸ y.2⟩ := Subtype.ext hn
          rw [hy', dupCollapse_of_add_succ]; exact le_self_add
        · rw [dupCollapse_of_ge_omega h3]; exact le_of_lt hy
      constructor
      · intro h; exact (not_lt_of_ge hge (lt_trans h β.2)).elim
      · intro h; exact (not_lt_of_ge (le_of_lt hy) (lt_trans h β.2)).elim

theorem duplicatedSeedBinaryAPI_J1 {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ) (X : Set (Set.Iio κ)) (y : Set.Iio μ) :
    y ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J1 (by decide) X ↔
      dupCollapse (κ := κ) y ∈ G.toArityAPI.J1 (by decide) X := by
  rfl

theorem duplicatedSeedBinaryAPI_J2 {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ) (R : Set (Set.Iio κ × Set.Iio κ))
    (x y : Set.Iio μ) (hκlt : κ < μ) (hκ1lt : κ + 1 < μ)
    (h01 : ¬(x = ⟨κ, hκlt⟩ ∧ y = ⟨κ + 1, hκ1lt⟩))
    (h10 : ¬(x = ⟨κ + 1, hκ1lt⟩ ∧ y = ⟨κ, hκlt⟩)) :
    (x, y) ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2 le_rfl R ↔
      (dupCollapse (κ := κ) x, dupCollapse (κ := κ) y) ∈ G.toArityAPI.J2 (by decide) R := by
  dsimp only [duplicatedSeedBinaryAPI, ArityAPI.J2, fromBin, toBin, mem_setOf_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [if_neg h01, if_neg h10]

/-- **Theorem A(a) (`R10-I-1.md` §4):** The unary part `J'₁` of the duplicated-seed binary API
cannot be the unary part of *any* arity-3 API `A : ArityAPI (Set.Iio κ) (Set.Iio μ) 3`. -/
theorem duplicatedSeed_unary_not_arity_three {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ)
    (A : ArityAPI (Set.Iio κ) (Set.Iio μ) 3) :
    A.J1 (by decide) ≠ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J1 (by decide) := by
  intro hEq
  have hκlt : κ < μ := lt_of_lt_of_le (by simp [Ordinal.omega0_pos]) hκμ
  have hκ1lt : κ + 1 < μ := lt_of_lt_of_le
    ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 1)) hκμ
  let κ0 : Set.Iio μ := ⟨κ, hκlt⟩
  let κ1 : Set.Iio μ := ⟨κ + 1, hκ1lt⟩
  have halt := arity_three_evenSet_alternates A le_rfl hκ_succ κ0 hκ1lt
  have hsame : κ0 ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J1 (by decide) (evenSet κ) ↔
      κ1 ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J1 (by decide) (evenSet κ) := by
    have hπ0 : dupCollapse (κ := κ) κ0 = κ0 := dupCollapse_of_le le_rfl
    have hπ1 : dupCollapse (κ := κ) κ1 = κ0 := Subtype.ext (by
      simpa [κ1, κ0] using dupCollapse_of_add_succ (κ := κ) (μ := μ) 0 (by simpa using hκ1lt))
    rw [duplicatedSeedBinaryAPI_J1, duplicatedSeedBinaryAPI_J1, hπ0, hπ1]
  rw [hEq] at halt
  exact iff_not_self (hsame.symm.trans halt)

/-- **Theorem A(b) (`R10-I-1.md` §4):** The binary part `J'₂` of the duplicated-seed binary API
violates the binary relational composition law (T7) (on `succRel κ` and its converse predecessor
relation `P_r = relConv (succRel κ)`), and hence has no arity-3 extension. -/
theorem duplicatedSeed_not_comp {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ) :
    ¬(duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.SatisfiesComp le_rfl := by
  intro hcomp
  have hκlt : κ < μ := lt_of_lt_of_le (by simp [Ordinal.omega0_pos]) hκμ
  have hκ1lt : κ + 1 < μ := lt_of_lt_of_le
    ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 1)) hκμ
  have hκ2lt : κ + 2 < μ := lt_of_lt_of_le
    ((add_lt_add_iff_left κ).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)) hκμ
  let κ0 : Set.Iio μ := ⟨κ, hκlt⟩
  let κ1 : Set.Iio μ := ⟨κ + 1, hκ1lt⟩
  let κ2 : Set.Iio μ := ⟨κ + 2, hκ2lt⟩
  have hπ0 : dupCollapse (κ := κ) κ0 = κ0 := dupCollapse_of_le le_rfl
  have hπ1 : dupCollapse (κ := κ) κ1 = κ0 := Subtype.ext (by
    simpa [κ1, κ0] using dupCollapse_of_add_succ (κ := κ) (μ := μ) 0 (by simpa using hκ1lt))
  have hπ2 : dupCollapse (κ := κ) κ2 = κ1 := by
    apply Subtype.ext
    have h2 : κ + ((1 : ℕ) + 1 : Ordinal.{0}) = κ + 2 := by
      rw [Nat.cast_one]; norm_num
    have hstep := dupCollapse_of_add_succ (κ := κ) (μ := μ) 1 (by rwa [h2])
    have heq : κ2 = ⟨κ + ((1 : ℕ) + 1 : Ordinal.{0}), by rwa [h2]⟩ := Subtype.ext h2.symm
    rw [heq, hstep]; simp [κ1]
  have h02_ne : ¬(κ0 = κ0 ∧ κ2 = κ1) := by
    rintro ⟨_, h⟩; have h' := congrArg Subtype.val h
    have hlt : κ + 1 < κ + 2 := (add_lt_add_iff_left κ).2 (by norm_num)
    exact ne_of_gt hlt h'
  have h20_ne : ¬(κ0 = κ1 ∧ κ2 = κ0) := by
    rintro ⟨h, _⟩; exact ne_of_lt (Order.lt_succ κ) (congrArg Subtype.val h)
  have h12_ne : ¬(κ1 = κ0 ∧ κ2 = κ1) := by
    rintro ⟨h, _⟩; exact ne_of_gt (Order.lt_succ κ) (congrArg Subtype.val h)
  have h21_ne : ¬(κ1 = κ1 ∧ κ2 = κ0) := by
    rintro ⟨_, h⟩; have h' := congrArg Subtype.val h
    have hlt : κ < κ + 2 := by
      have hpos : (0 : Ordinal.{0}) < 2 := by norm_num
      simp [hpos]
    exact ne_of_gt hlt h'
  have hGsucc : G.toArityAPI.J2 (by decide) (succRel κ) = succRel μ :=
    arity_three_preserves_succ G.toArityAPI (by decide)
  have h02 : (κ0, κ2) ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2 le_rfl (succRel κ) := by
    rw [duplicatedSeedBinaryAPI_J2 G hκ_succ hκμ (succRel κ) κ0 κ2 hκlt hκ1lt h02_ne h20_ne,
      hπ0, hπ2, hGsucc]
    rfl
  have h12 : (κ1, κ2) ∈ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2 le_rfl (succRel κ) := by
    rw [duplicatedSeedBinaryAPI_J2 G hκ_succ hκμ (succRel κ) κ1 κ2 hκlt hκ1lt h12_ne h21_ne,
      hπ1, hπ2, hGsucc]
    rfl
  have hsub : relComp (succRel κ) (relConv (succRel κ)) ⊆ relId (Set.Iio κ) := by
    rintro ⟨a, b⟩ ⟨c, hac, hbc⟩
    have heq : a.1 + 1 = b.1 + 1 := hac.symm.trans hbc
    exact Subtype.ext (Order.succ_eq_succ_iff.1 heq)
  have hmono := (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2_mono (h2 := le_rfl) hsub
  rw [hcomp, (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2_conv le_rfl,
    (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2_id le_rfl] at hmono
  have h01 : (κ0, κ1) ∈ relId (Set.Iio μ) := hmono ⟨κ2, h02, h12⟩
  exact ne_of_lt (Order.lt_succ κ) (congrArg Subtype.val h01)

/-- Corollary of Theorem A(b): the duplicated-seed binary API has no arity-3 extension. -/
theorem duplicatedSeed_no_arity_three_ext {κ μ : Ordinal.{0}} (G : OrdinalAPI κ μ ⊤)
    (hκ_succ : ∀ α < κ, α + 1 < κ) (hκμ : κ + ω ≤ μ)
    (A : ArityAPI (Set.Iio κ) (Set.Iio μ) 3) :
    A.J2 (by decide) ≠ (duplicatedSeedBinaryAPI G hκ_succ hκμ).toArityAPI.J2 le_rfl := by
  intro hEq
  apply duplicatedSeed_not_comp G hκ_succ hκμ
  intro R S
  rw [← hEq]
  exact A.comp_of_arity_three le_rfl R S

end DuplicatedSeed

/-! ### §5. Theorem C: Top-Arity Marginal Generation Criterion (`R10-I-1.md` §6) -/

section TopArityCriterion

variable {α β : Type*}

/-- The `i`-th `M`-marginal of an ultrafilter on `Fin (M + 1) → α`, deleting coordinate `i`. -/
def marginal {M : ℕ} (W : Ultrafilter (Fin (M + 1) → α)) (i : Fin (M + 1)) :
    Ultrafilter (Fin M → α) :=
  W.map (fun v => v ∘ i.succAbove)

@[simp] theorem mem_marginal_iff {M : ℕ} (W : Ultrafilter (Fin (M + 1) → α))
    (i : Fin (M + 1)) (Y : Set (Fin M → α)) :
    Y ∈ marginal W i ↔ pullback i.succAbove Y ∈ W :=
  Iff.rfl

/-- An ultrafilter `W` on `Fin (M + 1) → α` is generated by its `M`-marginals if every
`Z ∈ W` contains an intersection of pullbacks of sets from the `M + 1` marginals. -/
def IsGenerated {M : ℕ} (W : Ultrafilter (Fin (M + 1) → α)) : Prop :=
  ∀ Z ∈ W, ∃ Y : Fin (M + 1) → Set (Fin M → α),
    (∀ i, Y i ∈ marginal W i) ∧ (⋂ i, pullback i.succAbove (Y i)) ⊆ Z

/-- **Splitting Lemma (Part 1, `R10-I-1.md` §6):** If `W` is generated by its `M`-marginals,
then `W` is the unique ultrafilter with those `M`-marginals. -/
theorem unique_of_isGenerated {M : ℕ} {W W' : Ultrafilter (Fin (M + 1) → α)}
    (hgen : IsGenerated W) (hmarg : ∀ i, marginal W' i = marginal W i) :
    W' = W := by
  apply Ultrafilter.eq_of_le
  intro Z hZ
  obtain ⟨Y, hY, hsub⟩ := hgen Z hZ
  have hY' : ∀ i, pullback i.succAbove (Y i) ∈ W' := by
    intro i
    have hi : Y i ∈ marginal W' i := by rw [hmarg i]; exact hY i
    exact hi
  have hinter : (⋂ i, pullback i.succAbove (Y i)) ∈ W' := Filter.iInter_mem.2 hY'
  exact Filter.mem_of_superset hinter hsub

/-- **Splitting Lemma (Part 2, `R10-I-1.md` §6):** If `W` is not generated by its `M`-marginals,
then there exists a distinct ultrafilter `W' ≠ W` with the exact same `M`-marginals. -/
theorem exists_ne_of_not_isGenerated {M : ℕ} {W : Ultrafilter (Fin (M + 1) → α)}
    (hng : ¬ IsGenerated W) :
    ∃ W' : Ultrafilter (Fin (M + 1) → α), W' ≠ W ∧ ∀ i, marginal W' i = marginal W i := by
  simp only [IsGenerated, not_forall, not_exists, not_and] at hng
  obtain ⟨Z₀, hZ₀, hnot⟩ := hng
  let S : Set (Set (Fin (M + 1) → α)) :=
    insert Z₀ᶜ {A | ∃ (i : Fin (M + 1)) (Y : Set (Fin M → α)),
      Y ∈ marginal W i ∧ A = pullback i.succAbove Y}
  have hneBot : (Filter.generate S).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t htS htfin
    let Y : Fin (M + 1) → Set (Fin M → α) := fun i =>
      ⋂ A ∈ t, if h : ∃ Y' ∈ marginal W i, A = pullback i.succAbove Y' then h.choose else univ
    have hY : ∀ i, Y i ∈ marginal W i := by
      intro i
      refine (Filter.biInter_mem htfin).2 ?_
      intro A _
      split_ifs with h
      · exact h.choose_spec.1
      · exact Filter.univ_mem
    have hnsub : ¬ (⋂ i, pullback i.succAbove (Y i)) ⊆ Z₀ := hnot Y hY
    rw [Set.not_subset] at hnsub
    obtain ⟨u, huI, huZ⟩ := hnsub
    refine ⟨u, ?_⟩
    intro A hAt
    have hAS : A ∈ S := htS hAt
    rcases hAS with rfl | ⟨i, Y', hY'W, rfl⟩
    · exact huZ
    · have hui : u ∈ pullback i.succAbove (Y i) := Set.mem_iInter.1 huI i
      have hcond : ∃ Y'' ∈ marginal W i, pullback i.succAbove Y' = pullback i.succAbove Y'' :=
        ⟨Y', hY'W, rfl⟩
      have huA : u ∘ i.succAbove ∈
          (if h : ∃ Y'' ∈ marginal W i, pullback i.succAbove Y' = pullback i.succAbove Y''
            then h.choose else univ) :=
        Set.mem_iInter₂.1 hui (pullback i.succAbove Y') hAt
      rw [dif_pos hcond] at huA
      have heq : pullback i.succAbove Y' = pullback i.succAbove hcond.choose :=
        hcond.choose_spec.2
      rw [heq]
      exact huA
  obtain ⟨W', hW'le⟩ := Ultrafilter.exists_le (Filter.generate S)
  refine ⟨W', ?_, ?_⟩
  · intro hEq
    have hZ₀c : Z₀ᶜ ∈ W' := hW'le (Filter.mem_generate_of_mem (Set.mem_insert _ _))
    rw [hEq] at hZ₀c
    exact (Ultrafilter.compl_notMem_iff.2 hZ₀) hZ₀c
  · intro i
    apply Ultrafilter.eq_of_le
    intro Y hYW
    exact hW'le (Filter.mem_generate_of_mem (Set.mem_insert_of_mem _ ⟨i, Y, hYW, rfl⟩))

section WithOrders

variable [LinearOrder α] [LinearOrder β]

/-- The ultrafilter type of an `n`-tuple `s : Fin n → β` in an `ArityAPI`. -/
def ArityAPI.typeOf {N : ℕ∞} (A : ArityAPI α β N) {n : ℕ} (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ N)
    (s : Fin n → β) : Ultrafilter (Fin n → α) :=
  Ultrafilter.ofComplNotMemIff
    { sets := {X | s ∈ A.J n hn1 hnN X}
      univ_sets := by simp [A.map_univ]
      sets_of_superset := fun hX hXY => A.map_mono hXY hX
      inter_sets := fun hX hY => by
        change s ∈ A.J n hn1 hnN (_ ∩ _)
        rw [A.map_inter]
        exact ⟨hX, hY⟩ }
    (fun X => by
      change (s ∉ A.J n hn1 hnN Xᶜ) ↔ (s ∈ A.J n hn1 hnN X)
      rw [A.map_compl]
      simp)

@[simp] theorem ArityAPI.mem_typeOf {N : ℕ∞} (A : ArityAPI α β N) {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ N) (s : Fin n → β) (X : Set (Fin n → α)) :
    X ∈ A.typeOf hn1 hnN s ↔ s ∈ A.J n hn1 hnN X :=
  Iff.rfl

theorem ArityAPI.marginal_typeOf {N : ℕ∞} (A : ArityAPI α β N) {M : ℕ}
    (hM : 1 ≤ M) (hN : ((M + 1 : ℕ) : ℕ∞) ≤ N) (s : Fin (M + 1) → β) (i : Fin (M + 1)) :
    marginal (A.typeOf (by omega) hN s) i =
      A.typeOf hM (le_trans (by norm_cast; omega) hN) (s ∘ i.succAbove) := by
  ext Y
  simp only [mem_marginal_iff, ArityAPI.mem_typeOf]
  rw [A.map_pullback hM (by omega) (le_trans (by norm_cast; omega) hN) hN i.succAbove]
  rfl

/-- **Theorem C (Part (ii), `R10-I-1.md` §6 — Necessity):** If an arity-`(M + 1)` API (`M ≥ 2`)
over a domain with pairing differs at top arity `M + 1` from its canonical all-arity
reconstruction `J_all`, then there exists an injective `(M + 1)`-tuple `s` whose `J_all`-type
is NOT generated by its `M`-marginals (and differs from its `A`-type while agreeing on all
`M`-marginals). -/
theorem not_isGenerated_of_nongenuine_top {M : ℕ} (hM : 2 ≤ M)
    (A : ArityAPI α β ((M + 1 : ℕ) : ℕ∞)) (p : α × α ≃ α)
    (hne : A.J (M + 1) (by omega) le_rfl ≠
      (A.reconstructAPI (by norm_cast; omega)
        (A.comp_of_arity_three (by norm_cast; omega)) p).J (M + 1) (by omega) le_top) :
    ∃ s : Fin (M + 1) → β, Function.Injective s ∧
      ¬ IsGenerated ((A.reconstructAPI (by norm_cast; omega)
        (A.comp_of_arity_three (by norm_cast; omega)) p).typeOf (by omega) le_top s) := by
  let h2 : (2 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  let h3 : (3 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  let G : ArityAPI α β ⊤ := A.reconstructAPI h2 (A.comp_of_arity_three h3) p
  have hne' : A.J (M + 1) (by omega) le_rfl ≠ G.J (M + 1) (by omega) le_top := hne
  have hex : ∃ (X : Set (Fin (M + 1) → α)) (s : Fin (M + 1) → β),
      (s ∈ A.J (M + 1) (by omega) le_rfl X) ≠ (s ∈ G.J (M + 1) (by omega) le_top X) := by
    by_contra h
    push Not at h
    apply hne'
    funext X
    ext s
    exact eq_iff_iff.1 (h X s)
  obtain ⟨X, s, hsne⟩ := hex
  have htype_ne : A.typeOf (by omega) le_rfl s ≠ G.typeOf (by omega) le_top s := by
    intro hEq
    have hX := congrArg (fun W => X ∈ W) hEq
    exact hsne hX
  have hagreeM : ∀ (Y : Set (Fin M → α)),
      A.J M (by omega) (by norm_cast; omega) Y = G.J M (by omega) le_top Y := by
    intro Y
    exact A.agree_below_top h3 p (by omega) le_rfl Y
  have hsinj : Function.Injective s := by
    by_contra hninj
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨i, j, hsij, hij⟩ := hninj
    have hji : j ≠ i := Ne.symm hij
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
    let σ : Fin (M + 1) → Fin M := fun x =>
      if hx : x = i then k else (Fin.exists_succAbove_eq hx).choose
    have hσ_eq : ∀ u : Fin (M + 1) → α, u i = u j → u ∘ i.succAbove ∘ σ = u := by
      intro u hu
      funext x
      change u (i.succAbove (σ x)) = u x
      by_cases hx : x = i
      · subst hx
        simp only [σ, dif_pos rfl, hk]
        exact hu.symm
      · simp only [σ, dif_neg hx]
        rw [(Fin.exists_succAbove_eq hx).choose_spec]
    let τ : Fin 2 → Fin (M + 1) := ![i, j]
    let D : Set (Fin (M + 1) → α) := pullback τ (toBin (relId α))
    have hD_A : s ∈ A.J (M + 1) (by omega) le_rfl D := by
      change s ∈ A.J (M + 1) (by omega) le_rfl (pullback τ (toBin (relId α)))
      rw [A.map_pullback (by decide) (by omega) h2 le_rfl τ, A.map_id h2]
      simpa [pullback, toBin, relId, τ] using hsij
    have hD_G : s ∈ G.J (M + 1) (by omega) le_top D := by
      change s ∈ G.J (M + 1) (by omega) le_top (pullback τ (toBin (relId α)))
      rw [G.map_pullback (by decide) (by omega) le_top le_top τ, G.map_id le_top]
      simpa [pullback, toBin, relId, τ] using hsij
    have hXD : X ∩ D = pullback i.succAbove (pullback σ X) ∩ D := by
      ext u
      simp only [mem_inter_iff, pullback, mem_setOf_eq, D, toBin, relId, τ]
      constructor
      · rintro ⟨huX, huij⟩
        refine ⟨?_, huij⟩
        have hcomp : (u ∘ i.succAbove) ∘ σ = u := hσ_eq u (by simpa using huij)
        rwa [hcomp]
      · rintro ⟨huX, huij⟩
        refine ⟨?_, huij⟩
        have hcomp : (u ∘ i.succAbove) ∘ σ = u := hσ_eq u (by simpa using huij)
        rwa [hcomp] at huX
    have hiff : (s ∈ A.J (M + 1) (by omega) le_rfl X) ↔
        (s ∈ G.J (M + 1) (by omega) le_top X) := by
      constructor
      · intro hA
        have h1 : s ∈ A.J (M + 1) (by omega) le_rfl (X ∩ D) := by
          rw [A.map_inter]; exact ⟨hA, hD_A⟩
        rw [hXD, A.map_inter,
          A.map_pullback (by omega) (by omega) (by norm_cast; omega) le_rfl i.succAbove] at h1
        have h2' : s ∘ i.succAbove ∈ G.J M (by omega) le_top (pullback σ X) := by
          rw [← hagreeM]; exact h1.1
        have h3' : s ∈ G.J (M + 1) (by omega) le_top
            (pullback i.succAbove (pullback σ X) ∩ D) := by
          rw [G.map_inter, G.map_pullback (by omega) (by omega) le_top le_top i.succAbove]
          exact ⟨h2', hD_G⟩
        rw [← hXD, G.map_inter] at h3'
        exact h3'.1
      · intro hG
        have h1 : s ∈ G.J (M + 1) (by omega) le_top (X ∩ D) := by
          rw [G.map_inter]; exact ⟨hG, hD_G⟩
        rw [hXD, G.map_inter,
          G.map_pullback (by omega) (by omega) le_top le_top i.succAbove] at h1
        have h2' : s ∘ i.succAbove ∈ A.J M (by omega) (by norm_cast; omega) (pullback σ X) := by
          rw [hagreeM]; exact h1.1
        have h3' : s ∈ A.J (M + 1) (by omega) le_rfl
            (pullback i.succAbove (pullback σ X) ∩ D) := by
          rw [A.map_inter,
            A.map_pullback (by omega) (by omega) (by norm_cast; omega) le_rfl i.succAbove]
          exact ⟨h2', hD_A⟩
        rw [← hXD, A.map_inter] at h3'
        exact h3'.1
    exact hsne (propext hiff)
  refine ⟨s, hsinj, ?_⟩
  intro hgen
  apply htype_ne
  apply unique_of_isGenerated hgen
  intro i
  rw [A.marginal_typeOf (by omega) le_rfl s i, G.marginal_typeOf (by omega) le_top s i]
  ext Y
  simp only [ArityAPI.mem_typeOf, hagreeM Y]

/-- A tuple `s : Fin (M + 1) → β` is Skolem-independent over an all-arity API `G` if no
coordinate `s k` is determined by a function `f : (Fin M → α) → α` of the remaining `M`
coordinates in `G.J (M + 1)`. (This holds automatically for distinct indiscernibles /
iterated-ultrapower generators.) -/
def IsSkolemIndependent (G : ArityAPI α β ⊤) {M : ℕ} (s : Fin (M + 1) → β) : Prop :=
  ∀ (k : Fin (M + 1)) (f : (Fin M → α) → α),
    s ∉ G.J (M + 1) (by omega) le_top {u | u k = f (u ∘ k.succAbove)}

private theorem mem_proj_proj_two {γ : Type*} {M : ℕ} (R : Set (Fin (M + 1) → γ))
    (v : Fin M → γ) :
    v ∈ proj (proj (pullback (Fin.castSucc : Fin (M + 1) → Fin (M + 2)) R ∩
      pullback (fun j : Fin (M + 1) => if j = Fin.last M then Fin.last (M + 1) else j.castSucc) R ∩
      (pullback (![Fin.castSucc (Fin.last M), Fin.last (M + 1)] : Fin 2 → Fin (M + 2))
        (toBin (relId γ)))ᶜ)) ↔
      ∃ a b : γ, Fin.snoc v a ∈ R ∧ Fin.snoc v b ∈ R ∧ a ≠ b := by
  simp only [proj, mem_inter_iff, mem_compl_iff, pullback, toBin, relId, mem_setOf_eq]
  have hsn2 : ∀ (a b : γ),
      (Fin.snoc (Fin.snoc v a) b) ∘
        (fun j : Fin (M + 1) => if j = Fin.last M then Fin.last (M + 1) else j.castSucc) =
      Fin.snoc v b := by
    intro a b
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      have hne' : i.castSucc ≠ Fin.last M := Fin.castSucc_ne_last i
      simp only [Function.comp_apply, hne', ↓reduceIte]
      rw [Fin.snoc_castSucc (α := fun _ => γ), Fin.snoc_castSucc (α := fun _ => γ),
        Fin.snoc_castSucc (α := fun _ => γ)]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, hne⟩
    refine ⟨a, b, ?_, ?_, ?_⟩
    · have heq : (Fin.snoc (Fin.snoc v a) b) ∘ Fin.castSucc = Fin.snoc v a := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => γ) _ _ j
      rwa [← heq]
    · rwa [← hsn2 a b]
    · simpa using hne
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨a, b, ⟨?_, ?_⟩, ?_⟩
    · have heq : (Fin.snoc (Fin.snoc v a) b) ∘ Fin.castSucc = Fin.snoc v a := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => γ) _ _ j
      rwa [heq]
    · rwa [hsn2 a b]
    · simpa using hab

/-- Key lemma for Theorem C(i): under `IsSkolemIndependent G s`, if `s ∘ π ∈ G.J (M + 1) X`,
then `Fin.init (s ∘ π)` has a *second* witness `y' ≠ s (π (Fin.last M))` in `G.J (M + 1) X`. -/
theorem exists_other_witness_of_skolemIndependent (G : ArityAPI α β ⊤) {M : ℕ}
    (hM : 1 ≤ M) {s : Fin (M + 1) → β} (hsk : IsSkolemIndependent G s)
    (π : Equiv.Perm (Fin (M + 1))) (X : Set (Fin (M + 1) → α))
    (hmem : (s ∘ π) ∈ G.J (M + 1) (by omega) le_top X) :
    ∃ y' : β, y' ≠ s (π (Fin.last M)) ∧
      Fin.snoc (Fin.init (s ∘ π)) y' ∈ G.J (M + 1) (by omega) le_top X := by
  have hα : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hXempty : X = ∅ := Set.eq_empty_of_isEmpty X
    rw [hXempty, G.map_empty] at hmem
    exact hmem
  let σ₁ : Fin (M + 1) → Fin (M + 2) := Fin.castSucc
  let σ₂ : Fin (M + 1) → Fin (M + 2) := fun j =>
    if j = Fin.last M then Fin.last (M + 1) else j.castSucc
  let τ : Fin 2 → Fin (M + 2) := ![Fin.castSucc (Fin.last M), Fin.last (M + 1)]
  let TwoX : Set (Fin (M + 2) → α) :=
    pullback σ₁ X ∩ pullback σ₂ X ∩ (pullback τ (toBin (relId α)))ᶜ
  let P2 : Set (Fin M → α) := proj (proj TwoX)
  have hGP2 : G.J M hM le_top P2 =
      proj (proj (pullback σ₁ (G.J (M + 1) (by omega) le_top X) ∩
        pullback σ₂ (G.J (M + 1) (by omega) le_top X) ∩
        (pullback τ (toBin (relId β)))ᶜ)) := by
    simp only [P2, TwoX]
    rw [G.map_proj hM le_top, G.map_proj (by omega) le_top,
      G.map_inter, G.map_inter, G.map_compl,
      G.map_pullback (by omega) (by omega) le_top le_top σ₁,
      G.map_pullback (by omega) (by omega) le_top le_top σ₂,
      G.map_pullback (by omega) (by omega) le_top le_top τ,
      G.map_id le_top]
  by_cases hv : Fin.init (s ∘ π) ∈ G.J M hM le_top P2
  · rw [hGP2, mem_proj_proj_two] at hv
    obtain ⟨a, b, ha, hb, hab⟩ := hv
    by_cases ha' : a = s (π (Fin.last M))
    · exact ⟨b, by rw [← ha']; exact hab.symm, hb⟩
    · exact ⟨a, ha', ha⟩
  · exfalso
    have hvc : Fin.init (s ∘ π) ∈ G.J M hM le_top P2ᶜ := by
      rw [G.map_compl]; exact hv
    have hmem2 : (s ∘ π) ∈ G.J (M + 1) (by omega) le_top (X ∩ pullback Fin.castSucc P2ᶜ) := by
      rw [G.map_inter, G.map_pullback hM (by omega) le_top le_top Fin.castSucc]
      exact ⟨hmem, hvc⟩
    let k : Fin (M + 1) := π (Fin.last M)
    have hπ_ne : ∀ j : Fin M, π j.castSucc ≠ k := by
      intro j hEq
      exact Fin.castSucc_ne_last j (π.injective hEq)
    let e : Fin M → Fin M := fun j => (Fin.exists_succAbove_eq (hπ_ne j)).choose
    have he_spec : ∀ j : Fin M, k.succAbove (e j) = π j.castSucc :=
      fun j => (Fin.exists_succAbove_eq (hπ_ne j)).choose_spec
    let g : (Fin M → α) → α := fun w =>
      if h : ∃ a : α, Fin.snoc w a ∈ X then h.choose else Classical.arbitrary α
    let f : (Fin M → α) → α := fun w => g (w ∘ e)
    have hsub : pullback π (X ∩ pullback Fin.castSucc P2ᶜ) ⊆
        {u : Fin (M + 1) → α | u k = f (u ∘ k.succAbove)} := by
      intro u hu
      rcases hu with ⟨huX, huP2c⟩
      change u k = g ((u ∘ k.succAbove) ∘ e)
      have hw : (u ∘ k.succAbove) ∘ e = Fin.init (u ∘ π) := by
        funext j
        change u (k.succAbove (e j)) = u (π j.castSucc)
        rw [he_spec j]
      rw [hw]
      have hex : ∃ a : α, Fin.snoc (Fin.init (u ∘ π)) a ∈ X := by
        refine ⟨u k, ?_⟩
        have hsn : Fin.snoc (Fin.init (u ∘ π)) (u k) = u ∘ π := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [k]
          · intro i; simp [Fin.init]
        rwa [hsn]
      simp only [g, dif_pos hex]
      by_contra hne
      apply huP2c
      change Fin.init (u ∘ π) ∈ P2
      dsimp only [P2, TwoX]
      rw [mem_proj_proj_two]
      refine ⟨u k, hex.choose, ?_, hex.choose_spec, hne⟩
      have hsn : Fin.snoc (Fin.init (u ∘ π)) (u k) = u ∘ π := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [k]
        · intro i; simp [Fin.init]
      rwa [hsn]
    have hs_in : s ∈ G.J (M + 1) (by omega) le_top
        (pullback π (X ∩ pullback Fin.castSucc P2ᶜ)) := by
      rw [G.map_pullback (by omega) (by omega) le_top le_top π]
      exact hmem2
    exact hsk k f (G.map_mono hsub hs_in)

/-- Helper: if `f : Fin n → Fin (M + 1)` is not surjective, it factors through `k.succAbove`
for some missed coordinate `k : Fin (M + 1)`. -/
private theorem factor_of_not_surjective {n M : ℕ} {f : Fin n → Fin (M + 1)}
    (hns : ¬ Function.Surjective f) :
    ∃ (k : Fin (M + 1)) (ρ : Fin n → Fin M), f = k.succAbove ∘ ρ := by
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨k, hk⟩ := hns
  refine ⟨k, fun x => (Fin.exists_succAbove_eq (hk x)).choose, ?_⟩
  funext x
  exact ((Fin.exists_succAbove_eq (hk x)).choose_spec).symm

/-- **Theorem C (Part (i), `R10-I-1.md` §6 — Sufficiency under Skolem independence):**
Given an all-arity API `G : ArityAPI α β ⊤`, `M ≥ 2`, and an injective, Skolem-independent
`(M + 1)`-tuple `s` whose `G`-type is NOT generated by its `M`-marginals, the `S_{M+1}`-orbit
swap yields a genuine `ArityAPI α β (M + 1)` satisfying `(T1)`–`(T5)` that agrees with `G` on
all arities `1 ≤ n ≤ M` and differs from `G` at top arity `M + 1`. -/
theorem exists_nongenuine_top_api (G : ArityAPI α β ⊤) {M : ℕ} (hM : 2 ≤ M)
    {s : Fin (M + 1) → β} (hs_inj : Function.Injective s)
    (hsk : IsSkolemIndependent G s)
    (hng : ¬ IsGenerated (G.typeOf (by omega) le_top s)) :
    ∃ A : ArityAPI α β ((M + 1 : ℕ) : ℕ∞),
      (∀ (n : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) (X : Set (Fin n → α)),
        A.J n hn1 (by norm_cast; omega) X = G.J n hn1 le_top X) ∧
      A.J (M + 1) (by omega) le_rfl ≠ G.J (M + 1) (by omega) le_top := by
  obtain ⟨W', hW'_ne, hW'_marg⟩ := exists_ne_of_not_isGenerated hng
  let topJ : Set (Fin (M + 1) → α) → Set (Fin (M + 1) → β) := fun X =>
    {v | if h : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
         then pullback h.choose X ∈ W'
         else v ∈ G.J (M + 1) (by omega) le_top X}
  have htop_orbit : ∀ (π : Equiv.Perm (Fin (M + 1))) (X : Set (Fin (M + 1) → α)),
      (s ∘ π) ∈ topJ X ↔ pullback π X ∈ W' := by
    intro π X
    have hex : ∃ π' : Equiv.Perm (Fin (M + 1)), s ∘ π = s ∘ π' := ⟨π, rfl⟩
    simp only [topJ, mem_setOf_eq, dif_pos hex]
    have hπeq : hex.choose = π :=
      Equiv.ext fun i => hs_inj (congrFun hex.choose_spec.symm i)
    rw [hπeq]
  have htop_off : ∀ {v : Fin (M + 1) → β},
      (∀ π : Equiv.Perm (Fin (M + 1)), v ≠ s ∘ π) →
      ∀ X : Set (Fin (M + 1) → α),
        v ∈ topJ X ↔ v ∈ G.J (M + 1) (by omega) le_top X := by
    intro v hv X
    have hnex : ¬ ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π := by
      rintro ⟨π, h⟩; exact hv π h
    simp only [topJ, mem_setOf_eq, dif_neg hnex]
  -- Helper: marginal pullback agreement on W'
  have hW'_nonSurj : ∀ {n : ℕ} (hn1 : 1 ≤ n) (f : Fin n → Fin (M + 1)),
      ¬ Function.Surjective f → ∀ X : Set (Fin n → α),
        pullback f X ∈ W' ↔ (s ∘ f) ∈ G.J n hn1 le_top X := by
    intro n hn1 f hns X
    obtain ⟨k, ρ, rfl⟩ := factor_of_not_surjective hns
    have hpb : pullback (k.succAbove ∘ ρ) X = pullback k.succAbove (pullback ρ X) := rfl
    rw [hpb, ← mem_marginal_iff, hW'_marg k, G.marginal_typeOf (by omega) le_top s k,
      ArityAPI.mem_typeOf, G.map_pullback hn1 (by omega) le_top le_top ρ]
    rfl
  let Jfun : ∀ (n : ℕ), 1 ≤ n → (n : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) →
      Set (Fin n → α) → Set (Fin n → β) :=
    fun n hn1 _ X =>
      if h : n = M + 1 then
        h ▸ topJ (h ▸ X)
      else
        G.J n hn1 le_top X
  have hJfun_lt : ∀ {n : ℕ} (hn1 : 1 ≤ n) (hnN : (n : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞))
      (hne : n ≠ M + 1) (X : Set (Fin n → α)),
      Jfun n hn1 hnN X = G.J n hn1 le_top X := by
    intro n hn1 hnN hne X
    simp only [Jfun, dif_neg hne]
  have hJfun_top : ∀ (X : Set (Fin (M + 1) → α)),
      Jfun (M + 1) (by omega) le_rfl X = topJ X := by
    intro X
    simp only [Jfun, dif_pos rfl]
  let A : ArityAPI α β ((M + 1 : ℕ) : ℕ∞) :=
    { J := Jfun
      map_univ := fun n hn1 hnN => by
        by_cases h : n = M + 1
        · subst h
          rw [hJfun_top]
          ext v
          by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
          · obtain ⟨π, rfl⟩ := hv
            rw [htop_orbit]
            simp only [pullback, mem_univ, setOf_true, iff_true]
            exact Filter.univ_mem
          · push Not at hv
            rw [htop_off hv, G.map_univ]
        · rw [hJfun_lt hn1 hnN h, G.map_univ]
      map_compl := fun n hn1 hnN X => by
        by_cases h : n = M + 1
        · subst h
          rw [hJfun_top, hJfun_top]
          ext v
          by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
          · obtain ⟨π, rfl⟩ := hv
            simp only [mem_compl_iff, htop_orbit]
            exact Ultrafilter.compl_mem_iff_notMem
          · push Not at hv
            simp only [mem_compl_iff, htop_off hv, G.map_compl]
        · rw [hJfun_lt hn1 hnN h, hJfun_lt hn1 hnN h, G.map_compl]
      map_union := fun n hn1 hnN X Y => by
        by_cases h : n = M + 1
        · subst h
          rw [hJfun_top, hJfun_top, hJfun_top]
          ext v
          by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
          · obtain ⟨π, rfl⟩ := hv
            simp only [mem_union, htop_orbit]
            exact Ultrafilter.union_mem_iff
          · push Not at hv
            simp only [mem_union, htop_off hv, G.map_union]
        · rw [hJfun_lt hn1 hnN h, hJfun_lt hn1 hnN h, hJfun_lt hn1 hnN h, G.map_union]
      map_pullback := fun {n m} hn1 hm1 hnN hmN σ X => by
        have hnle : n ≤ M + 1 := Nat.cast_le.1 hnN
        have hmle : m ≤ M + 1 := Nat.cast_le.1 hmN
        by_cases hn : n = M + 1 <;> by_cases hm : m = M + 1
        · -- Case n = M + 1, m = M + 1
          subst hn; subst hm
          rw [hJfun_top, hJfun_top]
          by_cases hbij : Function.Bijective σ
          · let e : Equiv.Perm (Fin (M + 1)) := Equiv.ofBijective σ hbij
            ext v
            change v ∈ topJ (pullback σ X) ↔ v ∘ σ ∈ topJ X
            by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
            · obtain ⟨π, rfl⟩ := hv
              have hcomp : (s ∘ π) ∘ σ = s ∘ (e.trans π) := rfl
              rw [htop_orbit π (pullback σ X), hcomp, htop_orbit (e.trans π) X]
              rfl
            · push Not at hv
              have hvσ : ∀ π' : Equiv.Perm (Fin (M + 1)), v ∘ σ ≠ s ∘ π' := by
                intro π' hEq
                apply hv (e.symm.trans π')
                funext x
                have hx := congrFun hEq (e.symm x)
                have hσe : σ (e.symm x) = x := e.apply_symm_apply x
                simpa [e, hσe] using hx
              rw [htop_off hv (pullback σ X), htop_off hvσ X,
                G.map_pullback (by omega) (by omega) le_top le_top σ]
              rfl
          · have hninj : ¬ Function.Injective σ :=
              fun hinj => hbij ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
            have hnsurj : ¬ Function.Surjective σ :=
              fun hsurj => hbij ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
            ext v
            change v ∈ topJ (pullback σ X) ↔ v ∘ σ ∈ topJ X
            have hvσ_off : ∀ π' : Equiv.Perm (Fin (M + 1)), v ∘ σ ≠ s ∘ π' := by
              intro π' hEq
              apply hninj
              have hcomp_inj : Function.Injective (v ∘ σ) := by
                rw [hEq]; exact hs_inj.comp π'.injective
              exact Function.Injective.of_comp hcomp_inj
            rw [htop_off hvσ_off X]
            by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
            · obtain ⟨π, rfl⟩ := hv
              rw [htop_orbit π (pullback σ X)]
              have hns : ¬ Function.Surjective (π ∘ σ) := by
                intro hsurj
                apply hnsurj
                intro y
                obtain ⟨x, hx⟩ := hsurj (π y)
                exact ⟨x, π.injective hx⟩
              exact hW'_nonSurj (by omega) (π ∘ σ) hns X
            · push Not at hv
              rw [htop_off hv (pullback σ X),
                G.map_pullback (by omega) (by omega) le_top le_top σ]
              rfl
        · -- Case n = M + 1, m ≤ M
          subst hn
          rw [hJfun_lt hm1 hmN hm, hJfun_top]
          have hmlt : m < M + 1 := by omega
          ext v
          change v ∈ G.J m hm1 le_top (pullback σ X) ↔ v ∘ σ ∈ topJ X
          have hvσ_off : ∀ π' : Equiv.Perm (Fin (M + 1)), v ∘ σ ≠ s ∘ π' := by
            intro π' hEq
            have hinj : Function.Injective (v ∘ σ) := by
              rw [hEq]; exact hs_inj.comp π'.injective
            have hσinj : Function.Injective σ := Function.Injective.of_comp hinj
            have hcard := Fintype.card_le_of_injective σ hσinj
            simp only [Fintype.card_fin] at hcard
            omega
          rw [htop_off hvσ_off X, G.map_pullback (by omega) hm1 le_top le_top σ]
          rfl
        · -- Case n ≤ M, m = M + 1
          subst hm
          rw [hJfun_lt hn1 hnN hn, hJfun_top]
          have hnlt : n < M + 1 := by omega
          ext v
          change v ∈ topJ (pullback σ X) ↔ v ∘ σ ∈ G.J n hn1 le_top X
          by_cases hv : ∃ π : Equiv.Perm (Fin (M + 1)), v = s ∘ π
          · obtain ⟨π, rfl⟩ := hv
            rw [htop_orbit π (pullback σ X)]
            have hns : ¬ Function.Surjective (π ∘ σ) := by
              intro hsurj
              have hcard := Fintype.card_le_of_surjective (π ∘ σ) hsurj
              simp only [Fintype.card_fin] at hcard
              omega
            exact hW'_nonSurj hn1 (π ∘ σ) hns X
          · push Not at hv
            rw [htop_off hv (pullback σ X), G.map_pullback hn1 (by omega) le_top le_top σ]
            rfl
        · -- Case n ≤ M, m ≤ M
          rw [hJfun_lt hn1 hnN hn, hJfun_lt hm1 hmN hm,
            G.map_pullback hn1 hm1 le_top le_top σ]
      map_id := fun h2 => by
        rw [hJfun_lt (n := 2) (by omega) h2 (by omega), G.map_id le_top]
      map_proj := fun {n} hn1 hn1N X => by
        have hn1le : n + 1 ≤ M + 1 := Nat.cast_le.1 hn1N
        by_cases h : n + 1 = M + 1
        · have hnM : n = M := by omega
          subst hnM
          rw [hJfun_lt hn1 (le_trans (by norm_cast; omega) hn1N) (by omega), hJfun_top]
          ext v
          constructor
          · intro hv
            rw [G.map_proj hn1 le_top] at hv
            obtain ⟨y, hy⟩ := hv
            by_cases horb : ∃ π : Equiv.Perm (Fin (n + 1)), Fin.snoc v y = s ∘ π
            · obtain ⟨π, hπ⟩ := horb
              have hmemπ : (s ∘ π) ∈ G.J (n + 1) (by omega) le_top X := by
                rw [← hπ]; exact hy
              obtain ⟨y', hy'_ne, hy'_mem⟩ :=
                exists_other_witness_of_skolemIndependent G hn1 hsk π X hmemπ
              have hv_eq : Fin.init (s ∘ π) = v := by
                funext j
                have hj := congrFun hπ j.castSucc
                simpa [Fin.init] using hj.symm
              rw [hv_eq] at hy'_mem
              have hy'_off : ∀ π' : Equiv.Perm (Fin (n + 1)), Fin.snoc v y' ≠ s ∘ π' := by
                intro π' hπ'
                have hcast : ∀ j : Fin n, π' j.castSucc = π j.castSucc := by
                  intro j
                  apply hs_inj
                  have h1 := congrFun hπ j.castSucc
                  have h2 := congrFun hπ' j.castSucc
                  simp only [Fin.snoc_castSucc, Function.comp_apply] at h1 h2
                  exact h2.symm.trans h1
                have hlast : π' (Fin.last n) = π (Fin.last n) := by
                  by_contra hne
                  have hne' : π.symm (π' (Fin.last n)) ≠ Fin.last n := by
                    intro heq
                    exact hne (by simpa using congrArg π heq)
                  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hne'
                  have h2 := hcast j
                  have h3 : π' j.castSucc = π' (Fin.last n) := by
                    rw [h2, hj]; simp
                  exact Fin.castSucc_ne_last j (π'.injective h3)
                have hyl : y' = s (π (Fin.last n)) := by
                  have h2 := congrFun hπ' (Fin.last n)
                  simpa [hlast] using h2
                exact hy'_ne hyl
              refine ⟨y', ?_⟩
              rw [htop_off hy'_off]
              exact hy'_mem
            · push Not at horb
              refine ⟨y, ?_⟩
              rw [htop_off horb]
              exact hy
          · rintro ⟨y, hy⟩
            by_cases horb : ∃ π : Equiv.Perm (Fin (n + 1)), Fin.snoc v y = s ∘ π
            · obtain ⟨π, hπ⟩ := horb
              rw [hπ, htop_orbit] at hy
              have hsub : pullback π X ⊆ pullback (π ∘ Fin.castSucc) (proj X) := by
                intro u hu
                refine ⟨u (π (Fin.last n)), ?_⟩
                have hsn : Fin.snoc (u ∘ π ∘ Fin.castSucc) (u (π (Fin.last n))) = u ∘ π := by
                  funext j
                  refine Fin.lastCases ?_ ?_ j
                  · simp
                  · intro i; simp
                rwa [hsn]
              have hmemW : pullback (π ∘ Fin.castSucc) (proj X) ∈ W' :=
                Filter.mem_of_superset hy hsub
              have hns : ¬ Function.Surjective (π ∘ Fin.castSucc) := by
                intro hsurj
                have hcard := Fintype.card_le_of_surjective (π ∘ Fin.castSucc) hsurj
                simp only [Fintype.card_fin] at hcard
                omega
              have hv_in := (hW'_nonSurj hn1 (π ∘ Fin.castSucc) hns (proj X)).1 hmemW
              have hv_eq : s ∘ π ∘ Fin.castSucc = v := by
                funext j
                have hj := congrFun hπ j.castSucc
                simpa using hj.symm
              rwa [hv_eq] at hv_in
            · push Not at horb
              rw [htop_off horb] at hy
              rw [G.map_proj hn1 le_top]
              exact ⟨y, hy⟩
        · rw [hJfun_lt hn1 (le_trans (by norm_cast; omega) hn1N) (by omega),
            hJfun_lt (by omega) hn1N h, G.map_proj hn1 le_top]
      map_lt := fun h2 => by
        rw [hJfun_lt (n := 2) (by omega) h2 (by omega), G.map_lt le_top] }
  refine ⟨A, ?_, ?_⟩
  · intro n hn1 hnM X
    exact hJfun_lt hn1 (by norm_cast; omega) (by omega) X
  · intro hEq
    apply hW'_ne
    ext X
    have hX := congrArg (fun f => s ∈ f X) hEq
    have hAtop : A.J (M + 1) (by omega) le_rfl X = topJ X := hJfun_top X
    rw [hAtop] at hX
    have htop := htop_orbit (Equiv.refl (Fin (M + 1))) X
    simpa [pullback] using (eq_iff_iff.1 hX).symm.trans htop |>.symm

/-- Corollary of Theorem B + Theorem C(i): if `A : ArityAPI α β (M + 1)` (`M ≥ 2`) differs
at top arity `M + 1` from its canonical all-arity reconstruction (over a domain with pairing),
then `A` has NO arity-`(M + 2)` extension. -/
theorem no_extension_of_nongenuine_top {M : ℕ} (hM : 2 ≤ M) (p : α × α ≃ α)
    (A : ArityAPI α β ((M + 1 : ℕ) : ℕ∞))
    (hne : A.J (M + 1) (by omega) le_rfl ≠
      (A.reconstructAPI (by norm_cast; omega)
        (A.comp_of_arity_three (by norm_cast; omega)) p).J (M + 1) (by omega) le_top)
    (B : ArityAPI α β ((M + 2 : ℕ) : ℕ∞))
    (hB2 : B.J2 (by norm_cast; omega) = A.J2 (by norm_cast; omega)) :
    B.J (M + 1) (by omega) (by norm_cast; omega) ≠ A.J (M + 1) (by omega) le_rfl := by
  intro hBM1
  apply hne
  funext X
  rw [← hBM1]
  have hB3 : (3 : ℕ∞) ≤ ((M + 2 : ℕ) : ℕ∞) := by norm_cast; omega
  have hB := B.agree_below_top hB3 p (n := M + 1) (by omega)
    (by exact_mod_cast (by omega : M + 1 + 1 ≤ M + 2)) X
  rw [hB]
  -- Both `reconstructAPI` calls depend only on `J2`, and `B.J2 = A.J2`
  have hB2' : (2 : ℕ∞) ≤ ((M + 2 : ℕ) : ℕ∞) := by norm_cast; omega
  have hA2' : (2 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have hA3' : (3 : ℕ∞) ≤ ((M + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  let GB := B.reconstructAPI hB2' (B.comp_of_arity_three hB3) p
  let GA := A.reconstructAPI hA2' (A.comp_of_arity_three hA3') p
  have hGB2 : GB.J2 (by decide) = GA.J2 (by decide) := by
    rw [B.reconstruct_agree_two hB2' (B.comp_of_arity_three hB3) p,
      A.reconstruct_agree_two hA2' (A.comp_of_arity_three hA3') p]
    exact hB2
  exact ArityAPI.all_arity_unique p GB GA hGB2 (by omega) X

end WithOrders

end TopArityCriterion

/-! ### §6. `R1Calculator` (`by decide`) verification of `< ε₀` calibration anchors -/

section R1CalibrationChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def nFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := ONote.oadd nOne 1 nTwo
private def nOmegaSq : ONote := ONote.oadd nTwo 1 ONote.zero
private def nOmegaSqPlus2 : ONote := ONote.oadd nTwo 1 nTwo
private def nOmegaSqPlus3 : ONote := ONote.oadd nTwo 1 nThree
private def nOmegaCu : ONote := ONote.oadd nThree 1 ONote.zero
private def nOmegaCuPlus3 : ONote := ONote.oadd nThree 1 nThree
private def nOmegaCuPlus4 : ONote := ONote.oadd nThree 1 nFour

/-- `<₁`-anchor for `ω` (`endpoint ω = ω + 1`), verified via `by decide`. -/
theorem r1_anchor_omega :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus2, by decide⟩ = false := by
  decide

/-- `<₁`-anchor for `ω²` (`endpoint (ω²) = ω² + 2`), verified via `by decide`. -/
theorem r1_anchor_omega_sq :
    endpoint nOmegaSq = nOmegaSqPlus2 ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqPlus2, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqPlus3, by decide⟩ = false := by
  decide

/-- `<₁`-anchor for `ω³` (`endpoint (ω³) = ω³ + 3`), verified via `by decide`. -/
theorem r1_anchor_omega_cu :
    endpoint nOmegaCu = nOmegaCuPlus3 ∧
      intervalCheck ⟨nOmegaCu, by decide⟩ ⟨nOmegaCuPlus3, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaCu, by decide⟩ ⟨nOmegaCuPlus4, by decide⟩ = false := by
  decide

end R1CalibrationChecks

end LogicUnity.CrossRepo.EmbeddingArityReconstruction

#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.ArityAPI.comp_of_arity_three
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.ArityAPI.reconstruct_agree_one
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.ArityAPI.reconstruct_agree_two
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.ArityAPI.agree_below_top
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.ArityAPI.all_arity_unique
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.exists_pairing_Iio_cardinal
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.duplicatedSeed_unary_not_arity_three
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.duplicatedSeed_not_comp
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.duplicatedSeed_no_arity_three_ext
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.unique_of_isGenerated
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.exists_ne_of_not_isGenerated
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.not_isGenerated_of_nongenuine_top
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.exists_nongenuine_top_api
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.no_extension_of_nongenuine_top
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.r1_anchor_omega
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.r1_anchor_omega_sq
#print axioms LogicUnity.CrossRepo.EmbeddingArityReconstruction.r1_anchor_omega_cu
