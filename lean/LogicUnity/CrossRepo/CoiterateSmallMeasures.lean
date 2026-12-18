import LogicUnity.CrossRepo.RnKunenCoiterationFodor
import LogicUnity.CrossRepo.MeasureDependentMitchell

/-!
# Terminating Coiteration of Actual Small Iterable One-Measure Structures (`COITERATE`)

Addresses `ROADMAP.md` Queue target **COITERATE** (component 7):
Compare two actual small iterable one-measure structures with a real disagreement, deriving
all hypotheses of `RnKunenCoiterationFodor.LinearCoiterSystem` from genuine transfinite
finite-support iterated ultrapowers (Łoś evaluation via `prodMem`, direct limits from finite
supports, critical-point stability from unused-coordinate invariance, and Boolean negation).

## Main Results

1. **Coordinate-embedding invariance of `prodMem` (`prodMem_reindex_strictMono`, `prodMem_insert_last`):**
   - For any strictly increasing `emb : Fin n → Fin m`, `prodMem M m {ys | ys ∘ emb ∈ S} ↔ prodMem M n S`.
   - Integrating an appended last coordinate `Fin.last n` evaluates the inner measure `{z | ...} ∈ M.U`,
     yielding the exact Łoś formula for stage-`α` membership at the critical point `α`.

2. **Transfinite finite-support iterated ultrapower of a small one-measure structure (`SmallPredFamily`, `StagePred`):**
   - For any regular uncountable `θ` and `α : Pt θ`, `StagePred F α` consists of finite-support
     `s.card`-ary predicate families `(s, c)` with `s ⊂ Iio α`.
   - Functorial transition maps `embStage` (`embStage_comp`), direct limits at every limit stage
     (`stage_dirLim`), exact Łoś membership `memStage` below `α` and `False` at `≥ α`,
     critical-point stability (`memStage_emb_crit`), exact stage-`α` measure formula
     (`memStage_succ_self_iff`), and Boolean complement laws (`memStage_compl`, `stageMeasure_compl`).
   - Cardinality bound `#(StagePred F α) < Cardinal.lift θ` and `Small.{u} (StagePred F α)`.

3. **Instantiating `LinearCoiterSystem θ` (`coiterSystemOfSmallStructs`) & Termination (`coiter_terminates_small_measures`):**
   - Every pair of small one-measure structures `(Ω₁, U₁, F₁)` and `(Ω₂, U₂, F₂)` with
     `∀ n, #(Fᵢ.Carrier n) < θ` instantiates `RnKunenCoiterationFodor.LinearCoiterSystem θ`,
     yielding `∃ γ : Pt θ, Agreed γ`.

4. **Real Disagreement Instances (strictly positive termination `0 < γ < ω₁`):**
   - **Minimal 4-element constant algebra** (`twoSetFamily`): `¬ Agreed 0 ∧ Agreed 1` (exact
     termination at stage 1).
   - **1-ary dependent predicate family** (`depInsertFamily`, using `g₁(x) = A` vs `g₂(x) = insert x A`):
     genuine disagreement at BOTH stage 0 and stage 1 (`¬ Agreed 0 ∧ ¬ Agreed 1`), terminating at
     some countable `γ` with `2 ≤ γ < ω₁`.
   - **A-R1495 `TestExpr` pullback-closed algebra on a Mitchell-order pair `W ◁ U`**
     (`mitchell_pair_coiter_terminates`): given `MitchellLT W U`, `mitchellLT_irrefl` forces a
     separating set `A`; the countable pullback-closed `TestExpr` algebra has `¬ Agreed 0` and
     terminates at a strictly positive countable stage `0 < γ < ω₁`.
-/

namespace LogicUnity.CrossRepo.CoiterateSmallMeasures

open Cardinal Order Set
open scoped Ordinal Cardinal Classical
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.RnKunenCoiterationFodor

universe u v

/-! ### §1. Coordinate-Embedding Invariance & Last-Coordinate Łoś Formula for `prodMem` -/

section ProdMemInvariance

variable {Ω : Type v} [LinearOrder Ω]

/-- Pulling back a `prodMem`-set along any strictly increasing coordinate injection
    `emb : Fin n → Fin m` preserves `prodMem` exactly. -/
theorem prodMem_reindex_strictMono (M : NormalMeasure Ω) :
    ∀ {m n : ℕ} (emb : Fin n → Fin m) (_hemb : StrictMono emb) (S : Set (Fin n → Ω)),
      prodMem M m {ys : Fin m → Ω | (ys ∘ emb) ∈ S} ↔ prodMem M n S
  | 0, 0, emb, _, S => by
      have heq : ∀ ys : Fin 0 → Ω, ys ∘ emb = Fin.elim0 := fun ys =>
        funext fun i => i.elim0
      simp [prodMem, heq]
  | 0, _ + 1, emb, _, _ => Fin.elim0 (emb 0)
  | m + 1, 0, emb, _, S => by
      change {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} ∈ M.U ↔
        Fin.elim0 ∈ S
      have hsub : ∀ x : Ω,
          {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S} =
          {xs : Fin m → Ω | (xs ∘ Fin.elim0) ∈ S} := fun x => by
        ext xs; simp [show (Fin.cons x xs ∘ emb) = Fin.elim0 from funext fun i => i.elim0,
                      show (xs ∘ Fin.elim0) = Fin.elim0 from funext fun i => i.elim0]
      have hih : ∀ x : Ω, prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S} ↔
          Fin.elim0 ∈ S := fun x => by
        rw [hsub x]
        exact prodMem_reindex_strictMono M (m := m) (n := 0) Fin.elim0 (fun i => i.elim0) S
      by_cases hS : Fin.elim0 ∈ S
      · have : {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} = Set.univ := by
          ext x; simp [hih x, hS]
        rw [this]; exact ⟨fun _ => hS, fun _ => Filter.univ_mem⟩
      · have : {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} = ∅ := by
          ext x; simp [hih x, hS]
        rw [this]; exact ⟨fun h => absurd h M.U.empty_notMem, fun h => absurd h hS⟩
  | m + 1, n + 1, emb, hemb, S => by
      by_cases h0 : emb 0 = 0
      · -- Coordinate 0 is in the range of `emb`: peel off coordinate 0 on both sides.
        let emb' : Fin n → Fin m := fun i =>
          (emb i.succ).pred (by
            have hlt : (0 : Fin (m + 1)) < emb i.succ := h0 ▸ hemb (Fin.succ_pos i)
            exact ne_of_gt hlt)
        have hemb' : StrictMono emb' := fun i j hij => by
          have hlt : emb i.succ < emb j.succ := hemb (Fin.succ_lt_succ_iff.mpr hij)
          exact Fin.pred_lt_pred_iff.mpr hlt
        have hcomp : ∀ (x : Ω) (xs : Fin m → Ω),
            Fin.cons x xs ∘ emb = Fin.cons x (xs ∘ emb') := fun x xs => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.comp, h0]
          · intro j
            simp only [Function.comp, Fin.cons_succ]
            have hne : emb j.succ ≠ 0 := ne_of_gt (h0 ▸ hemb (Fin.succ_pos j))
            conv_lhs => rw [← Fin.succ_pred (emb j.succ) hne]
            rfl
        change {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} ∈ M.U ↔
          {x : Ω | prodMem M n {zs : Fin n → Ω | Fin.cons x zs ∈ S}} ∈ M.U
        have hset :
            {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} =
            {x : Ω | prodMem M n {zs : Fin n → Ω | Fin.cons x zs ∈ S}} := by
          ext x
          simp only [Set.mem_setOf_eq]
          have heq : {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S} =
              {xs : Fin m → Ω | (xs ∘ emb') ∈ {zs : Fin n → Ω | Fin.cons x zs ∈ S}} := by
            ext xs; simp [hcomp]
          rw [heq]
          exact prodMem_reindex_strictMono M emb' hemb' {zs | Fin.cons x zs ∈ S}
        rw [hset]
      · -- Coordinate 0 is NOT in the range of `emb`: every `emb i` is `> 0`.
        let emb' : Fin (n + 1) → Fin m := fun i =>
          (emb i).pred (by
            intro hzi
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact h0 hzi
            · have : emb 0 < emb j.succ := hemb (Fin.succ_pos j)
              rw [hzi] at this
              exact absurd this (Fin.not_lt_zero _))
        have hemb' : StrictMono emb' := fun i j hij =>
          Fin.pred_lt_pred_iff.mpr (hemb hij)
        have hcomp : ∀ (x : Ω) (xs : Fin m → Ω),
            Fin.cons x xs ∘ emb = xs ∘ emb' := fun x xs => by
          funext i
          simp only [Function.comp]
          have hne : emb i ≠ 0 := by
            intro hzi
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact h0 hzi
            · have : emb 0 < emb j.succ := hemb (Fin.succ_pos j)
              rw [hzi] at this
              exact absurd this (Fin.not_lt_zero _)
          conv_lhs => rw [← Fin.succ_pred (emb i) hne]
          rfl
        change {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} ∈ M.U ↔
          prodMem M (n + 1) S
        have hih : ∀ x : Ω,
            prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S} ↔
            prodMem M (n + 1) S := fun x => by
          have heq : {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S} =
              {xs : Fin m → Ω | (xs ∘ emb') ∈ S} := by
            ext xs; simp [hcomp]
          rw [heq]
          exact prodMem_reindex_strictMono M emb' hemb' S
        by_cases hS : prodMem M (n + 1) S
        · have : {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} = Set.univ := by
            ext x; simp [hih x, hS]
          rw [this]; exact ⟨fun _ => hS, fun _ => Filter.univ_mem⟩
        · have : {x : Ω | prodMem M m {xs : Fin m → Ω | (Fin.cons x xs ∘ emb) ∈ S}} = ∅ := by
            ext x; simp [hih x, hS]
          rw [this]; exact ⟨fun h => absurd h M.U.empty_notMem, fun h => absurd h hS⟩

/-- Integrating out an appended last coordinate `Fin.last n` evaluates the inner measure
    `{z : Ω | ...} ∈ M.U` at each fixed `xs : Fin n → Ω`. -/
theorem prodMem_snoc (M : NormalMeasure Ω) :
    ∀ {n : ℕ} (P : (Fin n → Ω) → Set Ω),
      prodMem M (n + 1) {ys : Fin (n + 1) → Ω | ys (Fin.last n) ∈ P (ys ∘ Fin.castSucc)} ↔
      prodMem M n {xs : Fin n → Ω | P xs ∈ M.U}
  | 0, P => by
      change {x : Ω | prodMem M 0 {xs : Fin 0 → Ω |
        (Fin.cons x xs : Fin 1 → Ω) (Fin.last 0) ∈ P ((Fin.cons x xs : Fin 1 → Ω) ∘ Fin.castSucc)}} ∈ M.U ↔
        P Fin.elim0 ∈ M.U
      have hset : {x : Ω | prodMem M 0 {xs : Fin 0 → Ω |
          (Fin.cons x xs : Fin 1 → Ω) (Fin.last 0) ∈ P ((Fin.cons x xs : Fin 1 → Ω) ∘ Fin.castSucc)}} = P Fin.elim0 := by
        ext x
        simp only [Set.mem_setOf_eq, prodMem]
        have h1 : (Fin.cons x Fin.elim0 : Fin 1 → Ω) (Fin.last 0) = x := rfl
        have h2 : (Fin.cons x Fin.elim0 : Fin 1 → Ω) ∘ Fin.castSucc = Fin.elim0 :=
          funext fun i => i.elim0
        rw [h1, h2]
      rw [hset]
  | n + 1, P => by
      change {x : Ω | prodMem M (n + 1) {xs : Fin (n + 1) → Ω |
        (Fin.cons x xs : Fin (n + 2) → Ω) (Fin.last (n + 1)) ∈
          P ((Fin.cons x xs : Fin (n + 2) → Ω) ∘ Fin.castSucc)}} ∈ M.U ↔
        {x : Ω | prodMem M n {zs : Fin n → Ω | P (Fin.cons x zs) ∈ M.U}} ∈ M.U
      have hset :
          {x : Ω | prodMem M (n + 1) {xs : Fin (n + 1) → Ω |
            (Fin.cons x xs : Fin (n + 2) → Ω) (Fin.last (n + 1)) ∈
              P ((Fin.cons x xs : Fin (n + 2) → Ω) ∘ Fin.castSucc)}} =
          {x : Ω | prodMem M n {zs : Fin n → Ω | P (Fin.cons x zs) ∈ M.U}} := by
        ext x
        simp only [Set.mem_setOf_eq]
        have heq : {xs : Fin (n + 1) → Ω |
            (Fin.cons x xs : Fin (n + 2) → Ω) (Fin.last (n + 1)) ∈
              P ((Fin.cons x xs : Fin (n + 2) → Ω) ∘ Fin.castSucc)} =
            {xs : Fin (n + 1) → Ω |
              xs (Fin.last n) ∈ P (Fin.cons x (xs ∘ Fin.castSucc))} := by
          ext xs
          have h1 : (Fin.cons x xs : Fin (n + 2) → Ω) (Fin.last (n + 1)) = xs (Fin.last n) := by
            rw [← Fin.succ_last, Fin.cons_succ]
          have h2 : (Fin.cons x xs : Fin (n + 2) → Ω) ∘ Fin.castSucc =
              Fin.cons x (xs ∘ Fin.castSucc) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
          simp only [Set.mem_setOf_eq]
          rw [h1, h2]
        rw [heq]
        exact prodMem_snoc M (fun zs => P (Fin.cons x zs))
      rw [hset]

end ProdMemInvariance

/-! ### §2. Transfinite Finite-Support Iterated Ultrapowers of Small One-Measure Structures -/

section TransfiniteIterUlt

/-- A small family of finite-arity predicate functions on a well-order `Ω`, closed under
    pointwise Boolean complement. Each `c : Carrier n` represents an `n`-ary definable
    family `eval c : (Fin n → Ω) → Set Ω` of subsets of `Ω` parametrized by `n` lower seeds. -/
structure SmallPredFamily (Ω : Type v) where
  Carrier : ℕ → Type u
  eval : ∀ {n : ℕ}, Carrier n → (Fin n → Ω) → Set Ω
  compl : ∀ {n : ℕ}, Carrier n → Carrier n
  eval_compl : ∀ {n : ℕ} (c : Carrier n) (xs : Fin n → Ω),
    eval (compl c) xs = (eval c xs)ᶜ

variable {θ : Cardinal.{u}} {Ω : Type v} [LinearOrder Ω]

/-- An element of the stage-`α` finite-support iterated ultrapower of `F`:
    a finite support `s ⊂ Iio α` together with an `s.card`-ary predicate family `c`. -/
structure StagePred (F : SmallPredFamily.{u, v} Ω) (α : Pt θ) where
  supp : Finset (Pt θ)
  supp_lt : ∀ γ ∈ supp, γ < α
  code : F.Carrier supp.card

namespace StagePred

variable {F : SmallPredFamily.{u, v} Ω}

omit [LinearOrder Ω] in
/-- Functorial transition embedding `π_{α, β} : StagePred F α → StagePred F β`. -/
def emb {α β : Pt θ} (hαβ : α ≤ β) (x : StagePred F α) : StagePred F β where
  supp := x.supp
  supp_lt := fun γ hγ => (x.supp_lt γ hγ).trans_le hαβ
  code := x.code

omit [LinearOrder Ω] in
@[simp] theorem emb_comp {α β γ : Pt θ} (h1 : α ≤ β) (h2 : β ≤ γ) (x : StagePred F α) :
    emb h2 (emb h1 x) = emb (h1.trans h2) x := rfl

omit [LinearOrder Ω] in
@[simp] theorem emb_supp {α β : Pt θ} (hαβ : α ≤ β) (x : StagePred F α) :
    (emb hαβ x).supp = x.supp := rfl

omit [LinearOrder Ω] in
/-- Boolean complement at stage `α`. -/
def neg {α : Pt θ} (x : StagePred F α) : StagePred F α where
  supp := x.supp
  supp_lt := x.supp_lt
  code := F.compl x.code

omit [LinearOrder Ω] in
@[simp] theorem emb_neg {α β : Pt θ} (hαβ : α ≤ β) (x : StagePred F α) :
    emb hαβ (neg x) = neg (emb hαβ x) := rfl

omit [LinearOrder Ω] in
/-- Direct-limit property at every limit stage `α`: every finite-support element comes from
    some strictly earlier stage `ξ < α`. -/
theorem dirLim (hω : ℵ₀ < θ) {α : Pt θ} (hlim : Order.IsSuccLimit α.1) (x : StagePred F α) :
    ∃ (ξ : Pt θ) (hξ : ξ < α) (a : StagePred F ξ), emb hξ.le a = x := by
  by_cases hne : x.supp.Nonempty
  · let m : Pt θ := x.supp.max' hne
    have hm_lt : m < α := x.supp_lt m (Finset.max'_mem x.supp hne)
    let ξ : Pt θ := pt_succ hω m
    have hξ_lt : ξ < α := by
      change Order.succ m.1 < α.1
      exact hlim.succ_lt hm_lt
    refine ⟨ξ, hξ_lt, ⟨x.supp, fun γ hγ => ?_, x.code⟩, rfl⟩
    exact (Finset.le_max' x.supp γ hγ).trans_lt (lt_pt_succ hω m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0_lt : pt_zero hω < α := by
      change (0 : Ordinal.{u}) < α.1
      exact hlim.bot_lt
    refine ⟨pt_zero hω, h0_lt, ⟨x.supp, fun γ hγ => ?_, x.code⟩, rfl⟩
    rw [hne] at hγ
    exact absurd hγ (Finset.notMem_empty _)

end StagePred

/-- Canonical order-preserving index inclusion `Fin s.card → Fin (insert ξ s).card`. -/
noncomputable def insertEmb (s : Finset (Pt θ)) (ξ : Pt θ) :
    Fin s.card → Fin (insert ξ s).card :=
  fun i =>
    let e_s := s.orderIsoOfFin rfl
    let e_t := (insert ξ s).orderIsoOfFin rfl
    e_t.symm ⟨(e_s i).1, Finset.mem_insert_of_mem (e_s i).2⟩

/-- Canonical index of `ξ` inside the sorted enumeration of `insert ξ s`. -/
noncomputable def insertIdx (s : Finset (Pt θ)) (ξ : Pt θ) :
    Fin (insert ξ s).card :=
  let e_t := (insert ξ s).orderIsoOfFin rfl
  e_t.symm ⟨ξ, Finset.mem_insert_self ξ s⟩

/-- When `∀ γ ∈ s, γ < α`, inserting `α` puts `α` at `Fin.last s.card` and shifts `s` by
    `Fin.castSucc` (up to the `card_insert_of_notMem` cast). -/
theorem insert_strict_above_eval {s : Finset (Pt θ)} {α : Pt θ} (hs : ∀ γ ∈ s, γ < α)
    (P : (Fin s.card → Ω) → Set Ω) (U : NormalMeasure Ω) :
    prodMem U (insert α s).card
      {ys : Fin (insert α s).card → Ω |
        ys (insertIdx s α) ∈ P (ys ∘ insertEmb s α)} ↔
    prodMem U s.card {xs : Fin s.card → Ω | P xs ∈ U.U} := by
  have hnotmem : α ∉ s := fun h => (hs α h).false
  have hcard : (insert α s).card = s.card + 1 := Finset.card_insert_of_notMem hnotmem
  -- Transport along `finCongr hcard : Fin (insert α s).card ≃o Fin (s.card + 1)`.
  let eqv : Fin (s.card + 1) ≃o Fin (insert α s).card := Fin.castOrderIso hcard.symm
  have hidx : insertIdx s α = eqv (Fin.last s.card) := by
    let e_t := (insert α s).orderIsoOfFin rfl
    apply e_t.injective
    apply Subtype.ext
    have hmax : ∀ y ∈ insert α s, y ≤ α := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact le_rfl
      · exact (hs y hys).le
    have hle : (e_t (eqv (Fin.last s.card))).1 ≤ α := hmax _ (e_t _).2
    have hmem : insertIdx s α ≤ eqv (Fin.last s.card) := by
      rw [← eqv.apply_symm_apply (insertIdx s α), eqv.le_iff_le]
      exact Fin.le_last _
    have hge : α ≤ (e_t (eqv (Fin.last s.card))).1 := by
      have hmono_le : (e_t (insertIdx s α)).1 ≤ (e_t (eqv (Fin.last s.card))).1 :=
        e_t.monotone hmem
      have h1 : (e_t (insertIdx s α)).1 = α := by
        simp only [insertIdx, e_t, OrderIso.apply_symm_apply]
      exact le_of_eq_of_le h1.symm hmono_le
    have h1 : (e_t (insertIdx s α)).1 = α := by
      simp only [insertIdx, e_t, OrderIso.apply_symm_apply]
    rw [h1]
    exact le_antisymm hge hle
  have hemb : ∀ i : Fin s.card, insertEmb s α i = eqv (Fin.castSucc i) := by
    intro i
    let e_s := s.orderIsoOfFin rfl
    let e_t := (insert α s).orderIsoOfFin rfl
    have hlt_last : ∀ j : Fin s.card, eqv.symm (insertEmb s α j) < Fin.last s.card := by
      intro j
      rw [← eqv.lt_iff_lt, OrderIso.apply_symm_apply, ← hidx]
      change e_t.symm ⟨(e_s j).1, _⟩ < e_t.symm ⟨α, _⟩
      exact e_t.symm.strictMono (hs (e_s j).1 (e_s j).2)
    let f : Fin s.card → Fin s.card := fun j =>
      (eqv.symm (insertEmb s α j)).castPred (ne_of_lt (hlt_last j))
    have hmono : StrictMono f := fun a b hab => by
      have h1 : insertEmb s α a < insertEmb s α b :=
        e_t.symm.strictMono (e_s.strictMono hab)
      have h2 : eqv.symm (insertEmb s α a) < eqv.symm (insertEmb s α b) :=
        eqv.symm.strictMono h1
      exact Fin.castPred_lt_castPred_iff.mpr h2
    have hid : ∀ j : Fin s.card, f j = j := by
      have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hmono.injective
      let e := Equiv.ofBijective f hbij
      have hsymm_mono : StrictMono e.symm := fun a b hab => by
        by_contra! hle
        have hle' : f (e.symm b) ≤ f (e.symm a) := hmono.monotone hle
        have hfb : f (e.symm b) = b := e.apply_symm_apply b
        have hfa : f (e.symm a) = a := e.apply_symm_apply a
        rw [hfb, hfa] at hle'
        exact hab.not_ge hle'
      have hle_id : ∀ j : Fin s.card, j ≤ f j := fun j => hmono.id_le j
      have hge_id : ∀ j : Fin s.card, f j ≤ j := fun j => by
        have := hsymm_mono.id_le (f j)
        have hinv : e.symm (f j) = j := e.symm_apply_apply j
        rwa [hinv] at this
      exact fun j => le_antisymm (hge_id j) (hle_id j)
    have hstep : eqv.symm (insertEmb s α i) = Fin.castSucc i := by
      have := congrArg Fin.castSucc (hid i)
      simpa [f, Fin.castSucc_castPred] using this
    exact (eqv.symm_apply_eq.mp hstep)
  -- Now apply `prodMem_reindex_strictMono` along `eqv` and `prodMem_snoc`.
  have h1 : prodMem U (insert α s).card
      {ys : Fin (insert α s).card → Ω | ys (insertIdx s α) ∈ P (ys ∘ insertEmb s α)} ↔
      prodMem U (s.card + 1)
      {zs : Fin (s.card + 1) → Ω | zs (Fin.last s.card) ∈ P (zs ∘ Fin.castSucc)} := by
    have heq : {zs : Fin (s.card + 1) → Ω | zs (Fin.last s.card) ∈ P (zs ∘ Fin.castSucc)} =
        {zs : Fin (s.card + 1) → Ω | (zs ∘ eqv.symm) ∈
          {ys : Fin (insert α s).card → Ω | ys (insertIdx s α) ∈ P (ys ∘ insertEmb s α)}} := by
      ext zs
      simp only [Set.mem_setOf_eq, Function.comp_apply, hidx, OrderIso.symm_apply_apply]
      have hcomp : (zs ∘ eqv.symm) ∘ insertEmb s α = zs ∘ Fin.castSucc := by
        funext i
        simp [Function.comp, hemb i]
      rw [hcomp]
    rw [heq]
    exact (prodMem_reindex_strictMono U eqv.symm eqv.symm.strictMono _).symm
  rw [h1]
  exact prodMem_snoc U P

/-- Łoś evaluation of `seed ξ ∈ x` at stage `α`:
    - for `ξ < α`, evaluates `prodMem U (insert ξ x.supp).card` at `insertIdx` and `insertEmb`;
    - for `α ≤ ξ`, evaluates to `False` (since `x` is a subset of `κ_α = seed α`). -/
def memStage {F : SmallPredFamily.{u, v} Ω} (U : NormalMeasure Ω) (α : Pt θ)
    (x : StagePred F α) (ξ : Pt θ) : Prop :=
  if ξ < α then
    prodMem U (insert ξ x.supp).card
      {ys : Fin (insert ξ x.supp).card → Ω |
        ys (insertIdx x.supp ξ) ∈ F.eval x.code (ys ∘ insertEmb x.supp ξ)}
  else False

/-- The stage-`α` measure predicate `x ∈ U_α`: `prodMem U x.supp.card {xs | F.eval x.code xs ∈ U.U}`. -/
def stageMeasure {F : SmallPredFamily.{u, v} Ω} (U : NormalMeasure Ω) (α : Pt θ)
    (x : StagePred F α) : Prop :=
  prodMem U x.supp.card {xs : Fin x.supp.card → Ω | F.eval x.code xs ∈ U.U}

/-- Exact Łoś law at the critical point: `seed α ∈ π_{α, α+1}(x) ↔ x ∈ U_α`. -/
theorem memStage_succ_self_iff (hω : ℵ₀ < θ) {F : SmallPredFamily.{u, v} Ω}
    (U : NormalMeasure Ω) (α : Pt θ) (x : StagePred F α) :
    memStage U (pt_succ hω α) (StagePred.emb (lt_pt_succ hω α).le x) α ↔
    stageMeasure U α x := by
  unfold memStage stageMeasure
  rw [if_pos (lt_pt_succ hω α)]
  exact insert_strict_above_eval x.supp_lt (F.eval x.code) U

/-- **Critical-point stability (`memM_emb_crit`):** for any `β ≥ α + 1`, membership of `seed α`
    in `π_{α, β}(x)` agrees with its membership in `π_{α, α+1}(x)`. -/
theorem memStage_emb_crit (hω : ℵ₀ < θ) {F : SmallPredFamily.{u, v} Ω}
    (U : NormalMeasure Ω) (α β : Pt θ) (h : pt_succ hω α ≤ β) (x : StagePred F α) :
    memStage U β (StagePred.emb ((lt_pt_succ hω α).le.trans h) x) α ↔
    memStage U (pt_succ hω α) (StagePred.emb (lt_pt_succ hω α).le x) α := by
  unfold memStage
  rw [if_pos ((lt_pt_succ hω α).trans_le h), if_pos (lt_pt_succ hω α)]
  rfl

/-- Boolean complement flips `memStage` for all `ξ < α`. -/
theorem memStage_neg_of_lt {F : SmallPredFamily.{u, v} Ω} (U : NormalMeasure Ω)
    {α ξ : Pt θ} (hξ : ξ < α) (x : StagePred F α) :
    memStage U α (StagePred.neg x) ξ ↔ ¬ memStage U α x ξ := by
  unfold memStage
  rw [if_pos hξ, if_pos hξ]
  have heq :
      {ys : Fin (insert ξ x.supp).card → Ω |
        ys (insertIdx x.supp ξ) ∈ F.eval (F.compl x.code) (ys ∘ insertEmb x.supp ξ)} =
      ({ys : Fin (insert ξ x.supp).card → Ω |
        ys (insertIdx x.supp ξ) ∈ F.eval x.code (ys ∘ insertEmb x.supp ξ)})ᶜ := by
    ext ys
    simp [F.eval_compl]
  change prodMem U (insert ξ x.supp).card
    {ys | ys (insertIdx x.supp ξ) ∈ F.eval (F.compl x.code) (ys ∘ insertEmb x.supp ξ)} ↔ _
  rw [heq]
  exact prodMem_compl_iff U

/-- Boolean complement flips `memStage` at `α ≤ ξ` vacuously (both sides are `False`). -/
theorem memStage_of_le {F : SmallPredFamily.{u, v} Ω} (U : NormalMeasure Ω)
    {α ξ : Pt θ} (hξ : α ≤ ξ) (x : StagePred F α) :
    ¬ memStage U α x ξ := by
  unfold memStage
  rw [if_neg (not_lt.mpr hξ)]
  exact id

/-- Boolean complement flips `stageMeasure U α`. -/
theorem stageMeasure_neg {F : SmallPredFamily.{u, v} Ω} (U : NormalMeasure Ω)
    {α : Pt θ} (x : StagePred F α) :
    stageMeasure U α (StagePred.neg x) ↔ ¬ stageMeasure U α x := by
  unfold stageMeasure
  have heq :
      {xs : Fin x.supp.card → Ω | F.eval (F.compl x.code) xs ∈ U.U} =
      ({xs : Fin x.supp.card → Ω | F.eval x.code xs ∈ U.U})ᶜ := by
    ext xs
    simp [F.eval_compl, Ultrafilter.compl_mem_iff_notMem]
  change prodMem U x.supp.card {xs | F.eval (F.compl x.code) xs ∈ U.U} ↔ _
  rw [heq]
  exact prodMem_compl_iff U

/-! ### Cardinality & `Small.{u}` for `StagePred F α` -/

/-- `Set.Iio α` is `Small.{u}` for any `α : Pt θ`, since `α.1 < θ.ord` is an ordinal in `u`. -/
theorem small_Iio_pt (α : Pt θ) : Small.{u} (Set.Iio α) := by
  have heqv : Set.Iio α ≃ Set.Iio α.1 :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, hx⟩
      invFun := fun ⟨o, ho⟩ => ⟨⟨o, Set.mem_Iio.mpr (lt_trans ho α.2)⟩, ho⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsmall : Small.{u} (Set.Iio α.1) := by
    have hcard : #(Set.Iio α.1) = #(ULift.{u + 1, u} α.1.card.out) := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_uLift, Cardinal.mk_out]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    exact ⟨α.1.card.out, ⟨e.trans Equiv.ulift⟩⟩
  exact small_of_injective heqv.injective

/-- Canonical injection of `StagePred F α` into the `Type u` product
    `Finset (Shrink.{u} (Set.Iio α)) × Σ n, F.Carrier n`. -/
noncomputable def stagePredEmb (F : SmallPredFamily.{u, v} Ω) (α : Pt θ) :
    haveI : Small.{u} (Set.Iio α) := small_Iio_pt α
    StagePred F α → Finset (Shrink.{u} (Set.Iio α)) × Σ n : ℕ, F.Carrier n :=
  haveI : Small.{u} (Set.Iio α) := small_Iio_pt α
  fun x =>
    (x.supp.attach.image fun γ => equivShrink (Set.Iio α) ⟨γ.1, Set.mem_Iio.mpr (x.supp_lt γ.1 γ.2)⟩,
     ⟨x.supp.card, x.code⟩)

omit [LinearOrder Ω] in
theorem stagePredEmb_injective (F : SmallPredFamily.{u, v} Ω) (α : Pt θ) :
    Function.Injective (stagePredEmb F α) := by
  haveI : Small.{u} (Set.Iio α) := small_Iio_pt α
  intro x₁ x₂ heq
  have h1 : (stagePredEmb F α x₁).1 = (stagePredEmb F α x₂).1 := congrArg Prod.fst heq
  have h2 : (stagePredEmb F α x₁).2 = (stagePredEmb F α x₂).2 := congrArg Prod.snd heq
  have hsupp : x₁.supp = x₂.supp := by
    ext γ
    constructor <;> intro hγ
    · have hmem : equivShrink (Set.Iio α) ⟨γ, Set.mem_Iio.mpr (x₁.supp_lt γ hγ)⟩ ∈
          (stagePredEmb F α x₁).1 :=
        Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
      rw [h1] at hmem
      obtain ⟨⟨δ, hδ⟩, _, hδeq⟩ := Finset.mem_image.mp hmem
      have hval : δ = γ := congrArg Subtype.val ((equivShrink (Set.Iio α)).injective hδeq)
      exact hval ▸ hδ
    · have hmem : equivShrink (Set.Iio α) ⟨γ, Set.mem_Iio.mpr (x₂.supp_lt γ hγ)⟩ ∈
          (stagePredEmb F α x₂).1 :=
        Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
      rw [← h1] at hmem
      obtain ⟨⟨δ, hδ⟩, _, hδeq⟩ := Finset.mem_image.mp hmem
      have hval : δ = γ := congrArg Subtype.val ((equivShrink (Set.Iio α)).injective hδeq)
      exact hval ▸ hδ
  cases x₁ with | mk s₁ hs₁ c₁ =>
  cases x₂ with | mk s₂ hs₂ c₂ =>
  simp only at hsupp
  subst hsupp
  simp only [stagePredEmb, Sigma.mk.injEq, heq_eq_eq, true_and] at h2
  subst h2
  rfl

omit [LinearOrder Ω] in
theorem small_stagePred (F : SmallPredFamily.{u, v} Ω) (α : Pt θ) :
    Small.{u} (StagePred F α) := by
  haveI : Small.{u} (Set.Iio α) := small_Iio_pt α
  exact small_of_injective (stagePredEmb_injective F α)

omit [LinearOrder Ω] in
/-- Cardinality of `Shrink.{u} (StagePred F α)` is `< θ` whenever `θ` is regular uncountable
    and `∀ n, #(F.Carrier n) < θ`. -/
theorem mk_shrink_stagePred_lt (hθ : θ.IsRegular) (hω : ℵ₀ < θ)
    (F : SmallPredFamily.{u, v} Ω) (hF : ∀ n : ℕ, #(F.Carrier n) < θ) (α : Pt θ) :
    haveI : Small.{u} (StagePred F α) := small_stagePred F α
    #(Shrink.{u} (StagePred F α)) < θ := by
  haveI : Small.{u} (StagePred F α) := small_stagePred F α
  haveI : Small.{u} (Set.Iio α) := small_Iio_pt α
  -- Bound `#(Shrink (Set.Iio α)) < θ`
  have hIio_lt : #(Shrink.{u} (Set.Iio α)) < θ := by
    have hcard : Cardinal.lift.{u + 1, u} #(Shrink.{u} (Set.Iio α)) = #(Set.Iio α) := by
      calc Cardinal.lift.{u + 1, u} #(Shrink.{u} (Set.Iio α))
          = #(ULift.{u + 1, u} (Shrink.{u} (Set.Iio α))) := (Cardinal.mk_uLift _).symm
        _ = #(Set.Iio α) :=
            Cardinal.mk_congr (Equiv.ulift.{u + 1, u}.trans (equivShrink (Set.Iio α)).symm)
    have hIio_eq : #(Set.Iio α) = Cardinal.lift.{u + 1, u} α.1.card := by
      have heqv : Set.Iio α ≃ Set.Iio α.1 :=
        { toFun := fun ⟨x, hx⟩ => ⟨x.1, hx⟩
          invFun := fun ⟨o, ho⟩ => ⟨⟨o, Set.mem_Iio.mpr (lt_trans ho α.2)⟩, ho⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Cardinal.mk_congr heqv, Cardinal.mk_Iio_ordinal]
    have hlt_lift : Cardinal.lift.{u + 1, u} #(Shrink.{u} (Set.Iio α)) <
        Cardinal.lift.{u + 1, u} θ := by
      rw [hcard, hIio_eq, Cardinal.lift_lt]
      exact Cardinal.lt_ord.mp α.2
    exact Cardinal.lift_lt.mp hlt_lift
  -- Bound `#(Finset (Shrink (Set.Iio α))) < θ`
  have hFinset_lt : #(Finset (Shrink.{u} (Set.Iio α))) < θ := by
    by_cases hfin : Finite (Shrink.{u} (Set.Iio α))
    · haveI := hfin
      exact (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).trans hω
    · haveI : Infinite (Shrink.{u} (Set.Iio α)) := not_finite_iff_infinite.mp hfin
      rw [Cardinal.mk_finset_of_infinite]
      exact hIio_lt
  -- Bound `⨆ n : ℕ, #(F.Carrier n) < θ` using regularity of `θ` and `ℵ₀ < θ`
  have hSup_lt : (⨆ n : ℕ, #(F.Carrier n)) < θ := by
    have hcof : Cardinal.lift.{u, 0} #(ℕ) < (Cardinal.lift.{0, u} θ).ord.cof := by
      simpa [hθ.cof_ord] using hω
    exact Cardinal.lift_iSup_lt_of_lt_cof_ord hcof hF
  -- Bound `#(Σ n : ℕ, F.Carrier n) < θ`
  have hSigma_lt : #(Σ n : ℕ, F.Carrier n) < θ := by
    have hle : #(Σ n : ℕ, F.Carrier n) ≤ ℵ₀ * (⨆ n : ℕ, #(F.Carrier n)) := by
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun n : ℕ => #(F.Carrier n))
          ≤ Cardinal.sum (fun _ : ℕ => ⨆ n : ℕ, #(F.Carrier n)) := by
            apply Cardinal.sum_le_sum
            intro n
            exact le_ciSup ⟨θ, by rintro _ ⟨k, rfl⟩; exact (hF k).le⟩ n
        _ = ℵ₀ * (⨆ n : ℕ, #(F.Carrier n)) := by
            rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact hle.trans_lt (Cardinal.mul_lt_of_lt hθ.aleph0_le hω hSup_lt)
  -- Inject `Shrink (StagePred F α)` into `Finset (Shrink (Set.Iio α)) × Σ n, F.Carrier n`
  have hinj : Function.Injective (fun y : Shrink.{u} (StagePred F α) =>
      stagePredEmb F α ((equivShrink (StagePred F α)).symm y)) :=
    (stagePredEmb_injective F α).comp (equivShrink (StagePred F α)).symm.injective
  exact (Cardinal.mk_le_of_injective hinj).trans_lt
    (by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt hθ.aleph0_le hFinset_lt hSigma_lt)

end TransfiniteIterUlt

/-! ### §3. Instantiating `RnKunenCoiterationFodor.LinearCoiterSystem` & Termination -/

section CoiterationSystem

variable {θ : Cardinal.{u}} {Ω₁ Ω₂ : Type v} [LinearOrder Ω₁] [LinearOrder Ω₂]

/-- Stage-`α` agreement between two small one-measure structures `(Ω₁, U₁, F₁)` and
    `(Ω₂, U₂, F₂)`: every pair `(x, y)` of stage-`α` predicates with identical seed-extensions
    below `α` receives the same stage-`α` measure. -/
def StageAgreed (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{u, v} Ω₁)
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{u, v} Ω₂) (α : Pt θ) : Prop :=
  ∀ (x : StagePred F₁ α) (y : StagePred F₂ α),
    (∀ ξ : Pt θ, ξ < α → (memStage U₁ α x ξ ↔ memStage U₂ α y ξ)) →
    (stageMeasure U₁ α x ↔ stageMeasure U₂ α y)

/-- If `¬ StageAgreed`, Boolean complement closure ensures an oriented disagreement witness
    `(x, y)` with identical seed-extension everywhere (`∀ ξ, memStage U₁ α x ξ ↔ memStage U₂ α y ξ`),
    `stageMeasure U₁ α x`, and `¬ stageMeasure U₂ α y`. -/
theorem exists_oriented_disagreement {U₁ : NormalMeasure Ω₁} {F₁ : SmallPredFamily.{u, v} Ω₁}
    {U₂ : NormalMeasure Ω₂} {F₂ : SmallPredFamily.{u, v} Ω₂} {α : Pt θ}
    (h : ¬ StageAgreed U₁ F₁ U₂ F₂ α) :
    ∃ (x : StagePred F₁ α) (y : StagePred F₂ α),
      (∀ ξ : Pt θ, memStage U₁ α x ξ ↔ memStage U₂ α y ξ) ∧
      stageMeasure U₁ α x ∧ ¬ stageMeasure U₂ α y := by
  unfold StageAgreed at h
  push Not at h
  obtain ⟨x, y, hext, hne⟩ := h
  have hfull : ∀ ξ : Pt θ, memStage U₁ α x ξ ↔ memStage U₂ α y ξ := fun ξ => by
    by_cases hlt : ξ < α
    · exact hext ξ hlt
    · have hle : α ≤ ξ := not_lt.mp hlt
      exact ⟨fun hm => absurd hm (memStage_of_le U₁ hle x),
             fun hm => absurd hm (memStage_of_le U₂ hle y)⟩
  rcases hne with ⟨hx, hny⟩ | ⟨hnx, hy⟩
  · exact ⟨x, y, hfull, hx, hny⟩
  · refine ⟨StagePred.neg x, StagePred.neg y, ?_,
      (stageMeasure_neg U₁ x).mpr hnx,
      fun hny => ((stageMeasure_neg U₂ y).mp hny) hy⟩
    intro ξ
    by_cases hlt : ξ < α
    · rw [memStage_neg_of_lt U₁ hlt x, memStage_neg_of_lt U₂ hlt y]
      exact not_congr (hext ξ hlt)
    · have hle : α ≤ ξ := not_lt.mp hlt
      exact ⟨fun hm => absurd hm (memStage_of_le U₁ hle _),
             fun hm => absurd hm (memStage_of_le U₂ hle _)⟩

/-- **Deriving `RnKunenCoiterationFodor.LinearCoiterSystem θ`** from two actual small
    one-measure structures `(Ω₁, U₁, F₁)` and `(Ω₂, U₂, F₂)`. -/
noncomputable def coiterSystemOfSmallStructs (hθ : θ.IsRegular) (hω : ℵ₀ < θ)
    (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{u, v} Ω₁) (hF₁ : ∀ n, #(F₁.Carrier n) < θ)
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{u, v} Ω₂) (hF₂ : ∀ n, #(F₂.Carrier n) < θ) :
    LinearCoiterSystem θ := by
  haveI hSm₁ : ∀ α : Pt θ, Small.{u} (StagePred F₁ α) := small_stagePred F₁
  haveI hSm₂ : ∀ α : Pt θ, Small.{u} (StagePred F₂ α) := small_stagePred F₂
  exact
    { hθ := hθ
      hω := hω
      Agreed := StageAgreed U₁ F₁ U₂ F₂
      M := fun α => Shrink.{u} (StagePred F₁ α)
      N := fun α => Shrink.{u} (StagePred F₂ α)
      M_small := fun α => mk_shrink_stagePred_lt hθ hω F₁ hF₁ α
      N_small := fun α => mk_shrink_stagePred_lt hθ hω F₂ hF₂ α
      π := fun hαβ x =>
        equivShrink (StagePred F₁ _) (StagePred.emb hαβ ((equivShrink (StagePred F₁ _)).symm x))
      σ := fun hαβ y =>
        equivShrink (StagePred F₂ _) (StagePred.emb hαβ ((equivShrink (StagePred F₂ _)).symm y))
      π_comp := fun h1 h2 x => by
        simp only [Equiv.symm_apply_apply, StagePred.emb_comp]
      σ_comp := fun h1 h2 y => by
        simp only [Equiv.symm_apply_apply, StagePred.emb_comp]
      M_dirLim := fun α hlim x => by
        obtain ⟨ξ, hξ, a, ha⟩ := StagePred.dirLim hω hlim ((equivShrink (StagePred F₁ α)).symm x)
        refine ⟨ξ, hξ, equivShrink (StagePred F₁ ξ) a, ?_⟩
        simp only [Equiv.symm_apply_apply, ha, Equiv.apply_symm_apply]
      N_dirLim := fun α hlim y => by
        obtain ⟨ξ, hξ, b, hb⟩ := StagePred.dirLim hω hlim ((equivShrink (StagePred F₂ α)).symm y)
        refine ⟨ξ, hξ, equivShrink (StagePred F₂ ξ) b, ?_⟩
        simp only [Equiv.symm_apply_apply, hb, Equiv.apply_symm_apply]
      crit := id
      crit_strictMono := strictMono_id
      crit_cont := fun d _ _ m hm => by simpa using hm
      memM := fun α x ξ => memStage U₁ α ((equivShrink (StagePred F₁ α)).symm x) ξ
      memN := fun α y ξ => memStage U₂ α ((equivShrink (StagePred F₂ α)).symm y) ξ
      memM_emb_crit := fun α β h x => by
        simp only [id_eq, Equiv.symm_apply_apply]
        exact memStage_emb_crit hω U₁ α β h ((equivShrink (StagePred F₁ α)).symm x)
      memN_emb_crit := fun α β h y => by
        simp only [id_eq, Equiv.symm_apply_apply]
        exact memStage_emb_crit hω U₂ α β h ((equivShrink (StagePred F₂ α)).symm y)
      aM := fun α h =>
        equivShrink (StagePred F₁ α) (exists_oriented_disagreement h).choose
      aN := fun α h =>
        equivShrink (StagePred F₂ α) (exists_oriented_disagreement h).choose_spec.choose
      same_ext := fun α h ξ => by
        simp only [Equiv.symm_apply_apply]
        exact (exists_oriented_disagreement h).choose_spec.choose_spec.1 ξ
      disagreement_M := fun α h => by
        simp only [id_eq, Equiv.symm_apply_apply]
        exact (memStage_succ_self_iff hω U₁ α _).mpr
          (exists_oriented_disagreement h).choose_spec.choose_spec.2.1
      disagreement_N := fun α h => by
        simp only [id_eq, Equiv.symm_apply_apply]
        exact fun hm =>
          (exists_oriented_disagreement h).choose_spec.choose_spec.2.2
            ((memStage_succ_self_iff hω U₂ α _).mp hm) }

/-- **Main Coiteration Termination Theorem for Small One-Measure Structures:**
    For any regular uncountable `θ` and any two small one-measure structures `(Ω₁, U₁, F₁)`
    and `(Ω₂, U₂, F₂)` with `∀ n, #(Fᵢ.Carrier n) < θ`, their transfinite linear coiteration
    reaches agreement at some stage `γ < θ.ord`. -/
theorem coiter_terminates_small_measures (hθ : θ.IsRegular) (hω : ℵ₀ < θ)
    (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{u, v} Ω₁) (hF₁ : ∀ n, #(F₁.Carrier n) < θ)
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{u, v} Ω₂) (hF₂ : ∀ n, #(F₂.Carrier n) < θ) :
    ∃ γ : Pt θ, StageAgreed U₁ F₁ U₂ F₂ γ :=
  coiter_terminates_lt_theta (coiterSystemOfSmallStructs hθ hω U₁ F₁ hF₁ U₂ F₂ hF₂)

/-- Countable specialization at `θ = ℵ₁`: any two countable one-measure structures agree
    at some countable stage `γ < ω₁`. -/
theorem coiter_terminates_countable
    (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{0, v} Ω₁) (hF₁ : ∀ n, Countable (F₁.Carrier n))
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{0, v} Ω₂) (hF₂ : ∀ n, Countable (F₂.Carrier n)) :
    ∃ γ : Pt (Cardinal.aleph 1), StageAgreed U₁ F₁ U₂ F₂ γ := by
  have ⟨hreg, hω⟩ := aleph1_isRegular_and_uncountable
  have hlt : ∀ {α : Type 0}, Countable α → #α < Cardinal.aleph 1 := fun h =>
    (Cardinal.mk_le_aleph0_iff.mpr h).trans_lt hω
  exact coiter_terminates_small_measures hreg hω U₁ F₁ (fun n => hlt (hF₁ n))
    U₂ F₂ (fun n => hlt (hF₂ n))

end CoiterationSystem

/-! ### §4. Concrete Real-Disagreement Instances -/

section ConcreteInstances

variable {Ω : Type v} [LinearOrder Ω]

/-- Constant-predicate `StagePred` with empty support. -/
def constPred {θ : Cardinal.{u}} {F : SmallPredFamily.{u, v} Ω} (c : F.Carrier 0) (α : Pt θ) :
    StagePred F α where
  supp := ∅
  supp_lt := fun _ h => absurd h (Finset.notMem_empty _)
  code := c

@[simp] theorem stageMeasure_constPred {θ : Cardinal.{u}} {F : SmallPredFamily.{u, v} Ω}
    (U : NormalMeasure Ω) (c : F.Carrier 0) (α : Pt θ) :
    stageMeasure U α (constPred c α) ↔ F.eval c Fin.elim0 ∈ U.U := Iff.rfl

/-- For any constant `SmallPredFamily` (whose `eval c xs = S` is independent of `xs`),
    `memStage U α x ξ` for `ξ < α` equals `S ∈ U.U`, and `stageMeasure U α x` equals `S ∈ U.U`. -/
theorem memStage_of_const_eval {θ : Cardinal.{u}} {F : SmallPredFamily.{u, v} Ω}
    (U : NormalMeasure Ω) {α ξ : Pt θ} (hξ : ξ < α) (x : StagePred F α) (S : Set Ω)
    (hconst : ∀ xs : Fin x.supp.card → Ω, F.eval x.code xs = S) :
    memStage U α x ξ ↔ S ∈ U.U := by
  unfold memStage
  rw [if_pos hξ]
  let idx := insertIdx x.supp ξ
  let emb1 : Fin 1 → Fin (insert ξ x.supp).card := fun _ => idx
  have hemb1 : StrictMono emb1 := fun a b hab => by
    have : a = 0 := Fin.eq_zero a
    have : b = 0 := Fin.eq_zero b
    omega
  have heq :
      {ys : Fin (insert ξ x.supp).card → Ω |
        ys idx ∈ F.eval x.code (ys ∘ insertEmb x.supp ξ)} =
      {ys : Fin (insert ξ x.supp).card → Ω | (ys ∘ emb1) ∈ {z : Fin 1 → Ω | z 0 ∈ S}} := by
    ext ys
    simp [emb1, hconst]
  rw [heq, prodMem_reindex_strictMono U emb1 hemb1]
  change {x : Ω | prodMem U 0 {xs : Fin 0 → Ω | (Fin.cons x xs : Fin 1 → Ω) 0 ∈ S}} ∈ U.U ↔ S ∈ U.U
  have hset : {x : Ω | prodMem U 0 {xs : Fin 0 → Ω | (Fin.cons x xs : Fin 1 → Ω) 0 ∈ S}} = S := by
    ext z; simp [prodMem]
  rw [hset]

theorem stageMeasure_of_const_eval {θ : Cardinal.{u}} {F : SmallPredFamily.{u, v} Ω}
    (U : NormalMeasure Ω) {α : Pt θ} (x : StagePred F α) (S : Set Ω)
    (hconst : ∀ xs : Fin x.supp.card → Ω, F.eval x.code xs = S) :
    stageMeasure U α x ↔ S ∈ U.U := by
  unfold stageMeasure
  by_cases hS : S ∈ U.U
  · have : {xs : Fin x.supp.card → Ω | F.eval x.code xs ∈ U.U} = Set.univ := by
      ext xs; simp [hconst xs, hS]
    rw [this]; exact ⟨fun _ => hS, fun _ => prodMem_univ U _⟩
  · have : {xs : Fin x.supp.card → Ω | F.eval x.code xs ∈ U.U} = ∅ := by
      ext xs; simp [hconst xs, hS]
    rw [this]; exact ⟨fun h => absurd h (prodMem_empty U _), fun h => absurd h hS⟩

/-! #### Instance 1: Minimal 4-Element Constant Algebra `{∅, A, Aᶜ, Ω}` (Exact Stage-1 Termination) -/

/-- The minimal 4-element Boolean algebra `{∅, A, Aᶜ, Ω}` as a constant `SmallPredFamily`. -/
def twoSetFamily (A : Set Ω) : SmallPredFamily.{0, v} Ω where
  Carrier := fun _ => Fin 4
  eval := fun c _ =>
    match c.1 with
    | 0 => ∅
    | 1 => A
    | 2 => Aᶜ
    | _ => Set.univ
  compl := fun c =>
    match c with
    | ⟨0, _⟩ => ⟨3, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨0, by omega⟩
  eval_compl := fun c _ => by
    fin_cases c <;> simp

/-- Real disagreement at stage 0 for `twoSetFamily A` whenever `A ∈ U₁.U` and `A ∉ U₂.U`. -/
theorem twoSetFamily_not_agreed_zero {θ : Cardinal.{0}} (hω : ℵ₀ < θ)
    {U₁ U₂ : NormalMeasure Ω} {A : Set Ω} (h1 : A ∈ U₁.U) (h2 : A ∉ U₂.U) :
    ¬ StageAgreed U₁ (twoSetFamily A) U₂ (twoSetFamily A) (pt_zero hω) := by
  intro hag
  have hiff := hag (constPred (⟨1, by omega⟩ : Fin 4) (pt_zero hω))
    (constPred (⟨1, by omega⟩ : Fin 4) (pt_zero hω)) (fun ξ hξ => by
      exact absurd hξ (not_lt_of_ge (Subtype.mk_le_mk.mpr bot_le)))
  rw [stageMeasure_constPred, stageMeasure_constPred] at hiff
  exact h2 (hiff.mp h1)

/-- Exact termination at stage 1 for `twoSetFamily A`: `StageAgreed` holds at `1 = pt_succ 0`. -/
theorem twoSetFamily_agreed_one {θ : Cardinal.{0}} (hω : ℵ₀ < θ)
    (U₁ U₂ : NormalMeasure Ω) (A : Set Ω) :
    StageAgreed U₁ (twoSetFamily A) U₂ (twoSetFamily A) (pt_succ hω (pt_zero hω)) := by
  intro x y hext
  have h0lt : pt_zero hω < pt_succ hω (pt_zero hω) := lt_pt_succ hω (pt_zero hω)
  have h0 := hext (pt_zero hω) h0lt
  have hx_mem := memStage_of_const_eval U₁ h0lt x
    ((twoSetFamily A).eval x.code (fun _ => Classical.choice (nonempty_of_normalMeasure U₁)))
    (fun _ => rfl)
  have hy_mem := memStage_of_const_eval U₂ h0lt y
    ((twoSetFamily A).eval y.code (fun _ => Classical.choice (nonempty_of_normalMeasure U₂)))
    (fun _ => rfl)
  have hx_meas := stageMeasure_of_const_eval U₁ x
    ((twoSetFamily A).eval x.code (fun _ => Classical.choice (nonempty_of_normalMeasure U₁)))
    (fun _ => rfl)
  have hy_meas := stageMeasure_of_const_eval U₂ y
    ((twoSetFamily A).eval y.code (fun _ => Classical.choice (nonempty_of_normalMeasure U₂)))
    (fun _ => rfl)
  rw [hx_meas, hy_meas, ← hx_mem, ← hy_mem]
  exact h0

/-! #### Instance 2: 1-Ary Dependent Family (`insert x A`) — Disagreement at BOTH Stage 0 and Stage 1 -/

/-- A countable 1-ary dependent predicate family containing `{∅, A, Aᶜ, Ω}` at every arity,
    plus the genuinely coordinate-dependent 1-ary sets `x ↦ insert x A` and `x ↦ (insert x A)ᶜ`
    at arity 1. -/
def depInsertFamily (A : Set Ω) : SmallPredFamily.{0, v} Ω where
  Carrier := fun n => if n = 1 then Fin 6 else Fin 4
  eval := fun {n} c xs => by
    by_cases hn : n = 1
    · subst hn
      have c' : Fin 6 := cast (by simp) c
      exact match c'.1 with
        | 0 => ∅
        | 1 => A
        | 2 => Aᶜ
        | 3 => Set.univ
        | 4 => insert (xs 0) A
        | _ => (insert (xs 0) A)ᶜ
    · have c' : Fin 4 := cast (by simp [hn]) c
      exact match c'.1 with
        | 0 => ∅
        | 1 => A
        | 2 => Aᶜ
        | _ => Set.univ
  compl := fun {n} c => by
    by_cases hn : n = 1
    · subst hn
      have c' : Fin 6 := cast (by simp) c
      exact cast (by simp) (match c' with
        | ⟨0, _⟩ => (⟨3, by omega⟩ : Fin 6)
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
        | ⟨3, _⟩ => ⟨0, by omega⟩
        | ⟨4, _⟩ => ⟨5, by omega⟩
        | ⟨5, _⟩ => ⟨4, by omega⟩)
    · have c' : Fin 4 := cast (by simp [hn]) c
      exact cast (by simp [hn]) (match c' with
        | ⟨0, _⟩ => (⟨3, by omega⟩ : Fin 4)
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
        | ⟨3, _⟩ => ⟨0, by omega⟩)
  eval_compl := fun {n} c xs => by
    by_cases hn : n = 1
    · subst hn
      simp only [dite_true]
      generalize hc : (cast (by simp : (if 1 = 1 then Fin 6 else Fin 4) = Fin 6) c) = c'
      fin_cases c' <;> simp
    · simp only [dif_neg hn]
      generalize hc : (cast (by simp [hn] : (if n = 1 then Fin 6 else Fin 4) = Fin 4) c) = c'
      fin_cases c' <;> simp

/-- For any `NormalMeasure U` and `x : Ω`, singletons have measure zero (`{x} ∉ U.U`),
    so `A ∉ U.U → insert x A ∉ U.U`. -/
theorem insert_notMem_of_notMem (U : NormalMeasure Ω) {A : Set Ω} (hA : A ∉ U.U) (x : Ω) :
    insert x A ∉ U.U := by
  intro hins
  have htail : {y : Ω | x < y} ∈ U.U := U.tail x
  have hinter : ({y : Ω | x < y} ∩ insert x A) ∈ U.U := U.U.inter_mem htail hins
  have hsub : {y : Ω | x < y} ∩ insert x A ⊆ A := by
    intro y ⟨hy1, hy2⟩
    rcases Set.mem_insert_iff.mp hy2 with rfl | hyA
    · exact absurd hy1 (lt_irrefl y)
    · exact hyA
  exact hA (Filter.mem_of_superset hinter hsub)

/-- Genuine stage-0 disagreement for `depInsertFamily A`. -/
theorem depInsertFamily_not_agreed_zero {θ : Cardinal.{0}} (hω : ℵ₀ < θ)
    {U₁ U₂ : NormalMeasure Ω} {A : Set Ω} (h1 : A ∈ U₁.U) (h2 : A ∉ U₂.U) :
    ¬ StageAgreed U₁ (depInsertFamily A) U₂ (depInsertFamily A) (pt_zero hω) := by
  intro hag
  let c1 : (depInsertFamily A).Carrier 0 := cast (by simp [depInsertFamily]) (⟨1, by omega⟩ : Fin 4)
  have hiff := hag (constPred c1 (pt_zero hω)) (constPred c1 (pt_zero hω))
    (fun ξ hξ => absurd hξ (not_lt_of_ge (Subtype.mk_le_mk.mpr bot_le)))
  rw [stageMeasure_constPred, stageMeasure_constPred] at hiff
  have hev : (depInsertFamily A).eval c1 Fin.elim0 = A := by
    simp [depInsertFamily, c1]
  rw [hev] at hiff
  exact h2 (hiff.mp h1)

/-- Genuine **stage-1** disagreement for `depInsertFamily A`: at stage `1`, the constant
    1-ary family `x ↦ A` (under `U₁`) and the dependent family `x ↦ insert x A` (under `U₂`)
    have the **exact same extension** at `seed 0` (both `True`), yet opposite stage-1 measures
    (`True` under `U₁`, `False` under `U₂`). -/
theorem depInsertFamily_not_agreed_one {θ : Cardinal.{0}} (hω : ℵ₀ < θ)
    {U₁ U₂ : NormalMeasure Ω} {A : Set Ω} (h1 : A ∈ U₁.U) (h2 : A ∉ U₂.U) :
    ¬ StageAgreed U₁ (depInsertFamily A) U₂ (depInsertFamily A) (pt_succ hω (pt_zero hω)) := by
  intro hag
  let s0 : Finset (Pt θ) := {pt_zero hω}
  have hs0_lt : ∀ γ ∈ s0, γ < pt_succ hω (pt_zero hω) := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact lt_pt_succ hω (pt_zero hω)
  have hs0_card : s0.card = 1 := Finset.card_singleton _
  let cA : (depInsertFamily A).Carrier s0.card :=
    cast (by simp [depInsertFamily, hs0_card]) (⟨1, by omega⟩ : Fin 6)
  let cIns : (depInsertFamily A).Carrier s0.card :=
    cast (by simp [depInsertFamily, hs0_card]) (⟨4, by omega⟩ : Fin 6)
  let x1 : StagePred (depInsertFamily A) (pt_succ hω (pt_zero hω)) := ⟨s0, hs0_lt, cA⟩
  let y1 : StagePred (depInsertFamily A) (pt_succ hω (pt_zero hω)) := ⟨s0, hs0_lt, cIns⟩
  -- Both `x1` and `y1` satisfy `memStage _ 1 _ 0 = True`
  have hx1_eval : ∀ xs : Fin s0.card → Ω, (depInsertFamily A).eval cA xs = A := by
    have hgen : ∀ (n : ℕ) (hn : n = 1) (xs : Fin n → Ω),
        (depInsertFamily A).eval (cast (by simp [depInsertFamily, hn]) (⟨1, by omega⟩ : Fin 6)) xs =
          A := by
      rintro _ rfl xs; rfl
    exact hgen s0.card hs0_card
  have hy1_eval : ∀ xs : Fin s0.card → Ω,
      (depInsertFamily A).eval cIns xs = insert (xs (Fin.cast hs0_card.symm 0)) A := by
    have hgen : ∀ (n : ℕ) (hn : n = 1) (xs : Fin n → Ω),
        (depInsertFamily A).eval (cast (by simp [depInsertFamily, hn]) (⟨4, by omega⟩ : Fin 6)) xs =
          insert (xs (Fin.cast hn.symm 0)) A := by
      rintro _ rfl xs; rfl
    exact hgen s0.card hs0_card
  have hext : ∀ ξ : Pt θ, ξ < pt_succ hω (pt_zero hω) →
      (memStage U₁ (pt_succ hω (pt_zero hω)) x1 ξ ↔
       memStage U₂ (pt_succ hω (pt_zero hω)) y1 ξ) := by
    intro ξ hξ
    have hξ0 : ξ = pt_zero hω := by
      apply Subtype.ext
      apply le_antisymm
      · exact Order.le_of_lt_succ hξ
      · exact bot_le
    subst hξ0
    have h1_mem : memStage U₁ (pt_succ hω (pt_zero hω)) x1 (pt_zero hω) := by
      rw [memStage_of_const_eval U₁ hξ x1 A hx1_eval]
      exact h1
    have h2_mem : memStage U₂ (pt_succ hω (pt_zero hω)) y1 (pt_zero hω) := by
      unfold memStage
      rw [if_pos hξ]
      have hins_eq : insert (pt_zero hω) s0 = s0 := Finset.insert_eq_of_mem (Finset.mem_singleton_self _)
      have hset : {ys : Fin (insert (pt_zero hω) s0).card → Ω |
          ys (insertIdx s0 (pt_zero hω)) ∈
            (depInsertFamily A).eval cIns (ys ∘ insertEmb s0 (pt_zero hω))} = Set.univ := by
        ext ys
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [hy1_eval]
        simp only [Function.comp_apply]
        have hidx_eq : insertIdx s0 (pt_zero hω) =
            insertEmb s0 (pt_zero hω) (Fin.cast hs0_card.symm 0) := by
          have : Subsingleton (Fin (insert (pt_zero hω) s0).card) := by
            rw [hins_eq, hs0_card]; infer_instance
          exact Subsingleton.elim _ _
        rw [← hidx_eq]
        exact Set.mem_insert _ _
      rw [hset]
      exact prodMem_univ U₂ _
    exact iff_of_true h1_mem h2_mem
  have hmeas_iff := hag x1 y1 hext
  -- `stageMeasure U₁ 1 x1 = True`
  have hx1_meas : stageMeasure U₁ (pt_succ hω (pt_zero hω)) x1 := by
    rw [stageMeasure_of_const_eval U₁ x1 A hx1_eval]
    exact h1
  -- `stageMeasure U₂ 1 y1 = False`
  have hy1_meas : ¬ stageMeasure U₂ (pt_succ hω (pt_zero hω)) y1 := by
    unfold stageMeasure
    have hset : {xs : Fin s0.card → Ω | (depInsertFamily A).eval cIns xs ∈ U₂.U} = ∅ := by
      ext xs
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [hy1_eval]
      exact insert_notMem_of_notMem U₂ h2 _
    rw [hset]
    exact prodMem_empty U₂ _
  exact hy1_meas (hmeas_iff.mp hx1_meas)

/-- Termination of `depInsertFamily A` occurs at a countable stage `γ ≥ 2` (`¬ Agreed 0 ∧ ¬ Agreed 1`). -/
theorem depInsertFamily_terminates_ge_two {U₁ U₂ : NormalMeasure Ω} {A : Set Ω}
    (h1 : A ∈ U₁.U) (h2 : A ∉ U₂.U) :
    let hω := aleph1_isRegular_and_uncountable.{0}.2
    ∃ γ : Pt (Cardinal.aleph.{0} 1),
      pt_succ hω (pt_succ hω (pt_zero hω)) ≤ γ ∧
      StageAgreed U₁ (depInsertFamily A) U₂ (depInsertFamily A) γ := by
  have hω := aleph1_isRegular_and_uncountable.{0}.2
  have hcnt : ∀ n : ℕ, Countable ((depInsertFamily A).Carrier n) := fun n => by
    dsimp [depInsertFamily]
    split_ifs <;> infer_instance
  obtain ⟨γ, hγ⟩ := coiter_terminates_countable U₁ (depInsertFamily A) hcnt U₂ (depInsertFamily A) hcnt
  refine ⟨γ, ?_, hγ⟩
  have hne0 : γ ≠ pt_zero hω := fun h =>
    depInsertFamily_not_agreed_zero hω h1 h2 (h ▸ hγ)
  have hne1 : γ ≠ pt_succ hω (pt_zero hω) := fun h =>
    depInsertFamily_not_agreed_one hω h1 h2 (h ▸ hγ)
  have hgt0 : pt_zero hω < γ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr bot_le) hne0.symm
  have hge1 : pt_succ hω (pt_zero hω) ≤ γ := pt_succ_le_of_lt hω hgt0
  have hgt1 : pt_succ hω (pt_zero hω) < γ := lt_of_le_of_ne hge1 hne1.symm
  exact pt_succ_le_of_lt hω hgt1

/-! #### Instance 3: A-R1495 `TestExpr` Pullback-Closed Algebra & Mitchell-Order Pair `W ◁ U` -/

/-- `SmallPredFamily` built directly from A-R1495's recursive diagram grammar `TestExpr ι μ`
    (closed under Boolean operations and dependent-measure pullbacks `pull m e`). -/
def SmallPredFamily.ofTestExpr {ι μ : Type 0}
    (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω) : SmallPredFamily.{0, v} Ω where
  Carrier := fun _ => TestExpr ι μ
  eval := fun e _ => evalExpr envSet envDep e
  compl := TestExpr.neg
  eval_compl := fun _ _ => rfl

/-- Bridge to A-R1453/A-R1495 `MemLift`: for any `TestExpr` predicate `e` with empty support,
    its stage-`α` measure equals `MemLift U (evalExpr envSet envDep e) (seed i)` at every seed `i`. -/
theorem stageMeasure_testExpr_iff_memLift_seed {θ : Cardinal.{0}} {ι μ : Type 0}
    (U : NormalMeasure Ω) (envSet : ι → Set Ω) (envDep : μ → DepMeasureName Ω)
    (e : TestExpr ι μ) (α : Pt θ) (i : ℕ) :
    stageMeasure U α (constPred (F := SmallPredFamily.ofTestExpr envSet envDep) e α) ↔
    MemLift U (evalExpr envSet envDep e) (seed i) := by
  rw [stageMeasure_constPred, memLift_seed]
  rfl

/-- **Terminating Coiteration of a Mitchell-Order Pair `W ◁ U` (A-R1495 + A-R1377):**
    Given ANY two normal measures `W ◁ U` (`MitchellLT W U`) on a well-order `Ω`:
    1. By `mitchellLT_irrefl` (A-R1495), `W.U ≠ U.U`, so there exists a separating set
       `A ∈ U.U \ W.U`.
    2. Using the dependent name `w` witnessing `W ◁ U` and the atom `A`, the countable
       pullback-closed `TestExpr` family `F := SmallPredFamily.ofTestExpr (fun _ => A) (fun _ => w)`
       has a genuine stage-0 disagreement (`¬ StageAgreed U F W F 0`).
    3. Its transfinite linear coiteration terminates at a strictly positive countable stage
       `0 < γ < ω₁` (`StageAgreed U F W F γ`). -/
theorem mitchell_pair_coiter_terminates [WellFoundedLT Ω] {W U : NormalMeasure Ω}
    (hWU : MitchellLT W U) :
    let hω := aleph1_isRegular_and_uncountable.{0}.2
    ∃ (A : Set Ω) (w : DepMeasureName Ω) (γ : Pt (Cardinal.aleph.{0} 1)),
      RepresentedBy W U w ∧
      A ∈ U.U ∧ A ∉ W.U ∧
      pt_zero hω < γ ∧
      let F := SmallPredFamily.ofTestExpr (ι := Unit) (μ := Unit) (fun _ => A) (fun _ => w)
      ¬ StageAgreed U F W F (pt_zero hω) ∧ StageAgreed U F W F γ := by
  have hω := aleph1_isRegular_and_uncountable.{0}.2
  obtain ⟨w, hw⟩ := hWU
  -- `W ≠ U` by irreflexivity of `MitchellLT` (A-R1495)
  have hne : W.U ≠ U.U := by
    intro heq
    have hW_eq_U : W = U := by cases W; cases U; congr
    rw [hW_eq_U] at hw
    exact mitchellLT_irrefl U ⟨w, hw⟩
  -- Extract a separating set `A ∈ U.U \ W.U`
  have hsep : ∃ A : Set Ω, A ∈ U.U ∧ A ∉ W.U := by
    by_contra hno
    push Not at hno
    apply hne
    ext B
    constructor
    · intro hB
      by_contra hBU
      have hBcU : Bᶜ ∈ U.U := Ultrafilter.compl_mem_iff_notMem.mpr hBU
      have hBcW : Bᶜ ∈ W.U := hno Bᶜ hBcU
      exact Ultrafilter.compl_mem_iff_notMem.mp hBcW hB
    · exact hno B
  obtain ⟨A, hAU, hAW⟩ := hsep
  let F := SmallPredFamily.ofTestExpr (ι := Unit) (μ := Unit) (fun _ => A) (fun _ => w)
  have hcnt : ∀ n : ℕ, Countable (F.Carrier n) := fun _ => testExpr_countable
  obtain ⟨γ, hγ⟩ := coiter_terminates_countable U F hcnt W F hcnt
  have hnot0 : ¬ StageAgreed U F W F (pt_zero hω) := by
    intro hag
    have hiff := hag (constPred (F := F) (TestExpr.atom ()) (pt_zero hω))
      (constPred (F := F) (TestExpr.atom ()) (pt_zero hω))
      (fun ξ hξ => absurd hξ (not_lt_of_ge (Subtype.mk_le_mk.mpr bot_le)))
    rw [stageMeasure_constPred, stageMeasure_constPred] at hiff
    exact hAW (hiff.mp hAU)
  have hpos : pt_zero hω < γ :=
    lt_of_le_of_ne (Subtype.mk_le_mk.mpr bot_le) (fun h => hnot0 (h ▸ hγ))
  exact ⟨A, w, γ, hw, hAU, hAW, hpos, hnot0, hγ⟩

end ConcreteInstances

end LogicUnity.CrossRepo.CoiterateSmallMeasures

#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.prodMem_reindex_strictMono
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.prodMem_snoc
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.StagePred.dirLim
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.memStage_succ_self_iff
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.memStage_emb_crit
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.coiterSystemOfSmallStructs
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.coiter_terminates_small_measures
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.coiter_terminates_countable
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.twoSetFamily_not_agreed_zero
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.twoSetFamily_agreed_one
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.depInsertFamily_not_agreed_zero
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.depInsertFamily_not_agreed_one
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.depInsertFamily_terminates_ge_two
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.stageMeasure_testExpr_iff_memLift_seed
#print axioms LogicUnity.CrossRepo.CoiterateSmallMeasures.mitchell_pair_coiter_terminates
