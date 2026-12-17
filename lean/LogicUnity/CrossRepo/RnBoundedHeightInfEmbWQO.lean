import Mathlib.Order.WellFoundedSet
import LogicUnity.CrossRepo.RnPatternWQODichotomy
import R1Calculator

/-!
# Carlson (2016) Bounded-Height Order-2 Inf-Preserving Embedding WQO

Component 5 of the I-1 programme (*WQO under coverings & concrete mathematical incompleteness*).

Formalizes Part 1 of Timothy J. Carlson,
*Generalizing Kruskal's theorem to pairs of cohabitating trees*
(Arch. Math. Logic 55 (2016), 37–48, §3, Theorem 3.3 & Lemma 3.4),
completing all four parts of Carlson (2016)'s main theorem alongside
`RnPatternWQODichotomy` (A-R1148):

1. **General `Q`-labelled bounded-height WQO (`lpat2_boundedHeight_wqo`, Theorem 3.3):**
   For every `n : ℕ` and every reflexive, transitive WQO `(Q, R)`, the collection of
   `Q`-labelled pure patterns of resemblance of order 2 of `<₂`-height `≤ n` is
   well-quasi-ordered under inf-preserving `Q`-embeddings (`QEmb R`).

2. **Bridge to `OriginalProblems.Patterns.pattern 2`:**
   - `CodeInfEmb2`: inf-preserving order-2 embeddings on natural-number pattern codes.
   - `pattern2_boundedHeight_wqo_infEmb` & `pattern2_boundedHeight_wqo_emb`:
     bounded-height valid order-2 patterns are WQO under `CodeInfEmb2` (and hence `CodeEmbN 2`),
     simultaneously monotone for `canonicalValue 2` and Carlson's `κ`-index (`valueIndex`).
   - `ii4_pattern2_boundedHeight_infEmb` & `ii4_pattern2_boundedHeight_emb`.
   - `carlson2016_four_part_theorem`: complete 4-part Carlson (2016) main theorem.

3. **Concrete `< ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck`
   (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnPatternWQODichotomy
open LogicUnity.CrossRepo.RnKappaIndex
open Proofs.N61

/-! ### 1. Universe-Polymorphic WQO Helpers -/

section WQO

/-- A relation `R` on `α` is a well-quasi-order (WQO) if it is reflexive, transitive,
and every infinite sequence has an increasing pair `i < j` with `R (f i) (f j)`. -/
structure IsWQO {α : Type u} (R : α → α → Prop) : Prop where
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  pwo : ∀ f : ℕ → α, ∃ i j, i < j ∧ R (f i) (f j)

theorem IsWQO.toPWO {α : Type u} {R : α → α → Prop} (h : IsWQO R) :
    (Set.univ : Set α).PartiallyWellOrderedOn R := by
  intro f
  exact h.pwo (fun n => (f n).1)

theorem isWQO_unit : IsWQO (fun _ _ : PUnit.{u + 1} => True) where
  refl _ := trivial
  trans _ _ := trivial
  pwo _ := ⟨0, 1, Nat.zero_lt_one, trivial⟩

/-- Product relation on `α × β`. -/
def ProdRel {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop) :
    α × β → α × β → Prop :=
  fun p q => R₁ p.1 q.1 ∧ R₂ p.2 q.2

/-- Disjoint union relation on `α ⊕ β`. -/
def SumRel {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R₁ a b
  | .inr a, .inr b => R₂ a b
  | _, _ => False

theorem isWQO_prod {α : Type u} {β : Type v} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₁ : IsWQO R₁) (h₂ : IsWQO R₂) : IsWQO (ProdRel R₁ R₂) where
  refl p := ⟨h₁.refl p.1, h₂.refl p.2⟩
  trans hp hq := ⟨h₁.trans hp.1 hq.1, h₂.trans hp.2 hq.2⟩
  pwo f := by
    haveI : IsPreorder α R₁ :=
      { refl := h₁.refl
        trans := fun _ _ _ => h₁.trans }
    obtain ⟨g, hg_rel⟩ :=
      h₁.toPWO.exists_monotone_subseq (f := fun n => (f n).1) (fun _ => Set.mem_univ _)
    obtain ⟨i, j, hij, h2⟩ := h₂.pwo (fun n => (f (g n)).2)
    exact ⟨g i, g j, g.strictMono hij, hg_rel i j (le_of_lt hij), h2⟩

theorem isWQO_sum {α : Type u} {β : Type v} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₁ : IsWQO R₁) (h₂ : IsWQO R₂) : IsWQO (SumRel R₁ R₂) where
  refl x := by
    cases x with
    | inl a => exact h₁.refl a
    | inr b => exact h₂.refl b
  trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [SumRel] at hxy hyz ⊢
    · exact h₁.trans hxy hyz
    · exact h₂.trans hxy hyz
  pwo f := by
    by_cases hinf : ∀ N, ∃ n ≥ N, ∃ a, f n = Sum.inl a
    · let idx : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
        (fun _ prev => Classical.choose (hinf (prev + 1)))
      have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k => by
        change idx k < Classical.choose (hinf (idx k + 1))
        have h := (Classical.choose_spec (hinf (idx k + 1))).1
        omega
      have hidx_inl : ∀ k, ∃ a, f (idx k) = Sum.inl a := fun k => by
        cases k with
        | zero => exact (Classical.choose_spec (hinf 0)).2
        | succ k => exact (Classical.choose_spec (hinf (idx k + 1))).2
      let aseq : ℕ → α := fun k => Classical.choose (hidx_inl k)
      have haseq : ∀ k, f (idx k) = Sum.inl (aseq k) := fun k =>
        Classical.choose_spec (hidx_inl k)
      obtain ⟨i, j, hij, hrel⟩ := h₁.pwo aseq
      refine ⟨idx i, idx j, hidx_mono hij, ?_⟩
      rw [haseq i, haseq j]
      exact hrel
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hinr : ∀ k, ∃ b, f (N + k) = Sum.inr b := fun k => by
        cases h : f (N + k) with
        | inl a => exact absurd h (hN (N + k) (Nat.le_add_right N k) a)
        | inr b => exact ⟨b, rfl⟩
      let bseq : ℕ → β := fun k => Classical.choose (hinr k)
      have hbseq : ∀ k, f (N + k) = Sum.inr (bseq k) := fun k =>
        Classical.choose_spec (hinr k)
      obtain ⟨i, j, hij, hrel⟩ := h₂.pwo bseq
      refine ⟨N + i, N + j, Nat.add_lt_add_left hij N, ?_⟩
      rw [hbseq i, hbseq j]
      exact hrel

theorem isWQO_list {α : Type u} {R : α → α → Prop} (h : IsWQO R) :
    IsWQO (List.SublistForall₂ R) where
  refl l := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (h.refl a) ih
  trans {l₁ l₂ l₃} h12 h23 := by
    induction h23 generalizing l₁ with
    | nil => cases h12; exact .nil
    | cons_right _ ih => exact .cons_right (ih h12)
    | cons hbc _ ih =>
      cases h12 with
      | nil => exact .nil
      | cons_right h12' => exact .cons_right (ih h12')
      | cons hab h12' => exact .cons (h.trans hab hbc) (ih h12')
  pwo f := by
    haveI : IsPreorder α R :=
      { refl := h.refl
        trans := fun _ _ _ => h.trans }
    have hpwo : ({l : List α | ∀ x ∈ l, x ∈ (Set.univ : Set α)}).PartiallyWellOrderedOn
        (List.SublistForall₂ R) :=
      h.toPWO.partiallyWellOrderedOn_sublistForall₂
    exact hpwo (fun n => ⟨f n, fun _ _ => Set.mem_univ _⟩)

end WQO

/-! ### 2. `Q`-Labelled Pure Patterns of Resemblance of Order 2 -/

/-- A finite `Q`-labelled pure pattern of resemblance of order 2 on `Fin size`. -/
structure LPat2 (Q : Type u) : Type u where
  size : ℕ
  le1 : Fin size → Fin size → Prop
  le2 : Fin size → Fin size → Prop
  lab : Fin size → Q
  le1_refl : ∀ x, le1 x x
  le1_le : ∀ {x y}, le1 x y → x ≤ y
  le1_trans : ∀ {x y z}, le1 x y → le1 y z → le1 x z
  le1_respects : ∀ {x y z}, x ≤ y → y ≤ z → le1 x z → le1 x y
  le2_refl : ∀ x, le2 x x
  le2_sub_le1 : ∀ {x y}, le2 x y → le1 x y
  le2_trans : ∀ {x y z}, le2 x y → le2 y z → le2 x z
  le2_respects : ∀ {x y z}, le1 x y → le1 y z → le2 x z → le2 x y

namespace LPat2

variable {Q : Type u}

theorem le1_antisymm (P : LPat2 Q) {x y : Fin P.size}
    (h1 : P.le1 x y) (h2 : P.le1 y x) : x = y :=
  le_antisymm (P.le1_le h1) (P.le1_le h2)

theorem le2_le (P : LPat2 Q) {x y : Fin P.size} (h : P.le2 x y) : x ≤ y :=
  P.le1_le (P.le2_sub_le1 h)

theorem le2_antisymm (P : LPat2 Q) {x y : Fin P.size}
    (h1 : P.le2 x y) (h2 : P.le2 y x) : x = y :=
  le_antisymm (P.le2_le h1) (P.le2_le h2)

theorem le1_comparable (P : LPat2 Q) {x y z : Fin P.size}
    (hx : P.le1 x z) (hy : P.le1 y z) : P.le1 x y ∨ P.le1 y x := by
  rcases le_total x y with hxy | hyx
  · exact Or.inl (P.le1_respects hxy (P.le1_le hy) hx)
  · exact Or.inr (P.le1_respects hyx (P.le1_le hx) hy)

theorem le2_comparable (P : LPat2 Q) {x y z : Fin P.size}
    (hx : P.le2 x z) (hy : P.le2 y z) : P.le2 x y ∨ P.le2 y x := by
  rcases P.le1_comparable (P.le2_sub_le1 hx) (P.le2_sub_le1 hy) with hxy | hyx
  · exact Or.inl (P.le2_respects hxy (P.le2_sub_le1 hy) hx)
  · exact Or.inr (P.le2_respects hyx (P.le2_sub_le1 hx) hy)

/-- `z` is the greatest lower bound of `x` and `y` in `(Fin P.size, P.le1)`. -/
def IsInf1 (P : LPat2 Q) (x y z : Fin P.size) : Prop :=
  P.le1 z x ∧ P.le1 z y ∧ ∀ w, P.le1 w x → P.le1 w y → P.le1 w z

/-- `z` is the greatest lower bound of `x` and `y` in `(Fin P.size, P.le2)`. -/
def IsInf2 (P : LPat2 Q) (x y z : Fin P.size) : Prop :=
  P.le2 z x ∧ P.le2 z y ∧ ∀ w, P.le2 w x → P.le2 w y → P.le2 w z

theorem isInf1_unique (P : LPat2 Q) {x y z₁ z₂ : Fin P.size}
    (h₁ : P.IsInf1 x y z₁) (h₂ : P.IsInf1 x y z₂) : z₁ = z₂ :=
  P.le1_antisymm (h₂.2.2 z₁ h₁.1 h₁.2.1) (h₁.2.2 z₂ h₂.1 h₂.2.1)

theorem isInf2_unique (P : LPat2 Q) {x y z₁ z₂ : Fin P.size}
    (h₁ : P.IsInf2 x y z₁) (h₂ : P.IsInf2 x y z₂) : z₁ = z₂ :=
  P.le2_antisymm (h₂.2.2 z₁ h₁.1 h₁.2.1) (h₁.2.2 z₂ h₂.1 h₂.2.1)

/-- Strict `<₂`-depth of `x` in `P` (number of strict `<₂`-predecessors). -/
noncomputable def depth2Pat (P : LPat2 Q) (x : Fin P.size) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun a : Fin P.size => a < x ∧ P.le2 a x)).card

/-- `P` has `<₂`-height at most `n` (every `≤₂`-chain has cardinality at most `n + 1`). -/
def HeightLe (P : LPat2 Q) (n : ℕ) : Prop :=
  ∀ x : Fin P.size, P.depth2Pat x ≤ n

/-- `P` is a `Q`-tree iff `(Fin P.size, P.le1)` has a least element. -/
def IsTree (P : LPat2 Q) : Prop :=
  ∃ h : 0 < P.size, ∀ y : Fin P.size, P.le1 ⟨0, h⟩ y

/-- An inf-preserving `Q`-embedding (Carlson 2016, Def. 3.2). -/
structure QEmbMap (R : Q → Q → Prop) (P₁ P₂ : LPat2 Q) where
  toFun : Fin P₁.size → Fin P₂.size
  strictMono : StrictMono toFun
  map_le1 : ∀ x y, P₁.le1 x y ↔ P₂.le1 (toFun x) (toFun y)
  map_le2 : ∀ x y, P₁.le2 x y ↔ P₂.le2 (toFun x) (toFun y)
  map_lb1 : ∀ x y, (∃ w, P₁.le1 w x ∧ P₁.le1 w y) ↔
    (∃ w', P₂.le1 w' (toFun x) ∧ P₂.le1 w' (toFun y))
  map_inf1 : ∀ x y z, P₁.IsInf1 x y z → P₂.IsInf1 (toFun x) (toFun y) (toFun z)
  map_lb2 : ∀ x y, (∃ w, P₁.le2 w x ∧ P₁.le2 w y) ↔
    (∃ w', P₂.le2 w' (toFun x) ∧ P₂.le2 w' (toFun y))
  map_inf2 : ∀ x y z, P₁.IsInf2 x y z → P₂.IsInf2 (toFun x) (toFun y) (toFun z)
  map_lab : ∀ x, R (P₁.lab x) (P₂.lab (toFun x))

/-- Existence of an inf-preserving `Q`-embedding. -/
def QEmb (R : Q → Q → Prop) (P₁ P₂ : LPat2 Q) : Prop :=
  Nonempty (QEmbMap R P₁ P₂)

theorem QEmb.refl {R : Q → Q → Prop} (hrefl : ∀ q, R q q) (P : LPat2 Q) : QEmb R P P :=
  ⟨{ toFun := id
     strictMono := strictMono_id
     map_le1 := fun _ _ => Iff.rfl
     map_le2 := fun _ _ => Iff.rfl
     map_lb1 := fun _ _ => Iff.rfl
     map_inf1 := fun _ _ _ h => h
     map_lb2 := fun _ _ => Iff.rfl
     map_inf2 := fun _ _ _ h => h
     map_lab := fun x => hrefl (P.lab x) }⟩

theorem QEmb.trans {R : Q → Q → Prop} (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {P₁ P₂ P₃ : LPat2 Q} (h12 : QEmb R P₁ P₂) (h23 : QEmb R P₂ P₃) : QEmb R P₁ P₃ := by
  obtain ⟨f⟩ := h12
  obtain ⟨g⟩ := h23
  exact ⟨{
    toFun := g.toFun ∘ f.toFun
    strictMono := g.strictMono.comp f.strictMono
    map_le1 := fun x y => (f.map_le1 x y).trans (g.map_le1 _ _)
    map_le2 := fun x y => (f.map_le2 x y).trans (g.map_le2 _ _)
    map_lb1 := fun x y => (f.map_lb1 x y).trans (g.map_lb1 _ _)
    map_inf1 := fun x y z h => g.map_inf1 _ _ _ (f.map_inf1 x y z h)
    map_lb2 := fun x y => (f.map_lb2 x y).trans (g.map_lb2 _ _)
    map_inf2 := fun x y z h => g.map_inf2 _ _ _ (f.map_inf2 x y z h)
    map_lab := fun x => htrans (f.map_lab x) (g.map_lab _) }⟩

/-! ### 3. Induced Subpatterns and `≤₁`-Cones -/

/-- The order-preserving enumeration of a finset `S ⊆ Fin m`. -/
noncomputable def subEmb {m : ℕ} (S : Finset (Fin m)) : Fin S.card ↪o Fin m :=
  S.orderEmbOfFin rfl

theorem subEmb_mem {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) : subEmb S i ∈ S :=
  Finset.orderEmbOfFin_mem S rfl i

theorem exists_subEmb_eq {m : ℕ} {S : Finset (Fin m)} {x : Fin m} (hx : x ∈ S) :
    ∃ i : Fin S.card, subEmb S i = x := by
  have hmem : x ∈ Set.range (subEmb S) := by
    rw [subEmb, Finset.range_orderEmbOfFin]
    exact hx
  exact hmem

/-- Induced subpattern of `P` on a finset `S ⊆ Fin P.size` with relabelling `lab'`. -/
noncomputable def subPat {Q' : Type v} (P : LPat2 Q) (S : Finset (Fin P.size))
    (lab' : Fin P.size → Q') : LPat2 Q' where
  size := S.card
  le1 i j := P.le1 (subEmb S i) (subEmb S j)
  le2 i j := P.le2 (subEmb S i) (subEmb S j)
  lab i := lab' (subEmb S i)
  le1_refl _ := P.le1_refl _
  le1_le h := (subEmb S).le_iff_le.mp (P.le1_le h)
  le1_trans h1 h2 := P.le1_trans h1 h2
  le1_respects hxy hyz hxz :=
    P.le1_respects ((subEmb S).monotone hxy) ((subEmb S).monotone hyz) hxz
  le2_refl _ := P.le2_refl _
  le2_sub_le1 h := P.le2_sub_le1 h
  le2_trans h1 h2 := P.le2_trans h1 h2
  le2_respects h1 h2 h3 := P.le2_respects h1 h2 h3

/-- The `≤₁`-cone above `x` in `P`. -/
noncomputable def coneSet (P : LPat2 Q) (x : Fin P.size) : Finset (Fin P.size) := by
  classical
  exact Finset.univ.filter (fun y => P.le1 x y)

theorem mem_coneSet (P : LPat2 Q) {x y : Fin P.size} :
    y ∈ P.coneSet x ↔ P.le1 x y := by
  classical
  simp [coneSet]

/-- The `≤₁`-cone subpattern `(P, δ)_x`. -/
noncomputable def conePat (P : LPat2 Q) (x : Fin P.size) : LPat2 Q :=
  P.subPat (P.coneSet x) P.lab

theorem conePat_pos (P : LPat2 Q) (x : Fin P.size) : 0 < (P.conePat x).size := by
  have hx : x ∈ P.coneSet x := (P.mem_coneSet).mpr (P.le1_refl x)
  exact Finset.card_pos.mpr ⟨x, hx⟩

theorem conePat_zero (P : LPat2 Q) (x : Fin P.size) :
    subEmb (P.coneSet x) ⟨0, P.conePat_pos x⟩ = x := by
  obtain ⟨i, hi⟩ := exists_subEmb_eq ((P.mem_coneSet).mpr (P.le1_refl x))
  have hle : x ≤ subEmb (P.coneSet x) ⟨0, P.conePat_pos x⟩ :=
    P.le1_le ((P.mem_coneSet).mp (subEmb_mem (P.coneSet x) _))
  have hge : subEmb (P.coneSet x) ⟨0, P.conePat_pos x⟩ ≤ x :=
    calc subEmb (P.coneSet x) ⟨0, P.conePat_pos x⟩
        ≤ subEmb (P.coneSet x) i :=
          (subEmb (P.coneSet x)).monotone
            (show (⟨0, P.conePat_pos x⟩ : Fin (P.coneSet x).card) ≤ i from
              Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))
      _ = x := hi
  exact le_antisymm hge hle

theorem conePat_isTree (P : LPat2 Q) (x : Fin P.size) : (P.conePat x).IsTree := by
  refine ⟨P.conePat_pos x, fun y => ?_⟩
  change P.le1 (subEmb (P.coneSet x) ⟨0, P.conePat_pos x⟩) (subEmb (P.coneSet x) y)
  rw [P.conePat_zero x]
  exact (P.mem_coneSet).mp (subEmb_mem (P.coneSet x) y)

theorem conePat_heightLe (P : LPat2 Q) (x : Fin P.size) {n : ℕ} (hn : P.HeightLe n) :
    (P.conePat x).HeightLe n := by
  intro y
  classical
  let f : Fin (P.conePat x).size → Fin P.size := subEmb (P.coneSet x)
  have hinj : Function.Injective f := (subEmb _).injective
  have hsub : (Finset.univ.filter (fun a : Fin (P.conePat x).size =>
      a < y ∧ (P.conePat x).le2 a y)).image f ⊆
      Finset.univ.filter (fun b : Fin P.size => b < f y ∧ P.le2 b (f y)) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨(subEmb _).strictMono ha.1, ha.2⟩
  calc (P.conePat x).depth2Pat y
      = ((Finset.univ.filter (fun a : Fin (P.conePat x).size =>
          a < y ∧ (P.conePat x).le2 a y)).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter (fun b : Fin P.size => b < f y ∧ P.le2 b (f y))).card :=
        Finset.card_le_card hsub
    _ = P.depth2Pat (f y) := rfl
    _ ≤ n := hn (f y)

/-- If `x` has no strict `≤₂`-predecessor in `P` (e.g. `x` is `≤₁`-minimal in `P` or in `B`),
then `subEmb (coneSet x)` is an inf-preserving `Q`-embedding of `conePat x` into `P`. -/
theorem conePat_qEmb {R : Q → Q → Prop} (hrefl : ∀ q, R q q) (P : LPat2 Q) (x : Fin P.size)
    (hmin2 : ∀ w, P.le2 w x → w = x) : QEmb R (P.conePat x) P := by
  let S := P.coneSet x
  let f := subEmb S
  have hle1_closed : ∀ {u v w : Fin P.size}, u ∈ S → v ∈ S → P.le1 w u → P.le1 w v →
      ∃ w' ∈ S, P.le1 w' u ∧ P.le1 w' v ∧ P.le1 w w' := by
    intro u v w hu hv hwu hwv
    have hxu : P.le1 x u := (P.mem_coneSet).mp hu
    have hxv : P.le1 x v := (P.mem_coneSet).mp hv
    rcases P.le1_comparable hxu hwu with hxw | hwx
    · exact ⟨w, (P.mem_coneSet).mpr hxw, hwu, hwv, P.le1_refl w⟩
    · exact ⟨x, (P.mem_coneSet).mpr (P.le1_refl x), hxu, hxv, hwx⟩
  have hle2_down : ∀ {u w : Fin P.size}, u ∈ S → P.le2 w u → w ∈ S := by
    intro u w hu hwu
    have hxu : P.le1 x u := (P.mem_coneSet).mp hu
    rcases P.le1_comparable hxu (P.le2_sub_le1 hwu) with hxw | hwx
    · exact (P.mem_coneSet).mpr hxw
    · have hwx2 : P.le2 w x := P.le2_respects hwx hxu hwu
      rw [hmin2 w hwx2]
      exact (P.mem_coneSet).mpr (P.le1_refl x)
  refine ⟨{
    toFun := f
    strictMono := f.strictMono
    map_le1 := fun _ _ => Iff.rfl
    map_le2 := fun _ _ => Iff.rfl
    map_lb1 := fun a b => by
      constructor
      · rintro ⟨w, h1, h2⟩; exact ⟨f w, h1, h2⟩
      · rintro ⟨w, h1, h2⟩
        obtain ⟨w', hw'S, hw'1, hw'2, _⟩ := hle1_closed (subEmb_mem S a) (subEmb_mem S b) h1 h2
        obtain ⟨i, rfl⟩ := exists_subEmb_eq hw'S
        exact ⟨i, hw'1, hw'2⟩
    map_inf1 := fun a b c hc => by
      refine ⟨hc.1, hc.2.1, fun w hw1 hw2 => ?_⟩
      obtain ⟨w', hw'S, hw'1, hw'2, hww'⟩ := hle1_closed (subEmb_mem S a) (subEmb_mem S b) hw1 hw2
      obtain ⟨i, rfl⟩ := exists_subEmb_eq hw'S
      exact P.le1_trans hww' (hc.2.2 i hw'1 hw'2)
    map_lb2 := fun a b => by
      constructor
      · rintro ⟨w, h1, h2⟩; exact ⟨f w, h1, h2⟩
      · rintro ⟨w, h1, h2⟩
        have hwS : w ∈ S := hle2_down (subEmb_mem S a) h1
        obtain ⟨i, rfl⟩ := exists_subEmb_eq hwS
        exact ⟨i, h1, h2⟩
    map_inf2 := fun a b c hc => by
      refine ⟨hc.1, hc.2.1, fun w hw1 hw2 => ?_⟩
      have hwS : w ∈ S := hle2_down (subEmb_mem S a) hw1
      obtain ⟨i, rfl⟩ := exists_subEmb_eq hwS
      exact hc.2.2 i hw1 hw2
    map_lab := fun a => hrefl _ }⟩

/-! ### 4. Tree Decomposition (Carlson 2016, Claim 1) -/

/-- Extract a strictly increasing index map from `List.SublistForall₂ R (l₁.map f₁) (l₂.map f₂)`. -/
private theorem sublistForall₂_map_get {α : Type u} {β : Type v} {γ : Type w}
    {R : γ → γ → Prop} {f₁ : α → γ} {f₂ : β → γ}
    {l₁ : List α} {l₂ : List β} (h : List.SublistForall₂ R (l₁.map f₁) (l₂.map f₂)) :
    ∃ s : Fin l₁.length → Fin l₂.length,
      StrictMono s ∧ ∀ i, R (f₁ (l₁.get i)) (f₂ (l₂.get (s i))) := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons _ _ => cases h
  | cons b l₂' ih =>
    cases l₁ with
    | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons a l₁' =>
      simp only [List.map_cons] at h
      cases h with
      | cons hab h' =>
        obtain ⟨s', hs'_mono, hs'_rel⟩ := ih h'
        refine ⟨Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i => (s' i).succ), ?_, ?_⟩
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases ?_ (fun j' => ?_) j
            · intro hij
              exact absurd hij (lt_irrefl _)
            · intro _
              simp only [Fin.cases_zero, Fin.cases_succ, Fin.lt_def]
              exact Nat.zero_lt_succ _
          · refine Fin.cases ?_ (fun j' => ?_) j
            · intro hij
              exact absurd hij (not_lt_of_ge (Fin.zero_le _))
            · intro hij
              simp only [Fin.cases_succ]
              exact Fin.succ_lt_succ_iff.mpr (hs'_mono (Fin.succ_lt_succ_iff.mp hij))
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simpa using hab
          · simpa using hs'_rel i'
      | cons_right h' =>
        obtain ⟨s', hs'_mono, hs'_rel⟩ := ih (l₁ := a :: l₁') (by simpa using h')
        refine ⟨fun i => (s' i).succ, ?_, ?_⟩
        · intro i j hij
          exact Fin.succ_lt_succ_iff.mpr (hs'_mono hij)
        · intro i
          simpa using hs'_rel i

/-- Extract a strictly increasing index map from `SublistForall₂` on `List.finRange` maps. -/
private theorem sublistForall₂_finRange {γ : Type u} {R : γ → γ → Prop} {m k : ℕ}
    {f₁ : Fin m → γ} {f₂ : Fin k → γ}
    (h : List.SublistForall₂ R ((List.finRange m).map f₁) ((List.finRange k).map f₂)) :
    ∃ s : Fin m → Fin k, StrictMono s ∧ ∀ i, R (f₁ i) (f₂ (s i)) := by
  obtain ⟨s, hs_mono, hs_rel⟩ := sublistForall₂_map_get h
  let e₁ : Fin m ≃ Fin (List.finRange m).length := finCongr (List.length_finRange).symm
  let e₂ : Fin (List.finRange k).length ≃ Fin k := finCongr List.length_finRange
  refine ⟨fun i => e₂ (s (e₁ i)), ?_, ?_⟩
  · intro i j hij
    exact hs_mono hij
  · intro i
    have h1 : (List.finRange m).get (e₁ i) = i := by
      apply Fin.ext; simp [e₁]
    have h2 : (List.finRange k).get (s (e₁ i)) = e₂ (s (e₁ i)) := by
      apply Fin.ext; simp [e₂]
    have hr := hs_rel (e₁ i)
    rw [h1, h2] at hr
    exact hr

/-- The set of `≤₁`-minimal elements (roots) of `P`. -/
noncomputable def roots1 (P : LPat2 Q) : Finset (Fin P.size) := by
  classical
  exact Finset.univ.filter (fun r => ∀ u, P.le1 u r → u = r)

theorem mem_roots1 (P : LPat2 Q) {r : Fin P.size} :
    r ∈ P.roots1 ↔ ∀ u, P.le1 u r → u = r := by
  classical
  simp [roots1]

theorem exists_unique_root1 (P : LPat2 Q) (y : Fin P.size) :
    ∃! r, r ∈ P.roots1 ∧ P.le1 r y := by
  classical
  let S : Finset (Fin P.size) := Finset.univ.filter (fun u => P.le1 u y)
  have hS : S.Nonempty := ⟨y, by simp [S, P.le1_refl]⟩
  let r := S.min' hS
  have hrS : r ∈ S := Finset.min'_mem S hS
  have hry : P.le1 r y := (Finset.mem_filter.mp hrS).2
  have hr_root : r ∈ P.roots1 := by
    rw [P.mem_roots1]
    intro u hur
    have huy : P.le1 u y := P.le1_trans hur hry
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩
    exact le_antisymm (P.le1_le hur) (Finset.min'_le S u huS)
  refine ⟨r, ⟨hr_root, hry⟩, ?_⟩
  rintro r' ⟨hr'_root, hr'y⟩
  rcases P.le1_comparable hry hr'y with h1 | h2
  · exact ((P.mem_roots1.mp hr'_root) r h1).symm
  · exact (P.mem_roots1.mp hr_root) r' h2

theorem root1_cone_lt (P : LPat2 Q) {r₁ r₂ x y : Fin P.size}
    (hr₂ : r₂ ∈ P.roots1) (h12 : r₁ < r₂)
    (hx : P.le1 r₁ x) (hy : P.le1 r₂ y) : x < y := by
  by_contra hnot
  have hyx : y ≤ x := le_of_not_gt hnot
  have hr2x : r₂ ≤ x := le_trans (P.le1_le hy) hyx
  have h12' : P.le1 r₁ r₂ := P.le1_respects (le_of_lt h12) hr2x hx
  have heq : r₁ = r₂ := (P.mem_roots1.mp hr₂) r₁ h12'
  exact absurd heq (ne_of_lt h12)

/-- Tree decomposition of `P` into its `≤₁`-component cones in increasing `<₀`-order. -/
noncomputable def treeDecomp (P : LPat2 Q) : List (LPat2 Q) :=
  (List.finRange P.roots1.card).map (fun i => P.conePat (subEmb P.roots1 i))

/-- Carlson (2016), Claim 1 (`⇐`): `SublistForall₂ (QEmb R)` on tree decompositions
yields an inf-preserving `Q`-embedding of the full patterns. -/
theorem qEmb_of_treeDecomp {R : Q → Q → Prop} {P₁ P₂ : LPat2 Q}
    (h : List.SublistForall₂ (QEmb R) P₁.treeDecomp P₂.treeDecomp) : QEmb R P₁ P₂ := by
  obtain ⟨s, hs_mono, hs_rel⟩ := sublistForall₂_finRange h
  let f : ∀ i : Fin P₁.roots1.card,
      QEmbMap R (P₁.conePat (subEmb P₁.roots1 i)) (P₂.conePat (subEmb P₂.roots1 (s i))) :=
    fun i => Classical.choice (hs_rel i)
  let rootIdx : Fin P₁.size → Fin P₁.roots1.card := fun y =>
    let r := Classical.choose (P₁.exists_unique_root1 y)
    have hr : r ∈ P₁.roots1 := (Classical.choose_spec (P₁.exists_unique_root1 y)).1.1
    Classical.choose (exists_subEmb_eq hr)
  have hrootIdx_le : ∀ y, P₁.le1 (subEmb P₁.roots1 (rootIdx y)) y := fun y => by
    let r := Classical.choose (P₁.exists_unique_root1 y)
    have hr : r ∈ P₁.roots1 := (Classical.choose_spec (P₁.exists_unique_root1 y)).1.1
    have heq : subEmb P₁.roots1 (rootIdx y) = r := Classical.choose_spec (exists_subEmb_eq hr)
    rw [heq]
    exact (Classical.choose_spec (P₁.exists_unique_root1 y)).1.2
  have hrootIdx_eq : ∀ {y : Fin P₁.size} {i : Fin P₁.roots1.card},
      P₁.le1 (subEmb P₁.roots1 i) y → i = rootIdx y := fun {y i} hiy => by
    have heq : subEmb P₁.roots1 i = subEmb P₁.roots1 (rootIdx y) :=
      (P₁.exists_unique_root1 y).unique ⟨subEmb_mem _ i, hiy⟩
        ⟨subEmb_mem _ (rootIdx y), hrootIdx_le y⟩
    exact (subEmb P₁.roots1).injective heq
  let gAt (i : Fin P₁.roots1.card) (a : Fin (P₁.coneSet (subEmb P₁.roots1 i)).card) : Fin P₂.size :=
    subEmb (P₂.coneSet (subEmb P₂.roots1 (s i))) ((f i).toFun a)
  let g : Fin P₁.size → Fin P₂.size := fun y =>
    gAt (rootIdx y) (Classical.choose (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le y))))
  have hg_eq : ∀ {i : Fin P₁.roots1.card} (a : Fin (P₁.coneSet (subEmb P₁.roots1 i)).card),
      g (subEmb (P₁.coneSet (subEmb P₁.roots1 i)) a) = gAt i a := by
    intro i a
    have hiy : P₁.le1 (subEmb P₁.roots1 i) (subEmb (P₁.coneSet (subEmb P₁.roots1 i)) a) :=
      (P₁.mem_coneSet).mp (subEmb_mem _ a)
    have hi : rootIdx (subEmb (P₁.coneSet (subEmb P₁.roots1 i)) a) = i := (hrootIdx_eq hiy).symm
    have haux : ∀ (j : Fin P₁.roots1.card)
        (b : Fin (P₁.coneSet (subEmb P₁.roots1 j)).card),
        j = i →
        subEmb (P₁.coneSet (subEmb P₁.roots1 j)) b =
          subEmb (P₁.coneSet (subEmb P₁.roots1 i)) a →
        gAt j b = gAt i a := by
      rintro _ b rfl hb
      have : b = a := (subEmb _).injective hb
      rw [this]
    exact haux _ _ hi
      (Classical.choose_spec (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le _))))
  have hg_root : ∀ y, P₂.le1 (subEmb P₂.roots1 (s (rootIdx y))) (g y) := fun y =>
    (P₂.mem_coneSet).mp (subEmb_mem (P₂.coneSet (subEmb P₂.roots1 (s (rootIdx y)))) _)
  have hg_same_root : ∀ {y z : Fin P₁.size}, rootIdx y = rootIdx z →
      (P₁.le1 y z ↔ P₂.le1 (g y) (g z)) ∧
      (P₁.le2 y z ↔ P₂.le2 (g y) (g z)) ∧
      (y < z ↔ g y < g z) := by
    intro y z heq
    let i := rootIdx y
    have hiz : P₁.le1 (subEmb P₁.roots1 i) z := by dsimp [i]; rw [heq]; exact hrootIdx_le z
    obtain ⟨a, ha⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le y))
    obtain ⟨b, hb⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
    rw [← ha, ← hb, hg_eq a, hg_eq b]
    refine ⟨(f i).map_le1 a b, (f i).map_le2 a b, ?_⟩
    dsimp only [gAt, i]
    rw [(subEmb _).lt_iff_lt, (subEmb _).lt_iff_lt]
    exact ((f (rootIdx y)).strictMono.lt_iff_lt (a := a) (b := b)).symm
  refine ⟨{
    toFun := g
    strictMono := fun y z hyz => by
      rcases lt_trichotomy (rootIdx y) (rootIdx z) with hlt | heq | hgt
      · exact P₂.root1_cone_lt (subEmb_mem _ _)
          ((subEmb P₂.roots1).strictMono (hs_mono hlt)) (hg_root y) (hg_root z)
      · exact (hg_same_root heq).2.2.mp hyz
      · have hzy : z < y := P₁.root1_cone_lt (subEmb_mem _ _)
          ((subEmb P₁.roots1).strictMono hgt) (hrootIdx_le z) (hrootIdx_le y)
        exact absurd (lt_trans hyz hzy) (lt_irrefl _)
    map_le1 := fun y z => by
      constructor
      · intro hyz
        have heq : rootIdx y = rootIdx z :=
          hrootIdx_eq (P₁.le1_trans (hrootIdx_le y) hyz)
        exact (hg_same_root heq).1.mp hyz
      · intro hgyz
        have hseq : subEmb P₂.roots1 (s (rootIdx y)) = subEmb P₂.roots1 (s (rootIdx z)) :=
          (P₂.exists_unique_root1 (g z)).unique
            ⟨subEmb_mem _ _, P₂.le1_trans (hg_root y) hgyz⟩ ⟨subEmb_mem _ _, hg_root z⟩
        have heq : rootIdx y = rootIdx z :=
          hs_mono.injective ((subEmb P₂.roots1).injective hseq)
        exact (hg_same_root heq).1.mpr hgyz
    map_le2 := fun y z => by
      constructor
      · intro hyz
        have heq : rootIdx y = rootIdx z :=
          hrootIdx_eq (P₁.le1_trans (hrootIdx_le y) (P₁.le2_sub_le1 hyz))
        exact (hg_same_root heq).2.1.mp hyz
      · intro hgyz
        have hseq : subEmb P₂.roots1 (s (rootIdx y)) = subEmb P₂.roots1 (s (rootIdx z)) :=
          (P₂.exists_unique_root1 (g z)).unique
            ⟨subEmb_mem _ _, P₂.le1_trans (hg_root y) (P₂.le2_sub_le1 hgyz)⟩
            ⟨subEmb_mem _ _, hg_root z⟩
        have heq : rootIdx y = rootIdx z :=
          hs_mono.injective ((subEmb P₂.roots1).injective hseq)
        exact (hg_same_root heq).2.1.mpr hgyz
    map_lb1 := fun y z => by
      constructor
      · rintro ⟨w, hwy, hwz⟩
        have h1 : rootIdx w = rootIdx y := hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) hwy)
        have h2 : rootIdx w = rootIdx z := hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) hwz)
        have heq : rootIdx y = rootIdx z := h1.symm.trans h2
        exact ⟨subEmb P₂.roots1 (s (rootIdx y)), hg_root y, by rw [heq]; exact hg_root z⟩
      · rintro ⟨w', hwy, hwz⟩
        obtain ⟨r', hr'root, hr'w⟩ := (P₂.exists_unique_root1 w').exists
        have h1 := (P₂.exists_unique_root1 (g y)).unique
          ⟨hr'root, P₂.le1_trans hr'w hwy⟩ ⟨subEmb_mem _ _, hg_root y⟩
        have h2 := (P₂.exists_unique_root1 (g z)).unique
          ⟨hr'root, P₂.le1_trans hr'w hwz⟩ ⟨subEmb_mem _ _, hg_root z⟩
        have heq : rootIdx y = rootIdx z :=
          hs_mono.injective ((subEmb P₂.roots1).injective (h1.symm.trans h2))
        exact ⟨subEmb P₁.roots1 (rootIdx y), hrootIdx_le y, by rw [heq]; exact hrootIdx_le z⟩
    map_inf1 := fun y z w hinf => by
      have hwy : rootIdx w = rootIdx y := hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) hinf.1)
      have hwz : rootIdx w = rootIdx z := hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) hinf.2.1)
      let i := rootIdx w
      have hiy : P₁.le1 (subEmb P₁.roots1 i) y := by dsimp [i]; rw [hwy]; exact hrootIdx_le y
      have hiz : P₁.le1 (subEmb P₁.roots1 i) z := by dsimp [i]; rw [hwz]; exact hrootIdx_le z
      obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le w))
      obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
      obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
      rw [← hyc, ← hzc, ← hwc] at hinf ⊢
      rw [hg_eq yc, hg_eq zc, hg_eq wc]
      have hinf_cone : (P₁.conePat (subEmb P₁.roots1 i)).IsInf1 yc zc wc :=
        ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
      have hinf_img := (f i).map_inf1 yc zc wc hinf_cone
      refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
      have hu'_mem : u' ∈ P₂.coneSet (subEmb P₂.roots1 (s i)) := by
        rw [P₂.mem_coneSet]
        have hy_cone : P₂.le1 (subEmb P₂.roots1 (s i)) (gAt i yc) :=
          (P₂.mem_coneSet).mp (subEmb_mem (P₂.coneSet (subEmb P₂.roots1 (s i))) _)
        rcases P₂.le1_comparable hy_cone hu'y with h1 | h2
        · exact h1
        · rw [(P₂.mem_roots1.mp (subEmb_mem P₂.roots1 (s i))) u' h2]
          exact P₂.le1_refl _
      obtain ⟨ui, rfl⟩ := exists_subEmb_eq hu'_mem
      exact hinf_img.2.2 ui hu'y hu'z
    map_lb2 := fun y z => by
      constructor
      · rintro ⟨w, hwy, hwz⟩
        have h1 : rootIdx w = rootIdx y :=
          hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) (P₁.le2_sub_le1 hwy))
        have h2 : rootIdx w = rootIdx z :=
          hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) (P₁.le2_sub_le1 hwz))
        exact ⟨g w, (hg_same_root h1).2.1.mp hwy, (hg_same_root h2).2.1.mp hwz⟩
      · rintro ⟨w', hwy, hwz⟩
        obtain ⟨r', hr'root, hr'w⟩ := (P₂.exists_unique_root1 w').exists
        have h1 := (P₂.exists_unique_root1 (g y)).unique
          ⟨hr'root, P₂.le1_trans hr'w (P₂.le2_sub_le1 hwy)⟩ ⟨subEmb_mem _ _, hg_root y⟩
        have h2 := (P₂.exists_unique_root1 (g z)).unique
          ⟨hr'root, P₂.le1_trans hr'w (P₂.le2_sub_le1 hwz)⟩ ⟨subEmb_mem _ _, hg_root z⟩
        have heq : rootIdx y = rootIdx z :=
          hs_mono.injective ((subEmb P₂.roots1).injective (h1.symm.trans h2))
        let i := rootIdx y
        have hiz : P₁.le1 (subEmb P₁.roots1 i) z := by dsimp [i]; rw [heq]; exact hrootIdx_le z
        obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le y))
        obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
        rw [← hyc, hg_eq yc] at hwy
        rw [← hzc, hg_eq zc] at hwz
        have hw'_mem : w' ∈ P₂.coneSet (subEmb P₂.roots1 (s i)) := by
          rw [P₂.mem_coneSet, ← h1]; exact hr'w
        obtain ⟨wi, rfl⟩ := exists_subEmb_eq hw'_mem
        obtain ⟨u, huy, huz⟩ := ((f i).map_lb2 yc zc).mpr ⟨wi, hwy, hwz⟩
        exact ⟨subEmb (P₁.coneSet (subEmb P₁.roots1 i)) u,
          by rw [← hyc]; exact huy, by rw [← hzc]; exact huz⟩
    map_inf2 := fun y z w hinf => by
      have hwy : rootIdx w = rootIdx y :=
        hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) (P₁.le2_sub_le1 hinf.1))
      have hwz : rootIdx w = rootIdx z :=
        hrootIdx_eq (P₁.le1_trans (hrootIdx_le w) (P₁.le2_sub_le1 hinf.2.1))
      let i := rootIdx w
      have hiy : P₁.le1 (subEmb P₁.roots1 i) y := by dsimp [i]; rw [hwy]; exact hrootIdx_le y
      have hiz : P₁.le1 (subEmb P₁.roots1 i) z := by dsimp [i]; rw [hwz]; exact hrootIdx_le z
      obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le w))
      obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
      obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
      rw [← hyc, ← hzc, ← hwc] at hinf ⊢
      rw [hg_eq yc, hg_eq zc, hg_eq wc]
      have hinf_cone : (P₁.conePat (subEmb P₁.roots1 i)).IsInf2 yc zc wc :=
        ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
      have hinf_img := (f i).map_inf2 yc zc wc hinf_cone
      refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
      have hu'_mem : u' ∈ P₂.coneSet (subEmb P₂.roots1 (s i)) := by
        rw [P₂.mem_coneSet]
        have hy_cone : P₂.le1 (subEmb P₂.roots1 (s i)) (gAt i yc) :=
          (P₂.mem_coneSet).mp (subEmb_mem (P₂.coneSet (subEmb P₂.roots1 (s i))) _)
        rcases P₂.le1_comparable hy_cone (P₂.le2_sub_le1 hu'y) with h1 | h2
        · exact h1
        · rw [(P₂.mem_roots1.mp (subEmb_mem P₂.roots1 (s i))) u' h2]
          exact P₂.le1_refl _
      obtain ⟨ui, rfl⟩ := exists_subEmb_eq hu'_mem
      exact hinf_img.2.2 ui hu'y hu'z
    map_lab := fun y => by
      obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrootIdx_le y))
      rw [← hyc, hg_eq yc]
      exact (f (rootIdx y)).map_lab yc }⟩

/-! ### 5. Root Decomposition (`A_m`, `B_m`, `min₁(B_m)`), Case 1 & Case 2 Gluing, and Theorem 3.3 -/

/-- The `≤₁`-root of a `Q`-tree (element `0`). -/
def root (P : LPat2 Q) (hT : P.IsTree) : Fin P.size := ⟨0, hT.1⟩

theorem root_le1 (P : LPat2 Q) (hT : P.IsTree) (x : Fin P.size) : P.le1 (P.root hT) x :=
  hT.2 x

theorem root_le (P : LPat2 Q) (hT : P.IsTree) (x : Fin P.size) : P.root hT ≤ x :=
  P.le1_le (hT.2 x)

theorem eq_root_of_le1_root (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size}
    (h : P.le1 x (P.root hT)) : x = P.root hT :=
  P.le1_antisymm h (hT.2 x)

theorem root_lt_of_ne (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size}
    (hx : x ≠ P.root hT) : P.root hT < x :=
  lt_of_le_of_ne (P.root_le hT x) hx.symm

/-- `A(P) = { y | r ≤₂ y }`. -/
noncomputable def A_set (P : LPat2 Q) (hT : P.IsTree) : Finset (Fin P.size) := by
  classical
  exact Finset.univ.filter (fun y => P.le2 (P.root hT) y)

/-- `A'(P) = A(P) \ {r}`. -/
noncomputable def A_strict (P : LPat2 Q) (hT : P.IsTree) : Finset (Fin P.size) := by
  classical
  exact (P.A_set hT).erase (P.root hT)

/-- `B(P) = |P| \ A(P) = { y | ¬ r ≤₂ y }`. -/
noncomputable def B_set (P : LPat2 Q) (hT : P.IsTree) : Finset (Fin P.size) := by
  classical
  exact Finset.univ.filter (fun y => ¬ P.le2 (P.root hT) y)

/-- `min₁(B(P))`: the `≤₁`-minimal elements of `B(P)`. -/
noncomputable def minB (P : LPat2 Q) (hT : P.IsTree) : Finset (Fin P.size) := by
  classical
  exact (P.B_set hT).filter (fun x => ∀ u ∈ P.B_set hT, P.le1 u x → u = x)

theorem mem_A_set (P : LPat2 Q) (hT : P.IsTree) {y : Fin P.size} :
    y ∈ P.A_set hT ↔ P.le2 (P.root hT) y := by
  classical simp [A_set]

theorem mem_A_strict (P : LPat2 Q) (hT : P.IsTree) {y : Fin P.size} :
    y ∈ P.A_strict hT ↔ y ≠ P.root hT ∧ P.le2 (P.root hT) y := by
  classical simp [A_strict, A_set]

theorem mem_B_set (P : LPat2 Q) (hT : P.IsTree) {y : Fin P.size} :
    y ∈ P.B_set hT ↔ ¬ P.le2 (P.root hT) y := by
  classical simp [B_set]

theorem mem_minB (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size} :
    x ∈ P.minB hT ↔ ¬ P.le2 (P.root hT) x ∧ ∀ u, ¬ P.le2 (P.root hT) u → P.le1 u x → u = x := by
  classical simp [minB, B_set]

theorem root_mem_A_set (P : LPat2 Q) (hT : P.IsTree) : P.root hT ∈ P.A_set hT :=
  (P.mem_A_set hT).mpr (P.le2_refl _)

theorem A_set_downward (P : LPat2 Q) (hT : P.IsTree) {x y : Fin P.size}
    (hy : y ∈ P.A_set hT) (hxy : P.le1 x y) : x ∈ P.A_set hT := by
  rw [P.mem_A_set] at hy ⊢
  exact P.le2_respects (P.root_le1 hT x) hxy hy

theorem B_set_upward (P : LPat2 Q) (hT : P.IsTree) {x y : Fin P.size}
    (hx : x ∈ P.B_set hT) (hxy : P.le1 x y) : y ∈ P.B_set hT := by
  rw [P.mem_B_set] at hx ⊢
  intro hy
  exact hx (P.le2_respects (P.root_le1 hT x) hxy hy)

theorem coneSet_sub_B_set (P : LPat2 Q) (hT : P.IsTree) {x y : Fin P.size}
    (hx : x ∈ P.B_set hT) (hxy : P.le1 x y) : y ∈ P.B_set hT :=
  P.B_set_upward hT hx hxy

theorem minB_no_strict_le2 (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size}
    (hx : x ∈ P.minB hT) : ∀ w, P.le2 w x → w = x := by
  intro w hwx
  rw [P.mem_minB] at hx
  by_cases hw : P.le2 (P.root hT) w
  · exact absurd (P.le2_trans hw hwx) hx.1
  · exact hx.2 w hw (P.le2_sub_le1 hwx)

theorem minB_conePat_size_lt (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size}
    (hx : x ∈ P.minB hT) : (P.conePat x).size < P.size := by
  have hnot : P.root hT ∉ P.coneSet x := by
    rw [P.mem_coneSet]
    intro hxr
    have hEq : x = P.root hT := P.eq_root_of_le1_root hT hxr
    have hB := (P.mem_minB hT).mp hx
    exact hB.1 (hEq ▸ P.le2_refl _)
  calc (P.conePat x).size = (P.coneSet x).card := rfl
    _ < (Finset.univ : Finset (Fin P.size)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ _)⟩)
    _ = P.size := by simp

theorem minB_conePat_qEmb {R : Q → Q → Prop} (hrefl : ∀ q, R q q)
    (P : LPat2 Q) (hT : P.IsTree) {x : Fin P.size} (hx : x ∈ P.minB hT) :
    QEmb R (P.conePat x) P :=
  P.conePat_qEmb hrefl x (P.minB_no_strict_le2 hT hx)

theorem exists_unique_minB (P : LPat2 Q) (hT : P.IsTree) {y : Fin P.size}
    (hy : y ∈ P.B_set hT) : ∃! x, x ∈ P.minB hT ∧ P.le1 x y := by
  classical
  let S : Finset (Fin P.size) := (P.B_set hT).filter (fun u => P.le1 u y)
  have hS : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, P.le1_refl y⟩⟩
  let x := S.min' hS
  have hxS : x ∈ S := Finset.min'_mem S hS
  have hxB : x ∈ P.B_set hT := (Finset.mem_filter.mp hxS).1
  have hxy : P.le1 x y := (Finset.mem_filter.mp hxS).2
  have hx_min : x ∈ P.minB hT := by
    rw [P.mem_minB]
    refine ⟨(P.mem_B_set hT).mp hxB, fun u huB hux => ?_⟩
    have huy : P.le1 u y := P.le1_trans hux hxy
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨(P.mem_B_set hT).mpr huB, huy⟩
    exact le_antisymm (P.le1_le hux) (Finset.min'_le S u huS)
  refine ⟨x, ⟨hx_min, hxy⟩, ?_⟩
  rintro x' ⟨hx'_min, hx'y⟩
  rcases P.le1_comparable hxy hx'y with h1 | h2
  · exact (((P.mem_minB hT).mp hx'_min).2 x ((P.mem_B_set hT).mp hxB) h1).symm
  · exact ((P.mem_minB hT).mp hx_min).2 x' ((P.mem_minB hT).mp hx'_min).1 h2

theorem minB_cone_lt (P : LPat2 Q) (hT : P.IsTree) {x₁ x₂ y₁ y₂ : Fin P.size}
    (hx₁ : x₁ ∈ P.minB hT) (hx₂ : x₂ ∈ P.minB hT) (h12 : x₁ < x₂)
    (hy₁ : P.le1 x₁ y₁) (hy₂ : P.le1 x₂ y₂) : y₁ < y₂ := by
  by_contra hnot
  have h21 : y₂ ≤ y₁ := le_of_not_gt hnot
  have hx2y1 : x₂ ≤ y₁ := le_trans (P.le1_le hy₂) h21
  have h12' : P.le1 x₁ x₂ := P.le1_respects (le_of_lt h12) hx2y1 hy₁
  have heq : x₁ = x₂ := ((P.mem_minB hT).mp hx₂).2 x₁ ((P.mem_minB hT).mp hx₁).1 h12'
  exact absurd heq (ne_of_lt h12)

theorem A_lt_cone_iff (P : LPat2 Q) (hT : P.IsTree) {a x z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hx : x ∈ P.minB hT) (hxz : P.le1 x z) :
    a < z ↔ a < x := by
  constructor
  · intro haz
    by_contra hnot
    have hxa : x ≤ a := le_of_not_gt hnot
    have hxa' : P.le1 x a := P.le1_respects hxa (le_of_lt haz) hxz
    have hxA : x ∈ P.A_set hT := P.A_set_downward hT ha hxa'
    exact ((P.mem_minB hT).mp hx).1 ((P.mem_A_set hT).mp hxA)
  · intro hax
    exact lt_of_lt_of_le hax (P.le1_le hxz)

theorem cone_lt_A_iff (P : LPat2 Q) (hT : P.IsTree) {a x z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hx : x ∈ P.minB hT) (hxz : P.le1 x z) :
    z < a ↔ x < a := by
  have hne_z : z ≠ a := by
    rintro rfl
    have hxA : x ∈ P.A_set hT := P.A_set_downward hT ha hxz
    exact ((P.mem_minB hT).mp hx).1 ((P.mem_A_set hT).mp hxA)
  have hne_x : x ≠ a := by
    rintro rfl
    exact ((P.mem_minB hT).mp hx).1 ((P.mem_A_set hT).mp ha)
  constructor
  · intro hza
    exact lt_of_le_of_lt (P.le1_le hxz) hza
  · intro hxa
    rcases lt_trichotomy z a with hlt | heq | hgt
    · exact hlt
    · exact absurd heq hne_z
    · exact absurd ((P.A_lt_cone_iff hT ha hx hxz).mp hgt) (not_lt_of_gt hxa)

theorem A_le1_cone_iff (P : LPat2 Q) (hT : P.IsTree) {a x z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hx : x ∈ P.minB hT) (hxz : P.le1 x z) :
    P.le1 a z ↔ P.le1 a x := by
  constructor
  · intro haz
    rcases P.le1_comparable haz hxz with hax | hxa
    · exact hax
    · exact absurd ((P.mem_A_set hT).mp (P.A_set_downward hT ha hxa)) ((P.mem_minB hT).mp hx).1
  · intro hax
    exact P.le1_trans hax hxz

theorem not_B_le1_A (P : LPat2 Q) (hT : P.IsTree) {a z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hz : z ∈ P.B_set hT) : ¬ P.le1 z a := fun hza =>
  (P.mem_B_set hT).mp hz ((P.mem_A_set hT).mp (P.A_set_downward hT ha hza))

theorem not_A_le2_B (P : LPat2 Q) (hT : P.IsTree) {a z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hz : z ∈ P.B_set hT) : ¬ P.le2 a z := fun haz =>
  (P.mem_B_set hT).mp hz (P.le2_trans ((P.mem_A_set hT).mp ha) haz)

theorem not_B_le2_A (P : LPat2 Q) (hT : P.IsTree) {a z : Fin P.size}
    (ha : a ∈ P.A_set hT) (hz : z ∈ P.B_set hT) : ¬ P.le2 z a := fun hza =>
  P.not_B_le1_A hT ha hz (P.le2_sub_le1 hza)

/-- The list of cones `(P, δ)_x` for `x ∈ min₁(B(P))` in increasing `<₀`-order. -/
noncomputable def minBCones (P : LPat2 Q) (hT : P.IsTree) : List (LPat2 Q) :=
  (List.finRange (P.minB hT).card).map (fun i => P.conePat (subEmb (P.minB hT) i))

/-- Case 1 gluing: when `A(P₁) = {r₁}` and `A(P₂) = {r₂}`, `R (lab r₁) (lab r₂)` and
`SublistForall₂ (QEmb R)` on `minBCones` yield `QEmb R P₁ P₂`. -/
theorem qEmb_of_case1 {R : Q → Q → Prop} {P₁ P₂ : LPat2 Q}
    (hT₁ : P₁.IsTree) (hT₂ : P₂.IsTree)
    (hA₁ : (P₁.A_set hT₁).card = 1) (hA₂ : (P₂.A_set hT₂).card = 1)
    (hr : R (P₁.lab (P₁.root hT₁)) (P₂.lab (P₂.root hT₂)))
    (hs : List.SublistForall₂ (QEmb R) (P₁.minBCones hT₁) (P₂.minBCones hT₂)) :
    QEmb R P₁ P₂ := by
  classical
  have hA₁_eq : ∀ y, y ∈ P₁.A_set hT₁ ↔ y = P₁.root hT₁ := by
    intro y
    have hsing : P₁.A_set hT₁ = {P₁.root hT₁} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨P₁.root_mem_A_set hT₁, fun z hz => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA₁
        have h1 : P₁.root hT₁ = a := Finset.mem_singleton.mp (ha ▸ P₁.root_mem_A_set hT₁)
        have h2 : z = a := Finset.mem_singleton.mp (ha ▸ hz)
        exact h2.trans h1.symm⟩)
    rw [hsing, Finset.mem_singleton]
  have hA₂_eq : ∀ y, y ∈ P₂.A_set hT₂ ↔ y = P₂.root hT₂ := by
    intro y
    have hsing : P₂.A_set hT₂ = {P₂.root hT₂} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨P₂.root_mem_A_set hT₂, fun z hz => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA₂
        have h1 : P₂.root hT₂ = a := Finset.mem_singleton.mp (ha ▸ P₂.root_mem_A_set hT₂)
        have h2 : z = a := Finset.mem_singleton.mp (ha ▸ hz)
        exact h2.trans h1.symm⟩)
    rw [hsing, Finset.mem_singleton]
  have hB₁ : ∀ {y}, y ≠ P₁.root hT₁ → y ∈ P₁.B_set hT₁ := fun hy => by
    rw [P₁.mem_B_set]; intro hle; exact hy ((hA₁_eq _).mp ((P₁.mem_A_set hT₁).mpr hle))
  have hB₂ : ∀ {y}, y ≠ P₂.root hT₂ → y ∈ P₂.B_set hT₂ := fun hy => by
    rw [P₂.mem_B_set]; intro hle; exact hy ((hA₂_eq _).mp ((P₂.mem_A_set hT₂).mpr hle))
  obtain ⟨s, hs_mono, hs_rel⟩ := sublistForall₂_finRange hs
  let f : ∀ i : Fin (P₁.minB hT₁).card,
      QEmbMap R (P₁.conePat (subEmb (P₁.minB hT₁) i))
        (P₂.conePat (subEmb (P₂.minB hT₂) (s i))) :=
    fun i => Classical.choice (hs_rel i)
  let bIdx : ∀ y : Fin P₁.size, y ≠ P₁.root hT₁ → Fin (P₁.minB hT₁).card := fun y hy =>
    let x := Classical.choose (P₁.exists_unique_minB hT₁ (hB₁ hy))
    have hx : x ∈ P₁.minB hT₁ := (Classical.choose_spec (P₁.exists_unique_minB hT₁ (hB₁ hy))).1.1
    Classical.choose (exists_subEmb_eq hx)
  have hbIdx_le : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      P₁.le1 (subEmb (P₁.minB hT₁) (bIdx y hy)) y := fun {y} hy => by
    let x := Classical.choose (P₁.exists_unique_minB hT₁ (hB₁ hy))
    have hx : x ∈ P₁.minB hT₁ := (Classical.choose_spec (P₁.exists_unique_minB hT₁ (hB₁ hy))).1.1
    have heq : subEmb (P₁.minB hT₁) (bIdx y hy) = x := Classical.choose_spec (exists_subEmb_eq hx)
    rw [heq]
    exact (Classical.choose_spec (P₁.exists_unique_minB hT₁ (hB₁ hy))).1.2
  have hbIdx_eq : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁) {i : Fin (P₁.minB hT₁).card},
      P₁.le1 (subEmb (P₁.minB hT₁) i) y → i = bIdx y hy := fun {y} hy {i} hiy => by
    have heq : subEmb (P₁.minB hT₁) i = subEmb (P₁.minB hT₁) (bIdx y hy) :=
      (P₁.exists_unique_minB hT₁ (hB₁ hy)).unique ⟨subEmb_mem _ i, hiy⟩
        ⟨subEmb_mem _ (bIdx y hy), hbIdx_le hy⟩
    exact (subEmb (P₁.minB hT₁)).injective heq
  let gAt (i : Fin (P₁.minB hT₁).card)
      (a : Fin (P₁.coneSet (subEmb (P₁.minB hT₁) i)).card) : Fin P₂.size :=
    subEmb (P₂.coneSet (subEmb (P₂.minB hT₂) (s i))) ((f i).toFun a)
  let g : Fin P₁.size → Fin P₂.size := fun y =>
    if hy : y = P₁.root hT₁ then P₂.root hT₂
    else gAt (bIdx y hy)
      (Classical.choose (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hy))))
  have hg_root : g (P₁.root hT₁) = P₂.root hT₂ := dif_pos rfl
  have hg_cone_eq : ∀ {i : Fin (P₁.minB hT₁).card}
      (a : Fin (P₁.coneSet (subEmb (P₁.minB hT₁) i)).card),
      g (subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) a) = gAt i a := by
    intro i a
    have hiy : P₁.le1 (subEmb (P₁.minB hT₁) i)
        (subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) a) :=
      (P₁.mem_coneSet).mp (subEmb_mem _ a)
    have hne : subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) a ≠ P₁.root hT₁ := by
      intro heq
      have hB : subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) a ∈ P₁.B_set hT₁ :=
        P₁.B_set_upward hT₁ ((P₁.mem_B_set hT₁).mpr ((P₁.mem_minB hT₁).mp (subEmb_mem _ i)).1) hiy
      exact (P₁.mem_B_set hT₁).mp hB (heq ▸ P₁.le2_refl _)
    simp only [g, dif_neg hne]
    have hi : bIdx _ hne = i := (hbIdx_eq hne hiy).symm
    have haux : ∀ (j : Fin (P₁.minB hT₁).card)
        (b : Fin (P₁.coneSet (subEmb (P₁.minB hT₁) j)).card),
        j = i →
        subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) j)) b =
          subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) a →
        gAt j b = gAt i a := by
      rintro _ b rfl hb
      have : b = a := (subEmb _).injective hb
      rw [this]
    exact haux _ _ hi
      (Classical.choose_spec (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hne))))
  have hg_in_cone : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      P₂.le1 (subEmb (P₂.minB hT₂) (s (bIdx y hy))) (g y) := fun {y} hy => by
    simp only [g, dif_neg hy, gAt]
    exact (P₂.mem_coneSet).mp (subEmb_mem _ _)
  have hg_ne_root : ∀ {y : Fin P₁.size}, y ≠ P₁.root hT₁ → g y ≠ P₂.root hT₂ := fun {y} hy heq => by
    have hle := hg_in_cone hy
    have hB : g y ∈ P₂.B_set hT₂ :=
      P₂.B_set_upward hT₂
        ((P₂.mem_B_set hT₂).mpr ((P₂.mem_minB hT₂).mp (subEmb_mem _ (s (bIdx y hy)))).1) hle
    exact (P₂.mem_B_set hT₂).mp hB (heq ▸ P₂.le2_refl _)
  have hg_same : ∀ {y z : Fin P₁.size} (hy : y ≠ P₁.root hT₁) (hz : z ≠ P₁.root hT₁),
      bIdx y hy = bIdx z hz →
      (P₁.le1 y z ↔ P₂.le1 (g y) (g z)) ∧
      (P₁.le2 y z ↔ P₂.le2 (g y) (g z)) ∧
      (y < z ↔ g y < g z) := by
    intro y z hy hz heq
    let i := bIdx y hy
    have hiz : P₁.le1 (subEmb (P₁.minB hT₁) i) z := by dsimp [i]; rw [heq]; exact hbIdx_le hz
    obtain ⟨a, ha⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hy))
    obtain ⟨b, hb⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
    rw [← ha, ← hb, hg_cone_eq a, hg_cone_eq b]
    refine ⟨(f i).map_le1 a b, (f i).map_le2 a b, ?_⟩
    dsimp only [gAt, i]
    rw [(subEmb _).lt_iff_lt, (subEmb _).lt_iff_lt]
    exact ((f (bIdx y hy)).strictMono.lt_iff_lt (a := a) (b := b)).symm
  refine ⟨{
    toFun := g
    strictMono := fun y z hyz => by
      by_cases hy : y = P₁.root hT₁
      · subst hy
        have hz : z ≠ P₁.root hT₁ := ne_of_gt hyz
        rw [hg_root]
        exact P₂.root_lt_of_ne hT₂ (hg_ne_root hz)
      · have hz : z ≠ P₁.root hT₁ := by
          intro hzr; subst hzr; exact absurd (lt_of_le_of_lt (P₁.root_le hT₁ y) hyz) (lt_irrefl _)
        rcases lt_trichotomy (bIdx y hy) (bIdx z hz) with hlt | heq | hgt
        · exact P₂.minB_cone_lt hT₂ (subEmb_mem _ _) (subEmb_mem _ _)
            ((subEmb (P₂.minB hT₂)).strictMono (hs_mono hlt)) (hg_in_cone hy) (hg_in_cone hz)
        · exact (hg_same hy hz heq).2.2.mp hyz
        · have hzy : z < y := P₁.minB_cone_lt hT₁ (subEmb_mem _ _) (subEmb_mem _ _)
            ((subEmb (P₁.minB hT₁)).strictMono hgt) (hbIdx_le hz) (hbIdx_le hy)
          exact absurd (lt_trans hyz hzy) (lt_irrefl _)
    map_le1 := fun y z => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; simp [hg_root, P₁.root_le1 hT₁, P₂.root_le1 hT₂]
      · by_cases hz : z = P₁.root hT₁
        · subst hz
          simp only [hg_root]
          exact ⟨fun h => absurd (P₁.eq_root_of_le1_root hT₁ h) hy,
            fun h => absurd (P₂.eq_root_of_le1_root hT₂ h) (hg_ne_root hy)⟩
        · constructor
          · intro hyz
            have heq : bIdx y hy = bIdx z hz := hbIdx_eq hz (P₁.le1_trans (hbIdx_le hy) hyz)
            exact (hg_same hy hz heq).1.mp hyz
          · intro hgyz
            have hseq : subEmb (P₂.minB hT₂) (s (bIdx y hy)) =
                subEmb (P₂.minB hT₂) (s (bIdx z hz)) :=
              (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hz))).unique
                ⟨subEmb_mem _ _, P₂.le1_trans (hg_in_cone hy) hgyz⟩
                ⟨subEmb_mem _ _, hg_in_cone hz⟩
            have heq : bIdx y hy = bIdx z hz :=
              hs_mono.injective ((subEmb (P₂.minB hT₂)).injective hseq)
            exact (hg_same hy hz heq).1.mpr hgyz
    map_le2 := fun y z => by
      by_cases hy : y = P₁.root hT₁
      · subst hy
        rw [hg_root]
        constructor
        · intro h; have : z = P₁.root hT₁ := (hA₁_eq z).mp ((P₁.mem_A_set hT₁).mpr h)
          rw [this, hg_root]; exact P₂.le2_refl _
        · intro h; have hgz : g z = P₂.root hT₂ := (hA₂_eq (g z)).mp ((P₂.mem_A_set hT₂).mpr h)
          by_cases hz : z = P₁.root hT₁
          · rw [hz]; exact P₁.le2_refl _
          · exact absurd hgz (hg_ne_root hz)
      · by_cases hz : z = P₁.root hT₁
        · subst hz
          rw [hg_root]
          exact ⟨fun h => absurd (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 h)) hy,
            fun h => absurd (P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 h)) (hg_ne_root hy)⟩
        · constructor
          · intro hyz
            have heq : bIdx y hy = bIdx z hz :=
              hbIdx_eq hz (P₁.le1_trans (hbIdx_le hy) (P₁.le2_sub_le1 hyz))
            exact (hg_same hy hz heq).2.1.mp hyz
          · intro hgyz
            have hseq : subEmb (P₂.minB hT₂) (s (bIdx y hy)) =
                subEmb (P₂.minB hT₂) (s (bIdx z hz)) :=
              (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hz))).unique
                ⟨subEmb_mem _ _, P₂.le1_trans (hg_in_cone hy) (P₂.le2_sub_le1 hgyz)⟩
                ⟨subEmb_mem _ _, hg_in_cone hz⟩
            have heq : bIdx y hy = bIdx z hz :=
              hs_mono.injective ((subEmb (P₂.minB hT₂)).injective hseq)
            exact (hg_same hy hz heq).2.1.mpr hgyz
    map_lb1 := fun _ _ =>
      ⟨fun _ => ⟨P₂.root hT₂, P₂.root_le1 hT₂ _, P₂.root_le1 hT₂ _⟩,
       fun _ => ⟨P₁.root hT₁, P₁.root_le1 hT₁ _, P₁.root_le1 hT₁ _⟩⟩
    map_inf1 := fun y z w hinf => by
      by_cases hw : w = P₁.root hT₁
      · subst hw
        rw [hg_root]
        refine ⟨P₂.root_le1 hT₂ _, P₂.root_le1 hT₂ _, fun t hty htz => ?_⟩
        by_cases ht : t = P₂.root hT₂
        · rw [ht]; exact P₂.le1_refl _
        · exfalso
          by_cases hy : y = P₁.root hT₁
          · subst hy; rw [hg_root] at hty; exact ht (P₂.eq_root_of_le1_root hT₂ hty)
          · by_cases hz : z = P₁.root hT₁
            · subst hz; rw [hg_root] at htz; exact ht (P₂.eq_root_of_le1_root hT₂ htz)
            · obtain ⟨x', hx'_min, hx't⟩ := (P₂.exists_unique_minB hT₂ (hB₂ ht)).exists
              have h1 := (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hy))).unique
                ⟨hx'_min, P₂.le1_trans hx't hty⟩ ⟨subEmb_mem _ _, hg_in_cone hy⟩
              have h2 := (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hz))).unique
                ⟨hx'_min, P₂.le1_trans hx't htz⟩ ⟨subEmb_mem _ _, hg_in_cone hz⟩
              have heq : bIdx y hy = bIdx z hz :=
                hs_mono.injective ((subEmb (P₂.minB hT₂)).injective (h1.symm.trans h2))
              have hxr : P₁.le1 (subEmb (P₁.minB hT₁) (bIdx y hy)) (P₁.root hT₁) :=
                hinf.2.2 _ (hbIdx_le hy) (by rw [heq]; exact hbIdx_le hz)
              have hEq := P₁.eq_root_of_le1_root hT₁ hxr
              exact ((P₁.mem_minB hT₁).mp (subEmb_mem _ (bIdx y hy))).1 (hEq ▸ P₁.le2_refl _)
      · have hy : y ≠ P₁.root hT₁ := fun h => hw (P₁.eq_root_of_le1_root hT₁ (h ▸ hinf.1))
        have hz : z ≠ P₁.root hT₁ := fun h => hw (P₁.eq_root_of_le1_root hT₁ (h ▸ hinf.2.1))
        have hwy : bIdx w hw = bIdx y hy := hbIdx_eq hy (P₁.le1_trans (hbIdx_le hw) hinf.1)
        have hwz : bIdx w hw = bIdx z hz := hbIdx_eq hz (P₁.le1_trans (hbIdx_le hw) hinf.2.1)
        let i := bIdx w hw
        have hiy : P₁.le1 (subEmb (P₁.minB hT₁) i) y := by dsimp [i]; rw [hwy]; exact hbIdx_le hy
        have hiz : P₁.le1 (subEmb (P₁.minB hT₁) i) z := by dsimp [i]; rw [hwz]; exact hbIdx_le hz
        obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hw))
        obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
        obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
        rw [← hyc, ← hzc, ← hwc] at hinf ⊢
        rw [hg_cone_eq yc, hg_cone_eq zc, hg_cone_eq wc]
        have hinf_cone : (P₁.conePat (subEmb (P₁.minB hT₁) i)).IsInf1 yc zc wc :=
          ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
        have hinf_img := (f i).map_inf1 yc zc wc hinf_cone
        refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
        by_cases hu'r : u' = P₂.root hT₂
        · rw [hu'r]; exact P₂.root_le1 hT₂ _
        · have hu'_mem : u' ∈ P₂.coneSet (subEmb (P₂.minB hT₂) (s i)) := by
            rw [P₂.mem_coneSet]
            have hy_cone : P₂.le1 (subEmb (P₂.minB hT₂) (s i)) (gAt i yc) :=
              (P₂.mem_coneSet).mp (subEmb_mem _ _)
            rcases P₂.le1_comparable hy_cone hu'y with h1 | h2
            · exact h1
            · rw [((P₂.mem_minB hT₂).mp (subEmb_mem _ (s i))).2 u'
                ((P₂.mem_B_set hT₂).mp (hB₂ hu'r)) h2]
              exact P₂.le1_refl _
          obtain ⟨ui, rfl⟩ := exists_subEmb_eq hu'_mem
          exact hinf_img.2.2 ui hu'y hu'z
    map_lb2 := fun y z => by
      by_cases hy : y = P₁.root hT₁
      · subst hy
        rw [hg_root]
        constructor
        · rintro ⟨w, hwy, hwz⟩
          have hw : w = P₁.root hT₁ := P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 hwy)
          have hz : z = P₁.root hT₁ := (hA₁_eq z).mp ((P₁.mem_A_set hT₁).mpr (hw ▸ hwz))
          rw [hz, hg_root]; exact ⟨P₂.root hT₂, P₂.le2_refl _, P₂.le2_refl _⟩
        · rintro ⟨w', hwy, hwz⟩
          have hw : w' = P₂.root hT₂ := P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 hwy)
          have hgz : g z = P₂.root hT₂ := (hA₂_eq (g z)).mp ((P₂.mem_A_set hT₂).mpr (hw ▸ hwz))
          by_cases hz : z = P₁.root hT₁
          · rw [hz]; exact ⟨P₁.root hT₁, P₁.le2_refl _, P₁.le2_refl _⟩
          · exact absurd hgz (hg_ne_root hz)
      · by_cases hz : z = P₁.root hT₁
        · subst hz
          rw [hg_root]
          constructor
          · rintro ⟨w, hwy, hwz⟩
            have hw : w = P₁.root hT₁ := P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 hwz)
            exact absurd ((hA₁_eq y).mp ((P₁.mem_A_set hT₁).mpr (hw ▸ hwy))) hy
          · rintro ⟨w', hwy, hwz⟩
            have hw : w' = P₂.root hT₂ := P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 hwz)
            exact absurd ((hA₂_eq (g y)).mp ((P₂.mem_A_set hT₂).mpr (hw ▸ hwy))) (hg_ne_root hy)
        · constructor
          · rintro ⟨w, hwy, hwz⟩
            have hw : w ≠ P₁.root hT₁ := fun h =>
              hy ((hA₁_eq y).mp ((P₁.mem_A_set hT₁).mpr (h ▸ hwy)))
            have h1 : bIdx w hw = bIdx y hy :=
              hbIdx_eq hy (P₁.le1_trans (hbIdx_le hw) (P₁.le2_sub_le1 hwy))
            have h2 : bIdx w hw = bIdx z hz :=
              hbIdx_eq hz (P₁.le1_trans (hbIdx_le hw) (P₁.le2_sub_le1 hwz))
            exact ⟨g w, (hg_same hw hy h1).2.1.mp hwy, (hg_same hw hz h2).2.1.mp hwz⟩
          · rintro ⟨w', hwy, hwz⟩
            have hw' : w' ≠ P₂.root hT₂ := fun h =>
              hg_ne_root hy ((hA₂_eq (g y)).mp ((P₂.mem_A_set hT₂).mpr (h ▸ hwy)))
            obtain ⟨x', hx'_min, hx'w⟩ := (P₂.exists_unique_minB hT₂ (hB₂ hw')).exists
            have h1 := (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hy))).unique
              ⟨hx'_min, P₂.le1_trans hx'w (P₂.le2_sub_le1 hwy)⟩ ⟨subEmb_mem _ _, hg_in_cone hy⟩
            have h2 := (P₂.exists_unique_minB hT₂ (hB₂ (hg_ne_root hz))).unique
              ⟨hx'_min, P₂.le1_trans hx'w (P₂.le2_sub_le1 hwz)⟩ ⟨subEmb_mem _ _, hg_in_cone hz⟩
            have heq : bIdx y hy = bIdx z hz :=
              hs_mono.injective ((subEmb (P₂.minB hT₂)).injective (h1.symm.trans h2))
            let i := bIdx y hy
            have hiz : P₁.le1 (subEmb (P₁.minB hT₁) i) z := by dsimp [i]; rw [heq]; exact hbIdx_le hz
            obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hy))
            obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
            rw [← hyc, hg_cone_eq yc] at hwy
            rw [← hzc, hg_cone_eq zc] at hwz
            have hw'_mem : w' ∈ P₂.coneSet (subEmb (P₂.minB hT₂) (s i)) := by
              rw [P₂.mem_coneSet, ← h1]; exact hx'w
            obtain ⟨wi, rfl⟩ := exists_subEmb_eq hw'_mem
            obtain ⟨u, huy, huz⟩ := ((f i).map_lb2 yc zc).mpr ⟨wi, hwy, hwz⟩
            exact ⟨subEmb (P₁.coneSet (subEmb (P₁.minB hT₁) i)) u,
              by rw [← hyc]; exact huy, by rw [← hzc]; exact huz⟩
    map_inf2 := fun y z w hinf => by
      by_cases hw : w = P₁.root hT₁
      · subst hw
        have hy : y = P₁.root hT₁ := (hA₁_eq y).mp ((P₁.mem_A_set hT₁).mpr hinf.1)
        have hz : z = P₁.root hT₁ := (hA₁_eq z).mp ((P₁.mem_A_set hT₁).mpr hinf.2.1)
        subst hy; subst hz; rw [hg_root]
        exact ⟨P₂.le2_refl _, P₂.le2_refl _, fun u' hu' _ => hu'⟩
      · have hy : y ≠ P₁.root hT₁ := fun h =>
          hw (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 (h ▸ hinf.1)))
        have hz : z ≠ P₁.root hT₁ := fun h =>
          hw (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 (h ▸ hinf.2.1)))
        have hwy : bIdx w hw = bIdx y hy :=
          hbIdx_eq hy (P₁.le1_trans (hbIdx_le hw) (P₁.le2_sub_le1 hinf.1))
        have hwz : bIdx w hw = bIdx z hz :=
          hbIdx_eq hz (P₁.le1_trans (hbIdx_le hw) (P₁.le2_sub_le1 hinf.2.1))
        let i := bIdx w hw
        have hiy : P₁.le1 (subEmb (P₁.minB hT₁) i) y := by dsimp [i]; rw [hwy]; exact hbIdx_le hy
        have hiz : P₁.le1 (subEmb (P₁.minB hT₁) i) z := by dsimp [i]; rw [hwz]; exact hbIdx_le hz
        obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hw))
        obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
        obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
        rw [← hyc, ← hzc, ← hwc] at hinf ⊢
        rw [hg_cone_eq yc, hg_cone_eq zc, hg_cone_eq wc]
        have hinf_cone : (P₁.conePat (subEmb (P₁.minB hT₁) i)).IsInf2 yc zc wc :=
          ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
        have hinf_img := (f i).map_inf2 yc zc wc hinf_cone
        refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
        have hu'r : u' ≠ P₂.root hT₂ := fun h => by
          have hyB : gAt i yc ∈ P₂.B_set hT₂ :=
            P₂.B_set_upward hT₂
              ((P₂.mem_B_set hT₂).mpr ((P₂.mem_minB hT₂).mp (subEmb_mem _ (s i))).1)
              ((P₂.mem_coneSet).mp (subEmb_mem _ _))
          exact (P₂.mem_B_set hT₂).mp hyB (h ▸ hu'y)
        have hu'_mem : u' ∈ P₂.coneSet (subEmb (P₂.minB hT₂) (s i)) := by
          rw [P₂.mem_coneSet]
          have hy_cone : P₂.le1 (subEmb (P₂.minB hT₂) (s i)) (gAt i yc) :=
            (P₂.mem_coneSet).mp (subEmb_mem _ _)
          rcases P₂.le1_comparable hy_cone (P₂.le2_sub_le1 hu'y) with h1 | h2
          · exact h1
          · rw [((P₂.mem_minB hT₂).mp (subEmb_mem _ (s i))).2 u'
              ((P₂.mem_B_set hT₂).mp (hB₂ hu'r)) h2]
            exact P₂.le1_refl _
        obtain ⟨ui, rfl⟩ := exists_subEmb_eq hu'_mem
        exact hinf_img.2.2 ui hu'y hu'z
    map_lab := fun y => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; rw [hg_root]; exact hr
      · obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hbIdx_le hy))
        rw [← hyc, hg_cone_eq yc]
        exact (f (bIdx y hy)).map_lab yc }⟩

/-- The Case 2 base set `S(P) = (A(P) \ {r}) ∪ min₁(B(P))`. -/
noncomputable def case2Set (P : LPat2 Q) (hT : P.IsTree) : Finset (Fin P.size) := by
  classical
  exact P.A_strict hT ∪ P.minB hT

theorem mem_case2Set (P : LPat2 Q) (hT : P.IsTree) {y : Fin P.size} :
    y ∈ P.case2Set hT ↔ y ∈ P.A_strict hT ∨ y ∈ P.minB hT := by
  classical simp [case2Set]

theorem root_not_mem_case2Set (P : LPat2 Q) (hT : P.IsTree) :
    P.root hT ∉ P.case2Set hT := by
  rw [P.mem_case2Set]
  rintro (hA | hB)
  · exact ((P.mem_A_strict hT).mp hA).1 rfl
  · exact ((P.mem_minB hT).mp hB).1 (P.le2_refl _)

/-- The Case 2 pattern `(Q_m, γ_m)` on `S(P)` with labels in `Q ⊕ LPat2 Q`. -/
noncomputable def case2Pat (P : LPat2 Q) (hT : P.IsTree) : LPat2 (Q ⊕ LPat2 Q) := by
  classical
  exact {
    size := (P.case2Set hT).card
    le1 := fun i j => P.le1 (subEmb (P.case2Set hT) i) (subEmb (P.case2Set hT) j)
    le2 := fun i j => P.le2 (subEmb (P.case2Set hT) i) (subEmb (P.case2Set hT) j)
    lab := fun i =>
      let y := subEmb (P.case2Set hT) i
      if y ∈ P.A_strict hT then Sum.inl (P.lab y) else Sum.inr (P.conePat y)
    le1_refl := fun i => P.le1_refl _
    le1_le := fun h => (subEmb (P.case2Set hT)).le_iff_le.mp (P.le1_le h)
    le1_trans := fun h1 h2 => P.le1_trans h1 h2
    le1_respects := fun hxy hyz hxz =>
      P.le1_respects ((subEmb _).le_iff_le.mpr hxy) ((subEmb _).le_iff_le.mpr hyz) hxz
    le2_refl := fun i => P.le2_refl _
    le2_sub_le1 := fun h => P.le2_sub_le1 h
    le2_trans := fun h1 h2 => P.le2_trans h1 h2
    le2_respects := fun hxy hyz hxz => P.le2_respects hxy hyz hxz
  }

/-- Height drops by at least 1 in `case2Pat`: if `P.HeightLe (n + 1)` then
`(P.case2Pat hT).HeightLe n`. -/
theorem case2Pat_heightLe (P : LPat2 Q) (hT : P.IsTree) {n : ℕ}
    (hH : P.HeightLe (n + 1)) : (P.case2Pat hT).HeightLe n := by
  classical
  intro i
  set y := subEmb (P.case2Set hT) i
  have hy_mem : y ∈ P.case2Set hT := subEmb_mem (P.case2Set hT) i
  rcases (P.mem_case2Set hT).mp hy_mem with hyA | hyB
  · -- `y ∈ A_strict`: `r` is a strict `<₂`-predecessor of `y` in `P` not in `case2Set`
    have hlt_ry : P.root hT < y := P.root_lt_of_ne hT ((P.mem_A_strict hT).mp hyA).1
    have hle2_ry : P.le2 (P.root hT) y := ((P.mem_A_strict hT).mp hyA).2
    let f : Fin (P.case2Pat hT).size → Fin P.size := subEmb (P.case2Set hT)
    let S₁ : Finset (Fin (P.case2Pat hT).size) :=
      Finset.univ.filter (fun u => u < i ∧ (P.case2Pat hT).le2 u i)
    let S₂ : Finset (Fin P.size) :=
      Finset.univ.filter (fun u => u < y ∧ P.le2 u y)
    have hsub : insert (P.root hT) (S₁.image f) ⊆ S₂ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ry, hle2_ry⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz'
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (subEmb (P.case2Set hT)).strictMono hu'.2.1, hu'.2.2⟩
    have hr_not : P.root hT ∉ S₁.image f := by
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
      exact P.root_not_mem_case2Set hT (hu ▸ subEmb_mem (P.case2Set hT) u)
    have hcard : S₁.card + 1 ≤ S₂.card := by
      have hfinj : Function.Injective f := (subEmb (P.case2Set hT)).injective
      calc S₁.card + 1 = (S₁.image f).card + 1 := by
            rw [Finset.card_image_of_injective S₁ hfinj]
        _ = (insert (P.root hT) (S₁.image f)).card := (Finset.card_insert_of_notMem hr_not).symm
        _ ≤ S₂.card := Finset.card_le_card hsub
    have hPy : S₂.card ≤ n + 1 := by
      have := hH y
      simpa [depth2Pat, S₂] using this
    have hQi : (P.case2Pat hT).depth2Pat i = S₁.card := by simp [depth2Pat, S₁]
    omega
  · -- `y ∈ minB`: `y` has no strict `<₂`-predecessors at all, so `depth2Pat i = 0 ≤ n`
    have hzero : (P.case2Pat hT).depth2Pat i = 0 := by
      simp only [depth2Pat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨hlt, hle2⟩
      have heq : subEmb (P.case2Set hT) u = y := P.minB_no_strict_le2 hT hyB _ hle2
      exact absurd ((subEmb (P.case2Set hT)).injective heq) (ne_of_lt hlt)
    omega

/-- Case 2 gluing: `R (lab r₁) (lab r₂)` and `QEmb (SumRel R (QEmb R)) (case2Pat P₁) (case2Pat P₂)`
yield `QEmb R P₁ P₂`. -/
theorem qEmb_of_case2 {R : Q → Q → Prop} {P₁ P₂ : LPat2 Q}
    (hT₁ : P₁.IsTree) (hT₂ : P₂.IsTree)
    (hr : R (P₁.lab (P₁.root hT₁)) (P₂.lab (P₂.root hT₂)))
    (hh : QEmb (SumRel R (QEmb R)) (P₁.case2Pat hT₁) (P₂.case2Pat hT₂)) :
    QEmb R P₁ P₂ := by
  classical
  obtain ⟨h⟩ := hh
  -- `hVal` maps `Fin (case2Set P₁).card` into `Fin P₂.size`
  let hVal : Fin (P₁.case2Set hT₁).card → Fin P₂.size :=
    fun i => subEmb (P₂.case2Set hT₂) (h.toFun i)
  -- `h` maps `A_strict` into `A_strict` and `minB` into `minB`
  have h_A_strict : ∀ {i : Fin (P₁.case2Set hT₁).card},
      subEmb (P₁.case2Set hT₁) i ∈ P₁.A_strict hT₁ →
      hVal i ∈ P₂.A_strict hT₂ ∧ R (P₁.lab (subEmb (P₁.case2Set hT₁) i)) (P₂.lab (hVal i)) := by
    intro i hi
    have hlab := h.map_lab i
    simp only [case2Pat, if_pos hi] at hlab
    by_cases h2 : hVal i ∈ P₂.A_strict hT₂
    · simp only [hVal] at h2
      simp only [if_pos h2, SumRel] at hlab
      exact ⟨h2, hlab⟩
    · simp only [hVal] at h2
      simp only [if_neg h2, SumRel] at hlab
  have h_minB : ∀ {i : Fin (P₁.case2Set hT₁).card},
      subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ →
      hVal i ∈ P₂.minB hT₂ ∧
      QEmb R (P₁.conePat (subEmb (P₁.case2Set hT₁) i)) (P₂.conePat (hVal i)) := by
    intro i hi
    have hnotA₁ : subEmb (P₁.case2Set hT₁) i ∉ P₁.A_strict hT₁ := fun hA =>
      ((P₁.mem_minB hT₁).mp hi).1 ((P₁.mem_A_strict hT₁).mp hA).2
    have hlab := h.map_lab i
    simp only [case2Pat, if_neg hnotA₁] at hlab
    by_cases h2 : hVal i ∈ P₂.A_strict hT₂
    · simp only [hVal] at h2
      simp only [if_pos h2, SumRel] at hlab
    · have h2B : hVal i ∈ P₂.minB hT₂ := by
        rcases (P₂.mem_case2Set hT₂).mp (subEmb_mem (P₂.case2Set hT₂) (h.toFun i)) with hA | hB
        · exact absurd hA h2
        · exact hB
      simp only [hVal] at h2
      simp only [if_neg h2, SumRel] at hlab
      exact ⟨h2B, hlab⟩
  -- Choice of cone embeddings `f_i` for `i` with `subEmb case2Set i ∈ minB`
  let f : ∀ i : Fin (P₁.case2Set hT₁).card,
      subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ →
      QEmbMap R (P₁.conePat (subEmb (P₁.case2Set hT₁) i)) (P₂.conePat (hVal i)) :=
    fun i hi => Classical.choice (h_minB hi).2
  -- Representative index `repIdx y : Fin (case2Set P₁).card` for every `y ≠ r₁`
  have hex_rep : ∀ {y : Fin P₁.size}, y ≠ P₁.root hT₁ →
      ∃ i : Fin (P₁.case2Set hT₁).card,
        (y ∈ P₁.A_strict hT₁ ∧ subEmb (P₁.case2Set hT₁) i = y) ∨
        (y ∈ P₁.B_set hT₁ ∧ subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ ∧
          P₁.le1 (subEmb (P₁.case2Set hT₁) i) y) := by
    intro y hy
    by_cases hyA : P₁.le2 (P₁.root hT₁) y
    · have hyAs : y ∈ P₁.A_strict hT₁ := (P₁.mem_A_strict hT₁).mpr ⟨hy, hyA⟩
      obtain ⟨i, hi⟩ := exists_subEmb_eq ((P₁.mem_case2Set hT₁).mpr (Or.inl hyAs))
      exact ⟨i, Or.inl ⟨hyAs, hi⟩⟩
    · have hyB : y ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr hyA
      obtain ⟨x, hx_min, hxy⟩ := (P₁.exists_unique_minB hT₁ hyB).exists
      obtain ⟨i, hi⟩ := exists_subEmb_eq ((P₁.mem_case2Set hT₁).mpr (Or.inr hx_min))
      exact ⟨i, Or.inr ⟨hyB, hi ▸ hx_min, hi ▸ hxy⟩⟩
  let repIdx : ∀ y : Fin P₁.size, y ≠ P₁.root hT₁ → Fin (P₁.case2Set hT₁).card :=
    fun y hy => Classical.choose (hex_rep hy)
  have hrep_spec : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      (y ∈ P₁.A_strict hT₁ ∧ subEmb (P₁.case2Set hT₁) (repIdx y hy) = y) ∨
      (y ∈ P₁.B_set hT₁ ∧ subEmb (P₁.case2Set hT₁) (repIdx y hy) ∈ P₁.minB hT₁ ∧
        P₁.le1 (subEmb (P₁.case2Set hT₁) (repIdx y hy)) y) :=
    fun hy => Classical.choose_spec (hex_rep hy)
  have hrep_A : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      y ∈ P₁.A_strict hT₁ → subEmb (P₁.case2Set hT₁) (repIdx y hy) = y := by
    intro y hy hyA
    rcases hrep_spec hy with ⟨_, heq⟩ | ⟨hyB, _⟩
    · exact heq
    · exact absurd ((P₁.mem_A_strict hT₁).mp hyA).2 ((P₁.mem_B_set hT₁).mp hyB)
  have hrep_B : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      y ∈ P₁.B_set hT₁ →
      subEmb (P₁.case2Set hT₁) (repIdx y hy) ∈ P₁.minB hT₁ ∧
      P₁.le1 (subEmb (P₁.case2Set hT₁) (repIdx y hy)) y := by
    intro y hy hyB
    rcases hrep_spec hy with ⟨hyA, _⟩ | ⟨_, hmin, hle⟩
    · exact absurd ((P₁.mem_A_strict hT₁).mp hyA).2 ((P₁.mem_B_set hT₁).mp hyB)
    · exact ⟨hmin, hle⟩
  have hrep_eq_of_minB : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁)
      {i : Fin (P₁.case2Set hT₁).card},
      subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ →
      P₁.le1 (subEmb (P₁.case2Set hT₁) i) y → i = repIdx y hy := by
    intro y hy i hi hiy
    have hyB : y ∈ P₁.B_set hT₁ :=
      P₁.B_set_upward hT₁ ((P₁.mem_B_set hT₁).mpr ((P₁.mem_minB hT₁).mp hi).1) hiy
    have hrb := hrep_B hy hyB
    have heq := (P₁.exists_unique_minB hT₁ hyB).unique ⟨hi, hiy⟩ hrb
    exact (subEmb (P₁.case2Set hT₁)).injective heq
  -- Helper for evaluating `f i` on cone elements
  let gCone (i : Fin (P₁.case2Set hT₁).card) (hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁)
      (a : Fin (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)).card) : Fin P₂.size :=
    subEmb (P₂.coneSet (hVal i)) ((f i hi).toFun a)
  -- The glued embedding `g : Fin P₁.size → Fin P₂.size`
  let g : Fin P₁.size → Fin P₂.size := fun y =>
    if hy : y = P₁.root hT₁ then P₂.root hT₂
    else if hyA : y ∈ P₁.A_strict hT₁ then hVal (repIdx y hy)
    else
      have hyB : y ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
      gCone (repIdx y hy) (hrep_B hy hyB).1
        (Classical.choose (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hy hyB).2)))
  have hg_root : g (P₁.root hT₁) = P₂.root hT₂ := dif_pos rfl
  have hg_A_eq : ∀ {i : Fin (P₁.case2Set hT₁).card},
      subEmb (P₁.case2Set hT₁) i ∈ P₁.A_strict hT₁ →
      g (subEmb (P₁.case2Set hT₁) i) = hVal i := by
    intro i hi
    have hne : subEmb (P₁.case2Set hT₁) i ≠ P₁.root hT₁ := ((P₁.mem_A_strict hT₁).mp hi).1
    simp only [g, dif_neg hne, dif_pos hi]
    have hri : repIdx _ hne = i := (subEmb (P₁.case2Set hT₁)).injective (hrep_A hne hi)
    rw [hri]
  have hg_cone_eq : ∀ {i : Fin (P₁.case2Set hT₁).card}
      (hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁)
      (a : Fin (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)).card),
      g (subEmb (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)) a) = gCone i hi a := by
    intro i hi a
    set y := subEmb (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)) a
    have hiy : P₁.le1 (subEmb (P₁.case2Set hT₁) i) y := (P₁.mem_coneSet).mp (subEmb_mem _ a)
    have hyB : y ∈ P₁.B_set hT₁ :=
      P₁.B_set_upward hT₁ ((P₁.mem_B_set hT₁).mpr ((P₁.mem_minB hT₁).mp hi).1) hiy
    have hne : y ≠ P₁.root hT₁ := fun heq =>
      (P₁.mem_B_set hT₁).mp hyB (heq ▸ P₁.le2_refl _)
    have hnotA : y ∉ P₁.A_strict hT₁ := fun hA =>
      (P₁.mem_B_set hT₁).mp hyB ((P₁.mem_A_strict hT₁).mp hA).2
    simp only [g, dif_neg hne, dif_neg hnotA]
    have hri : repIdx y hne = i := (hrep_eq_of_minB hne hi hiy).symm
    have haux : ∀ (j : Fin (P₁.case2Set hT₁).card)
        (hj : subEmb (P₁.case2Set hT₁) j ∈ P₁.minB hT₁)
        (b : Fin (P₁.coneSet (subEmb (P₁.case2Set hT₁) j)).card),
        j = i →
        subEmb (P₁.coneSet (subEmb (P₁.case2Set hT₁) j)) b =
          subEmb (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)) a →
        gCone j hj b = gCone i hi a := by
      rintro _ hj b rfl hb
      have : b = a := (subEmb _).injective hb
      rw [this]
    exact haux _ (hrep_B hne hyB).1 _ hri
      (Classical.choose_spec (exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hne hyB).2)))
  -- Key structural facts about `g y`
  have hg_mem_A : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      y ∈ P₁.A_strict hT₁ → g y = hVal (repIdx y hy) ∧ g y ∈ P₂.A_strict hT₂ := by
    intro y hy hyA
    have h1 : g y = hVal (repIdx y hy) := by simp [g, dif_neg hy, dif_pos hyA]
    have h2 : subEmb (P₁.case2Set hT₁) (repIdx y hy) ∈ P₁.A_strict hT₁ := by
      rw [hrep_A hy hyA]; exact hyA
    exact ⟨h1, h1 ▸ (h_A_strict h2).1⟩
  have hg_mem_B : ∀ {y : Fin P₁.size} (hy : y ≠ P₁.root hT₁),
      y ∈ P₁.B_set hT₁ →
      hVal (repIdx y hy) ∈ P₂.minB hT₂ ∧
      P₂.le1 (hVal (repIdx y hy)) (g y) ∧
      g y ∈ P₂.B_set hT₂ := by
    intro y hy hyB
    have hnotA : y ∉ P₁.A_strict hT₁ := fun hA =>
      (P₁.mem_B_set hT₁).mp hyB ((P₁.mem_A_strict hT₁).mp hA).2
    have hmin1 := (hrep_B hy hyB).1
    have hmin2 : hVal (repIdx y hy) ∈ P₂.minB hT₂ := (h_minB hmin1).1
    have hle2 : P₂.le1 (hVal (repIdx y hy)) (g y) := by
      simp only [g, dif_neg hy, dif_neg hnotA, gCone]
      exact (P₂.mem_coneSet).mp (subEmb_mem _ _)
    have hgB : g y ∈ P₂.B_set hT₂ :=
      P₂.B_set_upward hT₂ ((P₂.mem_B_set hT₂).mpr ((P₂.mem_minB hT₂).mp hmin2).1) hle2
    exact ⟨hmin2, hle2, hgB⟩
  have hg_ne_root : ∀ {y : Fin P₁.size}, y ≠ P₁.root hT₁ → g y ≠ P₂.root hT₂ := by
    intro y hy
    by_cases hyA : y ∈ P₁.A_strict hT₁
    · exact ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy hyA).2).1
    · have hyB : y ∈ P₁.B_set hT₁ :=
        (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
      intro heq
      exact (P₂.mem_B_set hT₂).mp (hg_mem_B hy hyB).2.2 (heq ▸ P₂.le2_refl _)
  have hg_same_B : ∀ {y z : Fin P₁.size} (hy : y ≠ P₁.root hT₁) (hz : z ≠ P₁.root hT₁),
      y ∈ P₁.B_set hT₁ → z ∈ P₁.B_set hT₁ → repIdx y hy = repIdx z hz →
      (P₁.le1 y z ↔ P₂.le1 (g y) (g z)) ∧
      (P₁.le2 y z ↔ P₂.le2 (g y) (g z)) ∧
      (y < z ↔ g y < g z) := by
    intro y z hy hz hyB hzB heq
    let i := repIdx y hy
    have hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ := (hrep_B hy hyB).1
    have hiz : P₁.le1 (subEmb (P₁.case2Set hT₁) i) z := by
      dsimp [i]; rw [heq]; exact (hrep_B hz hzB).2
    obtain ⟨a, ha⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hy hyB).2)
    obtain ⟨b, hb⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
    rw [← ha, ← hb, hg_cone_eq hi a, hg_cone_eq hi b]
    refine ⟨(f i hi).map_le1 a b, (f i hi).map_le2 a b, ?_⟩
    dsimp only [gCone, i]
    rw [(subEmb _).lt_iff_lt, (subEmb _).lt_iff_lt]
    exact ((f (repIdx y hy) hi).strictMono.lt_iff_lt (a := a) (b := b)).symm
  -- Relation between `<` on `y, z ≠ r₁` and `repIdx y, repIdx z` when `repIdx y ≠ repIdx z`
  have hlt_rep : ∀ {y z : Fin P₁.size} (hy : y ≠ P₁.root hT₁) (hz : z ≠ P₁.root hT₁),
      repIdx y hy ≠ repIdx z hz → (y < z ↔ repIdx y hy < repIdx z hz) := by
    intro y z hy hz hne
    rw [← (subEmb (P₁.case2Set hT₁)).lt_iff_lt]
    by_cases hyA : y ∈ P₁.A_strict hT₁
    · by_cases hzA : z ∈ P₁.A_strict hT₁
      · rw [hrep_A hy hyA, hrep_A hz hzA]
      · have hzB : z ∈ P₁.B_set hT₁ :=
          (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
        rw [hrep_A hy hyA]
        exact P₁.A_lt_cone_iff hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hyA).2)
          (hrep_B hz hzB).1 (hrep_B hz hzB).2
    · have hyB : y ∈ P₁.B_set hT₁ :=
        (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
      by_cases hzA : z ∈ P₁.A_strict hT₁
      · rw [hrep_A hz hzA]
        exact P₁.cone_lt_A_iff hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hzA).2)
          (hrep_B hy hyB).1 (hrep_B hy hyB).2
      · have hzB : z ∈ P₁.B_set hT₁ :=
          (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
        constructor
        · intro hyz
          rcases lt_trichotomy (subEmb (P₁.case2Set hT₁) (repIdx y hy))
              (subEmb (P₁.case2Set hT₁) (repIdx z hz)) with hlt | heq | hgt
          · exact hlt
          · exact absurd ((subEmb _).injective heq) hne
          · have hzy := P₁.minB_cone_lt hT₁ (hrep_B hz hzB).1 (hrep_B hy hyB).1 hgt
              (hrep_B hz hzB).2 (hrep_B hy hyB).2
            exact absurd (lt_trans hyz hzy) (lt_irrefl _)
        · intro hlt
          exact P₁.minB_cone_lt hT₁ (hrep_B hy hyB).1 (hrep_B hz hzB).1 hlt
            (hrep_B hy hyB).2 (hrep_B hz hzB).2
  have hlt_rep2 : ∀ {y z : Fin P₁.size} (hy : y ≠ P₁.root hT₁) (hz : z ≠ P₁.root hT₁),
      repIdx y hy ≠ repIdx z hz → (g y < g z ↔ hVal (repIdx y hy) < hVal (repIdx z hz)) := by
    intro y z hy hz hne
    have hne2 : hVal (repIdx y hy) ≠ hVal (repIdx z hz) := fun heq =>
      hne (h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective heq))
    by_cases hyA : y ∈ P₁.A_strict hT₁
    · by_cases hzA : z ∈ P₁.A_strict hT₁
      · rw [(hg_mem_A hy hyA).1, (hg_mem_A hz hzA).1]
      · have hzB : z ∈ P₁.B_set hT₁ :=
          (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
        rw [(hg_mem_A hy hyA).1]
        exact P₂.A_lt_cone_iff hT₂
          ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp ((hg_mem_A hy hyA).1 ▸ (hg_mem_A hy hyA).2)).2)
          (hg_mem_B hz hzB).1 (hg_mem_B hz hzB).2.1
    · have hyB : y ∈ P₁.B_set hT₁ :=
        (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
      by_cases hzA : z ∈ P₁.A_strict hT₁
      · rw [(hg_mem_A hz hzA).1]
        exact P₂.cone_lt_A_iff hT₂
          ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp ((hg_mem_A hz hzA).1 ▸ (hg_mem_A hz hzA).2)).2)
          (hg_mem_B hy hyB).1 (hg_mem_B hy hyB).2.1
      · have hzB : z ∈ P₁.B_set hT₁ :=
          (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
        constructor
        · intro hgyz
          rcases lt_trichotomy (hVal (repIdx y hy)) (hVal (repIdx z hz)) with hlt | heq | hgt
          · exact hlt
          · exact absurd heq hne2
          · have hzy := P₂.minB_cone_lt hT₂ (hg_mem_B hz hzB).1 (hg_mem_B hy hyB).1 hgt
              (hg_mem_B hz hzB).2.1 (hg_mem_B hy hyB).2.1
            exact absurd (lt_trans hgyz hzy) (lt_irrefl _)
        · intro hlt
          exact P₂.minB_cone_lt hT₂ (hg_mem_B hy hyB).1 (hg_mem_B hz hzB).1 hlt
            (hg_mem_B hy hyB).2.1 (hg_mem_B hz hzB).2.1
  -- Assemble the `QEmbMap`
  refine ⟨{
    toFun := g
    strictMono := fun y z hyz => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; rw [hg_root]; exact P₂.root_lt_of_ne hT₂ (hg_ne_root (ne_of_gt hyz))
      · have hz : z ≠ P₁.root hT₁ := by
          intro hzr; subst hzr; exact absurd (lt_of_le_of_lt (P₁.root_le hT₁ y) hyz) (lt_irrefl _)
        by_cases hreq : repIdx y hy = repIdx z hz
        · by_cases hyA : y ∈ P₁.A_strict hT₁
          · have hzA : z ∈ P₁.A_strict hT₁ := by
              have : subEmb (P₁.case2Set hT₁) (repIdx z hz) ∈ P₁.A_strict hT₁ := by
                rw [← hreq, hrep_A hy hyA]; exact hyA
              by_contra hnot
              have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hnot ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              exact ((P₁.mem_minB hT₁).mp (hrep_B hz hzB).1).1 ((P₁.mem_A_strict hT₁).mp this).2
            have hyz_eq : y = z := by
              rw [← hrep_A hy hyA, hreq, hrep_A hz hzA]
            exact absurd hyz_eq (ne_of_lt hyz)
          · have hyB : y ∈ P₁.B_set hT₁ :=
              (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
            have hzB : z ∈ P₁.B_set hT₁ := by
              by_contra hnot
              have hzA : z ∈ P₁.A_strict hT₁ :=
                (P₁.mem_A_strict hT₁).mpr ⟨hz, by_contra fun hn => hnot ((P₁.mem_B_set hT₁).mpr hn)⟩
              have : subEmb (P₁.case2Set hT₁) (repIdx y hy) ∈ P₁.A_strict hT₁ := by
                rw [hreq, hrep_A hz hzA]; exact hzA
              exact ((P₁.mem_minB hT₁).mp (hrep_B hy hyB).1).1 ((P₁.mem_A_strict hT₁).mp this).2
            exact (hg_same_B hy hz hyB hzB hreq).2.2.mp hyz
        · rw [hlt_rep2 hy hz hreq]
          have hlt1 := (hlt_rep hy hz hreq).mp hyz
          exact (subEmb (P₂.case2Set hT₂)).strictMono (h.strictMono hlt1)
    map_le1 := fun y z => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; simp [hg_root, P₁.root_le1 hT₁, P₂.root_le1 hT₂]
      · by_cases hz : z = P₁.root hT₁
        · subst hz; simp only [hg_root]
          exact ⟨fun h1 => absurd (P₁.eq_root_of_le1_root hT₁ h1) hy,
            fun h2 => absurd (P₂.eq_root_of_le1_root hT₂ h2) (hg_ne_root hy)⟩
        · by_cases hyA : y ∈ P₁.A_strict hT₁
          · by_cases hzA : z ∈ P₁.A_strict hT₁
            · rw [(hg_mem_A hy hyA).1, (hg_mem_A hz hzA).1]
              have h1 := h.map_le1 (repIdx y hy) (repIdx z hz)
              simp only [case2Pat, hrep_A hy hyA, hrep_A hz hzA] at h1
              exact h1
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              rw [P₁.A_le1_cone_iff hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hyA).2)
                (hrep_B hz hzB).1 (hrep_B hz hzB).2]
              rw [(hg_mem_A hy hyA).1]
              rw [P₂.A_le1_cone_iff hT₂
                ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp ((hg_mem_A hy hyA).1 ▸ (hg_mem_A hy hyA).2)).2)
                (hg_mem_B hz hzB).1 (hg_mem_B hz hzB).2.1]
              have h1 := h.map_le1 (repIdx y hy) (repIdx z hz)
              simp only [case2Pat, hrep_A hy hyA] at h1
              exact h1
          · have hyB : y ∈ P₁.B_set hT₁ :=
              (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
            by_cases hzA : z ∈ P₁.A_strict hT₁
            · exact ⟨fun h1 => absurd h1 (P₁.not_B_le1_A hT₁
                ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hzA).2) hyB),
                fun h2 => absurd h2 (P₂.not_B_le1_A hT₂
                ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz hzA).2).2)
                (hg_mem_B hy hyB).2.2)⟩
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              constructor
              · intro hyz
                have hreq : repIdx y hy = repIdx z hz :=
                  hrep_eq_of_minB hz (hrep_B hy hyB).1 (P₁.le1_trans (hrep_B hy hyB).2 hyz)
                exact (hg_same_B hy hz hyB hzB hreq).1.mp hyz
              · intro hgyz
                have hseq : hVal (repIdx y hy) = hVal (repIdx z hz) :=
                  (P₂.exists_unique_minB hT₂ (hg_mem_B hz hzB).2.2).unique
                    ⟨(hg_mem_B hy hyB).1, P₂.le1_trans (hg_mem_B hy hyB).2.1 hgyz⟩
                    ⟨(hg_mem_B hz hzB).1, (hg_mem_B hz hzB).2.1⟩
                have hreq : repIdx y hy = repIdx z hz :=
                  h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective hseq)
                exact (hg_same_B hy hz hyB hzB hreq).1.mpr hgyz
    map_le2 := fun y z => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; rw [hg_root]
        by_cases hz : z = P₁.root hT₁
        · subst hz; simp [hg_root, P₁.le2_refl, P₂.le2_refl]
        · by_cases hzA : z ∈ P₁.A_strict hT₁
          · exact ⟨fun _ => ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz hzA).2).2,
              fun _ => ((P₁.mem_A_strict hT₁).mp hzA).2⟩
          · have hzB : z ∈ P₁.B_set hT₁ :=
              (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
            exact ⟨fun h1 => absurd h1 ((P₁.mem_B_set hT₁).mp hzB),
              fun h2 => absurd h2 ((P₂.mem_B_set hT₂).mp (hg_mem_B hz hzB).2.2)⟩
      · by_cases hz : z = P₁.root hT₁
        · subst hz; rw [hg_root]
          exact ⟨fun h1 => absurd (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 h1)) hy,
            fun h2 => absurd (P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 h2)) (hg_ne_root hy)⟩
        · by_cases hyA : y ∈ P₁.A_strict hT₁
          · by_cases hzA : z ∈ P₁.A_strict hT₁
            · rw [(hg_mem_A hy hyA).1, (hg_mem_A hz hzA).1]
              have h2 := h.map_le2 (repIdx y hy) (repIdx z hz)
              simp only [case2Pat, hrep_A hy hyA, hrep_A hz hzA] at h2
              exact h2
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              exact ⟨fun h1 => absurd h1 (P₁.not_A_le2_B hT₁
                ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hyA).2) hzB),
                fun h2 => absurd h2 (P₂.not_A_le2_B hT₂
                ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy hyA).2).2)
                (hg_mem_B hz hzB).2.2)⟩
          · have hyB : y ∈ P₁.B_set hT₁ :=
              (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
            by_cases hzA : z ∈ P₁.A_strict hT₁
            · exact ⟨fun h1 => absurd h1 (P₁.not_B_le2_A hT₁
                ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hzA).2) hyB),
                fun h2 => absurd h2 (P₂.not_B_le2_A hT₂
                ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz hzA).2).2)
                (hg_mem_B hy hyB).2.2)⟩
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              constructor
              · intro hyz
                have hreq : repIdx y hy = repIdx z hz :=
                  hrep_eq_of_minB hz (hrep_B hy hyB).1
                    (P₁.le1_trans (hrep_B hy hyB).2 (P₁.le2_sub_le1 hyz))
                exact (hg_same_B hy hz hyB hzB hreq).2.1.mp hyz
              · intro hgyz
                have hseq : hVal (repIdx y hy) = hVal (repIdx z hz) :=
                  (P₂.exists_unique_minB hT₂ (hg_mem_B hz hzB).2.2).unique
                    ⟨(hg_mem_B hy hyB).1, P₂.le1_trans (hg_mem_B hy hyB).2.1 (P₂.le2_sub_le1 hgyz)⟩
                    ⟨(hg_mem_B hz hzB).1, (hg_mem_B hz hzB).2.1⟩
                have hreq : repIdx y hy = repIdx z hz :=
                  h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective hseq)
                exact (hg_same_B hy hz hyB hzB hreq).2.1.mpr hgyz
    map_lb1 := fun _ _ =>
      ⟨fun _ => ⟨P₂.root hT₂, P₂.root_le1 hT₂ _, P₂.root_le1 hT₂ _⟩,
       fun _ => ⟨P₁.root hT₁, P₁.root_le1 hT₁ _, P₁.root_le1 hT₁ _⟩⟩
    map_inf1 := fun y z w hinf => by
      by_cases hw : w = P₁.root hT₁
      · subst hw; rw [hg_root]
        refine ⟨P₂.root_le1 hT₂ _, P₂.root_le1 hT₂ _, fun t hty htz => ?_⟩
        by_cases ht : t = P₂.root hT₂
        · rw [ht]; exact P₂.le1_refl _
        · exfalso
          by_cases hy : y = P₁.root hT₁
          · subst hy; rw [hg_root] at hty; exact ht (P₂.eq_root_of_le1_root hT₂ hty)
          · by_cases hz : z = P₁.root hT₁
            · subst hz; rw [hg_root] at htz; exact ht (P₂.eq_root_of_le1_root hT₂ htz)
            · -- `repIdx y hy` and `repIdx z hz` have no common `le1`-lb in `case2Pat P₁`
              have hno_lb1 : ¬ ∃ c, (P₁.case2Pat hT₁).le1 c (repIdx y hy) ∧
                  (P₁.case2Pat hT₁).le1 c (repIdx z hz) := by
                rintro ⟨c, hcy, hcz⟩
                have hcy' : P₁.le1 (subEmb (P₁.case2Set hT₁) c) y := by
                  rcases hrep_spec hy with ⟨_, heq⟩ | ⟨_, _, hle⟩
                  · rw [← heq]; exact hcy
                  · exact P₁.le1_trans hcy hle
                have hcz' : P₁.le1 (subEmb (P₁.case2Set hT₁) c) z := by
                  rcases hrep_spec hz with ⟨_, heq⟩ | ⟨_, _, hle⟩
                  · rw [← heq]; exact hcz
                  · exact P₁.le1_trans hcz hle
                have hcr := P₁.eq_root_of_le1_root hT₁ (hinf.2.2 _ hcy' hcz')
                exact P₁.root_not_mem_case2Set hT₁ (hcr ▸ subEmb_mem (P₁.case2Set hT₁) c)
              have hno_lb2 : ¬ ∃ c', (P₂.case2Pat hT₂).le1 c' (h.toFun (repIdx y hy)) ∧
                  (P₂.case2Pat hT₂).le1 c' (h.toFun (repIdx z hz)) :=
                fun hex => hno_lb1 ((h.map_lb1 (repIdx y hy) (repIdx z hz)).mpr hex)
              by_cases htA : P₂.le2 (P₂.root hT₂) t
              · have htAs : t ∈ P₂.A_strict hT₂ := (P₂.mem_A_strict hT₂).mpr ⟨ht, htA⟩
                obtain ⟨c', hc'⟩ := exists_subEmb_eq ((P₂.mem_case2Set hT₂).mpr (Or.inl htAs))
                have hcy2 : P₂.le1 t (hVal (repIdx y hy)) := by
                  by_cases hyA : y ∈ P₁.A_strict hT₁
                  · rw [← (hg_mem_A hy hyA).1]; exact hty
                  · have hyB : y ∈ P₁.B_set hT₁ :=
                      (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
                    exact (P₂.A_le1_cone_iff hT₂ ((P₂.mem_A_set hT₂).mpr htA)
                      (hg_mem_B hy hyB).1 (hg_mem_B hy hyB).2.1).mp hty
                have hcz2 : P₂.le1 t (hVal (repIdx z hz)) := by
                  by_cases hzA : z ∈ P₁.A_strict hT₁
                  · rw [← (hg_mem_A hz hzA).1]; exact htz
                  · have hzB : z ∈ P₁.B_set hT₁ :=
                      (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
                    exact (P₂.A_le1_cone_iff hT₂ ((P₂.mem_A_set hT₂).mpr htA)
                      (hg_mem_B hz hzB).1 (hg_mem_B hz hzB).2.1).mp htz
                exact hno_lb2 ⟨c', by simpa [case2Pat, hVal, hc'] using hcy2,
                  by simpa [case2Pat, hVal, hc'] using hcz2⟩
              · have htB : t ∈ P₂.B_set hT₂ := (P₂.mem_B_set hT₂).mpr htA
                have hgyB : g y ∈ P₂.B_set hT₂ := P₂.B_set_upward hT₂ htB hty
                have hgzB : g z ∈ P₂.B_set hT₂ := P₂.B_set_upward hT₂ htB htz
                have hyB : y ∈ P₁.B_set hT₁ := by
                  by_contra hnot
                  have hyA : y ∈ P₁.A_strict hT₁ :=
                    (P₁.mem_A_strict hT₁).mpr ⟨hy, by_contra fun hn => hnot ((P₁.mem_B_set hT₁).mpr hn)⟩
                  exact (P₂.mem_B_set hT₂).mp hgyB ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy hyA).2).2
                have hzB : z ∈ P₁.B_set hT₁ := by
                  by_contra hnot
                  have hzA : z ∈ P₁.A_strict hT₁ :=
                    (P₁.mem_A_strict hT₁).mpr ⟨hz, by_contra fun hn => hnot ((P₁.mem_B_set hT₁).mpr hn)⟩
                  exact (P₂.mem_B_set hT₂).mp hgzB ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz hzA).2).2
                obtain ⟨x', hx'_min, hx't⟩ := (P₂.exists_unique_minB hT₂ htB).exists
                have h1 := (P₂.exists_unique_minB hT₂ hgyB).unique
                  ⟨hx'_min, P₂.le1_trans hx't hty⟩ ⟨(hg_mem_B hy hyB).1, (hg_mem_B hy hyB).2.1⟩
                have h2 := (P₂.exists_unique_minB hT₂ hgzB).unique
                  ⟨hx'_min, P₂.le1_trans hx't htz⟩ ⟨(hg_mem_B hz hzB).1, (hg_mem_B hz hzB).2.1⟩
                have hreq : repIdx y hy = repIdx z hz :=
                  h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective (h1.symm.trans h2))
                have hxr := P₁.eq_root_of_le1_root hT₁
                  (hinf.2.2 _ (hrep_B hy hyB).2 (by rw [hreq]; exact (hrep_B hz hzB).2))
                exact ((P₁.mem_minB hT₁).mp (hrep_B hy hyB).1).1 (hxr ▸ P₁.le2_refl _)
      · have hy : y ≠ P₁.root hT₁ := fun h1 => hw (P₁.eq_root_of_le1_root hT₁ (h1 ▸ hinf.1))
        have hz : z ≠ P₁.root hT₁ := fun h1 => hw (P₁.eq_root_of_le1_root hT₁ (h1 ▸ hinf.2.1))
        by_cases hwA : w ∈ P₁.A_strict hT₁
        · -- `w ∈ A_strict`: lift `IsInf1` to `case2Pat`
          have hwy : (P₁.case2Pat hT₁).le1 (repIdx w hw) (repIdx y hy) := by
            simp only [case2Pat, hrep_A hw hwA]
            by_cases hyA : y ∈ P₁.A_strict hT₁
            · rw [hrep_A hy hyA]; exact hinf.1
            · have hyB : y ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
              exact (P₁.A_le1_cone_iff hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hwA).2)
                (hrep_B hy hyB).1 (hrep_B hy hyB).2).mp hinf.1
          have hwz : (P₁.case2Pat hT₁).le1 (repIdx w hw) (repIdx z hz) := by
            simp only [case2Pat, hrep_A hw hwA]
            by_cases hzA : z ∈ P₁.A_strict hT₁
            · rw [hrep_A hz hzA]; exact hinf.2.1
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              exact (P₁.A_le1_cone_iff hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hwA).2)
                (hrep_B hz hzB).1 (hrep_B hz hzB).2).mp hinf.2.1
          have hinf_c : (P₁.case2Pat hT₁).IsInf1 (repIdx y hy) (repIdx z hz) (repIdx w hw) := by
            refine ⟨hwy, hwz, fun c hcy hcz => ?_⟩
            have hcy' : P₁.le1 (subEmb (P₁.case2Set hT₁) c) y := by
              rcases hrep_spec hy with ⟨_, heq⟩ | ⟨_, _, hle⟩
              · rw [← heq]; exact hcy
              · exact P₁.le1_trans hcy hle
            have hcz' : P₁.le1 (subEmb (P₁.case2Set hT₁) c) z := by
              rcases hrep_spec hz with ⟨_, heq⟩ | ⟨_, _, hle⟩
              · rw [← heq]; exact hcz
              · exact P₁.le1_trans hcz hle
            simpa [case2Pat, hrep_A hw hwA] using hinf.2.2 _ hcy' hcz'
          have hinf_img := h.map_inf1 (repIdx y hy) (repIdx z hz) (repIdx w hw) hinf_c
          have hgw_eq : g w = hVal (repIdx w hw) := (hg_mem_A hw hwA).1
          have hgw_y : P₂.le1 (g w) (g y) := by
            rw [hgw_eq]
            by_cases hyA : y ∈ P₁.A_strict hT₁
            · rw [(hg_mem_A hy hyA).1]; exact hinf_img.1
            · have hyB : y ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
              exact P₂.le1_trans hinf_img.1 (hg_mem_B hy hyB).2.1
          have hgw_z : P₂.le1 (g w) (g z) := by
            rw [hgw_eq]
            by_cases hzA : z ∈ P₁.A_strict hT₁
            · rw [(hg_mem_A hz hzA).1]; exact hinf_img.2.1
            · have hzB : z ∈ P₁.B_set hT₁ :=
                (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
              exact P₂.le1_trans hinf_img.2.1 (hg_mem_B hz hzB).2.1
          refine ⟨hgw_y, hgw_z, fun t hty htz => ?_⟩
          by_cases ht : t = P₂.root hT₂
          · rw [ht]; exact P₂.root_le1 hT₂ _
          · by_cases htA : P₂.le2 (P₂.root hT₂) t
            · have htAs : t ∈ P₂.A_strict hT₂ := (P₂.mem_A_strict hT₂).mpr ⟨ht, htA⟩
              obtain ⟨c', hc'⟩ := exists_subEmb_eq ((P₂.mem_case2Set hT₂).mpr (Or.inl htAs))
              have hcy2 : (P₂.case2Pat hT₂).le1 c' (h.toFun (repIdx y hy)) := by
                change P₂.le1 (subEmb (P₂.case2Set hT₂) c') (hVal (repIdx y hy))
                rw [hc']
                by_cases hyA : y ∈ P₁.A_strict hT₁
                · rw [← (hg_mem_A hy hyA).1]; exact hty
                · have hyB : y ∈ P₁.B_set hT₁ :=
                    (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
                  exact (P₂.A_le1_cone_iff hT₂ ((P₂.mem_A_set hT₂).mpr htA)
                    (hg_mem_B hy hyB).1 (hg_mem_B hy hyB).2.1).mp hty
              have hcz2 : (P₂.case2Pat hT₂).le1 c' (h.toFun (repIdx z hz)) := by
                change P₂.le1 (subEmb (P₂.case2Set hT₂) c') (hVal (repIdx z hz))
                rw [hc']
                by_cases hzA : z ∈ P₁.A_strict hT₁
                · rw [← (hg_mem_A hz hzA).1]; exact htz
                · have hzB : z ∈ P₁.B_set hT₁ :=
                    (P₁.mem_B_set hT₁).mpr (fun hle => hzA ((P₁.mem_A_strict hT₁).mpr ⟨hz, hle⟩))
                  exact (P₂.A_le1_cone_iff hT₂ ((P₂.mem_A_set hT₂).mpr htA)
                    (hg_mem_B hz hzB).1 (hg_mem_B hz hzB).2.1).mp htz
              have hcw2 := hinf_img.2.2 c' hcy2 hcz2
              rw [hgw_eq]; simpa [case2Pat, hVal, hc'] using hcw2
            · exfalso
              have htB : t ∈ P₂.B_set hT₂ := (P₂.mem_B_set hT₂).mpr htA
              have hgyB : g y ∈ P₂.B_set hT₂ := P₂.B_set_upward hT₂ htB hty
              have hgzB : g z ∈ P₂.B_set hT₂ := P₂.B_set_upward hT₂ htB htz
              have hyB : y ∈ P₁.B_set hT₁ := by
                by_contra hnot
                have hyA : y ∈ P₁.A_strict hT₁ :=
                  (P₁.mem_A_strict hT₁).mpr ⟨hy, by_contra fun hn => hnot ((P₁.mem_B_set hT₁).mpr hn)⟩
                exact (P₂.mem_B_set hT₂).mp hgyB ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy hyA).2).2
              have hzB : z ∈ P₁.B_set hT₁ := by
                by_contra hnot
                have hzA : z ∈ P₁.A_strict hT₁ :=
                  (P₁.mem_A_strict hT₁).mpr ⟨hz, by_contra fun hn => hnot ((P₁.mem_B_set hT₁).mpr hn)⟩
                exact (P₂.mem_B_set hT₂).mp hgzB ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz hzA).2).2
              obtain ⟨x', hx'_min, hx't⟩ := (P₂.exists_unique_minB hT₂ htB).exists
              have h1 := (P₂.exists_unique_minB hT₂ hgyB).unique
                ⟨hx'_min, P₂.le1_trans hx't hty⟩ ⟨(hg_mem_B hy hyB).1, (hg_mem_B hy hyB).2.1⟩
              have h2 := (P₂.exists_unique_minB hT₂ hgzB).unique
                ⟨hx'_min, P₂.le1_trans hx't htz⟩ ⟨(hg_mem_B hz hzB).1, (hg_mem_B hz hzB).2.1⟩
              have hreq : repIdx y hy = repIdx z hz :=
                h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective (h1.symm.trans h2))
              have hxw : P₁.le1 (subEmb (P₁.case2Set hT₁) (repIdx y hy)) w :=
                hinf.2.2 _ (hrep_B hy hyB).2 (by rw [hreq]; exact (hrep_B hz hzB).2)
              exact P₁.not_B_le1_A hT₁ ((P₁.mem_A_set hT₁).mpr ((P₁.mem_A_strict hT₁).mp hwA).2)
                ((P₁.mem_B_set hT₁).mpr ((P₁.mem_minB hT₁).mp (hrep_B hy hyB).1).1) hxw
        · -- `w ∈ B_set`: `y, z, w` are all in the same `coneSet`
          have hwB : w ∈ P₁.B_set hT₁ :=
            (P₁.mem_B_set hT₁).mpr (fun hle => hwA ((P₁.mem_A_strict hT₁).mpr ⟨hw, hle⟩))
          have hyB : y ∈ P₁.B_set hT₁ := P₁.B_set_upward hT₁ hwB hinf.1
          have hzB : z ∈ P₁.B_set hT₁ := P₁.B_set_upward hT₁ hwB hinf.2.1
          have hwy : repIdx w hw = repIdx y hy :=
            hrep_eq_of_minB hy (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 hinf.1)
          have hwz : repIdx w hw = repIdx z hz :=
            hrep_eq_of_minB hz (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 hinf.2.1)
          let i := repIdx w hw
          have hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ := (hrep_B hw hwB).1
          have hiy : P₁.le1 (subEmb (P₁.case2Set hT₁) i) y := by
            dsimp [i]; rw [hwy]; exact (hrep_B hy hyB).2
          have hiz : P₁.le1 (subEmb (P₁.case2Set hT₁) i) z := by
            dsimp [i]; rw [hwz]; exact (hrep_B hz hzB).2
          obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hw hwB).2)
          obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
          obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
          rw [← hyc, ← hzc, ← hwc] at hinf ⊢
          rw [hg_cone_eq hi yc, hg_cone_eq hi zc, hg_cone_eq hi wc]
          have hinf_cone : (P₁.conePat (subEmb (P₁.case2Set hT₁) i)).IsInf1 yc zc wc :=
            ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
          have hinf_img := (f i hi).map_inf1 yc zc wc hinf_cone
          refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
          have hy_cone : P₂.le1 (hVal i) (gCone i hi yc) :=
            (P₂.mem_coneSet).mp (subEmb_mem _ _)
          have hw_cone : P₂.le1 (hVal i) (gCone i hi wc) :=
            (P₂.mem_coneSet).mp (subEmb_mem _ _)
          rcases P₂.le1_comparable hy_cone hu'y with h1 | h2
          · obtain ⟨ui, rfl⟩ := exists_subEmb_eq ((P₂.mem_coneSet).mpr h1)
            exact hinf_img.2.2 ui hu'y hu'z
          · exact P₂.le1_trans h2 hw_cone
    map_lb2 := fun y z => by
      by_cases hyA : y ∈ P₁.A_set hT₁
      · by_cases hzA : z ∈ P₁.A_set hT₁
        · have hgyA : P₂.le2 (P₂.root hT₂) (g y) := by
            by_cases hy : y = P₁.root hT₁
            · rw [hy, hg_root]; exact P₂.le2_refl _
            · exact ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy
                ((P₁.mem_A_strict hT₁).mpr ⟨hy, (P₁.mem_A_set hT₁).mp hyA⟩)).2).2
          have hgzA : P₂.le2 (P₂.root hT₂) (g z) := by
            by_cases hz : z = P₁.root hT₁
            · rw [hz, hg_root]; exact P₂.le2_refl _
            · exact ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz
                ((P₁.mem_A_strict hT₁).mpr ⟨hz, (P₁.mem_A_set hT₁).mp hzA⟩)).2).2
          exact ⟨fun _ => ⟨P₂.root hT₂, hgyA, hgzA⟩,
            fun _ => ⟨P₁.root hT₁, (P₁.mem_A_set hT₁).mp hyA, (P₁.mem_A_set hT₁).mp hzA⟩⟩
        · have hzB : z ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr (fun h1 => hzA ((P₁.mem_A_set hT₁).mpr h1))
          have hz : z ≠ P₁.root hT₁ := fun h1 => hzA (h1 ▸ P₁.root_mem_A_set hT₁)
          have hgyA : g y ∈ P₂.A_set hT₂ := by
            by_cases hy : y = P₁.root hT₁
            · rw [hy, hg_root]; exact P₂.root_mem_A_set hT₂
            · exact (P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy
                ((P₁.mem_A_strict hT₁).mpr ⟨hy, (P₁.mem_A_set hT₁).mp hyA⟩)).2).2
          constructor
          · rintro ⟨w, hwy, hwz⟩
            have hwA := P₁.A_set_downward hT₁ hyA (P₁.le2_sub_le1 hwy)
            exact absurd hwz (P₁.not_A_le2_B hT₁ hwA hzB)
          · rintro ⟨w', hwy, hwz⟩
            have hw'A := P₂.A_set_downward hT₂ hgyA (P₂.le2_sub_le1 hwy)
            exact absurd hwz (P₂.not_A_le2_B hT₂ hw'A (hg_mem_B hz hzB).2.2)
      · have hyB : y ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr (fun h1 => hyA ((P₁.mem_A_set hT₁).mpr h1))
        have hy : y ≠ P₁.root hT₁ := fun h1 => hyA (h1 ▸ P₁.root_mem_A_set hT₁)
        by_cases hzA : z ∈ P₁.A_set hT₁
        · have hgzA : g z ∈ P₂.A_set hT₂ := by
            by_cases hz : z = P₁.root hT₁
            · rw [hz, hg_root]; exact P₂.root_mem_A_set hT₂
            · exact (P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz
                ((P₁.mem_A_strict hT₁).mpr ⟨hz, (P₁.mem_A_set hT₁).mp hzA⟩)).2).2
          constructor
          · rintro ⟨w, hwy, hwz⟩
            have hwA := P₁.A_set_downward hT₁ hzA (P₁.le2_sub_le1 hwz)
            exact absurd hwy (P₁.not_A_le2_B hT₁ hwA hyB)
          · rintro ⟨w', hwy, hwz⟩
            have hw'A := P₂.A_set_downward hT₂ hgzA (P₂.le2_sub_le1 hwz)
            exact absurd hwy (P₂.not_A_le2_B hT₂ hw'A (hg_mem_B hy hyB).2.2)
        · have hzB : z ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr (fun h1 => hzA ((P₁.mem_A_set hT₁).mpr h1))
          have hz : z ≠ P₁.root hT₁ := fun h1 => hzA (h1 ▸ P₁.root_mem_A_set hT₁)
          constructor
          · rintro ⟨w, hwy, hwz⟩
            have hwB : w ∈ P₁.B_set hT₁ := (P₁.mem_B_set hT₁).mpr fun h1 =>
              (P₁.mem_B_set hT₁).mp hyB (P₁.le2_trans h1 hwy)
            have hw : w ≠ P₁.root hT₁ := fun h1 => (P₁.mem_B_set hT₁).mp hwB (h1 ▸ P₁.le2_refl _)
            have h1 : repIdx w hw = repIdx y hy :=
              hrep_eq_of_minB hy (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 (P₁.le2_sub_le1 hwy))
            have h2 : repIdx w hw = repIdx z hz :=
              hrep_eq_of_minB hz (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 (P₁.le2_sub_le1 hwz))
            exact ⟨g w, (hg_same_B hw hy hwB hyB h1).2.1.mp hwy,
              (hg_same_B hw hz hwB hzB h2).2.1.mp hwz⟩
          · rintro ⟨w', hwy, hwz⟩
            have hw'B : w' ∈ P₂.B_set hT₂ := (P₂.mem_B_set hT₂).mpr fun h1 =>
              (P₂.mem_B_set hT₂).mp (hg_mem_B hy hyB).2.2 (P₂.le2_trans h1 hwy)
            obtain ⟨x', hx'_min, hx'w⟩ := (P₂.exists_unique_minB hT₂ hw'B).exists
            have h1 := (P₂.exists_unique_minB hT₂ (hg_mem_B hy hyB).2.2).unique
              ⟨hx'_min, P₂.le1_trans hx'w (P₂.le2_sub_le1 hwy)⟩
              ⟨(hg_mem_B hy hyB).1, (hg_mem_B hy hyB).2.1⟩
            have h2 := (P₂.exists_unique_minB hT₂ (hg_mem_B hz hzB).2.2).unique
              ⟨hx'_min, P₂.le1_trans hx'w (P₂.le2_sub_le1 hwz)⟩
              ⟨(hg_mem_B hz hzB).1, (hg_mem_B hz hzB).2.1⟩
            have hreq : repIdx y hy = repIdx z hz :=
              h.strictMono.injective ((subEmb (P₂.case2Set hT₂)).injective (h1.symm.trans h2))
            let i := repIdx y hy
            have hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ := (hrep_B hy hyB).1
            have hiz : P₁.le1 (subEmb (P₁.case2Set hT₁) i) z := by
              dsimp [i]; rw [hreq]; exact (hrep_B hz hzB).2
            obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hy hyB).2)
            obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
            rw [← hyc, hg_cone_eq hi yc] at hwy
            rw [← hzc, hg_cone_eq hi zc] at hwz
            have hw'_mem : w' ∈ P₂.coneSet (hVal i) := by
              rw [P₂.mem_coneSet, ← h1]; exact hx'w
            obtain ⟨wi, rfl⟩ := exists_subEmb_eq hw'_mem
            obtain ⟨u, huy, huz⟩ := ((f i hi).map_lb2 yc zc).mpr ⟨wi, hwy, hwz⟩
            exact ⟨subEmb (P₁.coneSet (subEmb (P₁.case2Set hT₁) i)) u,
              by rw [← hyc]; exact huy, by rw [← hzc]; exact huz⟩
    map_inf2 := fun y z w hinf => by
      by_cases hw : w = P₁.root hT₁
      · subst hw; rw [hg_root]
        have hgyA : P₂.le2 (P₂.root hT₂) (g y) := by
          by_cases hy : y = P₁.root hT₁
          · rw [hy, hg_root]; exact P₂.le2_refl _
          · exact ((P₂.mem_A_strict hT₂).mp (hg_mem_A hy ((P₁.mem_A_strict hT₁).mpr ⟨hy, hinf.1⟩)).2).2
        have hgzA : P₂.le2 (P₂.root hT₂) (g z) := by
          by_cases hz : z = P₁.root hT₁
          · rw [hz, hg_root]; exact P₂.le2_refl _
          · exact ((P₂.mem_A_strict hT₂).mp (hg_mem_A hz ((P₁.mem_A_strict hT₁).mpr ⟨hz, hinf.2.1⟩)).2).2
        refine ⟨hgyA, hgzA, fun t hty htz => ?_⟩
        by_cases ht : t = P₂.root hT₂
        · rw [ht]; exact P₂.le2_refl _
        · exfalso
          by_cases hy : y = P₁.root hT₁
          · subst hy; rw [hg_root] at hty; exact ht (P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 hty))
          · by_cases hz : z = P₁.root hT₁
            · subst hz; rw [hg_root] at htz; exact ht (P₂.eq_root_of_le1_root hT₂ (P₂.le2_sub_le1 htz))
            · have hyAs : y ∈ P₁.A_strict hT₁ := (P₁.mem_A_strict hT₁).mpr ⟨hy, hinf.1⟩
              have hzAs : z ∈ P₁.A_strict hT₁ := (P₁.mem_A_strict hT₁).mpr ⟨hz, hinf.2.1⟩
              have htA : t ∈ P₂.A_set hT₂ :=
                P₂.A_set_downward hT₂ ((P₂.mem_A_set hT₂).mpr hgyA) (P₂.le2_sub_le1 hty)
              have htAs : t ∈ P₂.A_strict hT₂ :=
                (P₂.mem_A_strict hT₂).mpr ⟨ht, (P₂.mem_A_set hT₂).mp htA⟩
              obtain ⟨c', hc'⟩ := exists_subEmb_eq ((P₂.mem_case2Set hT₂).mpr (Or.inl htAs))
              have hlb2 : ∃ c', (P₂.case2Pat hT₂).le2 c' (h.toFun (repIdx y hy)) ∧
                  (P₂.case2Pat hT₂).le2 c' (h.toFun (repIdx z hz)) :=
                ⟨c', by simpa [case2Pat, hVal, hc', (hg_mem_A hy hyAs).1] using hty,
                  by simpa [case2Pat, hVal, hc', (hg_mem_A hz hzAs).1] using htz⟩
              obtain ⟨c, hcy, hcz⟩ := (h.map_lb2 (repIdx y hy) (repIdx z hz)).mpr hlb2
              have hcy' : P₁.le2 (subEmb (P₁.case2Set hT₁) c) y := by
                simpa [case2Pat, hrep_A hy hyAs] using hcy
              have hcz' : P₁.le2 (subEmb (P₁.case2Set hT₁) c) z := by
                simpa [case2Pat, hrep_A hz hzAs] using hcz
              have hcr := P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 (hinf.2.2 _ hcy' hcz'))
              exact P₁.root_not_mem_case2Set hT₁ (hcr ▸ subEmb_mem (P₁.case2Set hT₁) c)
      · have hy : y ≠ P₁.root hT₁ := fun h1 =>
          hw (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 (h1 ▸ hinf.1)))
        have hz : z ≠ P₁.root hT₁ := fun h1 =>
          hw (P₁.eq_root_of_le1_root hT₁ (P₁.le2_sub_le1 (h1 ▸ hinf.2.1)))
        by_cases hwA : w ∈ P₁.A_strict hT₁
        · have hyAs : y ∈ P₁.A_strict hT₁ :=
            (P₁.mem_A_strict hT₁).mpr ⟨hy, P₁.le2_trans ((P₁.mem_A_strict hT₁).mp hwA).2 hinf.1⟩
          have hzAs : z ∈ P₁.A_strict hT₁ :=
            (P₁.mem_A_strict hT₁).mpr ⟨hz, P₁.le2_trans ((P₁.mem_A_strict hT₁).mp hwA).2 hinf.2.1⟩
          have hinf_c : (P₁.case2Pat hT₁).IsInf2 (repIdx y hy) (repIdx z hz) (repIdx w hw) := by
            refine ⟨by simpa [case2Pat, hrep_A hw hwA, hrep_A hy hyAs] using hinf.1,
              by simpa [case2Pat, hrep_A hw hwA, hrep_A hz hzAs] using hinf.2.1,
              fun c hcy hcz => ?_⟩
            have hcy' : P₁.le2 (subEmb (P₁.case2Set hT₁) c) y := by
              simpa [case2Pat, hrep_A hy hyAs] using hcy
            have hcz' : P₁.le2 (subEmb (P₁.case2Set hT₁) c) z := by
              simpa [case2Pat, hrep_A hz hzAs] using hcz
            simpa [case2Pat, hrep_A hw hwA] using hinf.2.2 _ hcy' hcz'
          have hinf_img := h.map_inf2 (repIdx y hy) (repIdx z hz) (repIdx w hw) hinf_c
          rw [(hg_mem_A hy hyAs).1, (hg_mem_A hz hzAs).1, (hg_mem_A hw hwA).1]
          refine ⟨hinf_img.1, hinf_img.2.1, fun t hty htz => ?_⟩
          by_cases ht : t = P₂.root hT₂
          · rw [ht]
            exact ((P₂.mem_A_strict hT₂).mp ((hg_mem_A hw hwA).1 ▸ (hg_mem_A hw hwA).2)).2
          · have htA : t ∈ P₂.A_set hT₂ :=
              P₂.A_set_downward hT₂
                ((P₂.mem_A_set hT₂).mpr ((P₂.mem_A_strict hT₂).mp ((hg_mem_A hy hyAs).1 ▸ (hg_mem_A hy hyAs).2)).2)
                (P₂.le2_sub_le1 hty)
            have htAs : t ∈ P₂.A_strict hT₂ :=
              (P₂.mem_A_strict hT₂).mpr ⟨ht, (P₂.mem_A_set hT₂).mp htA⟩
            obtain ⟨c', hc'⟩ := exists_subEmb_eq ((P₂.mem_case2Set hT₂).mpr (Or.inl htAs))
            have hcw2 := hinf_img.2.2 c'
              (by simpa [case2Pat, hVal, hc'] using hty)
              (by simpa [case2Pat, hVal, hc'] using htz)
            simpa [case2Pat, hVal, hc'] using hcw2
        · -- `w ∈ B_set`: `y, z, w` are all in the same `coneSet`
          have hwB : w ∈ P₁.B_set hT₁ :=
            (P₁.mem_B_set hT₁).mpr (fun hle => hwA ((P₁.mem_A_strict hT₁).mpr ⟨hw, hle⟩))
          have hyB : y ∈ P₁.B_set hT₁ := P₁.B_set_upward hT₁ hwB (P₁.le2_sub_le1 hinf.1)
          have hzB : z ∈ P₁.B_set hT₁ := P₁.B_set_upward hT₁ hwB (P₁.le2_sub_le1 hinf.2.1)
          have hwy : repIdx w hw = repIdx y hy :=
            hrep_eq_of_minB hy (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 (P₁.le2_sub_le1 hinf.1))
          have hwz : repIdx w hw = repIdx z hz :=
            hrep_eq_of_minB hz (hrep_B hw hwB).1 (P₁.le1_trans (hrep_B hw hwB).2 (P₁.le2_sub_le1 hinf.2.1))
          let i := repIdx w hw
          have hi : subEmb (P₁.case2Set hT₁) i ∈ P₁.minB hT₁ := (hrep_B hw hwB).1
          have hiy : P₁.le1 (subEmb (P₁.case2Set hT₁) i) y := by
            dsimp [i]; rw [hwy]; exact (hrep_B hy hyB).2
          have hiz : P₁.le1 (subEmb (P₁.case2Set hT₁) i) z := by
            dsimp [i]; rw [hwz]; exact (hrep_B hz hzB).2
          obtain ⟨wc, hwc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hw hwB).2)
          obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiy)
          obtain ⟨zc, hzc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr hiz)
          rw [← hyc, ← hzc, ← hwc] at hinf ⊢
          rw [hg_cone_eq hi yc, hg_cone_eq hi zc, hg_cone_eq hi wc]
          have hinf_cone : (P₁.conePat (subEmb (P₁.case2Set hT₁) i)).IsInf2 yc zc wc :=
            ⟨hinf.1, hinf.2.1, fun u huy huz => hinf.2.2 _ huy huz⟩
          have hinf_img := (f i hi).map_inf2 yc zc wc hinf_cone
          refine ⟨hinf_img.1, hinf_img.2.1, fun u' hu'y hu'z => ?_⟩
          have hu'B : u' ∈ P₂.B_set hT₂ := (P₂.mem_B_set hT₂).mpr fun h1 => by
            have hyB2 : gCone i hi yc ∈ P₂.B_set hT₂ :=
              P₂.B_set_upward hT₂
                ((P₂.mem_B_set hT₂).mpr ((P₂.mem_minB hT₂).mp (h_minB hi).1).1)
                ((P₂.mem_coneSet).mp (subEmb_mem _ _))
            exact (P₂.mem_B_set hT₂).mp hyB2 (P₂.le2_trans h1 hu'y)
          have hu'_mem : u' ∈ P₂.coneSet (hVal i) := by
            rw [P₂.mem_coneSet]
            have hy_cone : P₂.le1 (hVal i) (gCone i hi yc) :=
              (P₂.mem_coneSet).mp (subEmb_mem _ _)
            rcases P₂.le1_comparable hy_cone (P₂.le2_sub_le1 hu'y) with h1 | h2
            · exact h1
            · rw [((P₂.mem_minB hT₂).mp (h_minB hi).1).2 u' ((P₂.mem_B_set hT₂).mp hu'B) h2]
              exact P₂.le1_refl _
          obtain ⟨ui, rfl⟩ := exists_subEmb_eq hu'_mem
          exact hinf_img.2.2 ui hu'y hu'z
    map_lab := fun y => by
      by_cases hy : y = P₁.root hT₁
      · subst hy; rw [hg_root]; exact hr
      · by_cases hyA : y ∈ P₁.A_strict hT₁
        · rw [(hg_mem_A hy hyA).1]
          have hri : subEmb (P₁.case2Set hT₁) (repIdx y hy) ∈ P₁.A_strict hT₁ := by
            rw [hrep_A hy hyA]; exact hyA
          have := (h_A_strict hri).2
          rwa [hrep_A hy hyA] at this
        · have hyB : y ∈ P₁.B_set hT₁ :=
            (P₁.mem_B_set hT₁).mpr (fun hle => hyA ((P₁.mem_A_strict hT₁).mpr ⟨hy, hle⟩))
          obtain ⟨yc, hyc⟩ := exists_subEmb_eq ((P₁.mem_coneSet).mpr (hrep_B hy hyB).2)
          rw [← hyc, hg_cone_eq (hrep_B hy hyB).1 yc]
          exact (f (repIdx y hy) (hrep_B hy hyB).1).map_lab yc }⟩

/-- Relabel a pattern by a function `φ : Q₁ → Q₂` without changing its underlying order structure. -/
def mapLab {Q₁ : Type u} {Q₂ : Type v} (φ : Q₁ → Q₂) (P : LPat2 Q₁) : LPat2 Q₂ where
  size := P.size
  le1 := P.le1
  le2 := P.le2
  lab := fun x => φ (P.lab x)
  le1_refl := P.le1_refl
  le1_le := P.le1_le
  le1_trans := P.le1_trans
  le1_respects := P.le1_respects
  le2_refl := P.le2_refl
  le2_sub_le1 := P.le2_sub_le1
  le2_trans := P.le2_trans
  le2_respects := P.le2_respects

theorem qEmb_mapLab {Q₁ : Type u} {Q₂ : Type v} {R₁ : Q₁ → Q₁ → Prop} {R₂ : Q₂ → Q₂ → Prop}
    (φ : Q₁ → Q₂) (hφ : ∀ a b, R₁ a b → R₂ (φ a) (φ b))
    {P₁ P₂ : LPat2 Q₁} (h : QEmb R₁ P₁ P₂) : QEmb R₂ (P₁.mapLab φ) (P₂.mapLab φ) := by
  obtain ⟨e⟩ := h
  exact ⟨{
    toFun := e.toFun
    strictMono := e.strictMono
    map_le1 := e.map_le1
    map_le2 := e.map_le2
    map_lb1 := e.map_lb1
    map_inf1 := e.map_inf1
    map_lb2 := e.map_lb2
    map_inf2 := e.map_inf2
    map_lab := fun x => hφ _ _ (e.map_lab x)
  }⟩

/-- **Carlson (2016), Theorem 3.3 / Lemma 3.4**:
For every `n : ℕ` and every reflexive, transitive WQO `(Q, R)`, the collection of
`Q`-labelled pure patterns of resemblance of order 2 of `<₂`-height `≤ n` is WQO
under inf-preserving `Q`-embeddings `QEmb R`. -/
theorem lpat2_boundedHeight_wqo (n : ℕ) :
    ∀ {Q : Type u} {R : Q → Q → Prop}, IsWQO R →
      IsWQO (fun P₁ P₂ : { P : LPat2 Q // P.HeightLe n } => QEmb R P₁.1 P₂.1) := by
  induction n with
  | zero =>
    intro Q R hQ
    -- First prove WQO for height-0 `Q`-trees (in fact, height-0 trees have `A_set = {r}`)
    have hTrees : IsWQO (fun P₁ P₂ : { P : LPat2 Q // P.IsTree ∧ P.HeightLe 0 } => QEmb R P₁.1 P₂.1) := by
      refine { refl := fun P => QEmb.refl hQ.refl P.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
      intro seq0
      by_contra hnotgood
      -- Minimal bad sequence construction on `QTree0`
      let QTree := { P : LPat2 Q // P.IsTree ∧ P.HeightLe 0 }
      let Bad (s : ℕ → QTree) : Prop := ∀ i j, i < j → ¬ QEmb R (s i).1 (s j).1
      have hbad0 : ∃ s : ℕ → QTree, Bad s := ⟨seq0, fun i j hij h => hnotgood ⟨i, j, hij, h⟩⟩
      let ExtBad {m : ℕ} (f : Fin m → QTree) : Prop :=
        ∃ s : ℕ → QTree, Bad s ∧ ∀ k : Fin m, s k = f k
      let pref : ∀ m : ℕ, { f : Fin m → QTree // ExtBad f } :=
        Nat.rec
          ⟨Fin.elim0, by obtain ⟨s, hs⟩ := hbad0; exact ⟨s, hs, fun k => Fin.elim0 k⟩⟩
          (fun m ih => by
            classical
            have hex : ∃ sz : ℕ, ∃ P : QTree, P.1.size = sz ∧ ExtBad (Fin.snoc ih.1 P) := by
              obtain ⟨s, hs_bad, hs_eq⟩ := ih.2
              refine ⟨(s m).1.size, s m, rfl, s, hs_bad, fun k => ?_⟩
              refine Fin.lastCases ?_ (fun j => ?_) k
              · simp [Fin.snoc]
              · simp [Fin.snoc, hs_eq j]
            let sz₀ := Nat.find hex
            have hspec := Nat.find_spec hex
            let P₀ := Classical.choose hspec
            have hP₀ := Classical.choose_spec hspec
            exact ⟨Fin.snoc ih.1 P₀, hP₀.2⟩)
      let M : ℕ → QTree := fun m => (pref (m + 1)).1 (Fin.last m)
      have hpref_agree : ∀ (m : ℕ) (k : Fin m), (pref m).1 k = M k := by
        intro m
        induction m with
        | zero => intro k; exact Fin.elim0 k
        | succ m ih =>
          intro k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · rfl
          · have hstep : (pref (m + 1)).1 j.castSucc = (pref m).1 j := by
              dsimp only [pref]
              exact Fin.snoc_castSucc _ _ j
            rw [hstep, ih j]
            rfl
      have hM_bad : Bad M := by
        intro i j hij
        obtain ⟨s, hs_bad, hs_eq⟩ := (pref (j + 1)).2
        have hi : s i = M i := by
          have := hs_eq ⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩
          rwa [hpref_agree (j + 1) ⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩] at this
        have hj : s j = M j := by
          have := hs_eq ⟨j, Nat.lt_succ_self j⟩
          rwa [hpref_agree (j + 1) ⟨j, Nat.lt_succ_self j⟩] at this
        rw [← hi, ← hj]
        exact hs_bad i j hij
      have hM_min : ∀ (m : ℕ) (P : QTree), P.1.size < (M m).1.size →
          ¬ ExtBad (Fin.snoc (fun k : Fin m => M k) P) := by
        intro m P hlt hext
        classical
        have hsnoc : Fin.snoc (pref m).1 P = Fin.snoc (α := fun _ => QTree) (fun k : Fin m => M k) P := by
          congr 1; funext j; exact hpref_agree m j
        rw [← hsnoc] at hext
        have hex : ∃ sz : ℕ, ∃ Q' : QTree, Q'.1.size = sz ∧ ExtBad (Fin.snoc (pref m).1 Q') :=
          ⟨P.1.size, P, rfl, hext⟩
        have hsz : (M m).1.size = Nat.find hex := by
          dsimp only [M, pref]
          simp only [Fin.snoc_last]
          exact (Classical.choose_spec (Nat.find_spec hex)).1
        rw [hsz] at hlt
        exact Nat.find_min hex hlt ⟨P, rfl, hext⟩
      -- Claim 2: `T` (the collection of `minB` cones of `M`) is WQO
      let T : Type u := { t : LPat2 Q // ∃ m : ℕ, ∃ x ∈ (M m).1.minB (M m).2.1, t = (M m).1.conePat x }
      have hT_wqo : IsWQO (fun t₁ t₂ : T => QEmb R t₁.1 t₂.1) := by
        refine { refl := fun t => QEmb.refl hQ.refl t.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
        intro tseq
        by_contra hTnot
        have hex_m : ∃ m : ℕ, ∃ seq : ℕ → T, (∀ i j, i < j → ¬ QEmb R (seq i).1 (seq j).1) ∧
            ∃ x ∈ (M m).1.minB (M m).2.1, (seq 0).1 = (M m).1.conePat x := by
          obtain ⟨m, x, hx, hEq⟩ := (tseq 0).2
          exact ⟨m, tseq, fun i j hij h => hTnot ⟨i, j, hij, h⟩, x, hx, hEq⟩
        classical
        let m₀ := Nat.find hex_m
        obtain ⟨seq, hseq_bad, x₀, hx₀, hseq0⟩ := Nat.find_spec hex_m
        let P₀ : QTree := ⟨(seq 0).1, by rw [hseq0]; exact conePat_isTree _ _,
          by rw [hseq0]; exact conePat_heightLe _ _ (M m₀).2.2⟩
        let s' : ℕ → QTree := fun k =>
          if hk : k < m₀ then M k
          else
            let t := seq (k - m₀)
            have ht_tree : t.1.IsTree := by
              obtain ⟨m, x, _, hEq⟩ := t.2; rw [hEq]; exact conePat_isTree _ _
            have ht_ht : t.1.HeightLe 0 := by
              obtain ⟨m, x, _, hEq⟩ := t.2; rw [hEq]; exact conePat_heightLe _ _ (M m).2.2
            ⟨t.1, ht_tree, ht_ht⟩
        have hs'_bad : Bad s' := by
          intro i j hij
          by_cases hi : i < m₀
          · by_cases hj : j < m₀
            · simp only [s', dif_pos hi, dif_pos hj]
              exact hM_bad i j hij
            · simp only [s', dif_pos hi, dif_neg hj]
              intro hemb
              obtain ⟨m_j, x_j, hx_j, hEq_j⟩ := (seq (j - m₀)).2
              have hm₀_le : m₀ ≤ m_j := by
                by_contra hlt
                push Not at hlt
                exact Nat.find_min hex_m hlt ⟨fun k => seq (j - m₀ + k),
                  fun a b hab => hseq_bad _ _ (by omega), x_j, hx_j, by simpa using hEq_j⟩
              have hcone_emb : QEmb R (seq (j - m₀)).1 (M m_j).1 := by
                rw [hEq_j]; exact (M m_j).1.minB_conePat_qEmb hQ.refl (M m_j).2.1 hx_j
              exact hM_bad i m_j (lt_of_lt_of_le hi hm₀_le) (QEmb.trans (R := R) hQ.trans hemb hcone_emb)
          · have hj : ¬ j < m₀ := by omega
            simp only [s', dif_neg hi, dif_neg hj]
            exact hseq_bad (i - m₀) (j - m₀) (by omega)
        have hs'_ext : ExtBad (Fin.snoc (fun k : Fin m₀ => M k) P₀) := by
          refine ⟨s', hs'_bad, fun k => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Fin.snoc_last, Fin.val_last, s', dif_neg (lt_irrefl m₀), Nat.sub_self]
            rfl
          · simp only [Fin.snoc_castSucc, Fin.val_castSucc, s', dif_pos j.isLt]
        have hP₀_lt : P₀.1.size < (M m₀).1.size := by
          change (seq 0).1.size < (M m₀).1.size
          rw [hseq0]
          exact (M m₀).1.minB_conePat_size_lt (M m₀).2.1 hx₀
        exact hM_min m₀ P₀ hP₀_lt hs'_ext
      -- For height 0, every `M m` has `A_set = {r}` (Case 1 applies to every `m`)
      have hA_one : ∀ m, ((M m).1.A_set (M m).2.1).card = 1 := by
        intro m
        rw [Finset.card_eq_one]
        refine ⟨(M m).1.root (M m).2.1, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(M m).1.root_mem_A_set (M m).2.1, fun y hy => ?_⟩⟩
        by_contra hne
        have hlt : (M m).1.root (M m).2.1 < y := (M m).1.root_lt_of_ne (M m).2.1 hne
        have hle2 : (M m).1.le2 ((M m).1.root (M m).2.1) y := ((M m).1.mem_A_set _).mp hy
        have hpos : 0 < (M m).1.depth2Pat y := by
          classical
          simp only [depth2Pat, Finset.card_pos]
          exact ⟨(M m).1.root (M m).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hle2⟩⟩
        have hle0 := (M m).2.2 y
        omega
      let f : ℕ → Q × List T := fun m =>
        ((M m).1.lab ((M m).1.root (M m).2.1),
         (List.finRange ((M m).1.minB (M m).2.1).card).map (fun i =>
           ⟨(M m).1.conePat (subEmb ((M m).1.minB (M m).2.1) i),
            ⟨m, subEmb ((M m).1.minB (M m).2.1) i, subEmb_mem _ i, rfl⟩⟩))
      obtain ⟨i, j, hij, hlab, hlist⟩ := (isWQO_prod hQ (isWQO_list hT_wqo)).pwo f
      have hlist' : List.SublistForall₂ (QEmb R)
          ((M i).1.minBCones (M i).2.1) ((M j).1.minBCones (M j).2.1) := by
        have hsub := hlist
        have hmap : ∀ {l₁ l₂ : List T}, List.SublistForall₂ (fun a b : T => QEmb R a.1 b.1) l₁ l₂ →
            List.SublistForall₂ (QEmb R) (l₁.map Subtype.val) (l₂.map Subtype.val) := by
          intro l₁ l₂ hl
          induction hl with
          | nil => exact .nil
          | cons hab _ ih => exact .cons hab ih
          | cons_right _ ih => exact .cons_right ih
        have hm := hmap hsub
        have hfeq : ∀ k, (f k).2.map Subtype.val = (M k).1.minBCones (M k).2.1 := fun k => by
          simp [f, minBCones, List.map_map, Function.comp]
        rwa [hfeq i, hfeq j] at hm
      exact hM_bad i j hij (qEmb_of_case1 (M i).2.1 (M j).2.1 (hA_one i) (hA_one j) hlab hlist')
    -- Lift from height-0 `Q`-trees to all height-0 `LPat2 Q` via `treeDecomp` + Higman
    refine { refl := fun P => QEmb.refl hQ.refl P.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
    intro seq
    let toList (P : { P : LPat2 Q // P.HeightLe 0 }) :
        List { t : LPat2 Q // t.IsTree ∧ t.HeightLe 0 } :=
      (List.finRange P.1.roots1.card).map (fun i =>
        ⟨P.1.conePat (subEmb P.1.roots1 i), conePat_isTree _ _, conePat_heightLe _ _ P.2⟩)
    obtain ⟨i, j, hij, hsub⟩ := (isWQO_list hTrees).pwo (fun m => toList (seq m))
    have hmap : ∀ {l₁ l₂ : List { t : LPat2 Q // t.IsTree ∧ t.HeightLe 0 }},
        List.SublistForall₂ (fun a b => QEmb R a.1 b.1) l₁ l₂ →
        List.SublistForall₂ (QEmb R) (l₁.map Subtype.val) (l₂.map Subtype.val) := by
      intro l₁ l₂ hl
      induction hl with
      | nil => exact .nil
      | cons hab _ ih => exact .cons hab ih
      | cons_right _ ih => exact .cons_right ih
    have hm := hmap hsub
    have htd : List.SublistForall₂ (QEmb R) (seq i).1.treeDecomp (seq j).1.treeDecomp := by
      simpa [toList, treeDecomp, List.map_map, Function.comp] using hm
    exact ⟨i, j, hij, qEmb_of_treeDecomp htd⟩
  | succ n ih =>
    intro Q R hQ
    -- First prove WQO for height-(n+1) `Q`-trees
    have hTrees : IsWQO (fun P₁ P₂ : { P : LPat2 Q // P.IsTree ∧ P.HeightLe (n + 1) } => QEmb R P₁.1 P₂.1) := by
      refine { refl := fun P => QEmb.refl hQ.refl P.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
      intro seq0
      by_contra hnotgood
      let QTree := { P : LPat2 Q // P.IsTree ∧ P.HeightLe (n + 1) }
      let Bad (s : ℕ → QTree) : Prop := ∀ i j, i < j → ¬ QEmb R (s i).1 (s j).1
      have hbad0 : ∃ s : ℕ → QTree, Bad s := ⟨seq0, fun i j hij h => hnotgood ⟨i, j, hij, h⟩⟩
      let ExtBad {m : ℕ} (f : Fin m → QTree) : Prop :=
        ∃ s : ℕ → QTree, Bad s ∧ ∀ k : Fin m, s k = f k
      let pref : ∀ m : ℕ, { f : Fin m → QTree // ExtBad f } :=
        Nat.rec
          ⟨Fin.elim0, by obtain ⟨s, hs⟩ := hbad0; exact ⟨s, hs, fun k => Fin.elim0 k⟩⟩
          (fun m ihp => by
            classical
            have hex : ∃ sz : ℕ, ∃ P : QTree, P.1.size = sz ∧ ExtBad (Fin.snoc ihp.1 P) := by
              obtain ⟨s, hs_bad, hs_eq⟩ := ihp.2
              refine ⟨(s m).1.size, s m, rfl, s, hs_bad, fun k => ?_⟩
              refine Fin.lastCases ?_ (fun j => ?_) k
              · simp [Fin.snoc]
              · simp [Fin.snoc, hs_eq j]
            let sz₀ := Nat.find hex
            have hspec := Nat.find_spec hex
            let P₀ := Classical.choose hspec
            have hP₀ := Classical.choose_spec hspec
            exact ⟨Fin.snoc ihp.1 P₀, hP₀.2⟩)
      let M : ℕ → QTree := fun m => (pref (m + 1)).1 (Fin.last m)
      have hpref_agree : ∀ (m : ℕ) (k : Fin m), (pref m).1 k = M k := by
        intro m
        induction m with
        | zero => intro k; exact Fin.elim0 k
        | succ m ihm =>
          intro k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · rfl
          · have hstep : (pref (m + 1)).1 j.castSucc = (pref m).1 j := by
              dsimp only [pref]
              exact Fin.snoc_castSucc _ _ j
            rw [hstep, ihm j]
            rfl
      have hM_bad : Bad M := by
        intro i j hij
        obtain ⟨s, hs_bad, hs_eq⟩ := (pref (j + 1)).2
        have hi : s i = M i := by
          have := hs_eq ⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩
          rwa [hpref_agree (j + 1) ⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩] at this
        have hj : s j = M j := by
          have := hs_eq ⟨j, Nat.lt_succ_self j⟩
          rwa [hpref_agree (j + 1) ⟨j, Nat.lt_succ_self j⟩] at this
        rw [← hi, ← hj]
        exact hs_bad i j hij
      have hM_min : ∀ (m : ℕ) (P : QTree), P.1.size < (M m).1.size →
          ¬ ExtBad (Fin.snoc (fun k : Fin m => M k) P) := by
        intro m P hlt hext
        classical
        have hsnoc : Fin.snoc (pref m).1 P = Fin.snoc (α := fun _ => QTree) (fun k : Fin m => M k) P := by
          congr 1; funext j; exact hpref_agree m j
        rw [← hsnoc] at hext
        have hex : ∃ sz : ℕ, ∃ Q' : QTree, Q'.1.size = sz ∧ ExtBad (Fin.snoc (pref m).1 Q') :=
          ⟨P.1.size, P, rfl, hext⟩
        have hsz : (M m).1.size = Nat.find hex := by
          dsimp only [M, pref]
          simp only [Fin.snoc_last]
          exact (Classical.choose_spec (Nat.find_spec hex)).1
        rw [hsz] at hlt
        exact Nat.find_min hex hlt ⟨P, rfl, hext⟩
      -- Claim 2: `T` is WQO
      let T : Type u := { t : LPat2 Q // ∃ m : ℕ, ∃ x ∈ (M m).1.minB (M m).2.1, t = (M m).1.conePat x }
      have hT_wqo : IsWQO (fun t₁ t₂ : T => QEmb R t₁.1 t₂.1) := by
        refine { refl := fun t => QEmb.refl hQ.refl t.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
        intro tseq
        by_contra hTnot
        have hex_m : ∃ m : ℕ, ∃ seq : ℕ → T, (∀ i j, i < j → ¬ QEmb R (seq i).1 (seq j).1) ∧
            ∃ x ∈ (M m).1.minB (M m).2.1, (seq 0).1 = (M m).1.conePat x := by
          obtain ⟨m, x, hx, hEq⟩ := (tseq 0).2
          exact ⟨m, tseq, fun i j hij h => hTnot ⟨i, j, hij, h⟩, x, hx, hEq⟩
        classical
        let m₀ := Nat.find hex_m
        obtain ⟨seq, hseq_bad, x₀, hx₀, hseq0⟩ := Nat.find_spec hex_m
        let P₀ : QTree := ⟨(seq 0).1, by rw [hseq0]; exact conePat_isTree _ _,
          by rw [hseq0]; exact conePat_heightLe _ _ (M m₀).2.2⟩
        let s' : ℕ → QTree := fun k =>
          if hk : k < m₀ then M k
          else
            let t := seq (k - m₀)
            have ht_tree : t.1.IsTree := by
              obtain ⟨m, x, _, hEq⟩ := t.2; rw [hEq]; exact conePat_isTree _ _
            have ht_ht : t.1.HeightLe (n + 1) := by
              obtain ⟨m, x, _, hEq⟩ := t.2; rw [hEq]; exact conePat_heightLe _ _ (M m).2.2
            ⟨t.1, ht_tree, ht_ht⟩
        have hs'_bad : Bad s' := by
          intro i j hij
          by_cases hi : i < m₀
          · by_cases hj : j < m₀
            · simp only [s', dif_pos hi, dif_pos hj]
              exact hM_bad i j hij
            · simp only [s', dif_pos hi, dif_neg hj]
              intro hemb
              obtain ⟨m_j, x_j, hx_j, hEq_j⟩ := (seq (j - m₀)).2
              have hm₀_le : m₀ ≤ m_j := by
                by_contra hlt
                push Not at hlt
                exact Nat.find_min hex_m hlt ⟨fun k => seq (j - m₀ + k),
                  fun a b hab => hseq_bad _ _ (by omega), x_j, hx_j, by simpa using hEq_j⟩
              have hcone_emb : QEmb R (seq (j - m₀)).1 (M m_j).1 := by
                rw [hEq_j]; exact (M m_j).1.minB_conePat_qEmb hQ.refl (M m_j).2.1 hx_j
              exact hM_bad i m_j (lt_of_lt_of_le hi hm₀_le) (QEmb.trans (R := R) hQ.trans hemb hcone_emb)
          · have hj : ¬ j < m₀ := by omega
            simp only [s', dif_neg hi, dif_neg hj]
            exact hseq_bad (i - m₀) (j - m₀) (by omega)
        have hs'_ext : ExtBad (Fin.snoc (fun k : Fin m₀ => M k) P₀) := by
          refine ⟨s', hs'_bad, fun k => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Fin.snoc_last, Fin.val_last, s', dif_neg (lt_irrefl m₀), Nat.sub_self]
            rfl
          · simp only [Fin.snoc_castSucc, Fin.val_castSucc, s', dif_pos j.isLt]
        have hP₀_lt : P₀.1.size < (M m₀).1.size := by
          change (seq 0).1.size < (M m₀).1.size
          rw [hseq0]
          exact (M m₀).1.minB_conePat_size_lt (M m₀).2.1 hx₀
        exact hM_min m₀ P₀ hP₀_lt hs'_ext
      -- Split into Case 1 (`|A_m| = 1` infinitely often) and Case 2 (`|A_m| > 1` eventually)
      by_cases hCase1 : ∀ N, ∃ m ≥ N, ((M m).1.A_set (M m).2.1).card = 1
      · -- Case 1: extract strictly increasing subsequence `idx` with `|A_{idx k}| = 1`
        let idx : ℕ → ℕ := Nat.rec (Classical.choose (hCase1 0))
          (fun _ prev => Classical.choose (hCase1 (prev + 1)))
        have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k => by
          change idx k < Classical.choose (hCase1 (idx k + 1))
          have h := (Classical.choose_spec (hCase1 (idx k + 1))).1
          omega
        have hidx_A : ∀ k, ((M (idx k)).1.A_set (M (idx k)).2.1).card = 1 := fun k => by
          cases k with
          | zero => exact (Classical.choose_spec (hCase1 0)).2
          | succ k => exact (Classical.choose_spec (hCase1 (idx k + 1))).2
        let f : ℕ → Q × List T := fun k =>
          ((M (idx k)).1.lab ((M (idx k)).1.root (M (idx k)).2.1),
           (List.finRange ((M (idx k)).1.minB (M (idx k)).2.1).card).map (fun i =>
             ⟨(M (idx k)).1.conePat (subEmb ((M (idx k)).1.minB (M (idx k)).2.1) i),
              ⟨idx k, subEmb ((M (idx k)).1.minB (M (idx k)).2.1) i, subEmb_mem _ i, rfl⟩⟩))
        obtain ⟨i, j, hij, hlab, hlist⟩ := (isWQO_prod hQ (isWQO_list hT_wqo)).pwo f
        have hlist' : List.SublistForall₂ (QEmb R)
            ((M (idx i)).1.minBCones (M (idx i)).2.1)
            ((M (idx j)).1.minBCones (M (idx j)).2.1) := by
          have hmap : ∀ {l₁ l₂ : List T}, List.SublistForall₂ (fun a b : T => QEmb R a.1 b.1) l₁ l₂ →
              List.SublistForall₂ (QEmb R) (l₁.map Subtype.val) (l₂.map Subtype.val) := by
            intro l₁ l₂ hl
            induction hl with
            | nil => exact .nil
            | cons hab _ ih => exact .cons hab ih
            | cons_right _ ih => exact .cons_right ih
          have hm := hmap hlist
          have hfeq : ∀ k, (f k).2.map Subtype.val = (M (idx k)).1.minBCones (M (idx k)).2.1 := fun k => by
            simp [f, minBCones, List.map_map, Function.comp]
          rwa [hfeq i, hfeq j] at hm
        exact hM_bad (idx i) (idx j) (hidx_mono hij)
          (qEmb_of_case1 (M (idx i)).2.1 (M (idx j)).2.1 (hidx_A i) (hidx_A j) hlab hlist')
      · -- Case 2: lift `case2Pat (M m)` to `LPat2 (Q ⊕ T)` of height `≤ n`, apply IH
        have hQT_wqo : IsWQO (SumRel R (fun t₁ t₂ : T => QEmb R t₁.1 t₂.1)) :=
          isWQO_sum hQ hT_wqo
        have hPat_wqo := ih hQT_wqo
        let case2PatT (m : ℕ) : { P : LPat2 (Q ⊕ T) // P.HeightLe n } := by
          classical
          let P := (M m).1
          let hT := (M m).2.1
          let Qm : LPat2 (Q ⊕ T) := {
            size := (P.case2Set hT).card
            le1 := (P.case2Pat hT).le1
            le2 := (P.case2Pat hT).le2
            lab := fun i =>
              let y := subEmb (P.case2Set hT) i
              if hyA : y ∈ P.A_strict hT then Sum.inl (P.lab y)
              else
                have hyB : y ∈ P.minB hT := by
                  rcases (P.mem_case2Set hT).mp (subEmb_mem (P.case2Set hT) i) with hA | hB
                  · exact absurd hA hyA
                  · exact hB
                Sum.inr ⟨P.conePat y, ⟨m, y, hyB, rfl⟩⟩
            le1_refl := (P.case2Pat hT).le1_refl
            le1_le := (P.case2Pat hT).le1_le
            le1_trans := (P.case2Pat hT).le1_trans
            le1_respects := (P.case2Pat hT).le1_respects
            le2_refl := (P.case2Pat hT).le2_refl
            le2_sub_le1 := (P.case2Pat hT).le2_sub_le1
            le2_trans := (P.case2Pat hT).le2_trans
            le2_respects := (P.case2Pat hT).le2_respects
          }
          exact ⟨Qm, P.case2Pat_heightLe hT (M m).2.2⟩
        let f : ℕ → Q × { P : LPat2 (Q ⊕ T) // P.HeightLe n } := fun m =>
          ((M m).1.lab ((M m).1.root (M m).2.1), case2PatT m)
        obtain ⟨i, j, hij, hlab, hQemb⟩ := (isWQO_prod hQ hPat_wqo).pwo f
        have hQemb' : QEmb (SumRel R (QEmb R))
            ((M i).1.case2Pat (M i).2.1) ((M j).1.case2Pat (M j).2.1) := by
          have hproj := qEmb_mapLab (R₂ := SumRel R (QEmb R)) (Sum.map id Subtype.val) (by
            intro a b hab
            cases a <;> cases b <;> exact hab) hQemb
          have heq_map : ∀ m, (case2PatT m).1.mapLab (Sum.map id Subtype.val) =
              (M m).1.case2Pat (M m).2.1 := by
            intro m
            classical
            dsimp only [case2PatT, mapLab, case2Pat]
            congr 1
            funext k
            split_ifs <;> rfl
          rwa [heq_map i, heq_map j] at hproj
        exact hM_bad i j hij (qEmb_of_case2 (M i).2.1 (M j).2.1 hlab hQemb')
    -- Lift from height-(n+1) `Q`-trees to all height-(n+1) `LPat2 Q` via `treeDecomp` + Higman
    refine { refl := fun P => QEmb.refl hQ.refl P.1, trans := fun h1 h2 => QEmb.trans (R := R) hQ.trans h1 h2, pwo := ?_ }
    intro seq
    let toList (P : { P : LPat2 Q // P.HeightLe (n + 1) }) :
        List { t : LPat2 Q // t.IsTree ∧ t.HeightLe (n + 1) } :=
      (List.finRange P.1.roots1.card).map (fun i =>
        ⟨P.1.conePat (subEmb P.1.roots1 i), conePat_isTree _ _, conePat_heightLe _ _ P.2⟩)
    obtain ⟨i, j, hij, hsub⟩ := (isWQO_list hTrees).pwo (fun m => toList (seq m))
    have hmap : ∀ {l₁ l₂ : List { t : LPat2 Q // t.IsTree ∧ t.HeightLe (n + 1) }},
        List.SublistForall₂ (fun a b => QEmb R a.1 b.1) l₁ l₂ →
        List.SublistForall₂ (QEmb R) (l₁.map Subtype.val) (l₂.map Subtype.val) := by
      intro l₁ l₂ hl
      induction hl with
      | nil => exact .nil
      | cons hab _ ih => exact .cons hab ih
      | cons_right _ ih => exact .cons_right ih
    have hm := hmap hsub
    have htd : List.SublistForall₂ (QEmb R) (seq i).1.treeDecomp (seq j).1.treeDecomp := by
      simpa [toList, treeDecomp, List.map_map, Function.comp] using hm
    exact ⟨i, j, hij, qEmb_of_treeDecomp htd⟩

end LPat2

/-! ### 6. Bridge to `OriginalProblems.Patterns.pattern 2` and Complete 4-Part Carlson (2016) Theorem -/

section CodeBridge

/-- Inf-preserving order-2 embedding on `OriginalProblems.Patterns` natural-number codes:
strictly increasing in `<₀`, preserving and reflecting `rel · 1` and `rel · 2`, and
preserving lower bounds and greatest lower bounds in both `≤₁` and `≤₂`. -/
def CodeInfEmb2 (c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧
    (∀ i j : Fin (size c), rel c 1 i j ↔ rel d 1 (g i) (g j)) ∧
    (∀ i j : Fin (size c), rel c 2 i j ↔ rel d 2 (g i) (g j)) ∧
    (∀ i j : Fin (size c),
      (∃ w : Fin (size c), rel c 1 w i ∧ rel c 1 w j) ↔
      (∃ w' : Fin (size d), rel d 1 w' (g i) ∧ rel d 1 w' (g j))) ∧
    (∀ i j w : Fin (size c),
      (rel c 1 w i ∧ rel c 1 w j ∧ ∀ u : Fin (size c), rel c 1 u i → rel c 1 u j → rel c 1 u w) →
      (rel d 1 (g w) (g i) ∧ rel d 1 (g w) (g j) ∧
        ∀ u' : Fin (size d), rel d 1 u' (g i) → rel d 1 u' (g j) → rel d 1 u' (g w))) ∧
    (∀ i j : Fin (size c),
      (∃ w : Fin (size c), rel c 2 w i ∧ rel c 2 w j) ↔
      (∃ w' : Fin (size d), rel d 2 w' (g i) ∧ rel d 2 w' (g j))) ∧
    (∀ i j w : Fin (size c),
      (rel c 2 w i ∧ rel c 2 w j ∧ ∀ u : Fin (size c), rel c 2 u i → rel c 2 u j → rel c 2 u w) →
      (rel d 2 (g w) (g i) ∧ rel d 2 (g w) (g j) ∧
        ∀ u' : Fin (size d), rel d 2 u' (g i) → rel d 2 u' (g j) → rel d 2 u' (g w)))

theorem codeInfEmb2_imp_codeEmbN2 {c d : ℕ} (h : CodeInfEmb2 c d) : CodeEmbN 2 c d := by
  obtain ⟨g, hmono, h1, h2, _⟩ := h
  refine ⟨g, hmono, fun k hk1 hk2 i j => ?_⟩
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · exact h1 i j
  · exact h2 i j

theorem codeInfEmb2_imp_codeCovers {c d : ℕ} (h : CodeInfEmb2 c d) : CodeCovers c d := by
  rw [← codeCoversN_two_iff]
  obtain ⟨g, hmono, h1, h2, _⟩ := h
  refine ⟨g, hmono, fun k hk1 hk2 i j hij => ?_⟩
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · exact (h1 i j).mp hij
  · exact (h2 i j).mp hij

/-- Convert a valid `pattern 2 c` natural-number code into an unlabelled `LPat2 PUnit.{1}`. -/
def ofCode (c : ℕ) (hc : pattern 2 c) : LPat2 PUnit.{1} where
  size := size c
  le1 := fun i j => rel c 1 i j
  le2 := fun i j => rel c 2 i j
  lab := fun _ => PUnit.unit
  le1_refl := fun i => pat1_refl (pat2_to_pat1 hc) i.isLt
  le1_le := fun {i j} h => pat1_le (pat2_to_pat1 hc) i.isLt j.isLt h
  le1_trans := fun {i j k} h1 h2 => pat1_trans (pat2_to_pat1 hc) i.isLt j.isLt k.isLt h1 h2
  le1_respects := fun {i j k} hij hjk hik =>
    pat1_convex (pat2_to_pat1 hc) i.isLt j.isLt k.isLt hij hjk hik
  le2_refl := fun i => pat2_refl hc i.isLt
  le2_sub_le1 := fun {i j} h => pat2_sub1 hc i.isLt j.isLt h
  le2_trans := fun {i j k} h1 h2 => pat2_trans hc i.isLt j.isLt k.isLt h1 h2
  le2_respects := fun {i j k} h1 h2 h3 =>
    pat2_respect hc i.isLt j.isLt k.isLt h1 h2 h3

/-- `depth2Pat` on `ofCode c hc` agrees with `RnRespectingForestWQO.depth2 c`. -/
theorem ofCode_depth2Pat_eq (c : ℕ) (hc : pattern 2 c) (x : Fin (size c)) :
    (ofCode c hc).depth2Pat x = depth2 c x := by
  classical
  simp only [LPat2.depth2Pat, depth2, pred2]
  refine Finset.card_bij (fun (a : Fin (size c)) _ => a.val) ?_ ?_ ?_
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha'.2.1, ha'.2.2⟩
  · intro a₁ _ a₂ _ heq
    exact Fin.ext heq
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hlt : b < x.val := Finset.mem_range.mp hb'.1
    refine ⟨⟨b, lt_trans hlt x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hb'.2⟩, rfl⟩

theorem ofCode_heightLe {c n : ℕ} (hc : pattern 2 c)
    (hbound : ∀ x < size c, depth2 c x ≤ n) : (ofCode c hc).HeightLe n := by
  intro x
  rw [ofCode_depth2Pat_eq c hc x]
  exact hbound x.val x.isLt

theorem qEmb_ofCode_imp_codeInfEmb2 {c d : ℕ} {hc : pattern 2 c} {hd : pattern 2 d}
    (h : LPat2.QEmb (fun _ _ : PUnit.{1} => True) (ofCode c hc) (ofCode d hd)) :
    CodeInfEmb2 c d := by
  obtain ⟨e⟩ := h
  exact ⟨e.toFun, e.strictMono, e.map_le1, e.map_le2,
    e.map_lb1, e.map_inf1, e.map_lb2, e.map_inf2⟩

/-- **Carlson (2016), Main Theorem Part 1 (Theorem 3.3)**:
For every `n : ℕ`, the collection of valid order-2 patterns of `<₂`-height `≤ n`
is well-quasi-ordered under inf-preserving embeddings `CodeInfEmb2`. -/
theorem pattern2_boundedHeight_wqo_infEmb (n : ℕ) (c : ℕ → ℕ) (hc : ∀ m, pattern 2 (c m))
    (hbound : ∀ m, ∀ x < size (c m), depth2 (c m) x ≤ n) :
    ∃ i j, i < j ∧ CodeInfEmb2 (c i) (c j) := by
  let seq : ℕ → { P : LPat2 PUnit.{1} // P.HeightLe n } :=
    fun m => ⟨ofCode (c m) (hc m), ofCode_heightLe (hc m) (hbound m)⟩
  obtain ⟨i, j, hij, hemb⟩ := (LPat2.lpat2_boundedHeight_wqo n isWQO_unit.{0}).pwo seq
  exact ⟨i, j, hij, qEmb_ofCode_imp_codeInfEmb2 (hc := hc i) (hd := hc j) hemb⟩

/-- Corollary: bounded-height valid order-2 patterns are WQO under exact embeddings `CodeEmbN 2`. -/
theorem pattern2_boundedHeight_wqo_emb (n : ℕ) (c : ℕ → ℕ) (hc : ∀ m, pattern 2 (c m))
    (hbound : ∀ m, ∀ x < size (c m), depth2 (c m) x ≤ n) :
    ∃ i j, i < j ∧ CodeEmbN 2 (c i) (c j) := by
  obtain ⟨i, j, hij, hemb⟩ := pattern2_boundedHeight_wqo_infEmb n c hc hbound
  exact ⟨i, j, hij, codeInfEmb2_imp_codeEmbN2 hemb⟩

/-- Discharges `OriginalProblems.Patterns.ii4` for bounded-height order-2 patterns under `CodeInfEmb2`. -/
theorem ii4_pattern2_boundedHeight_infEmb (n : ℕ) :
    OriginalProblems.Patterns.ii4 2 (fun c => ∀ x < size c, depth2 c x ≤ n) CodeInfEmb2 := by
  intro f hf
  exact pattern2_boundedHeight_wqo_infEmb n f (fun m => (hf m).1) (fun m => (hf m).2)

/-- Discharges `OriginalProblems.Patterns.ii4` for bounded-height order-2 patterns under `CodeEmbN 2`. -/
theorem ii4_pattern2_boundedHeight_emb (n : ℕ) :
    OriginalProblems.Patterns.ii4 2 (fun c => ∀ x < size c, depth2 c x ≤ n) (CodeEmbN 2) := by
  intro f hf
  exact pattern2_boundedHeight_wqo_emb n f (fun m => (hf m).1) (fun m => (hf m).2)

/-- Bounded-height order-2 inf-preserving embedding WQO with simultaneous `canonicalValue 2`
monotonicity in every pure-`R₂` presentation. -/
theorem pattern2_boundedHeight_wqo_infEmb_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (n : ℕ) (c : ℕ → ℕ) (hc : ∀ m, pattern 2 (c m))
    (hbound : ∀ m, ∀ x < size (c m), depth2 (c m) x ≤ n) :
    ∃ i j, i < j ∧ CodeInfEmb2 (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) := by
  obtain ⟨i, j, hij, hemb⟩ := pattern2_boundedHeight_wqo_infEmb n c hc hbound
  have hcov : CodeCovers (c i) (c j) := codeInfEmb2_imp_codeCovers hemb
  have hvi : valueIs rows 2 (c i) (canonicalValue 2 (c i)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc i)]
    exact RnCodedMinima.codeValue_valueIs hR (hc i)
  have hvj : valueIs rows 2 (c j) (canonicalValue 2 (c j)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc j)]
    exact RnCodedMinima.codeValue_valueIs hR (hc j)
  exact ⟨i, j, hij, hemb, value_le_of_codeCovers (hc i).1 hcov hvi hvj⟩

/-- Bounded-height order-2 inf-preserving embedding WQO with simultaneous `canonicalValue 2`
and Carlson `κ`-index (`valueIndex`) monotonicity in every pure-`R₂` presentation. -/
theorem pattern2_boundedHeight_wqo_infEmb_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (n : ℕ) (c : ℕ → ℕ) (hc : ∀ m, pattern 2 (c m))
    (hbound : ∀ m, ∀ x < size (c m), depth2 (c m) x ≤ n) :
    ∃ i j, i < j ∧ CodeInfEmb2 (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) ∧
      RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ ≤
        RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := by
  obtain ⟨i, j, hij, hemb, hval⟩ := pattern2_boundedHeight_wqo_infEmb_value hR n c hc hbound
  refine ⟨i, j, hij, hemb, hval, ?_⟩
  rcases eq_or_lt_of_le hval with heq | hlt
  · have hsub : (⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ : canonicalRange 2) =
        ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := Subtype.ext heq
    rw [hsub]
  · exact le_of_lt ((RnEncoderCore.idx_lt ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩
      ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩).2 hlt)

/-- **Complete 4-Part Main Theorem of Carlson (2016)** (Arch. Math. Logic 55 (2016), 37–48):
1. For every `n : ℕ`, pure order-2 patterns of `<₂`-height `≤ n` are WQO under inf-preserving embeddings.
2. Pure order-2 patterns (unbounded height) are NOT WQO under exact embeddings.
3. Pure order-2 patterns (unbounded height) ARE WQO under coverings.
4. Pure order-3 patterns (even of `<₃`-height `≤ 1`) are NOT WQO under coverings. -/
theorem carlson2016_four_part_theorem :
    (∀ n : ℕ, OriginalProblems.Patterns.ii4 2 (fun c => ∀ x < size c, depth2 c x ≤ n) CodeInfEmb2) ∧
    (¬ OriginalProblems.Patterns.ii4 2 (fun _ => True) (CodeEmbN 2)) ∧
    (OriginalProblems.Patterns.ii4 2 (fun _ => True) CodeCovers) ∧
    (¬ OriginalProblems.Patterns.ii4 3 (fun c => ∀ x < size c, depth3 c x ≤ 1) (CodeCoversN 3)) :=
  ⟨ii4_pattern2_boundedHeight_infEmb,
   not_ii4_pattern2_emb,
   ii4_pattern2_covers,
   not_ii4_pattern3_height1_covers⟩

end CodeBridge

/-! ### 7. Concrete `< ε₀` Corroboration via `R1Calculator` (`by decide`) -/

section R1CalculatorChecks

/-- Pure-`R₁` endpoint check for `ω^2` (endpoint `ω^2 + 2`), `ω^3` (endpoint `ω^3 + 3`),
and `ω^ω` (endpoint `ω^ω + ω + 1`), corroborating `<₁`-reach below `ε₀`. -/
theorem r1calc_bounded_height_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let n2 : ONote := ONote.oadd .zero 2 .zero
    let n3 : ONote := ONote.oadd .zero 3 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nwp1 : ONote := ONote.oadd n1 1 n1
    let nw2 : ONote := ONote.oadd n2 1 .zero
    let nw3 : ONote := ONote.oadd n3 1 .zero
    let nww : ONote := ONote.oadd nw 1 .zero
    let end2 : ONote := ONote.oadd n2 1 n2
    let end3 : ONote := ONote.oadd n3 1 n3
    let endw : ONote := ONote.oadd nw 1 nwp1
    R1Calculator.endpoint nw2 = end2 ∧
      R1Calculator.endpoint nw3 = end3 ∧
      R1Calculator.endpoint nww = endw ∧
      R1Calculator.intervalCheck ⟨nw2, by decide⟩ ⟨end2, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nw3, by decide⟩ ⟨end3, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨endw, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO

#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.LPat2.lpat2_boundedHeight_wqo
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.pattern2_boundedHeight_wqo_infEmb
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.pattern2_boundedHeight_wqo_emb
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.ii4_pattern2_boundedHeight_infEmb
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.ii4_pattern2_boundedHeight_emb
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.pattern2_boundedHeight_wqo_infEmb_value
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.pattern2_boundedHeight_wqo_infEmb_valueIndex
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.carlson2016_four_part_theorem
#print axioms LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO.r1calc_bounded_height_check
