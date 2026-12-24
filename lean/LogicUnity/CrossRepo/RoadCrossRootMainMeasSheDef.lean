import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosPat
import Mathlib.ModelTheory.Complexity

/-!
# Existential formulas in the iterates of (order, addition)

`fl` is the first-order language of `fin`: x < y, x + y = z, "closed", x = 1, "indecomposable", x·m = y for a mark m, "mark", "consecutive marks". The iterate along a
linear order I is a structure for it, `Nw r h I`. Existential formulas are those of Mathlib (`IsExistential`): quantifiers "there is" in front of a formula without
quantifiers.

* `shE`: the shift along σ : I → J is an embedding of structures.
* `fin_supp`: an existential formula that is true in the iterate along J is true in the iterate along every sufficiently large finite part of J.
* `Gp`: the part of an index order that is not separated from y by a finite set A. `ex_gap`: a finite part of J can be moved into I with A fixed, if no gap of I has
  fewer points than the gap of J.
* `gap_suff`: then existential formulas with parameters over A have the same truth.
* `Cut σ`: every index of J outside I is a limit of indices of I from below or from above.
* `she_iff`: **the shift preserves existential formulas with parameters, in both directions, if and only if `Cut σ`.** One formula with one quantifier and two
  parameters is enough to see that (`gapF`).
-/

namespace LogicUnity.CrossRepo.MainMeasShe
open Ordinal Set Cardinal FirstOrder
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The language and the structures -/

/-- The relations. -/
inductive Rl : ℕ → Type
  | lt : Rl 2
  | sum : Rl 3
  | closed : Rl 1
  | one : Rl 1
  | ind : Rl 1
  | tim : Rl 3
  | mark : Rl 1
  | next : Rl 2

/-- **The language of `fin`**: relations only. -/
def fl : Language := ⟨fun _ => Empty, Rl⟩

instance (n : ℕ) : IsEmpty (fl.Functions n) := inferInstanceAs (IsEmpty Empty)

/-- The points of the iterate along I. -/
abbrev Nw {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I] := (plus r h).Iter I

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- The relations between points. -/
def rel : ∀ {n : ℕ}, Rl n → (Fin n → (plus r h).Iter I) → Prop
  | _, .lt, x => x 0 < x 1
  | _, .sum, x => iadd r h (x 0) (x 1) = x 2
  | _, .closed, x => Closed r h (x 0)
  | _, .one, x => x 0 = o1 r h
  | _, .ind, x => Ind r h (x 0)
  | _, .tim, x => Tim r h (x 0) (x 1) (x 2)
  | _, .mark, x => Mark r h (x 0)
  | _, .next, x => Next r h (x 0) (x 1)

instance : fl.Structure (Nw r h I) := ⟨fun f => f.elim, fun R x => rel r h R x⟩

theorem fa_shf {σ : I → J} (hσ : StrictMono σ) {n : ℕ} (x : Fin n → (plus r h).Iter I) (c : Cd) : fa r' h' (shf r h r' h' σ ∘ x) c ↔ fa r h x c :=
  exists_congr fun hc => shf_yh r h r' h' hσ x c hc

/-- **Shifts keep the relations.** -/
theorem rel_shf {σ : I → J} (hσ : StrictMono σ) {n : ℕ} (R : Rl n) (x : Fin n → (plus r h).Iter I) : rel r' h' R (shf r h r' h' σ ∘ x) ↔ rel r h R x := by
  have F (c) := fa_shf r h r' h' hσ x c
  cases R with
  | lt => exact (fa_lt r' h' _ 0 1 0).symm.trans ((F _).trans (fa_lt r h x 0 1 0))
  | sum => exact (fa_sum r' h' _ 0 1 2).symm.trans ((F _).trans (fa_sum r h x 0 1 2))
  | closed => exact (fa_closed r' h' _ 0 0 0).symm.trans ((F _).trans (fa_closed r h x 0 0 0))
  | one => exact (fa_one r' h' _ 0 0 0).symm.trans ((F _).trans (fa_one r h x 0 0 0))
  | ind => exact (fa_ind r' h' _ 0 0 0).symm.trans ((F _).trans (fa_ind r h x 0 0 0))
  | tim => exact (fa_tim r' h' _ 0 1 2).symm.trans ((F _).trans (fa_tim r h x 0 1 2))
  | mark => exact (fa_mark r' h' _ 0 0 0).symm.trans ((F _).trans (fa_mark r h x 0 0 0))
  | next => exact (fa_next r' h' _ 0 1 0).symm.trans ((F _).trans (fa_next r h x 0 1 0))

/-- **The shift along σ as an embedding of structures.** -/
noncomputable def shE {σ : I → J} (hσ : StrictMono σ) : Nw r h I ↪[fl] Nw r' h' J where
  toFun := shf r h r' h' σ
  inj' := (shf_strict r h r' h' hσ).injective
  map_fun' f := f.elim
  map_rel' R x := rel_shf r h r' h' hσ R x

theorem shE_apply {σ : I → J} (hσ : StrictMono σ) (p : Nw r h I) : shE r h r' h' hσ p = shf r h r' h' σ p := rfl
theorem shE_coe {σ : I → J} (hσ : StrictMono σ) : ⇑(shE r h r' h' hσ) = shf r h r' h' σ := rfl

end

section
variable {θ θ' θ'' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') (r'' : θ''.IsRegular) (h'' : ℵ₀ < θ'')
variable {I J K : Type v} [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem shf_shf {σ : I → J} {τ : J → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (p : (plus r h).Iter I) :
    shf r' h' r'' h'' τ (shf r h r' h' σ p) = shf r h r'' h'' (τ ∘ σ) p := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [shf_pt r h r' h' hσ, shf_pt r' h' r'' h'' hτ, shf_pt r h r'' h'' (hτ.comp hσ), ren_ren]

theorem shf_id (p : (plus r h).Iter I) : shf r h r h (id : I → I) p = p := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [shf_pt r h r h strictMono_id]
  congr 1
  refine (List.map_congr_left fun t _ => ?_).trans (List.map_id L)
  obtain ⟨_ | i, l⟩ := t <;> rfl

/-- p is a point over A. -/
def On (A : Finset I) (p : (plus r h).Iter I) : Prop := ∃ q : (plus r h).Iter A, shf r h r h Subtype.val q = p

theorem val_strict (A : Finset I) : StrictMono (Subtype.val : A → I) := fun _ _ l => l

theorem on_iff (A : Finset I) (p : (plus r h).Iter I) : On r h A p ↔ ∃ L, pt r h L = p ∧ ∀ t ∈ L, ∀ i, t.1 = some i → i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨L, rfl⟩ := all_named r h q
    refine ⟨_, (shf_pt r h r h (val_strict A) L).symm, fun t ht i e => ?_⟩
    obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp ht
    cases o with
    | none => exact absurd e (by simp [ren])
    | some i' => rw [← Option.some.inj e]; exact i'.2
  · rintro ⟨L, rfl, H⟩
    obtain ⟨L', e⟩ := pull_ren (σ := (Subtype.val : A → I)) L fun t ht j e => ⟨⟨j, H t ht j e⟩, rfl⟩
    exact ⟨pt r h L', by rw [shf_pt r h r h (val_strict A), e]⟩

theorem On.mono {A B : Finset I} (s : A ⊆ B) {p : (plus r h).Iter I} (H : On r h A p) : On r h B p := by
  obtain ⟨L, e, H⟩ := (on_iff r h A p).mp H
  exact (on_iff r h B p).mpr ⟨L, e, fun t ht i e => s (H t ht i e)⟩

theorem ex_on (p : (plus r h).Iter I) : ∃ A, On r h A p := by
  obtain ⟨L, rfl⟩ := all_named r h p
  exact ⟨supp L, (on_iff r h _ _).mpr ⟨L, rfl, fun t ht i e => over_supp L ht i e⟩⟩

theorem ex_on_all {n : ℕ} (p : Fin n → (plus r h).Iter I) : ∃ A, ∀ a, On r h A (p a) := by
  classical
  choose A hA using fun a => ex_on r h (p a)
  exact ⟨Finset.univ.biUnion A, fun a => (hA a).mono r h (Finset.subset_biUnion_of_mem A (Finset.mem_univ a))⟩

/-- **Finite support**: what is true along J is true along every sufficiently large finite part of J that has the parameters. -/
theorem fin_supp {α : Type w} {n : ℕ} {φ : fl.BoundedFormula α n} (E : φ.IsExistential) : ∀ (v : α → Nw r h J) (xs : Fin n → Nw r h J), φ.Realize v xs →
    ∃ B0 : Finset J, ∀ B, B0 ⊆ B → ∀ (v' : α → Nw r h B) (xs' : Fin n → Nw r h B), shf r h r h Subtype.val ∘ v' = v → shf r h r h Subtype.val ∘ xs' = xs →
      φ.Realize v' xs' := by
  classical
  induction E with
  | of_isQF Q =>
    rintro v xs H
    refine ⟨∅, fun B _ v' xs' e1 e2 => ?_⟩
    subst e1 e2
    exact (Q.realize_embedding (shE r h r h (val_strict B))).mp H
  | ex _ ih =>
    intro v xs H
    obtain ⟨a, ha⟩ := Language.BoundedFormula.realize_ex.mp H
    obtain ⟨B0, H0⟩ := ih v _ ha
    obtain ⟨B1, H1⟩ := ex_on r h a
    refine ⟨B0 ∪ B1, fun B s v' xs' e1 e2 => ?_⟩
    obtain ⟨a', e⟩ := H1.mono r h (Finset.union_subset_right s)
    refine Language.BoundedFormula.realize_ex.mpr ⟨a', H0 B (Finset.union_subset_left s) v' _ e1 ?_⟩
    exact (Fin.comp_snoc (shf r h r h Subtype.val) xs' a').trans (by rw [e2, e])

end

/-! ### Gaps -/

section
variable {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- The indices of I on the same side as y of all indices of A. -/
def Gp (σ : I → J) (A : Finset I) (y : J) : Set I := {x | ∀ a ∈ A, (σ a < y → a < x) ∧ (y < σ a → x < a)}

/-- The gap of A around y, in J. -/
def GpY (σ : I → J) (A : Finset I) (y : J) : Set J := {z | ∀ a ∈ A, (σ a < y → σ a < z) ∧ (y < σ a → z < σ a)}

/-- A finite set moves into a set with at least as many elements, in increasing order. -/
theorem emb_fin (G : Set J) (fG : G.Finite) (T : Set I) (l : G.encard ≤ T.encard) : ∃ f : G → I, StrictMono f ∧ ∀ b, f b ∈ T := by
  classical
  obtain ⟨S, sub, e⟩ := exists_subset_encard_eq l
  have fS : S.Finite := finite_of_encard_eq_coe (k := fG.toFinset.card) (by rw [e, fG.encard_eq_coe_toFinset_card])
  have := fG.fintype
  have := fS.fintype
  have c : Fintype.card S = Fintype.card G := by
    have h1 : S.encard = Fintype.card S := by rw [← coe_fintypeCard]
    have h2 : G.encard = Fintype.card G := by rw [← coe_fintypeCard]
    rw [h1, h2] at e; exact_mod_cast e
  let i1 := Fintype.orderIsoFinOfCardEq G rfl
  let i2 := Fintype.orderIsoFinOfCardEq S c
  exact ⟨fun b => (i2 (i1.symm b)).1, fun b b' l => i2.strictMono (i1.symm.strictMono l), fun b => sub (i2 (i1.symm b)).2⟩

/-- **A finite part of J moves into I with A fixed**, if no gap of A is smaller in I than in J. -/
theorem ex_gap {σ : I → J} (hσ : StrictMono σ) (A : Finset I) (B : Finset J) (H : ∀ y ∈ B, (∀ a ∈ A, σ a ≠ y) → (GpY σ A y).encard ≤ (Gp σ A y).encard) :
    ∃ g : B → I, StrictMono g ∧ ∀ a ∈ A, ∀ ha : σ a ∈ B, g ⟨σ a, ha⟩ = a := by
  classical
  let lo (b : J) : Finset I := A.filter fun a => σ a < b
  let G (S : Finset I) : Set J := {b | b ∈ B ∧ (∀ a ∈ A, σ a ≠ b) ∧ lo b = S}
  have fG (S) : (G S).Finite := B.finite_toSet.subset fun b hb => hb.1
  have ex (S : Finset I) : ∃ f : G S → I, StrictMono f ∧ ∀ b, f b ∈ Gp σ A b.1 := by
    rcases (G S).eq_empty_or_nonempty with e | ⟨y, hy⟩
    · have : IsEmpty (G S) := isEmpty_coe_sort.mpr e
      exact ⟨fun b => isEmptyElim b, fun b => isEmptyElim b, fun b => isEmptyElim b⟩
    have side {b} (hb : b ∈ G S) (a) (ha : a ∈ A) : σ a < b ↔ σ a < y := by
      have : a ∈ lo b ↔ a ∈ lo y := by rw [hb.2.2, hy.2.2]
      simpa [lo, ha] using this
    have up {b} (hb : b ∈ G S) (a) (ha : a ∈ A) : b < σ a ↔ y < σ a := by
      rw [← not_iff_not, not_lt, not_lt, (hb.2.1 a ha).le_iff_lt, (hy.2.1 a ha).le_iff_lt]; exact side hb a ha
    obtain ⟨f, m, hf⟩ := emb_fin (G S) (fG S) (Gp σ A y) ((encard_le_encard (show G S ⊆ GpY σ A y from fun b hb a ha => ⟨(side hb a ha).mpr, (up hb a ha).mpr⟩)).trans (H y hy.1 hy.2.1))
    exact ⟨f, m, fun b a ha => ⟨fun l => (hf b a ha).1 ((side b.2 a ha).mp l), fun l => (hf b a ha).2 ((up b.2 a ha).mp l)⟩⟩
  choose f fm fg using ex
  let g (b : B) : I := if H : ∃ a ∈ A, σ a = b.1 then H.choose else f (lo b.1) ⟨b.1, b.2, fun a ha e => H ⟨a, ha, e⟩, rfl⟩
  have g1 (b : B) (a) (ha : a ∈ A) (e : σ a = b.1) : g b = a := by
    have H : ∃ a ∈ A, σ a = b.1 := ⟨a, ha, e⟩
    simp only [g, dif_pos H]
    exact hσ.injective (H.choose_spec.2.trans e.symm)
  have g2 (b : B) (H : ¬ ∃ a ∈ A, σ a = b.1) : g b = f (lo b.1) ⟨b.1, b.2, fun a ha e => H ⟨a, ha, e⟩, rfl⟩ := by simp only [g, dif_neg H]
  have side (b : B) (a) (ha : a ∈ A) : (σ a < b.1 → a < g b) ∧ (b.1 < σ a → g b < a) := by
    by_cases H : ∃ a ∈ A, σ a = b.1
    · obtain ⟨a', ha', e⟩ := H
      rw [g1 b a' ha' e, ← e]; exact ⟨hσ.lt_iff_lt.mp, hσ.lt_iff_lt.mp⟩
    · rw [g2 b H]; exact fg _ ⟨b.1, b.2, fun a ha e => H ⟨a, ha, e⟩, rfl⟩ a ha
  refine ⟨g, fun b b' l => ?_, fun a ha hb => g1 _ a ha rfl⟩
  have l : b.1 < b'.1 := l
  by_cases H : ∃ a ∈ A, σ a = b.1
  · obtain ⟨a, ha, e⟩ := H
    rw [g1 b a ha e]; exact (side b' a ha).1 (e ▸ l)
  by_cases H' : ∃ a ∈ A, σ a = b'.1
  · obtain ⟨a, ha, e⟩ := H'
    rw [g1 b' a ha e]; exact (side b a ha).2 (e ▸ l)
  by_cases E : lo b.1 = lo b'.1
  · rw [g2 b H, g2 b' H']
    have (S) (e : lo b'.1 = S) (hb : b.1 ∈ G S) : f S ⟨b.1, hb⟩ < f (lo b'.1) ⟨b'.1, b'.2, fun a ha e => H' ⟨a, ha, e⟩, rfl⟩ := by
      subst e; exact fm _ l
    exact this _ E.symm _
  · have sub : lo b.1 ⊆ lo b'.1 := fun a ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h1, h2.trans l⟩
    obtain ⟨a, ha, na⟩ := Finset.exists_of_ssubset (sub.ssubset_of_ne E)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    have : b.1 < σ a := lt_of_le_of_ne (not_lt.mp fun t => na (Finset.mem_filter.mpr ⟨h1, t⟩)) fun e => H ⟨a, h1, e.symm⟩
    exact ((side b a h1).2 this).trans ((side b' a h1).1 h2)

/-- **Every index of J outside I is a limit of indices of I**, from below or from above. -/
def Cut (σ : I → J) : Prop := ∀ y, (∀ x, σ x ≠ y) →
  ((∃ a, σ a < y) ∧ ∀ a, σ a < y → ∃ a', a < a' ∧ σ a' < y) ∨ (∃ a, y < σ a) ∧ ∀ a, y < σ a → ∃ a', a' < a ∧ y < σ a'

theorem inf_up {P : I → Prop} {x : I} (hx : P x) (H : ∀ a, P a → ∃ a', a < a' ∧ P a') : {a | x ≤ a ∧ P a}.Infinite := by
  intro f
  obtain ⟨m, ⟨h1, h2⟩, M⟩ := f.exists_maximalFor id _ ⟨x, le_rfl, hx⟩
  obtain ⟨a, l, ha⟩ := H m h2
  exact absurd (M ⟨h1.trans l.le, ha⟩ l.le) (not_le.mpr l)

theorem inf_down {P : I → Prop} {x : I} (hx : P x) (H : ∀ a, P a → ∃ a', a' < a ∧ P a') : {a | a ≤ x ∧ P a}.Infinite := by
  intro f
  obtain ⟨m, ⟨h1, h2⟩, M⟩ := f.exists_minimalFor id _ ⟨x, le_rfl, hx⟩
  obtain ⟨a, l, ha⟩ := H m h2
  exact absurd (M ⟨l.le.trans h1, ha⟩ l.le) (not_le.mpr l)

/-- Then no gap of any finite set is smaller in I than in J. -/
theorem Cut.gap {σ : I → J} (hσ : StrictMono σ) (C : Cut σ) (A : Finset I) (y : J) : (GpY σ A y).encard ≤ (Gp σ A y).encard := by
  classical
  by_cases H : ∀ z ∈ GpY σ A y, ∃ x, σ x = z
  · have sub : GpY σ A y ⊆ σ '' Gp σ A y := fun z hz => by
      obtain ⟨x, rfl⟩ := H z hz
      exact ⟨x, fun a ha => ⟨fun l => hσ.lt_iff_lt.mp ((hz a ha).1 l), fun l => hσ.lt_iff_lt.mp ((hz a ha).2 l)⟩, rfl⟩
    exact (encard_le_encard sub).trans (encard_image_le _ _)
  · push Not at H
    obtain ⟨z, hz, nz⟩ := H
    have inf : (Gp σ A y).Infinite := by
      rcases C z nz with ⟨⟨x, hx⟩, U⟩ | ⟨⟨x, hx⟩, U⟩
      · -- an index of I below z and above all of A below z
        obtain ⟨x0, h0, h1⟩ : ∃ x0, σ x0 < z ∧ ∀ a ∈ A, σ a < z → a < x0 := by
          have : ∀ S : Finset I, ∃ x0, σ x0 < z ∧ ∀ a ∈ S, σ a < z → a < x0 := by
            intro S
            induction S using Finset.induction_on with
            | empty => exact ⟨x, hx, fun a ha => absurd ha (Finset.notMem_empty a)⟩
            | insert b S _ ih =>
              obtain ⟨x0, h0, h1⟩ := ih
              by_cases l : σ b < z
              · obtain ⟨x1, l1, h2⟩ := U (max b x0) (by rcases max_choice b x0 with e | e <;> rw [e] <;> assumption)
                refine ⟨x1, h2, fun a ha la => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha
                · exact (le_max_left _ _).trans_lt l1
                · exact (h1 a ha la).trans ((le_max_right _ _).trans_lt l1)
              · refine ⟨x0, h0, fun a ha la => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha
                · exact absurd la l
                · exact h1 a ha la
          exact this A
        refine (inf_up (P := fun a => σ a < z) h0 U).mono (show _ ⊆ Gp σ A y from ?_)
        rintro a ⟨l, la⟩ b hb
        refine ⟨fun lb => (h1 b hb ((hz b hb).1 lb)).trans_le l, fun lb => ?_⟩
        exact hσ.lt_iff_lt.mp (la.trans ((hz b hb).2 lb))
      · obtain ⟨x0, h0, h1⟩ : ∃ x0, z < σ x0 ∧ ∀ a ∈ A, z < σ a → x0 < a := by
          have : ∀ S : Finset I, ∃ x0, z < σ x0 ∧ ∀ a ∈ S, z < σ a → x0 < a := by
            intro S
            induction S using Finset.induction_on with
            | empty => exact ⟨x, hx, fun a ha => absurd ha (Finset.notMem_empty a)⟩
            | insert b S _ ih =>
              obtain ⟨x0, h0, h1⟩ := ih
              by_cases l : z < σ b
              · obtain ⟨x1, l1, h2⟩ := U (min b x0) (by rcases min_choice b x0 with e | e <;> rw [e] <;> assumption)
                refine ⟨x1, h2, fun a ha la => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha
                · exact l1.trans_le (min_le_left _ _)
                · exact (l1.trans_le (min_le_right _ _)).trans (h1 a ha la)
              · refine ⟨x0, h0, fun a ha la => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha
                · exact absurd la l
                · exact h1 a ha la
          exact this A
        refine (inf_down (P := fun a => z < σ a) h0 U).mono (show _ ⊆ Gp σ A y from ?_)
        rintro a ⟨l, la⟩ b hb
        refine ⟨fun lb => ?_, fun lb => l.trans_lt (h1 b hb ((hz b hb).2 lb))⟩
        exact hσ.lt_iff_lt.mp (((hz b hb).1 lb).trans la)
    rw [inf.encard_eq]; exact le_top

end

/-! ### Preservation -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- **Parameters over A**: if no gap of A is smaller in I than in J, existential formulas have the same truth along I and along J. -/
theorem gap_suff {σ : I → J} (hσ : StrictMono σ) {α : Type w} (A : Finset I) (H : ∀ y, (∀ a ∈ A, σ a ≠ y) → (GpY σ A y).encard ≤ (Gp σ A y).encard)
    {φ : fl.Formula α} (E : φ.IsExistential) (p : α → Nw r h I) (hp : ∀ a, On r h A (p a)) : φ.Realize (shf r h r' h' σ ∘ p) ↔ φ.Realize p := by
  classical
  constructor
  swap
  · intro T
    have := E.realize_embedding (shE r h r' h' hσ) T
    rwa [show (shE r h r' h' hσ ∘ default : Fin 0 → Nw r' h' J) = default from Subsingleton.elim _ _] at this
  intro T
  obtain ⟨B0, H0⟩ := fin_supp r' h' E _ _ T
  choose q hq using hp
  let B := B0 ∪ A.image σ
  have mB (a : A) : σ a.1 ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem σ a.2)
  let j (a : A) : B := ⟨σ a.1, mB a⟩
  have hj : StrictMono j := fun a b l => hσ l
  obtain ⟨g, hg, gA⟩ := ex_gap hσ A B fun y _ ny => H y ny
  have T' := H0 B Finset.subset_union_left (shf r h r' h' j ∘ q) default (funext fun a => by
    simp only [Function.comp]
    rw [shf_shf r h r' h' r' h' hj (val_strict B), ← hq a, shf_shf r h r h r' h' (val_strict A) hσ]; rfl) (Subsingleton.elim _ _)
  have := E.realize_embedding (shE r' h' r h hg) T'
  have e : (shE r' h' r h hg ∘ shf r h r' h' j ∘ q : α → Nw r h I) = p := funext fun a => by
    simp only [Function.comp, shE_apply]
    rw [shf_shf r h r' h' r h hj hg, ← hq a]
    exact congrArg (fun s => shf r h r h s (q a)) (funext fun a => gA a.1 a.2 _)
  rw [e, show (shE r' h' r h hg ∘ default : Fin 0 → Nw r h I) = default from Subsingleton.elim _ _] at this
  exact this

/-- **Existential formulas with parameters are preserved in both directions.** -/
def ExEl (σ : I → J) : Prop := ∀ (k : ℕ) (φ : fl.Formula (Fin k)), φ.IsExistential → ∀ p : Fin k → Nw r h I, φ.Realize (shf r h r' h' σ ∘ p) ↔ φ.Realize p

/-- "There is a seed z above p with z < q or q < p." -/
def gapF : fl.Formula (Fin 2) :=
  let z : fl.Term (Fin 2 ⊕ Fin 1) := .var (.inr 0)
  let p : fl.Term (Fin 2 ⊕ Fin 1) := .var (.inl 0)
  let q : fl.Term (Fin 2 ⊕ Fin 1) := .var (.inl 1)
  (Language.Relations.boundedFormula₁ (L := fl) Rl.closed z ⊓ (Language.Relations.boundedFormula₁ (L := fl) Rl.ind z ⊓
    (Language.Relations.boundedFormula₂ (L := fl) Rl.lt p z ⊓
      (Language.Relations.boundedFormula₂ (L := fl) Rl.lt z q ⊔ Language.Relations.boundedFormula₂ (L := fl) Rl.lt q p)))).ex

theorem gapF_ex : gapF.IsExistential := by
  refine .ex (.of_isQF ?_)
  have at1 {n} (R : fl.Relations 1) (t : fl.Term (Fin 2 ⊕ Fin n)) : (R.boundedFormula₁ t).IsQF := (Language.BoundedFormula.IsAtomic.rel R _).isQF
  have at2 {n} (R : fl.Relations 2) (t s : fl.Term (Fin 2 ⊕ Fin n)) : (R.boundedFormula₂ t s).IsQF := (Language.BoundedFormula.IsAtomic.rel R _).isQF
  exact (at1 _ _).inf ((at1 _ _).inf ((at2 _ _ _).inf ((at2 _ _ _).sup (at2 _ _ _))))

theorem gapF_iff (p : Fin 2 → Nw r h I) : gapF.Realize p ↔ ∃ z : (plus r h).Iter I, Closed r h z ∧ Ind r h z ∧ @LT.lt ((plus r h).Iter I) _ (p 0) z ∧
    (@LT.lt ((plus r h).Iter I) _ z (p 1) ∨ @LT.lt ((plus r h).Iter I) _ (p 1) (p 0)) := by
  unfold gapF Language.Formula.Realize
  rw [Language.BoundedFormula.realize_ex]
  refine exists_congr fun z => ?_
  simp only [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_sup, Language.BoundedFormula.realize_rel₁, Language.BoundedFormula.realize_rel₂,
    Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem seed_lt {i j : I} : pt r h [(some i, [])] < pt r h [(some j, [])] ↔ i < j := by
  rw [pt_seed, pt_seed]; exact (plus r h).seed_strict.lt_iff_lt

theorem one_seed (i : I) : o1 r h < pt r h [(some i, [])] := by rw [← cmp_iff r h]; rfl

theorem shf_seed {σ : I → J} (hσ : StrictMono σ) (i : I) : shf r h r' h' σ (pt r h [(some i, [])]) = pt r' h' [(some (σ i), [])] := shf_pt r h r' h' hσ _
theorem shf_one {σ : I → J} (hσ : StrictMono σ) : shf r h r' h' σ (o1 r h) = o1 r' h' := shf_pt r h r' h' hσ _
theorem shf_zero {σ : I → J} (hσ : StrictMono σ) : shf r h r' h' σ (o0 r h) = o0 r' h' := shf_pt r h r' h' hσ _

/-- A closed indecomposable point is 1 or a seed. -/
theorem seed_of {z : (plus r h).Iter I} (c : Closed r h z) (i : Ind r h z) : z = o1 r h ∨ ∃ x : I, z = pt r h [(some x, [])] := by
  rcases closed_cases r h c with e | ⟨_ | x, e⟩
  · exact absurd i.1 (by rw [e]; exact lt_irrefl _)
  · exact .inl e
  · exact .inr ⟨x, e⟩

/-- If the one formula `gapF` keeps its truth, every new index is a limit. -/
theorem cut_of_gapF {σ : I → J} (hσ : StrictMono σ) (H : ∀ p : Fin 2 → Nw r h I, gapF.Realize (shf r h r' h' σ ∘ p) → gapF.Realize p) : Cut σ := by
  intro y ny
  by_contra C
  push Not at C
  obtain ⟨C1, C2⟩ := C
  -- the last index below y, or 1
  obtain ⟨p, p1, p2, p3⟩ : ∃ p : (plus r h).Iter I, o1 r h ≤ p ∧ shf r h r' h' σ p < pt r' h' [(some y, [])] ∧ ∀ x, p < pt r h [(some x, [])] → y < σ x := by
    by_cases e : ∃ a, σ a < y
    · obtain ⟨a, la, M⟩ := C1 e
      refine ⟨pt r h [(some a, [])], (one_seed r h a).le, by rw [shf_seed r h r' h' hσ]; exact (seed_lt r' h').mpr la, fun x l => ?_⟩
      exact lt_of_le_of_ne (M x ((seed_lt r h).mp l)) (ny x).symm
    · push Not at e
      exact ⟨o1 r h, le_rfl, by rw [shf_one r h r' h' hσ]; exact one_seed r' h' y, fun x _ => lt_of_le_of_ne (e x) (ny x).symm⟩
  -- the first index above y, or 0
  obtain ⟨q, q1, q2⟩ : ∃ q : (plus r h).Iter I, (pt r' h' [(some y, [])] < shf r h r' h' σ q ∨ q = o0 r h) ∧ ∀ x, (pt r h [(some x, [])] < q ∨ q < p) → ¬ y < σ x := by
    by_cases e : ∃ a, y < σ a
    · obtain ⟨a, la, M⟩ := C2 e
      have la' : pt r' h' [(some y, [])] < shf r h r' h' σ (pt r h [(some a, [])]) := by rw [shf_seed r h r' h' hσ]; exact (seed_lt r' h').mpr la
      refine ⟨pt r h [(some a, [])], .inl la', fun x l => not_lt.mpr ?_⟩
      rcases l with l | l
      · exact M x ((seed_lt r h).mp l)
      · exact absurd ((p2.trans la').trans ((shf_strict r h r' h' hσ) l)) (lt_irrefl _)
    · push Not at e
      exact ⟨o0 r h, .inr rfl, fun x _ => not_lt.mpr (e x)⟩
  have T := H ![p, q] ((gapF_iff r' h' _).mpr ⟨pt r' h' [(some y, [])], closed_base r' h' _, ind_pt r' h' _, p2, ?_⟩)
  · obtain ⟨z, c, i, l1, l2⟩ := (gapF_iff r h _).mp T
    rcases seed_of r h c i with e | ⟨x, e⟩
    · exact absurd l1 (not_lt.mpr (e ▸ p1))
    · subst e
      exact q2 x l2 (p3 x l1)
  · rcases q1 with l | rfl
    · exact .inl l
    · refine .inr ((shf_strict r h r' h' hσ) (lt_of_lt_of_le ?_ p1))
      exact pt_pos r h (none, []) []

/-- **When the shift is elementary for existential formulas**: if and only if every new index is a limit of old ones, from below or from above. All linear orders are
allowed, and the two iterates may belong to different θ. Already the one formula `gapF`, with one quantifier and two parameters, decides it. -/
theorem she_iff {σ : I → J} (hσ : StrictMono σ) : (ExEl r h r' h' σ ↔ Cut σ) ∧
    ((∀ p : Fin 2 → Nw r h I, gapF.Realize (shf r h r' h' σ ∘ p) ↔ gapF.Realize p) ↔ Cut σ) := by
  have b : Cut σ → ExEl r h r' h' σ := fun C k φ E p => by
    obtain ⟨A, hA⟩ := ex_on_all r h p
    exact gap_suff r h r' h' hσ A (fun y _ => C.gap hσ A y) E p hA
  have c (H : ∀ p : Fin 2 → Nw r h I, gapF.Realize (shf r h r' h' σ ∘ p) ↔ gapF.Realize p) : Cut σ := cut_of_gapF r h r' h' hσ fun p => (H p).mp
  exact ⟨⟨fun H => c fun p => H 2 gapF gapF_ex p, b⟩, ⟨c, fun C p => b C 2 gapF gapF_ex p⟩⟩

end

end LogicUnity.CrossRepo.MainMeasShe

#print axioms LogicUnity.CrossRepo.MainMeasShe.she_iff
#print axioms LogicUnity.CrossRepo.MainMeasShe.gap_suff
