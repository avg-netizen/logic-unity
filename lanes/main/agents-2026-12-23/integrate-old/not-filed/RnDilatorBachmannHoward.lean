import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Cofinal
import Mathlib.Data.Finset.Sort
import R1Calculator
import R1Calculator.Semantics

/-!
# Girard–Freund Dilators, Relativized Patterns of Resemblance `≤₁^D`, and Bachmann–Howard Fixed Points

Component 12 / Front 6 of the I-1 programme (*Functorial / algebraic unification with dilators*).

Formalizes unconditionally in Lean 4 (ZFC / `Ordinal.{0}`) the core results of Anton Freund
(2020/2021), *Patterns of Resemblance and Bachmann–Howard Fixed Points* (`arXiv:2012.10292v2`,
§§2–4), unifying Carlson's patterns of resemblance with Girard–Freund dilators.
-/

namespace LogicUnity.CrossRepo.RnDilatorBachmannHoward

open Set Ordinal

abbrev Ord := Ordinal.{0}

noncomputable section

/-! ### 0. Small Helpers for `Ordinal.ToType` and `Finset` Order Embeddings -/

/-- Map an ordinal `< α` to `α.ToType`. -/
def toT {α : Ord} (x : Iio α) : α.ToType :=
  Ordinal.ToType.mk x

/-- Map `x : α.ToType` back to `Iio α`. -/
def ofT {α : Ord} (x : α.ToType) : Iio α :=
  Ordinal.ToType.mk.symm x

@[simp] theorem ofT_toT {α : Ord} (x : Iio α) : ofT (toT x) = x :=
  Ordinal.ToType.mk.symm_apply_apply x

@[simp] theorem toT_ofT {α : Ord} (x : α.ToType) : toT (ofT x) = x :=
  Ordinal.ToType.mk.apply_symm_apply x

theorem toT_lt_iff {α : Ord} {x y : Iio α} : toT x < toT y ↔ x < y :=
  Ordinal.ToType.mk.lt_iff_lt

theorem ofT_lt_iff {α : Ord} {x y : α.ToType} : ofT x < ofT y ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

/-- Inclusion order embedding `α.ToType ↪o β.ToType` for `α ≤ β`. -/
def inclToType {α β : Ord} (h : α ≤ β) : α.ToType ↪o β.ToType :=
  OrderEmbedding.ofStrictMono
    (fun x => toT ⟨(ofT x).1, lt_of_lt_of_le (show (ofT x).1 < α from (ofT x).2) h⟩)
    (fun _ _ hxy => toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (ofT_lt_iff.mpr hxy)))

@[simp] theorem ofT_inclToType {α β : Ord} (h : α ≤ β) (x : α.ToType) :
    (ofT (inclToType h x)).1 = (ofT x).1 := by
  simp [inclToType]

/-- Order embedding from `Fin m` into `Fin S.card` induced by `p : Fin m ↪o α` whose range lies in `S`. -/
def factorEmb {α : Type*} [LinearOrder α] {m : ℕ} (p : Fin m ↪o α)
    (S : Finset α) (hS : ∀ i, p i ∈ S) : Fin m ↪o Fin S.card where
  toFun i := (S.orderIsoOfFin rfl).symm ⟨p i, hS i⟩
  inj' i j h := by
    have h1 := congrArg (S.orderIsoOfFin rfl) h
    simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
    exact p.injective h1
  map_rel_iff' := by
    intro i j
    change (S.orderIsoOfFin rfl).symm ⟨p i, hS i⟩ ≤ (S.orderIsoOfFin rfl).symm ⟨p j, hS j⟩ ↔ i ≤ j
    rw [(S.orderIsoOfFin rfl).symm.le_iff_le]
    exact p.le_iff_le

/-- Order embedding `Fin S.card ↪o Fin T.card` induced by `S ⊆ T`. -/
def inclEmb {α : Type*} [LinearOrder α] (S T : Finset α) (hST : S ⊆ T) :
    Fin S.card ↪o Fin T.card where
  toFun i := (T.orderIsoOfFin rfl).symm ⟨((S.orderIsoOfFin rfl) i).1, hST ((S.orderIsoOfFin rfl) i).2⟩
  inj' i j h := by
    have h1 := congrArg (T.orderIsoOfFin rfl) h
    simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
    have h2 : (S.orderIsoOfFin rfl) i = (S.orderIsoOfFin rfl) j := Subtype.ext h1
    exact (S.orderIsoOfFin rfl).injective h2
  map_rel_iff' := by
    intro i j
    change (T.orderIsoOfFin rfl).symm _ ≤ (T.orderIsoOfFin rfl).symm _ ↔ i ≤ j
    rw [(T.orderIsoOfFin rfl).symm.le_iff_le]
    exact (S.orderIsoOfFin rfl).le_iff_le

theorem factorEmb_trans_inclEmb {α : Type*} [LinearOrder α] {m : ℕ} (p : Fin m ↪o α)
    (S T : Finset α) (hS : ∀ i, p i ∈ S) (hST : S ⊆ T) :
    (factorEmb p S hS).trans (inclEmb S T hST) = factorEmb p T (fun i => hST (hS i)) := by
  ext i
  change ((T.orderIsoOfFin rfl).symm
    ⟨((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p i, hS i⟩)).1, _⟩).val =
    ((T.orderIsoOfFin rfl).symm ⟨p i, hST (hS i)⟩).val
  simp

theorem factorEmb_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    (p : Fin m ↪o α) (f : α ↪o β) (S : Finset α) (hS : ∀ i, p i ∈ S) :
    factorEmb (p.trans f) (S.map f.toEmbedding)
      (fun i => Finset.mem_map.mpr ⟨p i, hS i, rfl⟩) =
    (factorEmb p S hS).trans (Fin.castOrderIso (Finset.card_map f.toEmbedding).symm).toOrderEmbedding := by
  ext i
  have hmap : ∀ j : Fin S.card,
      ((S.map f.toEmbedding).orderIsoOfFin rfl ((Fin.castOrderIso (Finset.card_map f.toEmbedding).symm) j)).1 =
      f (((S.orderIsoOfFin rfl) j).1) := by
    let e1 : Fin S.card ≃o (S.map f.toEmbedding) :=
      (Fin.castOrderIso (Finset.card_map f.toEmbedding).symm).trans
        ((S.map f.toEmbedding).orderIsoOfFin rfl)
    let e2 : Fin S.card ≃o (S.map f.toEmbedding) :=
      (S.orderIsoOfFin rfl).trans
        { toFun := fun x => ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
          left_inv := fun x => by
            apply Subtype.ext
            exact f.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
          right_inv := fun y => by
            apply Subtype.ext
            exact (Finset.mem_map.mp y.2).choose_spec.2
          map_rel_iff' := by
            intro a b
            exact f.le_iff_le }
    have heq : e1 = e2 := Subsingleton.elim e1 e2
    intro j
    exact congrArg Subtype.val (congrArg (fun e => e j) heq)
  have hval : ((S.map f.toEmbedding).orderIsoOfFin rfl
      ((Fin.castOrderIso (Finset.card_map f.toEmbedding).symm) (factorEmb p S hS i))).1 = f (p i) := by
    rw [hmap (factorEmb p S hS i)]
    have : ((S.orderIsoOfFin rfl) (factorEmb p S hS i)).1 = p i := by
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p i, hS i⟩)).1 = p i
      simp
    rw [this]
  have hLHS : ((S.map f.toEmbedding).orderIsoOfFin rfl
      (factorEmb (p.trans f) (S.map f.toEmbedding)
        (fun i => Finset.mem_map.mpr ⟨p i, hS i, rfl⟩) i)).1 = f (p i) := by
    simp [factorEmb, RelEmbedding.trans_apply]
  have hsub : (S.map f.toEmbedding).orderIsoOfFin rfl
      (factorEmb (p.trans f) (S.map f.toEmbedding)
        (fun i => Finset.mem_map.mpr ⟨p i, hS i, rfl⟩) i) =
      (S.map f.toEmbedding).orderIsoOfFin rfl
        ((Fin.castOrderIso (Finset.card_map f.toEmbedding).symm) (factorEmb p S hS i)) :=
    Subtype.ext (hLHS.trans hval.symm)
  exact congrArg Fin.val ((S.map f.toEmbedding).orderIsoOfFin rfl |>.injective hsub)

/-! ### 1. Pre-Dilators, Trace, Extension `Eval`, and Dilators (Freund §2, Defs 2.1–2.5) -/

/-- Freund Definition 2.1: A pre-dilator `(D, supp)` on `Nat`. -/
structure PreDilator where
  obj : ℕ → Ord
  map : ∀ {m n : ℕ}, (Fin m ↪o Fin n) → Iio (obj m) ↪o Iio (obj n)
  map_refl : ∀ (n : ℕ) (x : Iio (obj n)), map (RelEmbedding.refl (· ≤ ·)) x = x
  map_comp : ∀ {k m n : ℕ} (f : Fin k ↪o Fin m) (g : Fin m ↪o Fin n) (x : Iio (obj k)),
    map (f.trans g) x = map g (map f x)
  supp : ∀ (n : ℕ), Iio (obj n) → Finset (Fin n)
  supp_natural : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (x : Iio (obj m)),
    supp n (map f x) = (supp m x).map f.toEmbedding
  supp_cond : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (y : Iio (obj n)),
    (∀ i ∈ supp n y, ∃ j, f j = i) → ∃ x : Iio (obj m), map f x = y

namespace PreDilator

theorem map_congr {D : PreDilator} {m n : ℕ} {f g : Fin m ↪o Fin n} (h : f = g)
    (x : Iio (D.obj m)) : D.map f x = D.map g x := by
  subst h; rfl

/-- Freund Definition 2.2: The trace `Tr(D)` (in `Type 0`). -/
def Trace (D : PreDilator) : Type :=
  { p : Σ n : ℕ, (D.obj n).ToType // D.supp p.1 (ofT p.2) = Finset.univ }

/-- Freund Definition 2.3: Elements of the linear order `D̄(α)` (in `Type 0`). -/
structure Eval (D : PreDilator) (α : Ord) : Type where
  arity : ℕ
  code : (D.obj arity).ToType
  isTrace : D.supp arity (ofT code) = Finset.univ
  params : Fin arity ↪o α.ToType

namespace Eval

/-- Support of `x : D.Eval α` as a `Finset α.ToType`. -/
def paramSet {D : PreDilator} {α : Ord} (x : D.Eval α) : Finset α.ToType :=
  Finset.univ.map x.params.toEmbedding

theorem mem_paramSet {D : PreDilator} {α : Ord} (x : D.Eval α) (i : Fin x.arity) :
    x.params i ∈ x.paramSet :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Strict order on `D.Eval α` (Freund Definition 2.3). -/
def lt {D : PreDilator} {α : Ord} (x y : D.Eval α) : Prop :=
  let S := x.paramSet ∪ y.paramSet
  D.map (factorEmb x.params S (fun i => Finset.mem_union_left _ (x.mem_paramSet i))) (ofT x.code) <
  D.map (factorEmb y.params S (fun i => Finset.mem_union_right _ (y.mem_paramSet i))) (ofT y.code)

theorem lt_iff_of_superset {D : PreDilator} {α : Ord} (x y : D.Eval α)
    (T : Finset α.ToType) (hx : ∀ i, x.params i ∈ T) (hy : ∀ i, y.params i ∈ T) :
    lt x y ↔
    D.map (factorEmb x.params T hx) (ofT x.code) <
    D.map (factorEmb y.params T hy) (ofT y.code) := by
  let S := x.paramSet ∪ y.paramSet
  have hST : S ⊆ T := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact hx i
    · rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact hy i
  have hxS : ∀ i, x.params i ∈ S := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
  have hyS : ∀ i, y.params i ∈ S := fun i => Finset.mem_union_right _ (y.mem_paramSet i)
  change D.map (factorEmb x.params S hxS) (ofT x.code) <
         D.map (factorEmb y.params S hyS) (ofT y.code) ↔ _
  rw [← (D.map (inclEmb S T hST)).lt_iff_lt, ← D.map_comp, ← D.map_comp,
      factorEmb_trans_inclEmb, factorEmb_trans_inclEmb]

theorem eq_of_map_eq {D : PreDilator} {α : Ord} (x y : D.Eval α)
    (T : Finset α.ToType) (hx : ∀ i, x.params i ∈ T) (hy : ∀ i, y.params i ∈ T)
    (heq : D.map (factorEmb x.params T hx) (ofT x.code) =
           D.map (factorEmb y.params T hy) (ofT y.code)) : x = y := by
  have hsupp : D.supp T.card (D.map (factorEmb x.params T hx) (ofT x.code)) =
               D.supp T.card (D.map (factorEmb y.params T hy) (ofT y.code)) :=
    congrArg (D.supp T.card) heq
  rw [D.supp_natural, D.supp_natural, x.isTrace, y.isTrace] at hsupp
  have hcard : x.arity = y.arity := by
    have := congrArg Finset.card hsupp
    simpa [Finset.card_map] using this
  cases x with | mk ax cx tx px =>
  cases y with | mk ay cy ty py =>
  dsimp only at hcard hx hy heq hsupp
  subst hcard
  have hfactor : factorEmb px T hx = factorEmb py T hy := by
    let Rx : Finset (Fin T.card) := Finset.univ.map (factorEmb px T hx).toEmbedding
    have hmem_y : ∀ a : Fin T.card, a ∈ Rx → a ∈ Finset.univ.map (factorEmb py T hy).toEmbedding := by
      intro a ha; exact hsupp ▸ ha
    have hmem_x : ∀ i : Fin ax, factorEmb py T hy i ∈ Rx := by
      intro i
      change factorEmb py T hy i ∈ Finset.univ.map (factorEmb px T hx).toEmbedding
      rw [hsupp]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let ex : Fin ax ≃o Rx :=
      { toFun := fun i => ⟨factorEmb px T hx i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        invFun := fun a => (Finset.mem_map.mp a.2).choose
        left_inv := fun i => (factorEmb px T hx).injective
          (Finset.mem_map.mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
        right_inv := fun a => Subtype.ext (Finset.mem_map.mp a.2).choose_spec.2
        map_rel_iff' := by intro i j; exact (factorEmb px T hx).le_iff_le }
    let ey : Fin ax ≃o Rx :=
      { toFun := fun i => ⟨factorEmb py T hy i, hmem_x i⟩
        invFun := fun a => (Finset.mem_map.mp (hmem_y a.1 a.2)).choose
        left_inv := fun i => (factorEmb py T hy).injective
          (Finset.mem_map.mp (hmem_y _ (hmem_x i))).choose_spec.2
        right_inv := fun a => Subtype.ext (Finset.mem_map.mp (hmem_y a.1 a.2)).choose_spec.2
        map_rel_iff' := by intro i j; exact (factorEmb py T hy).le_iff_le }
    have hexy : ex = ey := Subsingleton.elim ex ey
    ext i
    exact congrArg (fun a => a.1.1) (congrArg (fun e => e i) hexy)
  have hparams : px = py := by
    ext i
    have hi : factorEmb px T hx i = factorEmb py T hy i := congrArg (fun f => f i) hfactor
    have hval := congrArg (T.orderIsoOfFin rfl) hi
    simpa [factorEmb] using congrArg Subtype.val hval
  have hcode : cx = cy := by
    rw [hfactor] at heq
    have hof := (D.map (factorEmb py T hy)).injective heq
    exact Ordinal.ToType.mk.symm.injective hof
  subst hparams; subst hcode; rfl

instance instLinearOrder {D : PreDilator} {α : Ord} : LinearOrder (D.Eval α) where
  le x y := lt x y ∨ x = y
  lt := lt
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · let T := x.paramSet ∪ y.paramSet
        have hx : ∀ i, x.params i ∈ T := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
        have hy : ∀ i, y.params i ∈ T := fun i => Finset.mem_union_right _ (y.mem_paramSet i)
        rw [lt_iff_of_superset x y T hx hy] at h
        rw [lt_iff_of_superset y x T hy hx] at h'
        exact lt_asymm h h'
      · exact lt_irrefl _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact False.elim (hnot (Or.inr rfl))
  le_refl x := Or.inr rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | rfl
    · rcases hyz with hyz | rfl
      · left
        let T := x.paramSet ∪ y.paramSet ∪ z.paramSet
        have hx : ∀ i, x.params i ∈ T := fun i =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (x.mem_paramSet i))
        have hy : ∀ i, y.params i ∈ T := fun i =>
          Finset.mem_union_left _ (Finset.mem_union_right _ (y.mem_paramSet i))
        have hz : ∀ i, z.params i ∈ T := fun i =>
          Finset.mem_union_right _ (z.mem_paramSet i)
        rw [lt_iff_of_superset x y T hx hy] at hxy
        rw [lt_iff_of_superset y z T hy hz] at hyz
        rw [lt_iff_of_superset x z T hx hz]
        exact lt_trans hxy hyz
      · exact Or.inl hxy
    · exact hyz
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | rfl
      · let T := x.paramSet ∪ y.paramSet
        have hx : ∀ i, x.params i ∈ T := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
        have hy : ∀ i, y.params i ∈ T := fun i => Finset.mem_union_right _ (y.mem_paramSet i)
        rw [lt_iff_of_superset x y T hx hy] at hxy
        rw [lt_iff_of_superset y x T hy hx] at hyx
        exact False.elim (lt_asymm hxy hyx)
      · rfl
    · rfl
  le_total := by
    intro x y
    let T := x.paramSet ∪ y.paramSet
    have hx : ∀ i, x.params i ∈ T := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
    have hy : ∀ i, y.params i ∈ T := fun i => Finset.mem_union_right _ (y.mem_paramSet i)
    rcases lt_trichotomy
      (D.map (factorEmb x.params T hx) (ofT x.code))
      (D.map (factorEmb y.params T hy) (ofT y.code)) with h | h | h
    · exact Or.inl (Or.inl ((lt_iff_of_superset x y T hx hy).mpr h))
    · exact Or.inl (Or.inr (eq_of_map_eq x y T hx hy h))
    · exact Or.inr (Or.inl ((lt_iff_of_superset y x T hy hx).mpr h))
  toDecidableLE := Classical.decRel _

end Eval

/-- Functorial action `D̄(f) : D̄(α) ↪o D̄(β)` (Freund Definition 2.3). -/
def evalMap (D : PreDilator) {α β : Ord} (f : α.ToType ↪o β.ToType) :
    D.Eval α ↪o D.Eval β :=
  OrderEmbedding.ofStrictMono
    (fun x => ⟨x.arity, x.code, x.isTrace, x.params.trans f⟩)
    (by
      intro x y hxy
      let S := x.paramSet ∪ y.paramSet
      have hx : ∀ i, x.params i ∈ S := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
      have hy : ∀ i, y.params i ∈ S := fun i => Finset.mem_union_right _ (y.mem_paramSet i)
      have hx' : ∀ i, (x.params.trans f) i ∈ S.map f.toEmbedding :=
        fun i => Finset.mem_map.mpr ⟨x.params i, hx i, rfl⟩
      have hy' : ∀ i, (y.params.trans f) i ∈ S.map f.toEmbedding :=
        fun i => Finset.mem_map.mpr ⟨y.params i, hy i, rfl⟩
      show Eval.lt _ _
      rw [Eval.lt_iff_of_superset _ _ (S.map f.toEmbedding) hx' hy']
      rw [factorEmb_comp x.params f S hx, factorEmb_comp y.params f S hy]
      rw [D.map_comp, D.map_comp]
      rw [(D.map _).lt_iff_lt]
      exact (Eval.lt_iff_of_superset x y S hx hy).mp hxy)

@[simp] theorem evalMap_apply (D : PreDilator) {α β : Ord} (f : α.ToType ↪o β.ToType) (x : D.Eval α) :
    D.evalMap f x = ⟨x.arity, x.code, x.isTrace, x.params.trans f⟩ := rfl

theorem evalMap_refl (D : PreDilator) (α : Ord) (x : D.Eval α) :
    D.evalMap (RelEmbedding.refl (· ≤ ·)) x = x := by
  cases x; rfl

theorem evalMap_comp (D : PreDilator) {α β γ : Ord}
    (f : α.ToType ↪o β.ToType) (g : β.ToType ↪o γ.ToType) (x : D.Eval α) :
    D.evalMap (f.trans g) x = D.evalMap g (D.evalMap f x) := by
  cases x; rfl

end PreDilator

/-- Freund Definition 2.4: A dilator is a pre-dilator whose extension `D̄(α)` is well-founded
for every ordinal `α`. -/
structure Dilator extends PreDilator where
  wf : ∀ α : Ord, WellFounded ((· < ·) : toPreDilator.Eval α → toPreDilator.Eval α → Prop)

namespace Dilator

instance instWellFoundedLT (D : Dilator) (α : Ord) : WellFoundedLT (D.Eval α) :=
  ⟨D.wf α⟩

instance instIsWellOrder (D : Dilator) (α : Ord) : IsWellOrder (D.Eval α) (· < ·) :=
  ⟨⟩

/-- Freund Definition 2.5: The ordinal value `D(α) := type(D̄(α))`. -/
def ord (D : Dilator) (α : Ord) : Ord :=
  Ordinal.type ((· < ·) : D.Eval α → D.Eval α → Prop)

/-- Freund Definition 2.5: The unique order isomorphism `η_α : Iio (D(α)) ≃o D̄(α)`. -/
def eta (D : Dilator) (α : Ord) : Iio (D.ord α) ≃o D.Eval α :=
  let e := Ordinal.enum ((· < ·) : D.Eval α → D.Eval α → Prop)
  { toFun := fun x => e x
    invFun := fun y => e.symm y
    left_inv := fun x => e.symm_apply_apply x
    right_inv := fun y => e.apply_symm_apply y
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge h (e.map_rel_iff.mpr hlt)
      · intro h
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (e.map_rel_iff.mpr hlt) }

/-- Freund Definition 2.5: The functorial action `D(f) : Iio (D(α)) ↪o Iio (D(β))`. -/
def ordMap (D : Dilator) {α β : Ord} (f : α.ToType ↪o β.ToType) :
    Iio (D.ord α) ↪o Iio (D.ord β) :=
  (D.eta α).toOrderEmbedding.trans ((D.evalMap f).trans (D.eta β).symm.toOrderEmbedding)

theorem eta_ordMap (D : Dilator) {α β : Ord} (f : α.ToType ↪o β.ToType) (x : Iio (D.ord α)) :
    D.eta β (D.ordMap f x) = D.evalMap f (D.eta α x) := by
  simp [ordMap]

/-- Freund Definition 2.5: Support `supp_α(γ) : Finset Ord` for `γ < D(α)`. -/
def suppOrd (D : Dilator) (α : Ord) (γ : Iio (D.ord α)) : Finset Ord :=
  Finset.univ.image (fun i => (ofT ((D.eta α γ).params i)).1)

theorem mem_suppOrd_lt (D : Dilator) (α : Ord) (γ : Iio (D.ord α)) {x : Ord}
    (hx : x ∈ D.suppOrd α γ) : x < α := by
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact (ofT ((D.eta α γ).params i)).2

theorem mem_suppOrd_ordMap (D : Dilator) {α β : Ord} (f : α.ToType ↪o β.ToType)
    (x : Iio (D.ord α)) {z : Ord} (hz : z ∈ D.suppOrd β (D.ordMap f x)) :
    ∃ i : Fin (D.eta α x).arity, z = (ofT (f ((D.eta α x).params i))).1 := by
  unfold suppOrd at hz
  rw [D.eta_ordMap] at hz
  rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-- Freund Theorem 2.6(i): A Bachmann–Howard collapse `ϑ : Iio (D(α)) → Iio α`. -/
structure BachmannHowardCollapse (D : Dilator) (α : Ord) where
  theta : Iio (D.ord α) → Iio α
  mono : ∀ {γ δ : Iio (D.ord α)}, γ < δ →
    (∀ x ∈ D.suppOrd α γ, x < (theta δ).1) → theta γ < theta δ
  supp_lt : ∀ (γ : Iio (D.ord α)), ∀ x ∈ D.suppOrd α γ, x < (theta γ).1

/-- `α` is a Bachmann–Howard fixed point of `D` if a Bachmann–Howard collapse exists. -/
def BachmannHowardFixedPoint (D : Dilator) (α : Ord) : Prop :=
  Nonempty (BachmannHowardCollapse D α)

end Dilator

/-! ### 2. Normal Dilators, Normality, and Unique Global Representations (Freund §2, Defs 2.7–2.10, Lemma 2.9, Prop 2.11) -/

/-- Freund Definition 2.7: A normal pre-dilator `(D, supp, μ)`. -/
structure NormalPreDilator extends PreDilator where
  mu : ∀ (n : ℕ), Fin n → Iio (obj n)
  mu_natural : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (k : Fin m),
    map f (mu m k) = mu n (f k)
  mu_iff : ∀ (n : ℕ) (k : Fin n) (σ : Iio (obj n)),
    σ < mu n k ↔ ∀ i ∈ supp n σ, i < k

namespace NormalPreDilator

theorem supp_mu_one (D : NormalPreDilator) : D.supp 1 (D.mu 1 0) = Finset.univ := by
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot
  have hlt : D.mu 1 0 < D.mu 1 0 := (D.mu_iff 1 0 (D.mu 1 0)).mpr (by
    intro j hj
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    exact False.elim (hnot hj))
  exact lt_irrefl _ hlt

/-- Freund Definition 2.8: `μ̄_α : α.ToType → D̄(α)`. -/
def muEval (D : NormalPreDilator) (α : Ord) (γ : α.ToType) : D.Eval α where
  arity := 1
  code := toT (D.mu 1 0)
  isTrace := by rw [ofT_toT]; exact D.supp_mu_one
  params := OrderEmbedding.ofStrictMono (fun _ => γ) (fun a b h => by omega)

/-- Freund equation (2): `x < μ̄_α(δ) ↔ ∀ i, x.params i < δ`. -/
theorem lt_muEval_iff (D : NormalPreDilator) (α : Ord) (x : D.Eval α) (δ : α.ToType) :
    x < D.muEval α δ ↔ ∀ i, x.params i < δ := by
  let T := x.paramSet ∪ {δ}
  have hx : ∀ i, x.params i ∈ T := fun i => Finset.mem_union_left _ (x.mem_paramSet i)
  let pδ : Fin 1 ↪o α.ToType := OrderEmbedding.ofStrictMono (fun _ => δ) (fun a b h => by omega)
  have hδ : ∀ i : Fin 1, pδ i ∈ T := fun _ =>
    Finset.mem_union_right _ (Finset.mem_singleton_self δ)
  change PreDilator.Eval.lt x (D.muEval α δ) ↔ _
  rw [PreDilator.Eval.lt_iff_of_superset x (D.muEval α δ) T hx hδ]
  have hmu : D.map (factorEmb pδ T hδ) (ofT (toT (D.mu 1 0))) =
      D.mu T.card (factorEmb pδ T hδ 0) := by
    rw [ofT_toT, D.mu_natural]
  change D.map (factorEmb x.params T hx) (ofT x.code) <
      D.map (factorEmb pδ T hδ) (ofT (toT (D.mu 1 0))) ↔ _
  rw [hmu, D.mu_iff, D.supp_natural, x.isTrace]
  constructor
  · intro h i
    have hlt : factorEmb x.params T hx i < factorEmb pδ T hδ 0 :=
      h _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hval := (T.orderIsoOfFin rfl).lt_iff_lt.mpr hlt
    simpa [factorEmb, pδ] using hval
  · intro h j hj
    rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
    rw [← (T.orderIsoOfFin rfl).lt_iff_lt]
    simpa [factorEmb, pδ] using h i

theorem evalMap_muEval (D : NormalPreDilator) {α β : Ord} (f : α.ToType ↪o β.ToType) (δ : α.ToType) :
    D.evalMap f (D.muEval α δ) = D.muEval β (f δ) := by
  rw [PreDilator.evalMap_apply]
  unfold muEval
  congr 1

end NormalPreDilator

/-- A normal dilator: a `NormalPreDilator` whose extension `D̄(α)` is well-founded for every `α`. -/
structure NormalDilator extends NormalPreDilator where
  wf : ∀ α : Ord, WellFounded ((· < ·) : toPreDilator.Eval α → toPreDilator.Eval α → Prop)

namespace NormalDilator

@[reducible] def toDilator (D : NormalDilator) : Dilator :=
  ⟨D.toPreDilator, D.wf⟩

/-- Freund Definition 2.8: `μ_α : Iio α → Iio (D(α))`. -/
def muOrd (D : NormalDilator) (α : Ord) (δ : Iio α) : Iio (D.toDilator.ord α) :=
  (D.toDilator.eta α).symm (D.muEval α (toT δ))

/-- Freund equation (3): `γ < μ_α(δ) ↔ supp_α(γ) ⊆ Iio δ`. -/
theorem lt_muOrd_iff (D : NormalDilator) (α : Ord) (γ : Iio (D.toDilator.ord α)) (δ : Iio α) :
    γ < D.muOrd α δ ↔ ∀ x ∈ D.toDilator.suppOrd α γ, x < δ.1 := by
  unfold muOrd
  rw [← (D.toDilator.eta α).lt_iff_lt, OrderIso.apply_symm_apply, D.lt_muEval_iff]
  constructor
  · intro h x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Subtype.mk_lt_mk.mp (ofT_lt_iff.mpr (h i) |> fun h' => by simpa using h')
  · intro h i
    have hi : (ofT ((D.toDilator.eta α γ).params i)).1 ∈ D.toDilator.suppOrd α γ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact ofT_lt_iff.mp (by simpa [Subtype.mk_lt_mk] using h _ hi)

/-- Helper: pull back an `Eval β` element whose parameters all lie `< α` to `Eval α`. -/
def pullEval (D : NormalDilator) {α β : Ord} (e : D.Eval β)
    (he : ∀ i, (ofT (e.params i)).1 < α) : D.Eval α where
  arity := e.arity
  code := e.code
  isTrace := e.isTrace
  params := OrderEmbedding.ofStrictMono
    (fun i => toT ⟨(ofT (e.params i)).1, he i⟩)
    (fun _ _ hij => toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (ofT_lt_iff.mpr (e.params.lt_iff_lt.mpr hij))))

theorem evalMap_pullEval (D : NormalDilator) {α β : Ord} (hαβ : α ≤ β) (e : D.Eval β)
    (he : ∀ i, (ofT (e.params i)).1 < α) :
    D.evalMap (inclToType hαβ) (D.pullEval e he) = e := by
  rw [PreDilator.evalMap_apply]
  cases e with | mk ar cd tr ps =>
  unfold pullEval
  congr 1
  ext i
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  change (ofT (inclToType hαβ (toT ⟨(ofT (ps i)).1, he i⟩))).1 = (ofT (ps i)).1
  rw [ofT_inclToType, ofT_toT]

/-- For `α < β`, the inclusion `D(ι_α^β)` fixes every ordinal `< D(α)`. -/
theorem ordMap_incl_val (D : NormalDilator) {α β : Ord} (hαβ : α < β)
    (x : Iio (D.toDilator.ord α)) :
    (D.toDilator.ordMap (inclToType hαβ.le) x).1 = x.1 := by
  obtain ⟨ξ, hξ⟩ := x
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hord_lt : D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ < D.muOrd β ⟨α, hαβ⟩ := by
        rw [D.lt_muOrd_iff]
        intro z hz
        rcases D.toDilator.mem_suppOrd_ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ hz with ⟨i, rfl⟩
        rw [ofT_inclToType]
        exact (ofT ((D.toDilator.eta α ⟨ξ, hξ⟩).params i)).2
      let y : Iio (D.toDilator.ord β) :=
        ⟨ξ, lt_trans hgt (show (D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩).1 < D.toDilator.ord β
          from (D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩).2)⟩
      have hy_lt_mu : y < D.muOrd β ⟨α, hαβ⟩ := lt_trans (Subtype.mk_lt_mk.mpr hgt) hord_lt
      have hy_supp : ∀ i, (ofT ((D.toDilator.eta β y).params i)).1 < α := fun i =>
        (D.lt_muOrd_iff β y ⟨α, hαβ⟩).mp hy_lt_mu _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      let x' : Iio (D.toDilator.ord α) :=
        (D.toDilator.eta α).symm (D.pullEval (D.toDilator.eta β y) hy_supp)
      have hx'_map : D.toDilator.ordMap (inclToType hαβ.le) x' = y := by
        apply (D.toDilator.eta β).injective
        rw [D.toDilator.eta_ordMap]
        simp only [x', OrderIso.apply_symm_apply]
        exact D.evalMap_pullEval hαβ.le (D.toDilator.eta β y) hy_supp
      have hx'_lt : x'.1 < ξ := by
        have : D.toDilator.ordMap (inclToType hαβ.le) x' <
               D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ := by
          rw [hx'_map]; exact Subtype.mk_lt_mk.mpr hgt
        exact Subtype.mk_lt_mk.mp ((D.toDilator.ordMap (inclToType hαβ.le)).lt_iff_lt.mp this)
      have hih := ih x'.1 hx'_lt x'.2
      have hxeq : ξ = x'.1 := by
        have : y.1 = x'.1 := by rw [← hx'_map]; exact hih
        exact this
      exact lt_irrefl ξ (hxeq ▸ hx'_lt)
    · by_contra hlt
      push Not at hlt
      let ζ := (D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩).1
      have hζ_lt : ζ < ξ := hlt
      have hih := ih ζ hζ_lt (lt_trans hζ_lt hξ)
      have hlt_map : D.toDilator.ordMap (inclToType hαβ.le) ⟨ζ, lt_trans hζ_lt hξ⟩ <
                     D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ :=
        (D.toDilator.ordMap (inclToType hαβ.le)).lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hζ_lt)
      have : ζ < ζ := by
        have h1 : (D.toDilator.ordMap (inclToType hαβ.le) ⟨ζ, lt_trans hζ_lt hξ⟩).1 < ζ :=
          Subtype.mk_lt_mk.mp hlt_map
        rwa [hih] at h1
      exact lt_irrefl _ this

/-- For `α < β`, `D(α) = μ_β(α) < D(β)`. -/
theorem ord_eq_muOrd (D : NormalDilator) {α β : Ord} (hαβ : α < β) :
    D.toDilator.ord α = (D.muOrd β ⟨α, hαβ⟩).1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    let ξ := (D.muOrd β ⟨α, hαβ⟩).1
    have hξ : ξ < D.toDilator.ord α := hgt
    have hval := D.ordMap_incl_val hαβ ⟨ξ, hξ⟩
    have hlt : D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ < D.muOrd β ⟨α, hαβ⟩ := by
      rw [D.lt_muOrd_iff]
      intro z hz
      rcases D.toDilator.mem_suppOrd_ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩ hz with ⟨i, rfl⟩
      rw [ofT_inclToType]
      exact (ofT ((D.toDilator.eta α ⟨ξ, hξ⟩).params i)).2
    have : ξ < ξ := by
      have h1 : (D.toDilator.ordMap (inclToType hαβ.le) ⟨ξ, hξ⟩).1 < ξ := Subtype.mk_lt_mk.mp hlt
      rwa [hval] at h1
    exact lt_irrefl _ this
  · by_contra hlt
    push Not at hlt
    let y : Iio (D.toDilator.ord β) :=
      ⟨D.toDilator.ord α, lt_trans hlt (show (D.muOrd β ⟨α, hαβ⟩).1 < D.toDilator.ord β from (D.muOrd β ⟨α, hαβ⟩).2)⟩
    have hy_lt : y < D.muOrd β ⟨α, hαβ⟩ := Subtype.mk_lt_mk.mpr hlt
    have hy_supp : ∀ i, (ofT ((D.toDilator.eta β y).params i)).1 < α := fun i =>
      (D.lt_muOrd_iff β y ⟨α, hαβ⟩).mp hy_lt _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    let x' : Iio (D.toDilator.ord α) :=
      (D.toDilator.eta α).symm (D.pullEval (D.toDilator.eta β y) hy_supp)
    have hx'_map : D.toDilator.ordMap (inclToType hαβ.le) x' = y := by
      apply (D.toDilator.eta β).injective
      rw [D.toDilator.eta_ordMap]
      simp only [x', OrderIso.apply_symm_apply]
      exact D.evalMap_pullEval hαβ.le (D.toDilator.eta β y) hy_supp
    have hval := D.ordMap_incl_val hαβ x'
    rw [hx'_map] at hval
    have hxeq : D.toDilator.ord α = x'.1 := hval
    have hlt' : x'.1 < D.toDilator.ord α := x'.2
    rw [← hxeq] at hlt'
    exact lt_irrefl _ hlt'

theorem ord_strictMono (D : NormalDilator) : StrictMono D.toDilator.ord := by
  intro α β hαβ
  rw [D.ord_eq_muOrd hαβ]
  exact (D.muOrd β ⟨α, hαβ⟩).2

/-- `α ↦ D(α)` is a normal function on `Ord` (Freund §2, p. 7). -/
theorem ord_isNormal (D : NormalDilator) : Order.IsNormal D.toDilator.ord := by
  rw [Order.isNormal_iff]
  refine ⟨D.ord_strictMono, ?_⟩
  intro o ho a ha
  by_contra hlt
  push Not at hlt
  let y : Iio (D.toDilator.ord o) := ⟨a, hlt⟩
  let S := D.toDilator.suppOrd o y
  have hS_lt : ∀ x ∈ S, x < o := fun x hx => D.toDilator.mem_suppOrd_lt o y hx
  let δ : Ord := S.sup (fun x => Order.succ x)
  have hδ_lt : δ < o := by
    rw [Finset.sup_lt_iff (Order.IsSuccLimit.bot_lt ho)]
    intro x hx
    exact Order.IsSuccLimit.succ_lt ho (hS_lt x hx)
  have hy_lt : y < D.muOrd o ⟨δ, hδ_lt⟩ := by
    rw [D.lt_muOrd_iff]
    intro x hx
    exact lt_of_lt_of_le (Order.lt_succ x) (Finset.le_sup (f := fun x => Order.succ x) hx)
  have ha_lt : a < D.toDilator.ord δ := by
    rw [D.ord_eq_muOrd hδ_lt]
    exact Subtype.mk_lt_mk.mp hy_lt
  exact not_lt_of_ge (ha δ hδ_lt) ha_lt

theorem le_ord (D : NormalDilator) (α : Ord) : α ≤ D.toDilator.ord α :=
  D.ord_strictMono.id_le α

theorem lt_ord_succ (D : NormalDilator) (α : Ord) : α < D.toDilator.ord (α + 1) :=
  lt_of_le_of_lt (D.le_ord α) (D.ord_strictMono (Order.lt_succ α))

/-- Global representation `(σ; γ₀, ..., γ_{n-1})_D` (Freund Definition 2.10). -/
structure Rep (D : NormalDilator) where
  arity : ℕ
  code : (D.obj arity).ToType
  isTrace : D.supp arity (ofT code) = Finset.univ
  params : Fin arity ↪o Ord

/-- Convert `D.Eval α` to a global `Rep`. -/
def evalToRep (D : NormalDilator) {α : Ord} (e : D.Eval α) : D.Rep where
  arity := e.arity
  code := e.code
  isTrace := e.isTrace
  params := OrderEmbedding.ofStrictMono
    (fun i => (ofT (e.params i)).1)
    (fun _ _ hij => Subtype.mk_lt_mk.mp (ofT_lt_iff.mpr (e.params.lt_iff_lt.mpr hij)))

/-- Freund Lemma 2.9: `evalToRep (η_α γ)` is independent of `α` with `γ < D(α)`. -/
theorem evalToRep_eta_indep (D : NormalDilator) {α β γ : Ord}
    (hα : γ < D.toDilator.ord α) (hβ : γ < D.toDilator.ord β) :
    D.evalToRep (D.toDilator.eta α ⟨γ, hα⟩) = D.evalToRep (D.toDilator.eta β ⟨γ, hβ⟩) := by
  suffices hle : ∀ {α₁ α₂ : Ord} (h₁₂ : α₁ < α₂) (h₁ : γ < D.toDilator.ord α₁) (h₂ : γ < D.toDilator.ord α₂),
      D.evalToRep (D.toDilator.eta α₁ ⟨γ, h₁⟩) = D.evalToRep (D.toDilator.eta α₂ ⟨γ, h₂⟩) by
    rcases lt_trichotomy α β with h | rfl | h
    · exact hle h hα hβ
    · rfl
    · exact (hle h hβ hα).symm
  intro α₁ α₂ h₁₂ h₁ h₂
  have hmap : D.toDilator.ordMap (inclToType h₁₂.le) ⟨γ, h₁⟩ = ⟨γ, h₂⟩ :=
    Subtype.ext (D.ordMap_incl_val h₁₂ ⟨γ, h₁⟩)
  have heta : D.toDilator.eta α₂ ⟨γ, h₂⟩ =
      D.evalMap (inclToType h₁₂.le) (D.toDilator.eta α₁ ⟨γ, h₁⟩) := by
    rw [← hmap, D.toDilator.eta_ordMap]
  rw [heta, PreDilator.evalMap_apply]
  unfold evalToRep
  congr 1
  ext i
  simp [RelEmbedding.trans_apply]

/-- Freund Definition 2.10 & Proposition 2.11: The unique global representation `rep γ` of any ordinal `γ`. -/
def rep (D : NormalDilator) (γ : Ord) : D.Rep :=
  D.evalToRep (D.toDilator.eta (γ + 1) ⟨γ, D.lt_ord_succ γ⟩)

theorem evalToRep_eta_eq_rep (D : NormalDilator) {α γ : Ord} (h : γ < D.toDilator.ord α) :
    D.evalToRep (D.toDilator.eta α ⟨γ, h⟩) = D.rep γ :=
  D.evalToRep_eta_indep h (D.lt_ord_succ γ)

theorem evalToRep_injective (D : NormalDilator) (α : Ord) :
    Function.Injective (D.evalToRep (α := α)) := by
  intro e₁ e₂ he
  cases e₁ with | mk a₁ c₁ t₁ p₁ =>
  cases e₂ with | mk a₂ c₂ t₂ p₂ =>
  unfold evalToRep at he
  have ha : a₁ = a₂ := congrArg Rep.arity he
  subst ha
  simp only [Rep.mk.injEq, heq_eq_eq, true_and] at he
  rcases he with ⟨rfl, hp⟩
  have hp' : p₁ = p₂ := by
    ext i
    have hi : (ofT (p₁ i)).1 = (ofT (p₂ i)).1 := congrArg (fun f : Fin a₁ ↪o Ord => f i) hp
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext hi)
  subst hp'; rfl

/-- Freund Proposition 2.11 (uniqueness): distinct ordinals have distinct representations. -/
theorem rep_injective (D : NormalDilator) : Function.Injective D.rep := by
  intro γ₁ γ₂ h
  let α := max γ₁ γ₂ + 1
  have h₁ : γ₁ < D.toDilator.ord α := lt_of_le_of_lt (le_max_left γ₁ γ₂) (D.lt_ord_succ _)
  have h₂ : γ₂ < D.toDilator.ord α := lt_of_le_of_lt (le_max_right γ₁ γ₂) (D.lt_ord_succ _)
  have he : D.evalToRep (D.toDilator.eta α ⟨γ₁, h₁⟩) = D.evalToRep (D.toDilator.eta α ⟨γ₂, h₂⟩) := by
    rw [D.evalToRep_eta_eq_rep h₁, D.evalToRep_eta_eq_rep h₂, h]
  exact congrArg Subtype.val ((D.toDilator.eta α).injective (D.evalToRep_injective α he))

theorem suppOrd_eq_rep_image (D : NormalDilator) {α γ : Ord} (h : γ < D.toDilator.ord α) :
    D.toDilator.suppOrd α ⟨γ, h⟩ = Finset.univ.image (fun i => (D.rep γ).params i) := by
  have hrep := D.evalToRep_eta_eq_rep h
  change Finset.univ.image (fun i => (D.evalToRep (D.toDilator.eta α ⟨γ, h⟩)).params i) = _
  rw [hrep]

/-- Freund Proposition 2.11 (support bound): `γ < D(α) ↔ ∀ i, (rep γ).params i < α`. -/
theorem lt_ord_iff_rep (D : NormalDilator) (γ α : Ord) :
    γ < D.toDilator.ord α ↔ ∀ i, (D.rep γ).params i < α := by
  let β := max γ α + 1
  have hγ : γ < D.toDilator.ord β := lt_of_le_of_lt (le_max_left γ α) (D.lt_ord_succ _)
  have hαβ : α < β := lt_of_le_of_lt (le_max_right γ α) (Order.lt_succ _)
  rw [D.ord_eq_muOrd hαβ]
  change (⟨γ, hγ⟩ : Iio (D.toDilator.ord β)) < D.muOrd β ⟨α, hαβ⟩ ↔ _
  rw [D.lt_muOrd_iff, D.suppOrd_eq_rep_image hγ]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Existence of an ordinal with a given `Rep` (Freund Prop 2.11, converse). -/
def ofRep (D : NormalDilator) (r : D.Rep) : Ord :=
  let α := Finset.univ.sup (fun i => Order.succ (r.params i))
  let p : Fin r.arity ↪o α.ToType :=
    OrderEmbedding.ofStrictMono
      (fun i => toT ⟨r.params i, lt_of_lt_of_le (Order.lt_succ (r.params i))
        (Finset.le_sup (f := fun j => Order.succ (r.params j)) (Finset.mem_univ i))⟩)
      (fun _ _ hij => toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (r.params.lt_iff_lt.mpr hij)))
  let e : D.Eval α := ⟨r.arity, r.code, r.isTrace, p⟩
  ((D.toDilator.eta α).symm e).1

theorem rep_ofRep (D : NormalDilator) (r : D.Rep) : D.rep (D.ofRep r) = r := by
  unfold ofRep
  set α := Finset.univ.sup (fun i => Order.succ (r.params i))
  set p : Fin r.arity ↪o α.ToType :=
    OrderEmbedding.ofStrictMono
      (fun i => toT ⟨r.params i, lt_of_lt_of_le (Order.lt_succ (r.params i))
        (Finset.le_sup (f := fun j => Order.succ (r.params j)) (Finset.mem_univ i))⟩)
      (fun _ _ hij => toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (r.params.lt_iff_lt.mpr hij)))
  set e : D.Eval α := ⟨r.arity, r.code, r.isTrace, p⟩
  have hlt : ((D.toDilator.eta α).symm e).1 < D.toDilator.ord α := ((D.toDilator.eta α).symm e).2
  rw [← D.evalToRep_eta_eq_rep hlt]
  simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
  unfold evalToRep
  cases r with | mk ar cd tr ps =>
  congr 1
  ext i
  change (ofT (p i)).1 = ps i
  simp [p]

theorem ofRep_rep (D : NormalDilator) (γ : Ord) : D.ofRep (D.rep γ) = γ :=
  D.rep_injective (D.rep_ofRep (D.rep γ))

end NormalDilator


/-! ### 3. Relativized `Σ₁`-Elementarity `≤₁^D` (Freund §2, Def 2.12 & Prop 2.13 (i) ↔ (iii)) -/

namespace NormalDilator

/-- The `(n + 1)`-ary relation `γ ≃ (σ; ps 0, ..., ps (n-1))_D` of language `L_D`. -/
def RepAt (D : NormalDilator) (γ : Ord) (n : ℕ) (σ : (D.obj n).ToType) (ps : Fin n → Ord) : Prop :=
  ∃ h : (D.rep γ).arity = n,
    HEq (D.rep γ).code σ ∧ ∀ i : Fin (D.rep γ).arity, (D.rep γ).params i = ps (Fin.cast h i)

theorem repAt_self (D : NormalDilator) (γ : Ord) :
    D.RepAt γ (D.rep γ).arity (D.rep γ).code (fun i => (D.rep γ).params i) :=
  ⟨rfl, HEq.rfl, fun _ => rfl⟩

theorem repAt_eq_of_repAt (D : NormalDilator) {γ : Ord} {n₁ n₂ : ℕ}
    {σ₁ : (D.obj n₁).ToType} {σ₂ : (D.obj n₂).ToType}
    {ps₁ : Fin n₁ → Ord} {ps₂ : Fin n₂ → Ord}
    (h₁ : D.RepAt γ n₁ σ₁ ps₁) (h₂ : D.RepAt γ n₂ σ₂ ps₂) :
    ∃ hn : n₁ = n₂, HEq σ₁ σ₂ ∧ ∀ i : Fin n₁, ps₁ i = ps₂ (Fin.cast hn i) := by
  rcases h₁ with ⟨hn₁, hσ₁, hp₁⟩
  rcases h₂ with ⟨hn₂, hσ₂, hp₂⟩
  subst hn₁; subst hn₂
  refine ⟨rfl, hσ₁.symm.trans hσ₂, ?_⟩
  intro i
  exact (hp₁ i).symm.trans (hp₂ i)

theorem eq_of_repAt (D : NormalDilator) {γ₁ γ₂ : Ord} {n : ℕ}
    {σ : (D.obj n).ToType} {ps : Fin n → Ord}
    (h₁ : D.RepAt γ₁ n σ ps) (h₂ : D.RepAt γ₂ n σ ps) : γ₁ = γ₂ := by
  apply D.rep_injective
  unfold RepAt at h₁ h₂
  generalize D.rep γ₁ = r₁ at h₁ ⊢
  generalize D.rep γ₂ = r₂ at h₂ ⊢
  rcases r₁ with ⟨a₁, c₁, t₁, p₁⟩
  rcases r₂ with ⟨a₂, c₂, t₂, p₂⟩
  rcases h₁ with ⟨hn₁, hσ₁, hp₁⟩
  rcases h₂ with ⟨hn₂, hσ₂, hp₂⟩
  dsimp only at hn₁ hn₂ hσ₁ hσ₂ hp₁ hp₂
  subst hn₁; subst hn₂
  have hc : c₁ = c₂ := eq_of_heq (hσ₁.trans hσ₂.symm)
  subst hc
  have hp : p₁ = p₂ := by
    ext i
    exact (hp₁ i).trans (hp₂ i).symm
  subst hp
  rfl

/-- An `L_D`-isomorphism on a finite set `S` relative to a binary relation `R`. -/
def IsLDIso (D : NormalDilator) (R : Ord → Ord → Prop) (S : Finset Ord) (f : Ord → Ord) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, f x ≤ f y ↔ x ≤ y) ∧
  (∀ x ∈ S, ∀ y ∈ S, R (f x) (f y) ↔ R x y) ∧
  (∀ x ∈ S, ∀ (n : ℕ) (σ : (D.obj n).ToType) (ps : Fin n → Ord),
    (∀ i, ps i ∈ S) → (D.RepAt x n σ ps ↔ D.RepAt (f x) n σ (fun i => f (ps i))))

/-- One-way `L_D`-homomorphism on a finite set `S` (Freund Proposition 2.13(iii)). -/
def IsLDHom (D : NormalDilator) (R : Ord → Ord → Prop) (S : Finset Ord) (f : Ord → Ord) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, f x ≤ f y ↔ x ≤ y) ∧
  (∀ x ∈ S, ∀ y ∈ S, R (f x) (f y) ↔ R x y) ∧
  (∀ x ∈ S, ∀ (n : ℕ) (σ : (D.obj n).ToType) (ps : Fin n → Ord),
    (∀ i, ps i ∈ S) → (D.RepAt x n σ ps → D.RepAt (f x) n σ (fun i => f (ps i))))

theorem IsLDIso.toHom {D : NormalDilator} {R : Ord → Ord → Prop} {S : Finset Ord} {f : Ord → Ord}
    (h : D.IsLDIso R S f) : D.IsLDHom R S f :=
  ⟨h.1, h.2.1, fun x hx n σ ps hps hrep => (h.2.2 x hx n σ ps hps).mp hrep⟩

theorem IsLDIso.mono_subset {D : NormalDilator} {R : Ord → Ord → Prop} {S T : Finset Ord}
    {f : Ord → Ord} (h : D.IsLDIso R T f) (hST : S ⊆ T) : D.IsLDIso R S f :=
  ⟨fun x hx y hy => h.1 x (hST hx) y (hST hy),
   fun x hx y hy => h.2.1 x (hST hx) y (hST hy),
   fun x hx n σ ps hps => h.2.2 x (hST hx) n σ ps (fun i => hST (hps i))⟩

theorem IsLDIso.injOn {D : NormalDilator} {R : Ord → Ord → Prop} {S : Finset Ord} {f : Ord → Ord}
    (h : D.IsLDIso R S f) {x y : Ord} (hx : x ∈ S) (hy : y ∈ S) (hf : f x = f y) : x = y :=
  le_antisymm ((h.1 x hx y hy).mp (le_of_eq hf)) ((h.1 y hy x hx).mp (le_of_eq hf.symm))

theorem IsLDHom.injOn {D : NormalDilator} {R : Ord → Ord → Prop} {S : Finset Ord} {f : Ord → Ord}
    (h : D.IsLDHom R S f) {x y : Ord} (hx : x ∈ S) (hy : y ∈ S) (hf : f x = f y) : x = y :=
  le_antisymm ((h.1 x hx y hy).mp (le_of_eq hf)) ((h.1 y hy x hx).mp (le_of_eq hf.symm))

/-- A finite set `S` is closed under representations if every parameter of every `x ∈ S` lies in `S`. -/
def IsRepClosed (D : NormalDilator) (S : Finset Ord) : Prop :=
  ∀ x ∈ S, ∀ i : Fin (D.rep x).arity, (D.rep x).params i ∈ S

/-- On a closed finite set, one-way `IsLDHom` upgrades to full `IsLDIso` (Freund Prop 2.13 proof). -/
theorem IsLDHom.toIso_of_closed {D : NormalDilator} {R : Ord → Ord → Prop} {S : Finset Ord}
    {f : Ord → Ord} (h : D.IsLDHom R S f) (hclosed : D.IsRepClosed S) : D.IsLDIso R S f := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx n σ ps hps
  refine ⟨h.2.2 x hx n σ ps hps, ?_⟩
  intro hfx
  have hself : D.RepAt (f x) (D.rep x).arity (D.rep x).code (fun i => f ((D.rep x).params i)) :=
    h.2.2 x hx (D.rep x).arity (D.rep x).code (fun i => (D.rep x).params i) (hclosed x hx) (D.repAt_self x)
  rcases D.repAt_eq_of_repAt hself hfx with ⟨hn, hσ, hpf⟩
  refine ⟨hn, hσ, ?_⟩
  intro i
  exact h.injOn (hclosed x hx i) (hps (Fin.cast hn i)) (hpf i)

/-- Finite syntactic closure `cl(γ)` (Freund Prop 2.13, p. 11). -/
def cl (D : NormalDilator) : Ord → Finset Ord :=
  Ordinal.lt_wf.fix (fun γ rec =>
    insert γ ((Finset.univ.filter (fun i : Fin (D.rep γ).arity => (D.rep γ).params i < γ)).biUnion
      (fun i => if h : (D.rep γ).params i < γ then rec ((D.rep γ).params i) h else ∅)))

theorem cl_eq (D : NormalDilator) (γ : Ord) :
    D.cl γ = insert γ ((Finset.univ.filter (fun i : Fin (D.rep γ).arity => (D.rep γ).params i < γ)).biUnion
      (fun i => D.cl ((D.rep γ).params i))) := by
  conv_lhs => unfold cl; rw [WellFounded.fix_eq]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  have hlt : (D.rep γ).params i < γ := (Finset.mem_filter.mp hi).2
  simp [hlt, cl]

theorem mem_cl_self (D : NormalDilator) (γ : Ord) : γ ∈ D.cl γ := by
  rw [D.cl_eq]; exact Finset.mem_insert_self _ _

theorem cl_le (D : NormalDilator) (γ : Ord) : ∀ x ∈ D.cl γ, x ≤ γ := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro x hx
    rw [D.cl_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      have hlt : (D.rep γ).params i < γ := (Finset.mem_filter.mp hi).2
      exact le_trans (ih _ hlt x hxi) hlt.le

theorem cl_closed (D : NormalDilator) (γ : Ord) : D.IsRepClosed (D.cl γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro x hx i
    rw [D.cl_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hle : (D.rep x).params i ≤ x := by
        have hlt : (D.rep x).params i < x + 1 := (D.lt_ord_iff_rep x (x + 1)).mp (D.lt_ord_succ x) i
        exact Order.le_of_lt_succ hlt
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; exact D.mem_cl_self x
      · rw [D.cl_eq]
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, D.mem_cl_self _⟩
    · rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      have hlt : (D.rep γ).params j < γ := (Finset.mem_filter.mp hj).2
      have hmem := ih _ hlt x hxj i
      rw [D.cl_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)

/-- Finite closure `Cl(Z)` of a finite set `Z` (Freund Prop 2.13, p. 11). -/
def Cl (D : NormalDilator) (Z : Finset Ord) : Finset Ord :=
  Z.biUnion D.cl

theorem subset_Cl (D : NormalDilator) (Z : Finset Ord) : Z ⊆ D.Cl Z :=
  fun x hx => Finset.mem_biUnion.mpr ⟨x, hx, D.mem_cl_self x⟩

theorem Cl_closed (D : NormalDilator) (Z : Finset Ord) : D.IsRepClosed (D.Cl Z) := by
  intro x hx i
  rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxz⟩
  exact Finset.mem_biUnion.mpr ⟨z, hz, D.cl_closed z x hxz i⟩

theorem Cl_lt (D : NormalDilator) {Z : Finset Ord} {β : Ord} (hZ : ∀ z ∈ Z, z < β) :
    ∀ x ∈ D.Cl Z, x < β := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxz⟩
  exact lt_of_le_of_lt (D.cl_le z x hxz) (hZ z hz)

/-- Recursive step for Freund Definition 2.12 (`α ≤₁^D β`). -/
def le1Step (D : NormalDilator) (β : Ord) (prev : ∀ γ < β, Ord → Prop) (α : Ord) : Prop :=
  α ≤ β ∧
  ∀ (X Y : Finset Ord), (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
    ∃ f : Ord → Ord,
      (∀ x ∈ X, f x = x) ∧
      (∀ y ∈ Y, f y < α) ∧
      D.IsLDIso (fun a b => ∃ hb : b < β, prev b hb a) (X ∪ Y) f

/-- Freund Definition 2.12: Relativized `Σ₁`-elementarity `α ≤₁^D β`. -/
def le1 (D : NormalDilator) (α β : Ord) : Prop :=
  Ordinal.lt_wf.fix (D.le1Step) β α

/-- Unfolded characterization of `α ≤₁^D β` (Freund Definition 2.12). -/
theorem le1_iff (D : NormalDilator) (α β : Ord) :
    D.le1 α β ↔
    α ≤ β ∧
    ∀ (X Y : Finset Ord), (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
      ∃ f : Ord → Ord,
        (∀ x ∈ X, f x = x) ∧
        (∀ y ∈ Y, f y < α) ∧
        D.IsLDIso (D.le1) (X ∪ Y) f := by
  conv_lhs => unfold le1; rw [WellFounded.fix_eq]
  unfold le1Step
  refine and_congr_right fun hαβ => ?_
  constructor
  · intro h X Y hX hY
    rcases h X Y hX hY with ⟨f, hfX, hfY, hiso⟩
    refine ⟨f, hfX, hfY, hiso.1, ?_, hiso.2.2⟩
    intro x hx y hy
    have hyβ : y < β := by
      rcases Finset.mem_union.mp hy with hy | hy
      · exact lt_of_lt_of_le (hX y hy) hαβ
      · exact (hY y hy).2
    have hfyβ : f y < β := by
      rcases Finset.mem_union.mp hy with hy | hy
      · rw [hfX y hy]; exact lt_of_lt_of_le (hX y hy) hαβ
      · exact lt_of_lt_of_le (hfY y hy) hαβ
    have hR := hiso.2.1 x hx y hy
    simp only [le1, hyβ, hfyβ, exists_true_left] at hR ⊢
    exact hR
  · intro h X Y hX hY
    rcases h X Y hX hY with ⟨f, hfX, hfY, hiso⟩
    refine ⟨f, hfX, hfY, hiso.1, ?_, hiso.2.2⟩
    intro x hx y hy
    have hyβ : y < β := by
      rcases Finset.mem_union.mp hy with hy | hy
      · exact lt_of_lt_of_le (hX y hy) hαβ
      · exact (hY y hy).2
    have hfyβ : f y < β := by
      rcases Finset.mem_union.mp hy with hy | hy
      · rw [hfX y hy]; exact lt_of_lt_of_le (hX y hy) hαβ
      · exact lt_of_lt_of_le (hfY y hy) hαβ
    have hR := hiso.2.1 x hx y hy
    simp only [le1, hyβ, hfyβ, exists_true_left] at hR ⊢
    exact hR

theorem le1_le {D : NormalDilator} {α β : Ord} (h : D.le1 α β) : α ≤ β :=
  ((D.le1_iff α β).mp h).1

theorem le1_refl (D : NormalDilator) (α : Ord) : D.le1 α α := by
  rw [D.le1_iff]
  refine ⟨le_rfl, fun X Y _ hY => ⟨id, fun _ _ => rfl, ?_, ?_⟩⟩
  · intro y hy; exact False.elim (not_lt_of_ge (hY y hy).1 (hY y hy).2)
  · exact ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩

theorem le1_trans {D : NormalDilator} {α β γ : Ord} (h₁ : D.le1 α β) (h₂ : D.le1 β γ) :
    D.le1 α γ := by
  have hαβ := D.le1_le h₁
  have hβγ := D.le1_le h₂
  rw [D.le1_iff]
  refine ⟨le_trans hαβ hβγ, fun X Y hX hY => ?_⟩
  let X₁ := X ∪ Y.filter (fun y => y < β)
  let Y₁ := Y.filter (fun y => β ≤ y)
  have hX₁ : ∀ x ∈ X₁, x < β := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact lt_of_lt_of_le (hX x hx) hαβ
    · exact (Finset.mem_filter.mp hx).2
  have hY₁ : ∀ y ∈ Y₁, β ≤ y ∧ y < γ := fun y hy =>
    ⟨(Finset.mem_filter.mp hy).2, (hY y (Finset.mem_filter.mp hy).1).2⟩
  rcases ((D.le1_iff β γ).mp h₂).2 X₁ Y₁ hX₁ hY₁ with ⟨f₁, hf₁X, hf₁Y, hiso₁⟩
  have hXY_eq : X ∪ Y = X₁ ∪ Y₁ := by
    ext z; simp only [X₁, Y₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Or.inl hz)
      · rcases lt_or_ge z β with hlt | hge
        · exact Or.inl (Or.inr ⟨hz, hlt⟩)
        · exact Or.inr ⟨hz, hge⟩
    · rintro ((hz | ⟨hz, _⟩) | ⟨hz, _⟩)
      · exact Or.inl hz
      · exact Or.inr hz
      · exact Or.inr hz
  let X₂ := X ∪ (Y.image f₁).filter (fun z => z < α)
  let Y₂ := (Y.image f₁).filter (fun z => α ≤ z)
  have hX₂ : ∀ x ∈ X₂, x < α := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hX x hx
    · exact (Finset.mem_filter.mp hx).2
  have hY₂ : ∀ y ∈ Y₂, α ≤ y ∧ y < β := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzimg, hαz⟩
    refine ⟨hαz, ?_⟩
    rcases Finset.mem_image.mp hzimg with ⟨y, hy, rfl⟩
    rcases lt_or_ge y β with hlt | hge
    · rw [hf₁X y (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hlt⟩))]; exact hlt
    · exact hf₁Y y (Finset.mem_filter.mpr ⟨hy, hge⟩)
  rcases ((D.le1_iff α β).mp h₁).2 X₂ Y₂ hX₂ hY₂ with ⟨f₂, hf₂X, hf₂Y, hiso₂⟩
  have hf₁_mem : ∀ z ∈ X ∪ Y, f₁ z ∈ X₂ ∪ Y₂ := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rw [hf₁X z (Finset.mem_union_left _ hz)]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
    · have himg : f₁ z ∈ Y.image f₁ := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      rcases lt_or_ge (f₁ z) α with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨himg, hlt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨himg, hge⟩)
  refine ⟨fun z => f₂ (f₁ z), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [hf₁X x (Finset.mem_union_left _ hx), hf₂X x (Finset.mem_union_left _ hx)]
  · intro y hy
    dsimp only
    have himg : f₁ y ∈ Y.image f₁ := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    rcases lt_or_ge (f₁ y) α with hlt | hge
    · rw [hf₂X (f₁ y) (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨himg, hlt⟩))]; exact hlt
    · exact hf₂Y (f₁ y) (Finset.mem_filter.mpr ⟨himg, hge⟩)
  · intro x hx y hy
    rw [hiso₂.1 _ (hf₁_mem x hx) _ (hf₁_mem y hy)]
    rw [hXY_eq] at hx hy
    exact hiso₁.1 x hx y hy
  · intro x hx y hy
    rw [hiso₂.2.1 _ (hf₁_mem x hx) _ (hf₁_mem y hy)]
    rw [hXY_eq] at hx hy
    exact hiso₁.2.1 x hx y hy
  · intro x hx n σ ps hps
    have hx' : x ∈ X₁ ∪ Y₁ := hXY_eq ▸ hx
    have hps' : ∀ i, ps i ∈ X₁ ∪ Y₁ := fun i => hXY_eq ▸ hps i
    rw [hiso₁.2.2 x hx' n σ ps hps']
    exact hiso₂.2.2 (f₁ x) (hf₁_mem x hx) n σ (fun i => f₁ (ps i)) (fun i => hf₁_mem (ps i) (hps i))

/-- Downward interval property of `≤₁^D`: `α ≤₁^D γ` and `α ≤ β ≤ γ` imply `α ≤₁^D β`. -/
theorem le1_interval {D : NormalDilator} {α β γ : Ord} (h : D.le1 α γ) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    D.le1 α β := by
  rw [D.le1_iff]
  refine ⟨hαβ, fun X Y hX hY => ?_⟩
  exact ((D.le1_iff α γ).mp h).2 X Y hX (fun y hy => ⟨(hY y hy).1, lt_of_lt_of_le (hY y hy).2 hβγ⟩)

/-- Limit closure of `≤₁^D` in the upper argument. -/
theorem le1_of_limit {D : NormalDilator} {α β : Ord} (hlim : Order.IsSuccLimit β) (hαβ : α ≤ β)
    (h : ∀ γ, α ≤ γ → γ < β → D.le1 α γ) : D.le1 α β := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact D.le1_refl α
  rw [D.le1_iff]
  refine ⟨hαβ, fun X Y hX hY => ?_⟩
  let γ : Ord := max α (Y.sup Order.succ)
  have hγ_ge : α ≤ γ := le_max_left _ _
  have hγ_lt : γ < β := by
    refine max_lt hlt ?_
    rw [Finset.sup_lt_iff (Order.IsSuccLimit.bot_lt hlim)]
    intro y hy
    exact Order.IsSuccLimit.succ_lt hlim (hY y hy).2
  exact ((D.le1_iff α γ).mp (h γ hγ_ge hγ_lt)).2 X Y hX (fun y hy =>
    ⟨(hY y hy).1, lt_of_lt_of_le (Order.lt_succ y) (le_trans (Finset.le_sup (f := Order.succ) hy) (le_max_right _ _))⟩)

/-- Freund Proposition 2.13 (i) ↔ (iii): `≤₁^D` is equivalent to the one-way representation-implication criterion. -/
theorem le1_iff_hom (D : NormalDilator) (α β : Ord) :
    D.le1 α β ↔
    α ≤ β ∧
    ∀ (X Y : Finset Ord), (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
      ∃ f : Ord → Ord,
        (∀ x ∈ X, f x = x) ∧
        (∀ y ∈ Y, f y < α) ∧
        D.IsLDHom (D.le1) (X ∪ Y) f := by
  rw [D.le1_iff]
  refine and_congr_right fun hαβ => ?_
  constructor
  · intro h X Y hX hY
    rcases h X Y hX hY with ⟨f, hfX, hfY, hiso⟩
    exact ⟨f, hfX, hfY, hiso.toHom⟩
  · intro h X Y hX hY
    let Z := D.Cl (X ∪ Y)
    let X' := Z.filter (fun z => z < α)
    let Y' := Z.filter (fun z => α ≤ z)
    have hZ_lt : ∀ z ∈ Z, z < β := D.Cl_lt (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact lt_of_lt_of_le (hX z hz) hαβ
      · exact (hY z hz).2)
    have hX' : ∀ x ∈ X', x < α := fun x hx => (Finset.mem_filter.mp hx).2
    have hY' : ∀ y ∈ Y', α ≤ y ∧ y < β := fun y hy =>
      ⟨(Finset.mem_filter.mp hy).2, hZ_lt y (Finset.mem_filter.mp hy).1⟩
    rcases h X' Y' hX' hY' with ⟨f, hfX', hfY', hhom⟩
    have hZ_eq : X' ∪ Y' = Z := by
      ext z; simp only [X', Y', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases lt_or_ge z α with hlt | hge
        · exact Or.inl ⟨hz, hlt⟩
        · exact Or.inr ⟨hz, hge⟩
    have hisoZ : D.IsLDIso (D.le1) Z f := by
      rw [hZ_eq] at hhom
      exact hhom.toIso_of_closed (D.Cl_closed (X ∪ Y))
    refine ⟨f, ?_, ?_, hisoZ.mono_subset (D.subset_Cl (X ∪ Y))⟩
    · intro x hx
      exact hfX' x (Finset.mem_filter.mpr ⟨D.subset_Cl (X ∪ Y) (Finset.mem_union_left _ hx), hX x hx⟩)
    · intro y hy
      exact hfY' y (Finset.mem_filter.mpr ⟨D.subset_Cl (X ∪ Y) (Finset.mem_union_right _ hy), (hY y hy).1⟩)

/-! ### 4. Parameter Substitution `γ*`, `γ[δ]` and Lemma 3.5 (Freund §3, Def 3.4 & Lemma 3.5) -/

/-- Order-preserving re-indexing of representations: if `f : Ord → Ord` is strictly increasing on a
    finite set `S` containing all parameters of `r₁` and `r₂`, then `ofRep r₁ < ofRep r₂` iff
    `ofRep r₁' < ofRep r₂'`. -/
theorem ofRep_lt_iff_map (E : NormalDilator) {r₁ r₂ r₁' r₂' : E.Rep}
    {S : Finset Ord} {f : Ord → Ord}
    (hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y)
    (hS₁ : ∀ i, r₁.params i ∈ S) (hS₂ : ∀ j, r₂.params j ∈ S)
    (ha₁ : r₁'.arity = r₁.arity) (hc₁ : HEq r₁'.code r₁.code)
    (hp₁ : ∀ i : Fin r₁'.arity, r₁'.params i = f (r₁.params (Fin.cast ha₁ i)))
    (ha₂ : r₂'.arity = r₂.arity) (hc₂ : HEq r₂'.code r₂.code)
    (hp₂ : ∀ j : Fin r₂'.arity, r₂'.params j = f (r₂.params (Fin.cast ha₂ j))) :
    E.ofRep r₁ < E.ofRep r₂ ↔ E.ofRep r₁' < E.ofRep r₂' := by
  -- Reduce to the case `r₁'.arity = r₁.arity` and `r₂'.arity = r₂.arity` by cases on `r₁, r₂, r₁', r₂'`.
  rcases r₁ with ⟨a₁, c₁, t₁, p₁⟩
  rcases r₂ with ⟨a₂, c₂, t₂, p₂⟩
  rcases r₁' with ⟨a₁', c₁', t₁', p₁'⟩
  rcases r₂' with ⟨a₂', c₂', t₂', p₂'⟩
  dsimp only at ha₁ hc₁ hp₁ ha₂ hc₂ hp₂ hS₁ hS₂
  subst a₁'; subst a₂'
  have hc₁' : c₁' = c₁ := eq_of_heq hc₁
  have hc₂' : c₂' = c₂ := eq_of_heq hc₂
  subst c₁'; subst c₂'
  let α : Ord := S.sup Order.succ
  let α' : Ord := (S.image f).sup Order.succ
  have hltS : ∀ x ∈ S, x < α := fun x hx =>
    lt_of_lt_of_le (Order.lt_succ x) (Finset.le_sup (f := Order.succ) hx)
  have hltS' : ∀ x ∈ S, f x < α' := fun x hx =>
    lt_of_lt_of_le (Order.lt_succ (f x))
      (Finset.le_sup (f := Order.succ) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  let q₁ : Fin a₁ ↪o α.ToType :=
    ⟨⟨fun i => toT ⟨p₁ i, hltS _ (hS₁ i)⟩, fun i j h => p₁.injective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩,
      by intro i j; simp [toT]⟩
  let q₂ : Fin a₂ ↪o α.ToType :=
    ⟨⟨fun j => toT ⟨p₂ j, hltS _ (hS₂ j)⟩, fun i j h => p₂.injective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩,
      by intro i j; simp [toT]⟩
  let q₁' : Fin a₁ ↪o α'.ToType :=
    ⟨⟨fun i => toT ⟨p₁' i, by rw [hp₁ i]; exact hltS' _ (hS₁ i)⟩,
      fun i j h => p₁'.injective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩,
      by intro i j; simp [toT]⟩
  let q₂' : Fin a₂ ↪o α'.ToType :=
    ⟨⟨fun j => toT ⟨p₂' j, by rw [hp₂ j]; exact hltS' _ (hS₂ j)⟩,
      fun i j h => p₂'.injective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩,
      by intro i j; simp [toT]⟩
  let e₁ : E.toPreDilator.Eval α := ⟨a₁, c₁, t₁, q₁⟩
  let e₂ : E.toPreDilator.Eval α := ⟨a₂, c₂, t₂, q₂⟩
  let e₁' : E.toPreDilator.Eval α' := ⟨a₁, c₁, t₁', q₁'⟩
  let e₂' : E.toPreDilator.Eval α' := ⟨a₂, c₂, t₂', q₂'⟩
  have he₁ : E.ofRep ⟨a₁, c₁, t₁, p₁⟩ = ((E.toDilator.eta α).symm e₁).1 := by
    apply E.rep_injective
    rw [E.rep_ofRep, ← E.evalToRep_eta_eq_rep ((E.toDilator.eta α).symm e₁).2]
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
    unfold evalToRep; congr 1; ext i; change p₁ i = (ofT (q₁ i)).1; simp [q₁]
  have he₂ : E.ofRep ⟨a₂, c₂, t₂, p₂⟩ = ((E.toDilator.eta α).symm e₂).1 := by
    apply E.rep_injective
    rw [E.rep_ofRep, ← E.evalToRep_eta_eq_rep ((E.toDilator.eta α).symm e₂).2]
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
    unfold evalToRep; congr 1; ext i; change p₂ i = (ofT (q₂ i)).1; simp [q₂]
  have he₁' : E.ofRep ⟨a₁, c₁, t₁', p₁'⟩ = ((E.toDilator.eta α').symm e₁').1 := by
    apply E.rep_injective
    rw [E.rep_ofRep, ← E.evalToRep_eta_eq_rep ((E.toDilator.eta α').symm e₁').2]
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
    unfold evalToRep; congr 1; ext i; change p₁' i = (ofT (q₁' i)).1; simp [q₁']
  have he₂' : E.ofRep ⟨a₂, c₂, t₂', p₂'⟩ = ((E.toDilator.eta α').symm e₂').1 := by
    apply E.rep_injective
    rw [E.rep_ofRep, ← E.evalToRep_eta_eq_rep ((E.toDilator.eta α').symm e₂').2]
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
    unfold evalToRep; congr 1; ext i; change p₂' i = (ofT (q₂' i)).1; simp [q₂']
  rw [he₁, he₂, he₁', he₂']
  have hord : ((E.toDilator.eta α).symm e₁).1 < ((E.toDilator.eta α).symm e₂).1 ↔ e₁ < e₂ := by
    change (E.toDilator.eta α).symm e₁ < (E.toDilator.eta α).symm e₂ ↔ e₁ < e₂
    exact (E.toDilator.eta α).symm.lt_iff_lt
  have hord' : ((E.toDilator.eta α').symm e₁').1 < ((E.toDilator.eta α').symm e₂').1 ↔ e₁' < e₂' := by
    change (E.toDilator.eta α').symm e₁' < (E.toDilator.eta α').symm e₂' ↔ e₁' < e₂'
    exact (E.toDilator.eta α').symm.lt_iff_lt
  rw [hord, hord']
  -- Embed `Fin S.card` into `α.ToType` and `α'.ToType` via `S.orderIsoOfFin rfl` and `f`.
  let embS : Fin S.card ↪o α.ToType :=
    ⟨⟨fun k => toT ⟨(S.orderIsoOfFin rfl k).1, hltS _ (S.orderIsoOfFin rfl k).2⟩,
      fun i j h => (S.orderIsoOfFin rfl).injective (Subtype.ext (congrArg (Subtype.val : Iio α → Ord) (Ordinal.ToType.mk.injective h)))⟩,
      by intro i j; simp [toT]⟩
  have hf_le : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y ↔ x ≤ y := by
    intro x hx y hy
    constructor
    · intro hle
      by_contra hlt
      exact not_lt_of_ge hle (hf y hy x hx (lt_of_not_ge hlt))
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hf x hx y hy hlt)
  let embS' : Fin S.card ↪o α'.ToType :=
    ⟨⟨fun k => toT ⟨f (S.orderIsoOfFin rfl k).1, hltS' _ (S.orderIsoOfFin rfl k).2⟩,
      fun i j h => by
        have hv : f (S.orderIsoOfFin rfl i).1 = f (S.orderIsoOfFin rfl j).1 :=
          congrArg (Subtype.val : Iio α' → Ord) (Ordinal.ToType.mk.injective h)
        have h1 : (S.orderIsoOfFin rfl i).1 ≤ (S.orderIsoOfFin rfl j).1 :=
          (hf_le _ (S.orderIsoOfFin rfl i).2 _ (S.orderIsoOfFin rfl j).2).mp (le_of_eq hv)
        have h2 : (S.orderIsoOfFin rfl j).1 ≤ (S.orderIsoOfFin rfl i).1 :=
          (hf_le _ (S.orderIsoOfFin rfl j).2 _ (S.orderIsoOfFin rfl i).2).mp (le_of_eq hv.symm)
        exact (S.orderIsoOfFin rfl).injective (Subtype.ext (le_antisymm h1 h2))⟩,
      by
        intro i j
        simp only [Function.Embedding.coeFn_mk, toT, OrderIso.le_iff_le, Subtype.mk_le_mk]
        rw [hf_le _ (S.orderIsoOfFin rfl i).2 _ (S.orderIsoOfFin rfl j).2]
        exact (S.orderIsoOfFin rfl).le_iff_le⟩
  -- Pull `e₁, e₂` back to `E.toPreDilator.Eval (S.card : Ord)` via `Fin S.card ≃o (S.card : Ord).ToType`
  let finToT : Fin S.card ≃o ((S.card : ℕ) : Ord).ToType :=
    { toFun := fun k => toT ⟨(k.1 : Ord), (Nat.cast_lt (α := Ord)).mpr k.2⟩
      invFun := fun x =>
        let hx : (ofT x).1 < ((S.card : ℕ) : Ord) := (ofT x).2
        let hex := Ordinal.lt_omega0.mp (lt_trans hx (Ordinal.natCast_lt_omega0 S.card))
        ⟨hex.choose, Nat.cast_lt.mp (by rw [← hex.choose_spec]; exact hx)⟩
      left_inv := fun k => by
        ext
        dsimp only
        have hx : (ofT (toT ⟨(k.1 : Ord), (Nat.cast_lt (α := Ord)).mpr k.2⟩)).1 < ((S.card : ℕ) : Ord) :=
          (ofT (toT ⟨(k.1 : Ord), (Nat.cast_lt (α := Ord)).mpr k.2⟩)).2
        have hspec := (Ordinal.lt_omega0.mp (lt_trans hx (Ordinal.natCast_lt_omega0 S.card))).choose_spec
        have hv : (ofT (toT ⟨(k.1 : Ord), (Nat.cast_lt (α := Ord)).mpr k.2⟩)).1 = (k.1 : Ord) := by simp
        exact Nat.cast_injective (hspec.symm.trans hv)
      right_inv := fun x => by
        apply Ordinal.ToType.mk.symm.injective
        apply Subtype.ext
        have hx : (ofT x).1 < ((S.card : ℕ) : Ord) := (ofT x).2
        have hspec := (Ordinal.lt_omega0.mp (lt_trans hx (Ordinal.natCast_lt_omega0 S.card))).choose_spec
        change (ofT (toT ⟨_, _⟩)).1 = (ofT x).1
        rw [ofT_toT]
        exact hspec.symm
      map_rel_iff' := by
        intro a b
        simp [toT] }
  let g : ((S.card : ℕ) : Ord).ToType ↪o α.ToType := finToT.symm.toOrderEmbedding.trans embS
  let g' : ((S.card : ℕ) : Ord).ToType ↪o α'.ToType := finToT.symm.toOrderEmbedding.trans embS'
  let b₁ : E.toPreDilator.Eval (S.card : ℕ) :=
    ⟨a₁, c₁, t₁,
      ⟨⟨fun i => finToT ((S.orderIsoOfFin rfl).symm ⟨p₁ i, hS₁ i⟩),
        fun i j h => p₁.injective (congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (finToT.injective h)))⟩,
        by intro i j; simp [finToT.le_iff_le]⟩⟩
  let b₂ : E.toPreDilator.Eval (S.card : ℕ) :=
    ⟨a₂, c₂, t₂,
      ⟨⟨fun j => finToT ((S.orderIsoOfFin rfl).symm ⟨p₂ j, hS₂ j⟩),
        fun i j h => p₂.injective (congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (finToT.injective h)))⟩,
        by intro i j; simp [finToT.le_iff_le]⟩⟩
  have hgb₁ : E.toPreDilator.evalMap g b₁ = e₁ := by
    change (⟨a₁, c₁, t₁, b₁.params.trans g⟩ : E.toPreDilator.Eval α) = ⟨a₁, c₁, t₁, q₁⟩
    congr 1; ext i
    change embS (finToT.symm (finToT ((S.orderIsoOfFin rfl).symm ⟨p₁ i, hS₁ i⟩))) = q₁ i
    rw [OrderIso.symm_apply_apply]
    change toT ⟨((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p₁ i, hS₁ i⟩)).1, _⟩ = q₁ i
    rw [OrderIso.apply_symm_apply]; rfl
  have hgb₂ : E.toPreDilator.evalMap g b₂ = e₂ := by
    change (⟨a₂, c₂, t₂, b₂.params.trans g⟩ : E.toPreDilator.Eval α) = ⟨a₂, c₂, t₂, q₂⟩
    congr 1; ext j
    change embS (finToT.symm (finToT ((S.orderIsoOfFin rfl).symm ⟨p₂ j, hS₂ j⟩))) = q₂ j
    rw [OrderIso.symm_apply_apply]
    change toT ⟨((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p₂ j, hS₂ j⟩)).1, _⟩ = q₂ j
    rw [OrderIso.apply_symm_apply]; rfl
  have hgb₁' : E.toPreDilator.evalMap g' b₁ = e₁' := by
    change (⟨a₁, c₁, t₁, b₁.params.trans g'⟩ : E.toPreDilator.Eval α') = ⟨a₁, c₁, t₁', q₁'⟩
    congr 1; ext i
    change embS' (finToT.symm (finToT ((S.orderIsoOfFin rfl).symm ⟨p₁ i, hS₁ i⟩))) = q₁' i
    rw [OrderIso.symm_apply_apply]
    change toT ⟨f ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p₁ i, hS₁ i⟩)).1, _⟩ = q₁' i
    rw [OrderIso.apply_symm_apply]
    simp [q₁', hp₁ i]
  have hgb₂' : E.toPreDilator.evalMap g' b₂ = e₂' := by
    change (⟨a₂, c₂, t₂, b₂.params.trans g'⟩ : E.toPreDilator.Eval α') = ⟨a₂, c₂, t₂', q₂'⟩
    congr 1; ext j
    change embS' (finToT.symm (finToT ((S.orderIsoOfFin rfl).symm ⟨p₂ j, hS₂ j⟩))) = q₂' j
    rw [OrderIso.symm_apply_apply]
    change toT ⟨f ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨p₂ j, hS₂ j⟩)).1, _⟩ = q₂' j
    rw [OrderIso.apply_symm_apply]
    simp [q₂', hp₂ j]
  rw [← hgb₁, ← hgb₂, ← hgb₁', ← hgb₂']
  rw [(E.toPreDilator.evalMap g).lt_iff_lt, (E.toPreDilator.evalMap g').lt_iff_lt]

/-- `E.ord 0 ≤ γ` iff `(E.rep γ).arity > 0`. -/
theorem arity_pos_iff (E : NormalDilator) (γ : Ord) :
    0 < (E.rep γ).arity ↔ E.toDilator.ord 0 ≤ γ := by
  constructor
  · intro hpos
    by_contra hlt
    have h := (E.lt_ord_iff_rep γ 0).mp (lt_of_not_ge hlt) ⟨0, hpos⟩
    exact not_lt_of_ge zero_le h
  · intro hge
    by_contra hzero
    have h0 : (E.rep γ).arity = 0 := Nat.eq_zero_of_not_pos hzero
    have hlt : γ < E.toDilator.ord 0 := (E.lt_ord_iff_rep γ 0).mpr (fun i => False.elim (by have := i.2; omega))
    exact not_lt_of_ge hge hlt

/-- If `E(δ) ≤ γ < E(δ + 1)`, then `(E.rep γ).arity > 0` and its last parameter equals `δ`. -/
theorem rep_last_param_eq (E : NormalDilator) {δ γ : Ord}
    (hlo : E.toDilator.ord δ ≤ γ) (hhi : γ < E.toDilator.ord (δ + 1)) :
    ∃ hpos : 0 < (E.rep γ).arity, (E.rep γ).params ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ = δ := by
  have hpos : 0 < (E.rep γ).arity :=
    (E.arity_pos_iff γ).mpr (le_trans (E.ord_strictMono.monotone zero_le) hlo)
  refine ⟨hpos, ?_⟩
  have hall : ∀ i, (E.rep γ).params i ≤ δ := fun i =>
    Order.le_of_lt_succ ((E.lt_ord_iff_rep γ (δ + 1)).mp hhi i)
  have hle : (E.rep γ).params ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ ≤ δ := hall _
  have hge : δ ≤ (E.rep γ).params ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
    by_contra hlt
    have hlt' : (E.rep γ).params ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ < δ :=
      lt_of_not_ge hlt
    have hall_lt : ∀ i, (E.rep γ).params i < δ := by
      intro i
      have hi : i ≤ ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
        show i.1 ≤ (E.rep γ).arity - 1; omega
      exact lt_of_le_of_lt ((E.rep γ).params.monotone hi) hlt'
    exact not_lt_of_ge hlo ((E.lt_ord_iff_rep γ δ).mpr hall_lt)
  exact le_antisymm hle hge

/-- Freund Definition 3.4: `γ* := sup {γ_i + 1 | i < n}` where `γ ≃ (σ; γ_0, ..., γ_n)_E`. -/
def star (E : NormalDilator) (γ : Ord) : Ord :=
  (Finset.univ.filter (fun i : Fin (E.rep γ).arity => i.1 + 1 < (E.rep γ).arity)).sup
    (fun i => Order.succ ((E.rep γ).params i))

theorem star_le_iff (E : NormalDilator) (γ δ : Ord) :
    E.star γ ≤ δ ↔ ∀ i : Fin (E.rep γ).arity, i.1 + 1 < (E.rep γ).arity → (E.rep γ).params i < δ := by
  simp only [star, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, Order.succ_le_iff]

theorem star_lt_of_limit (E : NormalDilator) {γ δ : Ord} (hlim : Order.IsSuccLimit δ)
    (h : E.star γ ≤ δ) : E.star γ < δ := by
  unfold star
  rw [Finset.sup_lt_iff (Order.IsSuccLimit.bot_lt hlim)]
  intro i hi
  exact Order.IsSuccLimit.succ_lt hlim ((E.star_le_iff γ δ).mp h i (Finset.mem_filter.mp hi).2)

/-- Freund Definition 3.4: `γ[δ] ≃ (σ; γ_0, ..., γ_{n-1}, δ)_E` for `γ ≥ E(0)` and `δ ≥ γ*`. -/
def subst (E : NormalDilator) (γ δ : Ord) : Ord :=
  if h : 0 < (E.rep γ).arity ∧ E.star γ ≤ δ then
    E.ofRep
      { arity := (E.rep γ).arity
        code := (E.rep γ).code
        isTrace := (E.rep γ).isTrace
        params :=
          OrderEmbedding.ofStrictMono
            (fun i => if i.1 + 1 < (E.rep γ).arity then (E.rep γ).params i else δ)
            (by
              intro i j hij
              dsimp only
              split_ifs with hi hj hj
              · exact (E.rep γ).params.strictMono hij
              · exact (E.star_le_iff γ δ).mp h.2 i hi
              · exfalso; have : i.1 < j.1 := hij; omega
              · exfalso; have : i.1 < j.1 := hij; have := j.2; omega) }
  else γ

theorem rep_subst (E : NormalDilator) {γ δ : Ord} (hγ : E.toDilator.ord 0 ≤ γ) (hδ : E.star γ ≤ δ) :
    ∃ (ha : (E.rep (E.subst γ δ)).arity = (E.rep γ).arity),
      HEq (E.rep (E.subst γ δ)).code (E.rep γ).code ∧
      ∀ i : Fin (E.rep (E.subst γ δ)).arity,
        (E.rep (E.subst γ δ)).params i =
          if (Fin.cast ha i).1 + 1 < (E.rep γ).arity then
            (E.rep γ).params (Fin.cast ha i)
          else δ := by
  have hpos : 0 < (E.rep γ).arity := (E.arity_pos_iff γ).mpr hγ
  have hrep : E.rep (E.subst γ δ) =
      { arity := (E.rep γ).arity
        code := (E.rep γ).code
        isTrace := (E.rep γ).isTrace
        params :=
          OrderEmbedding.ofStrictMono
            (fun i => if i.1 + 1 < (E.rep γ).arity then (E.rep γ).params i else δ)
            (by
              intro i j hij
              dsimp only
              split_ifs with hi hj hj
              · exact (E.rep γ).params.strictMono hij
              · exact (E.star_le_iff γ δ).mp hδ i hi
              · exfalso; have : i.1 < j.1 := hij; omega
              · exfalso; have : i.1 < j.1 := hij; have := j.2; omega) } := by
    unfold subst
    rw [dif_pos ⟨hpos, hδ⟩, E.rep_ofRep]
  generalize E.rep (E.subst γ δ) = r at hrep ⊢
  subst hrep
  refine ⟨rfl, HEq.rfl, fun i => rfl⟩

/-- Freund Lemma 3.5(a). -/
theorem subst_bounds (E : NormalDilator) {γ δ : Ord} (hγ : E.toDilator.ord 0 ≤ γ) (hδ : E.star γ ≤ δ) :
    E.toDilator.ord δ ≤ E.subst γ δ ∧ E.subst γ δ < E.toDilator.ord (δ + 1) := by
  have hpos : 0 < (E.rep γ).arity := (E.arity_pos_iff γ).mpr hγ
  rcases E.rep_subst hγ hδ with ⟨ha, _, hp⟩
  constructor
  · by_contra hlt
    have hlt' : E.subst γ δ < E.toDilator.ord δ := lt_of_not_ge hlt
    have hall := (E.lt_ord_iff_rep (E.subst γ δ) δ).mp hlt'
    let idx : Fin (E.rep (E.subst γ δ)).arity := ⟨(E.rep (E.subst γ δ)).arity - 1, Nat.sub_lt (ha.symm ▸ hpos) Nat.one_pos⟩
    have hlast := hall idx
    rw [hp idx] at hlast
    have hnot : ¬ (Fin.cast ha idx).1 + 1 < (E.rep γ).arity := by
      show ¬ ((E.rep (E.subst γ δ)).arity - 1) + 1 < (E.rep γ).arity; omega
    rw [if_neg hnot] at hlast
    exact lt_irrefl δ hlast
  · rw [E.lt_ord_iff_rep]
    intro i
    rw [hp i]
    split_ifs with hlt2
    · exact Order.lt_succ_of_le (le_of_lt ((E.star_le_iff γ δ).mp hδ _ hlt2))
    · exact Order.lt_succ δ

/-- Freund Lemma 3.5(b). -/
theorem subst_self_of_bounds (E : NormalDilator) {γ δ : Ord}
    (hlo : E.toDilator.ord δ ≤ γ) (hhi : γ < E.toDilator.ord (δ + 1)) :
    E.star γ ≤ δ ∧ E.subst γ δ = γ := by
  rcases E.rep_last_param_eq hlo hhi with ⟨hpos, hlast⟩
  have hstar : E.star γ ≤ δ := by
    rw [E.star_le_iff]
    intro i hi
    have hlt : i < ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      show i.1 < (E.rep γ).arity - 1; omega
    calc (E.rep γ).params i < (E.rep γ).params ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
          (E.rep γ).params.strictMono hlt
      _ = δ := hlast
  refine ⟨hstar, ?_⟩
  have hγ0 : E.toDilator.ord 0 ≤ γ := le_trans (E.ord_strictMono.monotone zero_le) hlo
  rcases E.rep_subst hγ0 hstar with ⟨ha, hc, hp⟩
  apply E.eq_of_repAt (n := (E.rep γ).arity) (σ := (E.rep γ).code) (ps := fun i => (E.rep γ).params i)
  · refine ⟨ha, hc, fun i => ?_⟩
    rw [hp i]
    split_ifs with hi
    · rfl
    · have hieq : Fin.cast ha i = ⟨(E.rep γ).arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
        ext; dsimp only; omega
      dsimp only
      rw [hieq, hlast]
  · exact E.repAt_self γ

/-- Freund Lemma 3.5(c). -/
theorem star_subst_and_subst_subst (E : NormalDilator) {γ δ : Ord}
    (hγ : E.toDilator.ord 0 ≤ γ) (hδ : E.star γ ≤ δ) :
    E.star (E.subst γ δ) = E.star γ ∧
      ∀ ρ, E.star γ ≤ ρ → E.subst (E.subst γ δ) ρ = E.subst γ ρ := by
  rcases E.rep_subst hγ hδ with ⟨ha, hc, hp⟩
  have hstar : E.star (E.subst γ δ) = E.star γ := by
    apply le_antisymm
    · rw [E.star_le_iff]
      intro i hi
      rw [hp i, if_pos (by show i.1 + 1 < (E.rep γ).arity; omega)]
      exact (E.star_le_iff γ (E.star γ)).mp le_rfl (Fin.cast ha i) (by show i.1 + 1 < (E.rep γ).arity; omega)
    · rw [E.star_le_iff]
      intro i hi
      let i' : Fin (E.rep (E.subst γ δ)).arity := Fin.cast ha.symm i
      have hcast_eq : Fin.cast ha i' = i := by ext; rfl
      have h1 : (E.rep (E.subst γ δ)).params i' = (E.rep γ).params i := by
        rw [hp i', hcast_eq, if_pos hi]
      rw [← h1]
      exact (E.star_le_iff (E.subst γ δ) (E.star (E.subst γ δ))).mp le_rfl i'
        (by show i.1 + 1 < (E.rep (E.subst γ δ)).arity; omega)
  refine ⟨hstar, fun ρ hρ => ?_⟩
  have hsub0 : E.toDilator.ord 0 ≤ E.subst γ δ :=
    le_trans (E.ord_strictMono.monotone zero_le) (E.subst_bounds hγ hδ).1
  rcases E.rep_subst hsub0 (hstar.symm ▸ hρ) with ⟨ha2, hc2, hp2⟩
  rcases E.rep_subst hγ hρ with ⟨ha3, hc3, hp3⟩
  apply E.eq_of_repAt (n := (E.rep γ).arity) (σ := (E.rep γ).code)
    (ps := fun i => if i.1 + 1 < (E.rep γ).arity then (E.rep γ).params i else ρ)
  · refine ⟨ha2.trans ha, hc2.trans hc, fun i => ?_⟩
    rw [hp2 i]
    dsimp only
    by_cases h1 : (Fin.cast ha2 i).1 + 1 < (E.rep (E.subst γ δ)).arity
    · have h2 : (Fin.cast (ha2.trans ha) i).1 + 1 < (E.rep γ).arity := by
        show i.1 + 1 < (E.rep γ).arity
        have : (Fin.cast ha2 i).1 = i.1 := rfl
        omega
      rw [if_pos h1, if_pos h2, hp (Fin.cast ha2 i), if_pos (by exact h2)]
      rfl
    · have h2 : ¬ (Fin.cast (ha2.trans ha) i).1 + 1 < (E.rep γ).arity := by
        show ¬ i.1 + 1 < (E.rep γ).arity
        have : (Fin.cast ha2 i).1 = i.1 := rfl
        omega
      rw [if_neg h1, if_neg h2]
  · exact ⟨ha3, hc3, hp3⟩

/-- Freund Lemma 3.5(d). -/
theorem subst_lt_iff (E : NormalDilator) {ρ β γ δ : Ord}
    (hβlo : E.toDilator.ord ρ ≤ β) (hβhi : β < E.toDilator.ord (ρ + 1))
    (hγlo : E.toDilator.ord ρ ≤ γ) (hγhi : γ < E.toDilator.ord (ρ + 1))
    (hδ : max (E.star β) (E.star γ) ≤ δ) :
    β < γ ↔ E.subst β δ < E.subst γ δ := by
  have hβ0 : E.toDilator.ord 0 ≤ β := le_trans (E.ord_strictMono.monotone zero_le) hβlo
  have hγ0 : E.toDilator.ord 0 ≤ γ := le_trans (E.ord_strictMono.monotone zero_le) hγlo
  have hβstar : E.star β ≤ δ := le_trans (le_max_left _ _) hδ
  have hγstar : E.star γ ≤ δ := le_trans (le_max_right _ _) hδ
  rcases E.rep_last_param_eq hβlo hβhi with ⟨hβpos, hβlast⟩
  rcases E.rep_last_param_eq hγlo hγhi with ⟨hγpos, hγlast⟩
  rcases E.rep_subst hβ0 hβstar with ⟨haβ, hcβ, hpβ⟩
  rcases E.rep_subst hγ0 hγstar with ⟨haγ, hcγ, hpγ⟩
  let S : Finset Ord :=
    insert ρ ((Finset.univ.image (fun i => (E.rep β).params i)) ∪
              (Finset.univ.image (fun j => (E.rep γ).params j)))
  let f : Ord → Ord := fun x => if x < ρ then x else δ
  have hS_lt_or_eq : ∀ x ∈ S, x < ρ ∨ x = ρ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr rfl
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact lt_or_eq_of_le (Order.le_of_lt_succ ((E.lt_ord_iff_rep β (ρ + 1)).mp hβhi i))
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact lt_or_eq_of_le (Order.le_of_lt_succ ((E.lt_ord_iff_rep γ (ρ + 1)).mp hγhi j))
  have hS_lt_δ : ∀ x ∈ S, x < ρ → x < δ := by
    intro x hx hxρ
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact False.elim (lt_irrefl _ hxρ)
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have hi : i.1 + 1 < (E.rep β).arity := by
          by_contra hge
          have hieq : i = ⟨(E.rep β).arity - 1, Nat.sub_lt hβpos Nat.one_pos⟩ := by ext; dsimp only; omega
          rw [hieq, hβlast] at hxρ; exact lt_irrefl _ hxρ
        exact (E.star_le_iff β δ).mp hβstar i hi
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        have hj : j.1 + 1 < (E.rep γ).arity := by
          by_contra hge
          have hjeq : j = ⟨(E.rep γ).arity - 1, Nat.sub_lt hγpos Nat.one_pos⟩ := by ext; dsimp only; omega
          rw [hjeq, hγlast] at hxρ; exact lt_irrefl _ hxρ
        exact (E.star_le_iff γ δ).mp hγstar j hj
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    rcases hS_lt_or_eq x hx with hxρ | rfl
    · rcases hS_lt_or_eq y hy with hyρ | rfl
      · simp only [f, if_pos hxρ, if_pos hyρ]; exact hxy
      · simp only [f, if_pos hxρ, lt_irrefl, ↓reduceIte]; exact hS_lt_δ x hx hxρ
    · rcases hS_lt_or_eq y hy with hyρ | rfl
      · exact False.elim (lt_asymm hxy hyρ)
      · exact False.elim (lt_irrefl _ hxy)
  have h1 := E.ofRep_lt_iff_map (r₁ := E.rep β) (r₂ := E.rep γ)
    (r₁' := E.rep (E.subst β δ)) (r₂' := E.rep (E.subst γ δ)) (S := S) (f := f) hf
    (fun i => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    (fun j => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    haβ hcβ
    (by
      intro i
      rw [hpβ i]
      dsimp only [f]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have hlt : Fin.cast haβ i < ⟨(E.rep β).arity - 1, Nat.sub_lt hβpos Nat.one_pos⟩ := by
          show (Fin.cast haβ i).1 < (E.rep β).arity - 1; omega
        exact h2 (hβlast ▸ (E.rep β).params.strictMono hlt)
      · exfalso
        have heq : Fin.cast haβ i = ⟨(E.rep β).arity - 1, Nat.sub_lt hβpos Nat.one_pos⟩ := by
          ext; dsimp only; omega
        rw [heq, hβlast] at h2; exact lt_irrefl _ h2
      · rfl)
    haγ hcγ
    (by
      intro j
      rw [hpγ j]
      dsimp only [f]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have hlt : Fin.cast haγ j < ⟨(E.rep γ).arity - 1, Nat.sub_lt hγpos Nat.one_pos⟩ := by
          show (Fin.cast haγ j).1 < (E.rep γ).arity - 1; omega
        exact h2 (hγlast ▸ (E.rep γ).params.strictMono hlt)
      · exfalso
        have heq : Fin.cast haγ j = ⟨(E.rep γ).arity - 1, Nat.sub_lt hγpos Nat.one_pos⟩ := by
          ext; dsimp only; omega
        rw [heq, hγlast] at h2; exact lt_irrefl _ h2
      · rfl)
  simpa only [E.ofRep_rep] using h1

/-- Freund Lemma 3.5(e). -/
theorem subst_succ (E : NormalDilator) {ρ γ δ : Ord}
    (hlo : E.toDilator.ord ρ ≤ γ) (hhi : γ + 1 < E.toDilator.ord (ρ + 1))
    (hδ : max (E.star γ) (E.star (γ + 1)) ≤ δ) (hδρ : δ ≤ ρ) :
    E.subst (γ + 1) δ = E.subst γ δ + 1 := by
  have hγhi : γ < E.toDilator.ord (ρ + 1) := lt_trans (Order.lt_succ γ) hhi
  have hγ1lo : E.toDilator.ord ρ ≤ γ + 1 := le_trans hlo (Order.le_succ γ)
  have hlt : E.subst γ δ < E.subst (γ + 1) δ :=
    (E.subst_lt_iff hlo hγhi hγ1lo hhi hδ).mp (Order.lt_succ γ)
  have hle : E.subst γ δ + 1 ≤ E.subst (γ + 1) δ := Order.succ_le_of_lt hlt
  rcases eq_or_lt_of_le hle with heq | hstrict
  · exact heq.symm
  · exfalso
    let η := E.subst γ δ + 1
    have hγ0 : E.toDilator.ord 0 ≤ γ := le_trans (E.ord_strictMono.monotone zero_le) hlo
    have hγ10 : E.toDilator.ord 0 ≤ γ + 1 := le_trans hγ0 (Order.le_succ γ)
    have hηlo : E.toDilator.ord δ ≤ η :=
      le_trans (E.subst_bounds hγ0 (le_trans (le_max_left _ _) hδ)).1 (Order.le_succ _)
    have hηhi : η < E.toDilator.ord (δ + 1) :=
      lt_trans hstrict (E.subst_bounds hγ10 (le_trans (le_max_right _ _) hδ)).2
    have hη0 : E.toDilator.ord 0 ≤ η := le_trans (E.ord_strictMono.monotone zero_le) hηlo
    have hηstar_δ : E.star η ≤ δ := (E.subst_self_of_bounds hηlo hηhi).1
    have hηstar_ρ : E.star η ≤ ρ := le_trans hηstar_δ hδρ
    have hηρ_bounds := E.subst_bounds hη0 hηstar_ρ
    have hηρ_star : E.star (E.subst η ρ) = E.star η := (E.star_subst_and_subst_subst hη0 hηstar_ρ).1
    have hηρ_δ : E.subst (E.subst η ρ) δ = η := by
      rw [(E.star_subst_and_subst_subst hη0 hηstar_ρ).2 δ hηstar_δ]
      exact (E.subst_self_of_bounds hηlo hηhi).2
    have h1 : γ < E.subst η ρ := by
      rw [E.subst_lt_iff hlo hγhi hηρ_bounds.1 hηρ_bounds.2
        (max_le (le_trans (le_max_left _ _) hδ) (hηρ_star.symm ▸ hηstar_δ)), hηρ_δ]
      exact Order.lt_succ _
    have h2 : E.subst η ρ < γ + 1 := by
      rw [E.subst_lt_iff hηρ_bounds.1 hηρ_bounds.2 hγ1lo hhi
        (max_le (hηρ_star.symm ▸ hηstar_δ) (le_trans (le_max_right _ _) hδ)), hηρ_δ]
      exact hstrict
    exact not_lt_of_ge (Order.succ_le_of_lt h1) h2

/-- Freund Lemma 3.5(f). -/
theorem star_and_subst_ord (E : NormalDilator) (ρ δ : Ord) :
    E.star (E.toDilator.ord ρ) = 0 ∧ E.subst (E.toDilator.ord ρ) δ = E.toDilator.ord δ := by
  have hrep_ord : ∀ α : Ord,
      E.rep (E.toDilator.ord α) =
        { arity := 1
          code := toT (E.mu 1 ⟨0, Nat.zero_lt_one⟩)
          isTrace := by rw [ofT_toT]; exact E.supp_mu_one
          params :=
            OrderEmbedding.ofStrictMono (fun _ : Fin 1 => α)
              (fun i j hij => False.elim (by omega)) } := by
    intro α
    have hlt : E.toDilator.ord α < E.toDilator.ord (α + 1) :=
      E.ord_strictMono (Order.lt_succ α)
    rw [← E.evalToRep_eta_eq_rep hlt]
    have heta : E.toDilator.eta (α + 1) ⟨E.toDilator.ord α, hlt⟩ =
        E.toNormalPreDilator.muEval (α + 1) (toT ⟨α, Order.lt_succ α⟩) := by
      have hmu : (⟨E.toDilator.ord α, hlt⟩ : Iio (E.toDilator.ord (α + 1))) =
          E.muOrd (α + 1) ⟨α, Order.lt_succ α⟩ := Subtype.ext (E.ord_eq_muOrd (Order.lt_succ α))
      rw [hmu]
      exact OrderIso.apply_symm_apply _ _
    rw [heta]
    unfold evalToRep NormalPreDilator.muEval
    congr 1
    ext i
    change (ofT (toT ⟨α, Order.lt_succ α⟩)).1 = α
    simp
  have hstar : E.star (E.toDilator.ord ρ) = 0 := by
    apply le_antisymm _ zero_le
    rw [E.star_le_iff]
    intro i hi
    have har : (E.rep (E.toDilator.ord ρ)).arity = 1 := by rw [hrep_ord ρ]
    omega
  refine ⟨hstar, ?_⟩
  have h0 : E.toDilator.ord 0 ≤ E.toDilator.ord ρ := E.ord_strictMono.monotone zero_le
  have hstar0 : E.star (E.toDilator.ord ρ) ≤ δ := by rw [hstar]; exact zero_le
  rcases E.rep_subst h0 hstar0 with ⟨ha, hc, hp⟩
  apply E.eq_of_repAt (n := 1) (σ := toT (E.mu 1 ⟨0, Nat.zero_lt_one⟩)) (ps := fun _ => δ)
  · refine ⟨ha.trans (by rw [hrep_ord ρ]), hc.trans (by rw [hrep_ord ρ]), fun i => ?_⟩
    rw [hp i]
    have har : (E.rep (E.toDilator.ord ρ)).arity = 1 := by rw [hrep_ord ρ]
    have hnot : ¬ (Fin.cast ha i).1 + 1 < (E.rep (E.toDilator.ord ρ)).arity := by omega
    rw [if_neg hnot]
  · rw [RepAt, hrep_ord δ]
    exact ⟨rfl, HEq.rfl, fun _ => rfl⟩

/-- Freund Lemma 3.5(g). -/
theorem subst_isSuccLimit (E : NormalDilator) {ρ γ δ : Ord}
    (hlo : E.toDilator.ord ρ < γ) (hhi : γ < E.toDilator.ord (ρ + 1))
    (hδ : E.star γ ≤ δ) (hδρ : δ ≤ ρ)
    (hγlim : Order.IsSuccLimit γ) (hδlim : Order.IsSuccLimit δ) :
    Order.IsSuccLimit (E.subst γ δ) := by
  have hγ0 : E.toDilator.ord 0 ≤ γ :=
    le_trans (E.ord_strictMono.monotone zero_le) (le_of_lt hlo)
  have hEδ_lt : E.toDilator.ord δ < E.subst γ δ := by
    rw [← (E.star_and_subst_ord ρ δ).2]
    exact (E.subst_lt_iff le_rfl (E.ord_strictMono (Order.lt_succ ρ)) (le_of_lt hlo) hhi
      (max_le (by rw [(E.star_and_subst_ord ρ δ).1]; exact zero_le) hδ)).mp hlo
  have hne0 : E.subst γ δ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hEδ_lt)
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨hne0, ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro α hα
  by_contra hnot
  have hge : E.subst γ δ ≤ α + 1 := le_of_not_gt hnot
  have hEq : E.subst γ δ = α + 1 := le_antisymm hge (Order.succ_le_of_lt hα)
  have hαlo : E.toDilator.ord δ ≤ α := by
    by_contra hlt
    have h1 : α + 1 ≤ E.toDilator.ord δ := Order.succ_le_of_lt (lt_of_not_ge hlt)
    exact not_lt_of_ge h1 (hEq ▸ hEδ_lt)
  have hαhi : α < E.toDilator.ord (δ + 1) := lt_trans hα (E.subst_bounds hγ0 hδ).2
  have hα0 : E.toDilator.ord 0 ≤ α := le_trans (E.ord_strictMono.monotone zero_le) hαlo
  have hαstar : E.star α ≤ δ := (E.subst_self_of_bounds hαlo hαhi).1
  have hαρ_bounds := E.subst_bounds hα0 (le_trans hαstar hδρ)
  have hαρ_star : E.star (E.subst α ρ) = E.star α :=
    (E.star_subst_and_subst_subst hα0 (le_trans hαstar hδρ)).1
  have hαρ_δ : E.subst (E.subst α ρ) δ = α := by
    rw [(E.star_subst_and_subst_subst hα0 (le_trans hαstar hδρ)).2 δ hαstar]
    exact (E.subst_self_of_bounds hαlo hαhi).2
  have hαρ_lt : E.subst α ρ < γ := by
    rw [E.subst_lt_iff hαρ_bounds.1 hαρ_bounds.2 (le_of_lt hlo) hhi
      (max_le (hαρ_star.symm ▸ hαstar) hδ), hαρ_δ]
    exact hα
  let β := E.subst α ρ + 1
  have hβ_gt : E.subst α ρ < β := Order.lt_succ _
  have hβ_lt : β < γ := Order.IsSuccLimit.succ_lt hγlim hαρ_lt
  have hβlo : E.toDilator.ord ρ ≤ β := le_trans hαρ_bounds.1 (le_of_lt hβ_gt)
  have hβhi : β < E.toDilator.ord (ρ + 1) := lt_trans hβ_lt hhi
  let ξ := max (E.star α) (E.star γ)
  have hξ_lt : ξ < δ := max_lt (E.star_lt_of_limit hδlim hαstar) (E.star_lt_of_limit hδlim hδ)
  let S_mid : Finset Ord :=
    (Finset.univ.image (fun i => (E.rep β).params i)).filter (fun x => ξ ≤ x ∧ x < ρ)
  let S : Finset Ord :=
    insert ρ ((Finset.univ.image (fun i => (E.rep (E.subst α ρ)).params i)) ∪
              (Finset.univ.image (fun i => (E.rep β).params i)) ∪
              (Finset.univ.image (fun i => (E.rep γ).params i)))
  let f : Ord → Ord := fun x =>
    if x < ξ then x
    else if hx : x ∈ S_mid then ξ + (((S_mid.orderIsoOfFin rfl).symm ⟨x, hx⟩).1 : Ord)
    else δ
  have hmid_lt_δ : ∀ k : ℕ, ξ + (k : Ord) < δ := by
    intro k
    induction k with
    | zero => simpa using hξ_lt
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact Order.IsSuccLimit.succ_lt hδlim ih
  have hS_cases : ∀ x ∈ S, x < ξ ∨ x ∈ S_mid ∨ x = ρ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr (Or.inr rfl)
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rcases E.rep_last_param_eq hαρ_bounds.1 hαρ_bounds.2 with ⟨hp, hl⟩
          by_cases hi : i.1 + 1 < (E.rep (E.subst α ρ)).arity
          · exact Or.inl (lt_of_lt_of_le ((E.star_le_iff _ _).mp le_rfl i hi)
              (hαρ_star ▸ le_max_left _ _))
          · have heq : i = ⟨(E.rep (E.subst α ρ)).arity - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
              ext; dsimp only; omega
            exact Or.inr (Or.inr (heq ▸ hl))
        · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rcases lt_or_ge ((E.rep β).params i) ξ with hlt | hge
          · exact Or.inl hlt
          · rcases lt_or_eq_of_le (Order.le_of_lt_succ ((E.lt_ord_iff_rep β (ρ + 1)).mp hβhi i)) with hltρ | heqρ
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hge, hltρ⟩))
            · exact Or.inr (Or.inr heqρ)
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases E.rep_last_param_eq (le_of_lt hlo) hhi with ⟨hp, hl⟩
        by_cases hi : i.1 + 1 < (E.rep γ).arity
        · exact Or.inl (lt_of_lt_of_le ((E.star_le_iff _ _).mp le_rfl i hi) (le_max_right _ _))
        · have heq : i = ⟨(E.rep γ).arity - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
            ext; dsimp only; omega
          exact Or.inr (Or.inr (heq ▸ hl))
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    rcases hS_cases x hx with hx1 | hx2 | hx3
    · rcases hS_cases y hy with hy1 | hy2 | hy3
      · simp only [f, if_pos hx1, if_pos hy1]; exact hxy
      · have hnoty : ¬ y < ξ := not_lt_of_ge (Finset.mem_filter.mp hy2).2.1
        simp only [f, if_pos hx1, if_neg hnoty, dif_pos hy2]
        exact lt_of_lt_of_le hx1 le_self_add
      · rw [hy3]
        have hnotρ : ¬ ρ < ξ := not_lt_of_ge (le_trans (le_of_lt hξ_lt) hδρ)
        have hnotmid : ρ ∉ S_mid := fun hm => lt_irrefl ρ (Finset.mem_filter.mp hm).2.2
        simp only [f, if_pos hx1, if_neg hnotρ, dif_neg hnotmid]
        exact lt_trans hx1 hξ_lt
    · have hnotx : ¬ x < ξ := not_lt_of_ge (Finset.mem_filter.mp hx2).2.1
      rcases hS_cases y hy with hy1 | hy2 | hy3
      · exact False.elim (not_lt_of_ge (Finset.mem_filter.mp hx2).2.1 (lt_trans hxy hy1))
      · have hnoty : ¬ y < ξ := not_lt_of_ge (Finset.mem_filter.mp hy2).2.1
        simp only [f, if_neg hnotx, dif_pos hx2, if_neg hnoty, dif_pos hy2]
        have hlt_idx : ((S_mid.orderIsoOfFin rfl).symm ⟨x, hx2⟩) <
            ((S_mid.orderIsoOfFin rfl).symm ⟨y, hy2⟩) :=
          (S_mid.orderIsoOfFin rfl).symm.lt_iff_lt.mpr hxy
        exact add_lt_add_right (Nat.cast_lt.mpr hlt_idx) ξ
      · rw [hy3]
        have hnotρ : ¬ ρ < ξ := not_lt_of_ge (le_trans (le_of_lt hξ_lt) hδρ)
        have hnotmid : ρ ∉ S_mid := fun hm => lt_irrefl ρ (Finset.mem_filter.mp hm).2.2
        simp only [f, if_neg hnotx, dif_pos hx2, if_neg hnotρ, dif_neg hnotmid]
        exact hmid_lt_δ _
    · rw [hx3] at hxy
      rcases hS_cases y hy with hy1 | hy2 | hy3
      · exact False.elim (not_lt_of_ge (le_trans (le_of_lt hξ_lt) hδρ) (lt_trans hxy hy1))
      · exact False.elim (lt_asymm hxy (Finset.mem_filter.mp hy2).2.2)
      · rw [hy3] at hxy; exact False.elim (lt_irrefl _ hxy)
  let rβ' : E.Rep :=
    { arity := (E.rep β).arity
      code := (E.rep β).code
      isTrace := (E.rep β).isTrace
      params :=
        OrderEmbedding.ofStrictMono (fun i => f ((E.rep β).params i))
          (fun i j hij => hf _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))) _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
            ((E.rep β).params.strictMono hij)) }
  let β' := E.ofRep rβ'
  have hf_ρ : f ρ = δ := by
    have hnotρ : ¬ ρ < ξ := not_lt_of_ge (le_trans (le_of_lt hξ_lt) hδρ)
    have hnotmid : ρ ∉ S_mid := fun hm => lt_irrefl ρ (Finset.mem_filter.mp hm).2.2
    simp only [f, if_neg hnotρ, dif_neg hnotmid]
  have hαρ0 : E.toDilator.ord 0 ≤ E.subst α ρ :=
    le_trans (E.ord_strictMono.monotone zero_le) hαρ_bounds.1
  rcases E.rep_subst hαρ0 (hαρ_star.symm ▸ hαstar) with ⟨haα, hcα, hpα⟩
  rcases E.rep_subst hγ0 hδ with ⟨haγ, hcγ, hpγ⟩
  have hα_lt_β' : α < β' := by
    rw [← hαρ_δ]
    have hcmp := E.ofRep_lt_iff_map (r₁ := E.rep (E.subst α ρ)) (r₂ := E.rep β)
      (r₁' := E.rep (E.subst (E.subst α ρ) δ)) (r₂' := rβ') (S := S) (f := f) hf
      (fun i => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
      (fun j => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
      haα hcα
      (by
        intro i
        rw [hpα i]
        split_ifs with hi
        · have hltξ : (E.rep (E.subst α ρ)).params (Fin.cast haα i) < ξ :=
            lt_of_lt_of_le ((E.star_le_iff _ _).mp le_rfl _ hi) (hαρ_star ▸ le_max_left _ _)
          simp only [f, if_pos hltξ]
        · rcases E.rep_last_param_eq hαρ_bounds.1 hαρ_bounds.2 with ⟨hp, hl⟩
          have heq : Fin.cast haα i = ⟨(E.rep (E.subst α ρ)).arity - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
            ext; dsimp only; omega
          rw [heq, hl, hf_ρ])
      rfl HEq.rfl (fun _ => rfl)
    rw [E.ofRep_rep, E.ofRep_rep, E.ofRep_rep] at hcmp
    exact hcmp.mp hβ_gt
  have hβ'_lt_γ : β' < E.subst γ δ := by
    have hcmp := E.ofRep_lt_iff_map (r₁ := E.rep β) (r₂ := E.rep γ)
      (r₁' := rβ') (r₂' := E.rep (E.subst γ δ)) (S := S) (f := f) hf
      (fun j => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
      (fun i => Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      rfl HEq.rfl (fun _ => rfl)
      haγ hcγ
      (by
        intro i
        rw [hpγ i]
        split_ifs with hi
        · have hltξ : (E.rep γ).params (Fin.cast haγ i) < ξ :=
            lt_of_lt_of_le ((E.star_le_iff _ _).mp le_rfl _ hi) (le_max_right _ _)
          simp only [f, if_pos hltξ]
        · rcases E.rep_last_param_eq (le_of_lt hlo) hhi with ⟨hp, hl⟩
          have heq : Fin.cast haγ i = ⟨(E.rep γ).arity - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
            ext; dsimp only; omega
          rw [heq, hl, hf_ρ])
    rw [E.ofRep_rep, E.ofRep_rep, E.ofRep_rep] at hcmp
    exact hcmp.mp hβ_lt
  rw [hEq] at hβ'_lt_γ
  exact not_lt_of_ge (Order.succ_le_of_lt hα_lt_β') hβ'_lt_γ

end NormalDilator


/-! ### 5. The Construction `ΣD`, Proposition 3.3, Lemma 3.6, and Theorem 3.7 (Freund §3) -/

/-- `ΣD(n) = ∑_{k < n} (1 + D(k))` (Freund Definition 3.2). -/
def sigmaObj (D : PreDilator) : ℕ → Ord
  | 0 => 0
  | n + 1 => sigmaObj D n + (1 + D.obj n)

theorem sigmaObj_strictMono (D : PreDilator) : StrictMono (sigmaObj D) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show sigmaObj D n < sigmaObj D n + (1 + D.obj n)
  have hpos : (0 : Ord) < 1 + D.obj n :=
    lt_of_lt_of_le (zero_lt_one' Ord) le_self_add
  simpa using add_lt_add_right hpos (sigmaObj D n)

theorem sigmaObj_le_of_le (D : PreDilator) {m n : ℕ} (h : m ≤ n) :
    sigmaObj D m ≤ sigmaObj D n :=
  (sigmaObj_strictMono D).monotone h

/-- Normal-form terms for elements of `ΣD(n)`: either `ΣD(k)` (`none`) or `ΣD(k) + 1 + β` (`some β`). -/
structure SigmaTerm (D : PreDilator) (n : ℕ) where
  idx : Fin n
  val : Option (Iio (D.obj idx.1))

namespace SigmaTerm

def toVal {D : PreDilator} {n : ℕ} (t : SigmaTerm D n) : Iio (sigmaObj D n) :=
  match t.val with
  | none =>
      ⟨sigmaObj D t.idx.1, (sigmaObj_strictMono D) t.idx.2⟩
  | some β =>
      ⟨sigmaObj D t.idx.1 + 1 + β.1, by
        have h1 : sigmaObj D t.idx.1 + 1 + β.1 < sigmaObj D (t.idx.1 + 1) := by
          show sigmaObj D t.idx.1 + 1 + β.1 < sigmaObj D t.idx.1 + (1 + D.obj t.idx.1)
          rw [← add_assoc]
          exact add_lt_add_right β.2 (sigmaObj D t.idx.1 + 1)
        exact lt_of_lt_of_le h1 (sigmaObj_le_of_le D t.idx.2)⟩

theorem toVal_injective (D : PreDilator) (n : ℕ) : Function.Injective (@toVal D n) := by
  intro t₁ t₂ h
  have hval : (toVal t₁).1 = (toVal t₂).1 := congrArg Subtype.val h
  have hlt_step : ∀ (t : SigmaTerm D n),
      sigmaObj D t.idx.1 ≤ (toVal t).1 ∧ (toVal t).1 < sigmaObj D (t.idx.1 + 1) := by
    rintro ⟨k, v⟩
    cases v with
    | none =>
      exact ⟨le_rfl, (sigmaObj_strictMono D) (Nat.lt_succ_self k.1)⟩
    | some β =>
      refine ⟨le_trans le_self_add le_self_add, ?_⟩
      show sigmaObj D k.1 + 1 + β.1 < sigmaObj D k.1 + (1 + D.obj k.1)
      rw [← add_assoc]
      exact add_lt_add_right β.2 (sigmaObj D k.1 + 1)
  have hidx : t₁.idx = t₂.idx := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hlt_step t₁).2
      have h2 := (hlt_step t₂).1
      have h3 : sigmaObj D (t₁.idx.1 + 1) ≤ sigmaObj D t₂.idx.1 := sigmaObj_le_of_le D hlt
      exact not_lt_of_ge (le_trans h3 h2) (hval ▸ h1)
    · have h1 := (hlt_step t₂).2
      have h2 := (hlt_step t₁).1
      have h3 : sigmaObj D (t₂.idx.1 + 1) ≤ sigmaObj D t₁.idx.1 := sigmaObj_le_of_le D hgt
      exact not_lt_of_ge (le_trans h3 h2) (hval.symm ▸ h1)
  rcases t₁ with ⟨k₁, v₁⟩
  rcases t₂ with ⟨k₂, v₂⟩
  dsimp only at hidx
  subst hidx
  congr 1
  cases v₁ with
  | none =>
    cases v₂ with
    | none => rfl
    | some β₂ =>
      exfalso
      change sigmaObj D k₁.1 = sigmaObj D k₁.1 + 1 + β₂.1 at hval
      have hlt : sigmaObj D k₁.1 < sigmaObj D k₁.1 + 1 + β₂.1 :=
        lt_of_lt_of_le (Order.lt_succ _) le_self_add
      exact ne_of_lt hlt hval
  | some β₁ =>
    cases v₂ with
    | none =>
      exfalso
      change sigmaObj D k₁.1 + 1 + β₁.1 = sigmaObj D k₁.1 at hval
      have hlt : sigmaObj D k₁.1 < sigmaObj D k₁.1 + 1 + β₁.1 :=
        lt_of_lt_of_le (Order.lt_succ _) le_self_add
      exact ne_of_lt hlt hval.symm
    | some β₂ =>
      congr 1
      apply Subtype.ext
      change sigmaObj D k₁.1 + 1 + β₁.1 = sigmaObj D k₁.1 + 1 + β₂.1 at hval
      exact add_left_cancel hval

theorem toVal_surjective (D : PreDilator) (n : ℕ) : Function.Surjective (@toVal D n) := by
  induction n with
  | zero =>
    intro x
    exact False.elim (not_lt_of_ge (zero_le : (0 : Ord) ≤ x.1) x.2)
  | succ n ih =>
    intro ⟨x, hx⟩
    rcases lt_or_ge x (sigmaObj D n) with hlt | hge
    · rcases ih ⟨x, hlt⟩ with ⟨⟨k, v⟩, hkv⟩
      refine ⟨⟨k.castSucc, v⟩, Subtype.ext ?_⟩
      have hv := congrArg Subtype.val hkv
      cases v <;> exact hv
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact ⟨⟨Fin.last n, none⟩, Subtype.ext rfl⟩
      · have h1 : sigmaObj D n + 1 ≤ x := Order.succ_le_of_lt hgt
        let β : Ord := x - (sigmaObj D n + 1)
        have hβ_eq : sigmaObj D n + 1 + β = x := Ordinal.add_sub_cancel_of_le h1
        have hβ_lt : β < D.obj n := by
          by_contra hnot
          have hge2 : D.obj n ≤ β := le_of_not_gt hnot
          have hle2 : sigmaObj D (n + 1) ≤ x := by
            calc sigmaObj D (n + 1) = sigmaObj D n + 1 + D.obj n := by simp [sigmaObj, add_assoc]
              _ ≤ sigmaObj D n + 1 + β := add_le_add_right hge2 _
              _ = x := hβ_eq
          exact not_lt_of_ge hle2 hx
        exact ⟨⟨Fin.last n, some ⟨β, hβ_lt⟩⟩, Subtype.ext hβ_eq⟩

noncomputable def equiv (D : PreDilator) (n : ℕ) : SigmaTerm D n ≃ Iio (sigmaObj D n) :=
  Equiv.ofBijective (@toVal D n) ⟨toVal_injective D n, toVal_surjective D n⟩

@[simp] theorem equiv_symm_toVal (D : PreDilator) (n : ℕ) (t : SigmaTerm D n) :
    (equiv D n).symm (toVal t) = t :=
  (equiv D n).symm_apply_apply t

theorem toVal_lt_iff {D : PreDilator} {n : ℕ} (t₁ t₂ : SigmaTerm D n) :
    toVal t₁ < toVal t₂ ↔
      t₁.idx < t₂.idx ∨
      ∃ h : t₁.idx = t₂.idx,
        match t₁.val, h ▸ t₂.val with
        | none, some _ => True
        | some β₁, some β₂ => β₁ < β₂
        | _, none => False := by
  have hlt_step : ∀ (t : SigmaTerm D n),
      sigmaObj D t.idx.1 ≤ (toVal t).1 ∧ (toVal t).1 < sigmaObj D (t.idx.1 + 1) := by
    rintro ⟨k, v⟩
    cases v with
    | none => exact ⟨le_rfl, (sigmaObj_strictMono D) (Nat.lt_succ_self k.1)⟩
    | some β =>
      refine ⟨le_trans le_self_add le_self_add, ?_⟩
      show sigmaObj D k.1 + 1 + β.1 < sigmaObj D k.1 + (1 + D.obj k.1)
      rw [← add_assoc]; exact add_lt_add_right β.2 (sigmaObj D k.1 + 1)
  rcases t₁ with ⟨k₁, v₁⟩
  rcases t₂ with ⟨k₂, v₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · intro _
      show (toVal ⟨k₁, v₁⟩).1 < (toVal ⟨k₂, v₂⟩).1
      exact lt_of_lt_of_le (hlt_step ⟨k₁, v₁⟩).2 (le_trans (sigmaObj_le_of_le D hlt) (hlt_step ⟨k₂, v₂⟩).1)
  · simp only [lt_irrefl, false_or, exists_true_left]
    cases v₁ with
    | none =>
      cases v₂ with
      | none => simp [toVal]
      | some β₂ =>
        simp only [iff_true]
        show sigmaObj D k₁.1 < sigmaObj D k₁.1 + 1 + β₂.1
        exact lt_of_lt_of_le (Order.lt_succ _) le_self_add
    | some β₁ =>
      cases v₂ with
      | none =>
        simp only [iff_false, not_lt]
        show sigmaObj D k₁.1 ≤ sigmaObj D k₁.1 + 1 + β₁.1
        exact le_trans le_self_add le_self_add
      | some β₂ =>
        show sigmaObj D k₁.1 + 1 + β₁.1 < sigmaObj D k₁.1 + 1 + β₂.1 ↔ β₁.1 < β₂.1
        exact add_lt_add_iff_left _
  · constructor
    · intro hlt
      exfalso
      have hrev : (toVal ⟨k₂, v₂⟩).1 < (toVal ⟨k₁, v₁⟩).1 :=
        lt_of_lt_of_le (hlt_step ⟨k₂, v₂⟩).2 (le_trans (sigmaObj_le_of_le D hgt) (hlt_step ⟨k₁, v₁⟩).1)
      exact lt_asymm hlt hrev
    · rintro (hlt | ⟨heq, _⟩)
      · exact False.elim (lt_asymm hlt hgt)
      · dsimp only at heq; subst heq; exact False.elim (lt_irrefl _ hgt)

end SigmaTerm

/-- Restrict an order embedding `f : Fin m ↪o Fin n` to `f ↾ k : Fin k ↪o Fin (f k)`. -/
def finRestrict {m n : ℕ} (f : Fin m ↪o Fin n) (k : Fin m) : Fin k.1 ↪o Fin (f k).1 :=
  ⟨⟨fun j => ⟨(f ⟨j.1, lt_trans j.2 k.2⟩).1, f.strictMono (show (⟨j.1, lt_trans j.2 k.2⟩ : Fin m) < k from j.2)⟩,
    fun j₁ j₂ h => by
      have h1 : f ⟨j₁.1, lt_trans j₁.2 k.2⟩ = f ⟨j₂.1, lt_trans j₂.2 k.2⟩ :=
        Fin.ext (by simpa using congrArg Fin.val h)
      exact Fin.ext (by simpa using congrArg Fin.val (f.injective h1))⟩,
    by
      intro j₁ j₂
      show (f ⟨j₁.1, lt_trans j₁.2 k.2⟩).1 ≤ (f ⟨j₂.1, lt_trans j₂.2 k.2⟩).1 ↔ j₁.1 ≤ j₂.1
      exact f.le_iff_le⟩

theorem finRestrict_refl {n : ℕ} (k : Fin n) :
    finRestrict (RelEmbedding.refl (· ≤ ·)) k = RelEmbedding.refl (· ≤ ·) := by
  ext j; rfl

theorem finRestrict_comp {k m n : ℕ} (f : Fin k ↪o Fin m) (g : Fin m ↪o Fin n) (i : Fin k) :
    finRestrict (f.trans g) i = (finRestrict f i).trans (finRestrict g (f i)) := by
  ext j; rfl

/-- Freund Definition 3.2: `ΣD` as a `NormalPreDilator`. -/
noncomputable def sigmaPreDilator (D : PreDilator) : NormalPreDilator where
  obj := sigmaObj D
  map := fun {m n} f =>
    OrderEmbedding.ofStrictMono
      (fun x =>
        match (SigmaTerm.equiv D m).symm x with
        | ⟨k, none⟩ => SigmaTerm.toVal ⟨f k, none⟩
        | ⟨k, some β⟩ => SigmaTerm.toVal ⟨f k, some (D.map (finRestrict f k) β)⟩)
      (by
        intro x₁ x₂ hlt
        dsimp only
        generalize ht₁ : (SigmaTerm.equiv D m).symm x₁ = t₁
        generalize ht₂ : (SigmaTerm.equiv D m).symm x₂ = t₂
        have hx₁ : SigmaTerm.toVal t₁ = x₁ := by rw [← ht₁]; exact (SigmaTerm.equiv D m).apply_symm_apply x₁
        have hx₂ : SigmaTerm.toVal t₂ = x₂ := by rw [← ht₂]; exact (SigmaTerm.equiv D m).apply_symm_apply x₂
        have htlt : SigmaTerm.toVal t₁ < SigmaTerm.toVal t₂ := by rw [hx₁, hx₂]; exact hlt
        rw [SigmaTerm.toVal_lt_iff] at htlt
        rcases t₁ with ⟨k₁, v₁⟩
        rcases t₂ with ⟨k₂, v₂⟩
        rcases htlt with hklt | ⟨heq, hv⟩
        · cases v₁ <;> cases v₂ <;> rw [SigmaTerm.toVal_lt_iff] <;> exact Or.inl (f.strictMono hklt)
        · dsimp only at heq
          subst heq
          cases v₁ with
          | none =>
            cases v₂ with
            | none => exact False.elim hv
            | some β₂ => rw [SigmaTerm.toVal_lt_iff]; exact Or.inr ⟨rfl, trivial⟩
          | some β₁ =>
            cases v₂ with
            | none => exact False.elim hv
            | some β₂ =>
              rw [SigmaTerm.toVal_lt_iff]
              exact Or.inr ⟨rfl, (D.map (finRestrict f k₁)).strictMono hv⟩)
  map_refl := fun n x => by
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    generalize ht : (SigmaTerm.equiv D n).symm x = t
    have htv : SigmaTerm.toVal t = x := by rw [← ht]; exact (SigmaTerm.equiv D n).apply_symm_apply x
    rcases t with ⟨k, v⟩
    cases v with
    | none => exact htv
    | some β =>
      have hβ : D.map (finRestrict (RelEmbedding.refl (· ≤ ·)) k) β = β := by
        rw [finRestrict_refl]; exact D.map_refl k.1 β
      show SigmaTerm.toVal ⟨k, some (D.map (finRestrict (RelEmbedding.refl (· ≤ ·)) k) β)⟩ = x
      rw [hβ]
      exact htv
  map_comp := fun {k m n} f g x => by
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    generalize ht : (SigmaTerm.equiv D k).symm x = t
    rcases t with ⟨i, v⟩
    cases v with
    | none =>
      rw [SigmaTerm.equiv_symm_toVal]; rfl
    | some β =>
      rw [SigmaTerm.equiv_symm_toVal]
      have hcomp : D.map (finRestrict (f.trans g) i) β =
          D.map (finRestrict g (f i)) (D.map (finRestrict f i) β) := by
        rw [finRestrict_comp]; exact D.map_comp _ _ β
      show SigmaTerm.toVal ⟨g (f i), some (D.map (finRestrict (f.trans g) i) β)⟩ =
        SigmaTerm.toVal ⟨g (f i), some (D.map (finRestrict g (f i)) (D.map (finRestrict f i) β))⟩
      rw [hcomp]
  supp := fun n x =>
    match (SigmaTerm.equiv D n).symm x with
    | ⟨k, none⟩ => {k}
    | ⟨k, some β⟩ => insert k ((D.supp k.1 β).map ⟨Fin.castLE k.2.le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩)
  supp_natural := fun {m n} f x => by
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    generalize ht : (SigmaTerm.equiv D m).symm x = t
    rcases t with ⟨k, v⟩
    cases v with
    | none =>
      rw [SigmaTerm.equiv_symm_toVal]; simp
    | some β =>
      rw [SigmaTerm.equiv_symm_toVal]
      dsimp only
      rw [D.supp_natural]
      ext j
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro (rfl | ⟨a, ⟨b, hb, rfl⟩, rfl⟩)
        · exact ⟨k, Or.inl rfl, rfl⟩
        · exact ⟨⟨b.1, lt_trans b.2 k.2⟩, Or.inr ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨a, (rfl | ⟨b, hb, rfl⟩), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨finRestrict f k b, ⟨b, hb, rfl⟩, rfl⟩
  supp_cond := fun {m n} f y hy => by
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    generalize ht : (SigmaTerm.equiv D n).symm y = t
    have htv : SigmaTerm.toVal t = y := by rw [← ht]; exact (SigmaTerm.equiv D n).apply_symm_apply y
    rcases t with ⟨k, v⟩
    rw [ht] at hy
    cases v with
    | none =>
      rcases hy k (Finset.mem_singleton_self k) with ⟨j, hj⟩
      refine ⟨SigmaTerm.toVal ⟨j, none⟩, ?_⟩
      rw [SigmaTerm.equiv_symm_toVal]
      dsimp only
      rw [hj, htv]
    | some β =>
      rcases hy k (Finset.mem_insert_self k _) with ⟨j, hj⟩
      have hβ_sub : ∀ i ∈ D.supp k.1 β, ∃ a : Fin j.1, finRestrict f j a = (Fin.cast (congrArg Fin.val hj.symm) i) := by
        intro i hi
        have hmem : Fin.castLE k.2.le i ∈ insert k ((D.supp k.1 β).map
            ⟨Fin.castLE k.2.le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) :=
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        rcases hy _ hmem with ⟨a, ha⟩
        have halt : a < j := by
          rw [← f.lt_iff_lt, ha, hj]
          exact i.2
        refine ⟨⟨a.1, halt⟩, ?_⟩
        ext
        show (f ⟨a.1, lt_trans halt j.2⟩).1 = i.1
        have hval := congrArg Fin.val ha
        simpa using hval
      have hβ_cond : ∀ i ∈ D.supp (f j).1 (hj ▸ β), ∃ a : Fin j.1, finRestrict f j a = i := by
        intro i hi
        have hi' : Fin.cast (congrArg Fin.val hj) i ∈ D.supp k.1 β := by
          subst hj; exact hi
        rcases hβ_sub _ hi' with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        ext; exact congrArg Fin.val ha
      rcases D.supp_cond (finRestrict f j) (hj ▸ β) hβ_cond with ⟨β₀, hβ₀⟩
      refine ⟨SigmaTerm.toVal ⟨j, some β₀⟩, ?_⟩
      rw [SigmaTerm.equiv_symm_toVal]
      dsimp only
      subst hj
      rw [hβ₀]
      exact htv
  mu := fun _ k => SigmaTerm.toVal ⟨k, none⟩
  mu_natural := fun {m n} f i => by
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    rw [SigmaTerm.equiv_symm_toVal]
  mu_iff := fun n i x => by
    generalize ht : (SigmaTerm.equiv D n).symm x = t
    have htv : SigmaTerm.toVal t = x := by rw [← ht]; exact (SigmaTerm.equiv D n).apply_symm_apply x
    rw [← htv, SigmaTerm.toVal_lt_iff]
    rcases t with ⟨k, v⟩
    cases v with
    | none =>
      simp only [Finset.mem_singleton, forall_eq]
      constructor
      · rintro (hlt | ⟨heq, hf⟩)
        · exact hlt
        · subst heq; exact False.elim hf
      · exact Or.inl
    | some β =>
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (hlt | ⟨heq, hf⟩)
        · rintro j (rfl | ⟨a, _, rfl⟩)
          · exact hlt
          · exact lt_trans a.2 hlt
        · subst heq; exact False.elim hf
      · intro h
        exact Or.inl (h k (Or.inl rfl))

private theorem le_add_one (α : Ord) : α ≤ α + 1 := Order.le_succ α
private theorem lt_add_one (α : Ord) : α < α + 1 := Order.lt_succ α
private theorem add_one_le_of_lt {α β : Ord} (h : α < β) : α + 1 ≤ β :=
  Order.succ_le_of_lt h
private theorem ofT_lt_ofT_iff {α : Ord} {x y : α.ToType} :
    (ofT x).1 < (ofT y).1 ↔ x < y :=
  ofT_lt_iff
private theorem ofT_le_ofT_iff {α : Ord} {x y : α.ToType} :
    (ofT x).1 ≤ (ofT y).1 ↔ x ≤ y :=
  Ordinal.ToType.mk.symm.le_iff_le

private noncomputable def xiEvalFun (D : PreDilator) (α : Ord) (e : D.Eval α) :
    (sigmaPreDilator D).toPreDilator.Eval (α + 1) :=
  { arity := e.arity + 1
    code := toT (SigmaTerm.toVal ⟨Fin.last e.arity, some (ofT e.code)⟩)
    isTrace := by
      rw [ofT_toT]
      dsimp only [sigmaPreDilator]
      rw [SigmaTerm.equiv_symm_toVal]
      dsimp only
      have htr : D.supp (Fin.last e.arity).1 (ofT e.code) = Finset.univ := e.isTrace
      rw [htr]
      ext j
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and, iff_true]
      by_cases hj : j.1 < e.arity
      · exact Or.inr ⟨⟨j.1, hj⟩, rfl⟩
      · exact Or.inl (Fin.ext (by have := j.2; simp only [Fin.val_last]; omega))
    params :=
      OrderEmbedding.ofStrictMono
        (fun i =>
          if h : i.1 < e.arity then
            inclToType (le_add_one α) (e.params ⟨i.1, h⟩)
          else
            toT ⟨α, lt_add_one α⟩)
        (by
          intro i j hij
          dsimp only
          split_ifs with hi hj hj
          · exact (inclToType (le_add_one α)).strictMono
              (e.params.strictMono (show (⟨i.1, hi⟩ : Fin e.arity) < ⟨j.1, hj⟩ from hij))
          · rw [← ofT_lt_ofT_iff, ofT_inclToType, ofT_toT]
            exact (ofT (e.params ⟨i.1, hi⟩)).2
          · exfalso; have : i.1 < j.1 := hij; omega
          · exfalso; have : i.1 < j.1 := hij; have := j.2; omega) }

private theorem xiEvalFun_strictMono (D : PreDilator) (α : Ord) :
    StrictMono (xiEvalFun D α) := by
      intro e₁ e₂ hlt
      let S₁ : Finset α.ToType := Finset.univ.image e₁.params
      let S₂ : Finset α.ToType := Finset.univ.image e₂.params
      let S := S₁ ∪ S₂
      let S₁' : Finset (α + 1).ToType := Finset.univ.image (fun i : Fin (e₁.arity + 1) =>
        if h : i.1 < e₁.arity then inclToType (le_add_one α) (e₁.params ⟨i.1, h⟩)
        else toT ⟨α, lt_add_one α⟩)
      let S₂' : Finset (α + 1).ToType := Finset.univ.image (fun i : Fin (e₂.arity + 1) =>
        if h : i.1 < e₂.arity then inclToType (le_add_one α) (e₂.params ⟨i.1, h⟩)
        else toT ⟨α, lt_add_one α⟩)
      let S' := S₁' ∪ S₂'
      have he₁S : ∀ i, e₁.params i ∈ S := fun i =>
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have he₂S : ∀ i, e₂.params i ∈ S := fun i =>
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      change e₁.lt e₂ at hlt
      rw [PreDilator.Eval.lt_iff_of_superset e₁ e₂ S he₁S he₂S] at hlt
      change PreDilator.Eval.lt _ _
      rw [PreDilator.Eval.lt_iff_of_superset _ _ S'
        (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]
      have hS'_eq : S' = insert (toT ⟨α, lt_add_one α⟩) (S.map (inclToType (le_add_one α)).toEmbedding) := by
        ext x
        simp only [S', S₁', S₂', S, S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_map,
          Finset.mem_image, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · split_ifs with hi
            · exact Or.inr ⟨e₁.params ⟨i.1, hi⟩, Or.inl ⟨⟨i.1, hi⟩, rfl⟩, rfl⟩
            · exact Or.inl rfl
          · split_ifs with hi
            · exact Or.inr ⟨e₂.params ⟨i.1, hi⟩, Or.inr ⟨⟨i.1, hi⟩, rfl⟩, rfl⟩
            · exact Or.inl rfl
        · rintro (rfl | ⟨y, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩)
          · exact Or.inl ⟨Fin.last e₁.arity, by simp⟩
          · exact Or.inl ⟨i.castSucc, by simp⟩
          · exact Or.inr ⟨i.castSucc, by simp⟩
      have hnotmem : toT ⟨α, lt_add_one α⟩ ∉ S.map (inclToType (le_add_one α)).toEmbedding := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨y, _, hy⟩
        have hv : (ofT y).1 = α := by
          have := congrArg (fun z => (ofT z).1) hy
          simpa [ofT_inclToType, ofT_toT] using this
        have hlt_y : (ofT y).1 < α := (ofT y).2
        exact ne_of_lt hlt_y hv
      have hcard : S'.card = S.card + 1 := by
        rw [hS'_eq, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
      -- Identify the `factorEmb` maps for `xiEval e₁` and `xiEval e₂` into `S'`
      have hlast_S' : ∀ k : Fin S'.card,
          ((S'.orderIsoOfFin rfl k).1 = toT ⟨α, lt_add_one α⟩) ↔ k.1 = S.card := by
        intro k
        have htop : ∀ y ∈ S', y ≤ toT ⟨α, lt_add_one α⟩ := by
          intro y hy
          rw [hS'_eq] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
            dsimp only [RelEmbedding.coe_toEmbedding]
            rw [← ofT_le_ofT_iff, ofT_inclToType, ofT_toT]
            exact le_of_lt (ofT z).2
        have hmem_top : toT ⟨α, lt_add_one α⟩ ∈ S' := by rw [hS'_eq]; exact Finset.mem_insert_self _ _
        let ktop : Fin S'.card := ⟨S.card, by omega⟩
        have hval_top : (S'.orderIsoOfFin rfl ktop).1 = toT ⟨α, lt_add_one α⟩ := by
          apply le_antisymm (htop _ (S'.orderIsoOfFin rfl ktop).2)
          have hle : (S'.orderIsoOfFin rfl).symm ⟨toT ⟨α, lt_add_one α⟩, hmem_top⟩ ≤ ktop := by
            show ((S'.orderIsoOfFin rfl).symm ⟨toT ⟨α, lt_add_one α⟩, hmem_top⟩).1 ≤ S.card
            have := ((S'.orderIsoOfFin rfl).symm ⟨toT ⟨α, lt_add_one α⟩, hmem_top⟩).2
            omega
          have h2 : (⟨toT ⟨α, lt_add_one α⟩, hmem_top⟩ : S') ≤ S'.orderIsoOfFin rfl ktop := by
            simpa only [OrderIso.apply_symm_apply] using (S'.orderIsoOfFin rfl).monotone hle
          exact h2
        constructor
        · intro heq
          have hk : k = ktop := (S'.orderIsoOfFin rfl).injective (Subtype.ext (heq.trans hval_top.symm))
          exact congrArg Fin.val hk
        · intro heq
          have hk : k = ktop := Fin.ext heq
          rw [hk]; exact hval_top
      have hinit_S' : ∀ (j : Fin S.card),
          (S'.orderIsoOfFin rfl ⟨j.1, by omega⟩).1 = inclToType (le_add_one α) (S.orderIsoOfFin rfl j).1 := by
        have hmem_of_S : ∀ z ∈ S, inclToType (le_add_one α) z ∈ S' := fun z hz => by
          rw [hS'_eq]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hz, rfl⟩)
        have hmem_top : toT ⟨α, lt_add_one α⟩ ∈ S' := by rw [hS'_eq]; exact Finset.mem_insert_self _ _
        have hmem_map_of_ne : ∀ y : S', y.1 ≠ toT ⟨α, lt_add_one α⟩ →
            y.1 ∈ S.map (inclToType (le_add_one α)).toEmbedding := fun y hy => by
          have h1 : y.1 ∈ insert (toT ⟨α, lt_add_one α⟩) (S.map (inclToType (le_add_one α)).toEmbedding) :=
            hS'_eq ▸ y.2
          exact (Finset.mem_insert.mp h1).resolve_left hy
        let fiso : Fin S'.card ≃o S' :=
          { toFun := fun k =>
              if h : k.1 < S.card then
                ⟨inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨k.1, h⟩).1,
                  hmem_of_S _ (S.orderIsoOfFin rfl ⟨k.1, h⟩).2⟩
              else
                ⟨toT ⟨α, lt_add_one α⟩, hmem_top⟩
            invFun := fun y =>
              if h : y.1 = toT ⟨α, lt_add_one α⟩ then ⟨S.card, by omega⟩
              else
                let hy := hmem_map_of_ne y h
                let z := (Finset.mem_map.mp hy).choose
                have hz := (Finset.mem_map.mp hy).choose_spec
                ⟨((S.orderIsoOfFin rfl).symm ⟨z, hz.1⟩).1, by omega⟩
            left_inv := fun k => by
              ext; dsimp only
              split_ifs with h1 h2 h3
              · exfalso
                have hv : (ofT (S.orderIsoOfFin rfl ⟨k.1, h1⟩).1).1 = α := by
                  have := congrArg (fun z => (ofT z).1) h2
                  simpa [ofT_inclToType, ofT_toT] using this
                have hlt_y : (ofT (S.orderIsoOfFin rfl ⟨k.1, h1⟩).1).1 < α := (ofT _).2
                exact ne_of_lt hlt_y hv
              · dsimp only
                have hy := hmem_map_of_ne ⟨inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨k.1, h1⟩).1,
                  hmem_of_S _ (S.orderIsoOfFin rfl ⟨k.1, h1⟩).2⟩ h2
                have hspec := (Finset.mem_map.mp hy).choose_spec
                have hzeq : (Finset.mem_map.mp hy).choose = (S.orderIsoOfFin rfl ⟨k.1, h1⟩).1 :=
                  (inclToType (le_add_one α)).injective hspec.2
                have hsub : (⟨(Finset.mem_map.mp hy).choose, hspec.1⟩ : S) = S.orderIsoOfFin rfl ⟨k.1, h1⟩ :=
                  Subtype.ext hzeq
                rw [hsub, OrderIso.symm_apply_apply]
              · dsimp only; have := k.2; omega
              · exfalso; exact h3 rfl
            right_inv := fun y => by
              apply Subtype.ext; dsimp only
              by_cases h1 : y.1 = toT ⟨α, lt_add_one α⟩
              · simp only [h1, ↓reduceDIte, lt_irrefl]
              · simp only [h1, ↓reduceDIte]
                have hy := hmem_map_of_ne y h1
                have hspec := (Finset.mem_map.mp hy).choose_spec
                have hltS : ((S.orderIsoOfFin rfl).symm ⟨(Finset.mem_map.mp hy).choose, hspec.1⟩).1 < S.card :=
                  ((S.orderIsoOfFin rfl).symm _).2
                simp only [hltS, ↓reduceDIte]
                change inclToType (le_add_one α) (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨(Finset.mem_map.mp hy).choose, hspec.1⟩)).1 = y.1
                rw [OrderIso.apply_symm_apply]
                exact hspec.2
            map_rel_iff' := by
              intro a b
              dsimp only [Equiv.coe_fn_mk]
              by_cases ha : a.1 < S.card <;> by_cases hb : b.1 < S.card
              · rw [dif_pos ha, dif_pos hb]
                change inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨a.1, ha⟩).1 ≤
                  inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨b.1, hb⟩).1 ↔ a ≤ b
                rw [(inclToType (le_add_one α)).le_iff_le]
                change (S.orderIsoOfFin rfl ⟨a.1, ha⟩ : S) ≤ S.orderIsoOfFin rfl ⟨b.1, hb⟩ ↔ a ≤ b
                rw [(S.orderIsoOfFin rfl).le_iff_le]
                exact Iff.rfl
              · rw [dif_pos ha, dif_neg hb]
                change inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨a.1, ha⟩).1 ≤
                  toT ⟨α, lt_add_one α⟩ ↔ a ≤ b
                constructor
                · intro _; have := b.2; exact show a.1 ≤ b.1 by omega
                · intro _
                  rw [← ofT_le_ofT_iff, ofT_inclToType, ofT_toT]
                  exact le_of_lt (ofT (S.orderIsoOfFin rfl ⟨a.1, ha⟩).1).2
              · rw [dif_neg ha, dif_pos hb]
                change toT ⟨α, lt_add_one α⟩ ≤
                  inclToType (le_add_one α) (S.orderIsoOfFin rfl ⟨b.1, hb⟩).1 ↔ a ≤ b
                constructor
                · intro hle
                  exfalso
                  have hle' : α ≤ (ofT (S.orderIsoOfFin rfl ⟨b.1, hb⟩).1).1 := by
                    have h1 := ofT_le_ofT_iff.mpr hle
                    simpa [ofT_inclToType, ofT_toT] using h1
                  exact not_lt_of_ge hle' (ofT _).2
                · intro hle; exfalso; exact ha (lt_of_le_of_lt hle hb)
              · rw [dif_neg ha, dif_neg hb]
                change toT ⟨α, lt_add_one α⟩ ≤ toT ⟨α, lt_add_one α⟩ ↔ a ≤ b
                exact ⟨fun _ => by have := a.2; have := b.2; exact show a.1 ≤ b.1 by omega,
                  fun _ => le_rfl⟩ }
        have heq : S'.orderIsoOfFin rfl = fiso := Subsingleton.elim _ _
        intro j
        rw [heq]
        simp [fiso, j.2]
      -- Now evaluate `sigmaPreDilator.map` on both sides
      have hmap : ∀ {m n} (f : Fin m ↪o Fin n) (k : Fin m) (β : Iio (D.obj k.1)),
          (sigmaPreDilator D).map f (SigmaTerm.toVal ⟨k, some β⟩) =
            SigmaTerm.toVal ⟨f k, some (D.map (finRestrict f k) β)⟩ := by
        intro m n f k β
        change (match (SigmaTerm.equiv D m).symm (SigmaTerm.toVal ⟨k, some β⟩) with
          | ⟨k', none⟩ => SigmaTerm.toVal ⟨f k', none⟩
          | ⟨k', some β'⟩ => SigmaTerm.toVal ⟨f k', some (D.map (finRestrict f k') β')⟩) = _
        rw [SigmaTerm.equiv_symm_toVal]
      have hcode₁ : ofT (xiEvalFun D α e₁).code = SigmaTerm.toVal ⟨Fin.last e₁.arity, some (ofT e₁.code)⟩ :=
        ofT_toT _
      have hcode₂ : ofT (xiEvalFun D α e₂).code = SigmaTerm.toVal ⟨Fin.last e₂.arity, some (ofT e₂.code)⟩ :=
        ofT_toT _
      rw [hcode₁, hcode₂]
      refine lt_of_eq_of_lt (hmap _ (Fin.last e₁.arity) (ofT e₁.code))
        (lt_of_lt_of_eq ?_ (hmap _ (Fin.last e₂.arity) (ofT e₂.code)).symm)
      refine (SigmaTerm.toVal_lt_iff _ _).mpr ?_
      have hlast₁ : (factorEmb _ S' _ (Fin.last e₁.arity)).1 = S.card := by
        rw [← hlast_S']
        simp [factorEmb]
      have hlast₂ : (factorEmb _ S' _ (Fin.last e₂.arity)).1 = S.card := by
        rw [← hlast_S']
        simp [factorEmb]
      have hidx_eq : factorEmb _ S' _ (Fin.last e₁.arity) = factorEmb _ S' _ (Fin.last e₂.arity) :=
        Fin.ext (hlast₁.trans hlast₂.symm)
      refine Or.inr ⟨hidx_eq, ?_⟩
      -- Both sides evaluate `D.map` on `factorEmb e₁.params S` and `factorEmb e₂.params S` up to `Fin.cast`!
      have hres₁ : finRestrict (factorEmb _ S' _) (Fin.last e₁.arity) =
          (factorEmb e₁.params S (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).trans
            (Fin.castOrderIso hlast₁.symm).toOrderEmbedding := by
        ext j
        have h2 := hinit_S' (factorEmb e₁.params S (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j)
        have h3 : (S.orderIsoOfFin rfl (factorEmb e₁.params S (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j)).1 =
            e₁.params j := by
          simp [factorEmb]
        rw [h3] at h2
        have hsub : S'.orderIsoOfFin rfl (factorEmb _ S' _ ⟨j.1, lt_trans j.2 (Nat.lt_succ_self _)⟩) =
            S'.orderIsoOfFin rfl ⟨(factorEmb e₁.params S (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j).1, by omega⟩ := by
          apply Subtype.ext
          rw [h2]
          simp [factorEmb, j.2]
        exact congrArg Fin.val ((S'.orderIsoOfFin rfl).injective hsub)
      have hres₂ : finRestrict (factorEmb _ S' _) (Fin.last e₂.arity) =
          (factorEmb e₂.params S (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).trans
            (Fin.castOrderIso hlast₂.symm).toOrderEmbedding := by
        ext j
        have h2 := hinit_S' (factorEmb e₂.params S (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j)
        have h3 : (S.orderIsoOfFin rfl (factorEmb e₂.params S (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j)).1 =
            e₂.params j := by
          simp [factorEmb]
        rw [h3] at h2
        have hsub : S'.orderIsoOfFin rfl (factorEmb _ S' _ ⟨j.1, lt_trans j.2 (Nat.lt_succ_self _)⟩) =
            S'.orderIsoOfFin rfl ⟨(factorEmb e₂.params S (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j).1, by omega⟩ := by
          apply Subtype.ext
          rw [h2]
          simp [factorEmb, j.2]
        exact congrArg Fin.val ((S'.orderIsoOfFin rfl).injective hsub)
      -- Now transport `hidx_eq` and compare via `D.map_comp`
      have hcast_eq : hidx_eq ▸ some (D.map (finRestrict (factorEmb _ S' _) (Fin.last e₂.arity)) (ofT e₂.code)) =
          some (D.map ((factorEmb e₂.params S (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).trans
            (Fin.castOrderIso hlast₁.symm).toOrderEmbedding) (ofT e₂.code)) := by
        have hEq : (factorEmb _ S' _ (Fin.last e₂.arity)).1 = (factorEmb _ S' _ (Fin.last e₁.arity)).1 :=
          congrArg Fin.val hidx_eq.symm
        rw [hres₂]
        generalize_proofs p1 p2
        revert hidx_eq p2
        generalize (factorEmb _ S' _ (Fin.last e₁.arity)) = k₁
        generalize (factorEmb _ S' _ (Fin.last e₂.arity)) = k₂
        intro hidx_eq; subst hidx_eq; intro p2
        rfl
      rw [hcast_eq, hres₁, D.map_comp, D.map_comp]
      exact (D.map (Fin.castOrderIso hlast₁.symm).toOrderEmbedding).strictMono hlt

/-- Freund Proposition 3.3: `ξ̄_α : D̄(α) ↪o (ΣD)̄(α + 1)`. -/
noncomputable def xiEval (D : PreDilator) (α : Ord) :
    D.Eval α ↪o (sigmaPreDilator D).toPreDilator.Eval (α + 1) :=
  OrderEmbedding.ofStrictMono (xiEvalFun D α) (xiEvalFun_strictMono D α)

@[simp] theorem xiEval_apply (D : PreDilator) (α : Ord) (e : D.Eval α) :
    xiEval D α e = xiEvalFun D α e := rfl

/-- Range of `xiEval D α` is `{ρ : (ΣD)̄(α + 1) | μ_{α+1}(α) < ρ}` (Freund Prop 3.3). -/
theorem mem_range_xiEval_iff (D : PreDilator) (α : Ord)
    (ρ : (sigmaPreDilator D).toPreDilator.Eval (α + 1)) :
    (∃ e : D.Eval α, xiEval D α e = ρ) ↔
      (sigmaPreDilator D).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) < ρ := by
  constructor
  · rintro ⟨e, rfl⟩
    have hle : (sigmaPreDilator D).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) ≤ xiEval D α e := by
      by_contra hlt
      have h := ((sigmaPreDilator D).lt_muEval_iff (α + 1) (xiEval D α e) (toT ⟨α, lt_add_one α⟩)).mp
        (lt_of_not_ge hlt) (Fin.last e.arity)
      have hv : (xiEval D α e).params (Fin.last e.arity) = toT ⟨α, lt_add_one α⟩ := by
        change (if h : (Fin.last e.arity).1 < e.arity then _ else toT ⟨α, lt_add_one α⟩) = toT ⟨α, lt_add_one α⟩
        simp
      rw [hv] at h
      exact lt_irrefl _ h
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hcode : HEq ((sigmaPreDilator D).muEval (α + 1) (toT ⟨α, lt_add_one α⟩)).code (xiEval D α e).code := by
        rw [heq]
      have har : e.arity + 1 = 1 := (congrArg PreDilator.Eval.arity heq).symm
      have har0 : e.arity = 0 := by omega
      rcases e with ⟨ear, ecd, etr, eps⟩
      dsimp only at har0 hcode
      subst har0
      have h1 : SigmaTerm.toVal (D := D) (n := 1) ⟨⟨0, Nat.zero_lt_one⟩, none⟩ =
          SigmaTerm.toVal ⟨Fin.last 0, some (ofT ecd)⟩ := by
        have hcode' : toT (SigmaTerm.toVal (D := D) (n := 1) ⟨⟨0, Nat.zero_lt_one⟩, none⟩) =
            toT (SigmaTerm.toVal ⟨Fin.last 0, some (ofT ecd)⟩) := eq_of_heq hcode
        simpa only [ofT_toT] using congrArg ofT hcode'
      have hne := SigmaTerm.toVal_injective D 1 h1
      cases hne
    · exact hlt
  · intro hlt
    have hnotlt : ¬ ρ < (sigmaPreDilator D).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) := not_lt_of_gt hlt
    have hex : ∃ i : Fin ρ.arity, toT ⟨α, lt_add_one α⟩ ≤ ρ.params i := by
      by_contra hno
      push Not at hno
      exact hnotlt (((sigmaPreDilator D).lt_muEval_iff (α + 1) ρ (toT ⟨α, lt_add_one α⟩)).mpr hno)
    rcases hex with ⟨i₀, hi₀⟩
    have hpos : 0 < ρ.arity := Nat.pos_of_ne_zero (fun h0 => by have := i₀.2; omega)
    have hlast : ρ.params ⟨ρ.arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ = toT ⟨α, lt_add_one α⟩ := by
      apply le_antisymm
      · rw [← ofT_le_ofT_iff, ofT_toT]
        exact Order.le_of_lt_succ (ofT (ρ.params _)).2
      · exact le_trans hi₀ (ρ.params.monotone (show i₀ ≤ ⟨ρ.arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ by
          show i₀.1 ≤ ρ.arity - 1; omega))
    -- Inspect `(SigmaTerm.equiv D ρ.arity).symm (ofT ρ.code)`
    generalize ht : (SigmaTerm.equiv D ρ.arity).symm (ofT ρ.code) = t
    have htv : SigmaTerm.toVal t = ofT ρ.code := by rw [← ht]; exact (SigmaTerm.equiv D ρ.arity).apply_symm_apply _
    rcases t with ⟨k, v⟩
    have hsupp := ρ.isTrace
    dsimp only [sigmaPreDilator] at hsupp
    rw [ht] at hsupp
    cases v with
    | none =>
      exfalso
      -- `supp = {k} = univ` forces `ρ.arity = 1`, `k = 0`, so `ρ = muEval (α + 1) α`!
      have har1 : ρ.arity = 1 := by
        have hcard := congrArg Finset.card hsupp
        simp at hcard; exact hcard.symm
      have hk0 : k = ⟨0, by omega⟩ := by ext; have := k.2; omega
      have hρ_eq : ρ = (sigmaPreDilator D).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) := by
        rcases ρ with ⟨ar, cd, tr, ps⟩
        dsimp only at har1 htv hlast hk0
        subst har1
        have hcd : cd = toT ((sigmaPreDilator D).mu 1 ⟨0, Nat.zero_lt_one⟩) := by
          apply Ordinal.ToType.mk.symm.injective
          change ofT cd = ofT (toT _)
          rw [ofT_toT, ← htv, hk0]; rfl
        subst hcd
        congr 1; ext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
        rw [hj]; exact hlast
      exact lt_irrefl _ (hρ_eq ▸ hlt)
    | some β =>
      -- `supp = insert k (D.supp k β) = univ` forces `k.1 + 1 = ρ.arity` and `D.supp k β = univ`!
      dsimp only at hsupp
      have hk_last : k.1 + 1 = ρ.arity := by
        by_contra hne
        have hmem : (⟨ρ.arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin ρ.arity) ∈
            insert k ((D.supp k.1 β).map ⟨Fin.castLE k.2.le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
          rw [hsupp]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have := congrArg Fin.val h1; dsimp only at this; omega
        · rcases Finset.mem_map.mp h2 with ⟨a, _, ha⟩
          have hval : a.1 = ρ.arity - 1 := by simpa using congrArg Fin.val ha
          have := a.2; have := k.2; omega
      have hDsupp : D.supp k.1 β = Finset.univ := by
        ext a
        simp only [Finset.mem_univ, iff_true]
        have hmem : (⟨a.1, lt_trans a.2 k.2⟩ : Fin ρ.arity) ∈
            insert k ((D.supp k.1 β).map ⟨Fin.castLE k.2.le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
          rw [hsupp]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exfalso; have := congrArg Fin.val h1; dsimp only at this; have := a.2; omega
        · rcases Finset.mem_map.mp h2 with ⟨b, hb, hb_eq⟩
          have hab : a = b := Fin.ext (by simpa using (congrArg Fin.val hb_eq).symm)
          exact hab ▸ hb
      -- Construct `e : D.Eval α` with `e.arity = k.1`
      let e : D.Eval α :=
        { arity := k.1
          code := toT β
          isTrace := by rw [ofT_toT]; exact hDsupp
          params :=
            OrderEmbedding.ofStrictMono
              (fun j => toT ⟨(ofT (ρ.params ⟨j.1, lt_trans j.2 k.2⟩)).1, by
                have hlt1 : ρ.params ⟨j.1, lt_trans j.2 k.2⟩ < ρ.params ⟨ρ.arity - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
                  ρ.params.strictMono (show (⟨j.1, lt_trans j.2 k.2⟩ : Fin ρ.arity) < ⟨ρ.arity - 1, _⟩ by
                    show j.1 < ρ.arity - 1; omega)
                rw [hlast] at hlt1
                have hlt2 := ofT_lt_ofT_iff.mpr hlt1
                exact Set.mem_Iio.mpr (by simpa only [ofT_toT] using hlt2)⟩)
              (by
                intro j₁ j₂ hj
                rw [toT_lt_iff]
                exact Subtype.mk_lt_mk.mpr (ofT_lt_iff.mpr
                  (ρ.params.strictMono (show (⟨j₁.1, _⟩ : Fin ρ.arity) < ⟨j₂.1, _⟩ from hj)))) }
      refine ⟨e, ?_⟩
      have hmk : ∀ (x y : (sigmaPreDilator D).toPreDilator.Eval (α + 1)),
          x.arity = y.arity → HEq x.code y.code → HEq x.params y.params → x = y := by
        rintro ⟨a₁, c₁, t₁, p₁⟩ ⟨a₂, c₂, t₂, p₂⟩ rfl hc hp
        cases eq_of_heq hc; cases eq_of_heq hp; rfl
      apply hmk _ _ hk_last
      · have h1 : ∀ (n m : ℕ) (hm : m + 1 = n)
            (rcd : ((sigmaPreDilator D).obj n).ToType)
            (k' : Fin n) (hk' : k'.1 = m)
            (β' : Iio (D.obj k'.1)) (htv' : SigmaTerm.toVal ⟨k', some β'⟩ = ofT rcd),
            HEq (toT (SigmaTerm.toVal (D := D) (n := m + 1) ⟨Fin.last m, some (hk' ▸ β')⟩)) rcd := by
          rintro n m rfl rcd k' hk' β' htv'
          have hkeq : k' = Fin.last m := Fin.ext hk'
          subst hkeq
          refine heq_of_eq ?_
          apply Ordinal.ToType.mk.symm.injective
          change ofT (toT _) = ofT rcd
          rw [ofT_toT, ← htv']
        have hcode_eq : (xiEval D α e).code =
            toT (SigmaTerm.toVal (D := D) (n := k.1 + 1) ⟨Fin.last k.1, some β⟩) := by
          change toT (SigmaTerm.toVal ⟨Fin.last k.1, some (ofT (toT β))⟩) = _
          rw [ofT_toT]
        rw [hcode_eq]
        exact h1 ρ.arity k.1 hk_last ρ.code k rfl β htv
      · have h2 : ∀ (n m : ℕ) (hm : m + 1 = n)
            (rps : Fin n ↪o (α + 1).ToType)
            (hlast' : rps ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = toT ⟨α, lt_add_one α⟩)
            (e' : D.Eval α) (he'_ar : e'.arity = m)
            (he'_ps : ∀ j : Fin e'.arity, (ofT (e'.params j)).1 = (ofT (rps ⟨j.1, by omega⟩)).1),
            HEq (xiEval D α e').params rps := by
          rintro n m rfl rps hlast' e' rfl he'_ps
          refine heq_of_eq ?_
          ext j
          change (if h : j.1 < e'.arity then inclToType (le_add_one α) (e'.params ⟨j.1, h⟩) else toT ⟨α, lt_add_one α⟩) = rps j
          split_ifs with hj
          · apply Ordinal.ToType.mk.symm.injective
            apply Subtype.ext
            change (ofT (inclToType (le_add_one α) (e'.params ⟨j.1, hj⟩))).1 = (ofT (rps j)).1
            rw [ofT_inclToType]
            exact he'_ps ⟨j.1, hj⟩
          · rw [← hlast']
            congr 1
            ext
            dsimp only
            have : j.1 < e'.arity + 1 := j.2
            omega
        exact h2 ρ.arity k.1 hk_last ρ.params hlast e rfl (fun j => by simp [e])

/-- Freund Proposition 3.3: If `D` is a dilator, then `ΣD` is a normal dilator. -/
noncomputable def sigmaDilator (D : Dilator) : NormalDilator :=
  { toNormalPreDilator := sigmaPreDilator D.toPreDilator
    wf := fun β => by
      -- Every element `x : (ΣD)̄(β)` has `x.arity > 0` (since `ΣD(0) = 0`), hence a largest parameter `α < β`.
      have har_pos : ∀ x : (sigmaPreDilator D.toPreDilator).toPreDilator.Eval β, 0 < x.arity := by
        intro x
        by_contra h0
        have har0 : x.arity = 0 := Nat.eq_zero_of_not_pos h0
        rcases x with ⟨ar, cd, tr, ps⟩
        dsimp only at har0; subst har0
        exact not_lt_of_ge (zero_le : (0 : Ord) ≤ (ofT cd).1) (ofT cd).2
      let maxParam : (sigmaPreDilator D.toPreDilator).toPreDilator.Eval β → Ord :=
        fun x => (ofT (x.params ⟨x.arity - 1, Nat.sub_lt (har_pos x) Nat.one_pos⟩)).1
      have hmax_lt : ∀ x, maxParam x < β := fun x => (ofT _).2
      have hacc_all : ∀ α : Ord, ∀ x : (sigmaPreDilator D.toPreDilator).toPreDilator.Eval β,
          maxParam x = α → Acc (· < ·) x := by
        intro α
        induction α using WellFoundedLT.induction with
        | ind α ih =>
          -- First show `Acc` for `muEval β (toT ⟨α, hαβ⟩)` whenever `α < β`.
          have hacc_mu : ∀ hαβ : α < β,
              Acc (· < ·) ((sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α, hαβ⟩)) := by
            intro hαβ
            refine Acc.intro _ fun y hy => ?_
            have hy_lt : maxParam y < α := by
              have h := ofT_lt_ofT_iff.mpr
                (((sigmaPreDilator D.toPreDilator).lt_muEval_iff β y (toT ⟨α, hαβ⟩)).mp hy
                  ⟨y.arity - 1, Nat.sub_lt (har_pos y) Nat.one_pos⟩)
              rw [ofT_toT] at h
              exact h
            exact ih (maxParam y) hy_lt y rfl
          -- Next show `Acc` for `evalMap (incl (α+1) β) (xiEval α e)` by `D.wf α`.
          have hacc_xi : ∀ (hαβ : α < β) (e : D.toPreDilator.Eval α),
              Acc (· < ·) ((sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                (inclToType (add_one_le_of_lt hαβ)) (xiEval D.toPreDilator α e)) := by
            intro hαβ e
            induction e using (D.wf α).induction with
            | h e ihe =>
              refine Acc.intro _ fun y hy => ?_
              rcases lt_trichotomy y ((sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α, hαβ⟩)) with hylt | rfl | hygt
              · have hy_lt : maxParam y < α := by
                  have h := ofT_lt_ofT_iff.mpr
                    (((sigmaPreDilator D.toPreDilator).lt_muEval_iff β y (toT ⟨α, hαβ⟩)).mp hylt
                      ⟨y.arity - 1, Nat.sub_lt (har_pos y) Nat.one_pos⟩)
                  rw [ofT_toT] at h
                  exact h
                exact ih (maxParam y) hy_lt y rfl
              · exact hacc_mu hαβ
              · -- `y` has all params `≤ α`, so `y = evalMap (incl (α+1) β) y'` with `muEval (α+1) α < y'`.
                have hy_le : ∀ i, (ofT (y.params i)).1 < α + 1 := by
                  intro i
                  have hy_lt_x : y < (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                      (inclToType (add_one_le_of_lt hαβ)) (xiEval D.toPreDilator α e) := hy
                  by_contra hge
                  have hge' : α + 1 ≤ (ofT (y.params i)).1 := le_of_not_gt hge
                  have hα1β : α + 1 < β := lt_of_le_of_lt hge' (ofT (y.params i)).2
                  have hmu_le : (sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α + 1, hα1β⟩) ≤ y := by
                    by_contra hlt2
                    have h := ofT_lt_ofT_iff.mpr
                      (((sigmaPreDilator D.toPreDilator).lt_muEval_iff β y (toT ⟨α + 1, hα1β⟩)).mp
                        (lt_of_not_ge hlt2) i)
                    rw [ofT_toT] at h
                    exact not_lt_of_ge hge' h
                  have hx_lt_mu : (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                      (inclToType (add_one_le_of_lt hαβ)) (xiEval D.toPreDilator α e) <
                      (sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α + 1, hα1β⟩) := by
                    rw [(sigmaPreDilator D.toPreDilator).lt_muEval_iff]
                    intro j
                    rw [← ofT_lt_ofT_iff]
                    change (ofT (inclToType (show α + 1 ≤ β from Order.succ_le_of_lt hαβ) ((xiEval D.toPreDilator α e).params j))).1 <
                      (ofT (toT ⟨α + 1, hα1β⟩)).1
                    rw [ofT_inclToType, ofT_toT]
                    exact (ofT ((xiEval D.toPreDilator α e).params j)).2
                  exact not_lt_of_ge hmu_le (lt_trans hy_lt_x hx_lt_mu)
                let y' : (sigmaPreDilator D.toPreDilator).toPreDilator.Eval (α + 1) :=
                  { arity := y.arity
                    code := y.code
                    isTrace := y.isTrace
                    params :=
                      OrderEmbedding.ofStrictMono (fun i => toT ⟨(ofT (y.params i)).1, hy_le i⟩)
                        (by intro i j hij; exact toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (ofT_lt_iff.mpr (y.params.strictMono hij)))) }
                have hy'_eq : (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                    (inclToType (add_one_le_of_lt hαβ)) y' = y := by
                  rcases y with ⟨ar, cd, tr, ps⟩
                  change PreDilator.Eval.mk ar cd tr _ = PreDilator.Eval.mk ar cd tr ps
                  congr 1; ext i; apply Ordinal.ToType.mk.symm.injective; apply Subtype.ext; simp [inclToType, y']
                have hmu_eq : (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                    (inclToType (add_one_le_of_lt hαβ))
                    ((sigmaPreDilator D.toPreDilator).muEval (α + 1) (toT ⟨α, lt_add_one α⟩)) =
                    (sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α, hαβ⟩) := by
                  rw [(sigmaPreDilator D.toPreDilator).evalMap_muEval]
                  congr 1; apply Ordinal.ToType.mk.symm.injective; apply Subtype.ext; simp [inclToType]
                have hy'_gt : (sigmaPreDilator D.toPreDilator).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) < y' := by
                  rw [← ((sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                    (inclToType (add_one_le_of_lt hαβ))).lt_iff_lt, hmu_eq, hy'_eq]
                  exact hygt
                rcases (mem_range_xiEval_iff D.toPreDilator α y').mpr hy'_gt with ⟨e', he'⟩
                have he'_lt : e' < e := by
                  rw [← (xiEval D.toPreDilator α).lt_iff_lt, he',
                    ← ((sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                      (inclToType (add_one_le_of_lt hαβ))).lt_iff_lt, hy'_eq]
                  exact hy
                rw [← hy'_eq, ← he']
                exact ihe e' he'_lt
          intro x hx
          have hαβ : α < β := hx ▸ hmax_lt x
          rcases lt_trichotomy x ((sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α, hαβ⟩)) with hlt | rfl | hgt
          · exfalso
            have h := ofT_lt_ofT_iff.mpr
              (((sigmaPreDilator D.toPreDilator).lt_muEval_iff β x (toT ⟨α, hαβ⟩)).mp hlt
                ⟨x.arity - 1, Nat.sub_lt (har_pos x) Nat.one_pos⟩)
            rw [ofT_toT] at h
            exact lt_irrefl α (hx ▸ h)
          · exact hacc_mu hαβ
          · have hx_le : ∀ i, (ofT (x.params i)).1 < α + 1 := by
              intro i
              have hle : (ofT (x.params i)).1 ≤ maxParam x :=
                Ordinal.ToType.mk.symm.monotone (x.params.monotone (show i ≤ ⟨x.arity - 1, Nat.sub_lt (har_pos x) Nat.one_pos⟩ by
                  show i.1 ≤ x.arity - 1; omega))
              exact Order.lt_succ_of_le (hx ▸ hle)
            let x' : (sigmaPreDilator D.toPreDilator).toPreDilator.Eval (α + 1) :=
              { arity := x.arity
                code := x.code
                isTrace := x.isTrace
                params :=
                  OrderEmbedding.ofStrictMono (fun i => toT ⟨(ofT (x.params i)).1, hx_le i⟩)
                    (by intro i j hij; exact toT_lt_iff.mpr (Subtype.mk_lt_mk.mpr (ofT_lt_iff.mpr (x.params.strictMono hij)))) }
            have hx'_eq : (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                (inclToType (add_one_le_of_lt hαβ)) x' = x := by
              rcases x with ⟨ar, cd, tr, ps⟩
              change PreDilator.Eval.mk ar cd tr _ = PreDilator.Eval.mk ar cd tr ps
              congr 1; ext i; apply Ordinal.ToType.mk.symm.injective; apply Subtype.ext; simp [inclToType, x']
            have hmu_eq : (sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                (inclToType (add_one_le_of_lt hαβ))
                ((sigmaPreDilator D.toPreDilator).muEval (α + 1) (toT ⟨α, lt_add_one α⟩)) =
                (sigmaPreDilator D.toPreDilator).muEval β (toT ⟨α, hαβ⟩) := by
              rw [(sigmaPreDilator D.toPreDilator).evalMap_muEval]
              congr 1; apply Ordinal.ToType.mk.symm.injective; apply Subtype.ext; simp [inclToType]
            have hx'_gt : (sigmaPreDilator D.toPreDilator).muEval (α + 1) (toT ⟨α, lt_add_one α⟩) < x' := by
              rw [← ((sigmaPreDilator D.toPreDilator).toPreDilator.evalMap
                (inclToType (add_one_le_of_lt hαβ))).lt_iff_lt, hmu_eq, hx'_eq]
              exact hgt
            rcases (mem_range_xiEval_iff D.toPreDilator α x').mpr hx'_gt with ⟨e, he⟩
            rw [← hx'_eq, ← he]
            exact hacc_xi hαβ e
      exact ⟨fun x => hacc_all (maxParam x) x rfl⟩ }

/-- Freund Proposition 3.3: `ξ_α : D(α) ↪o ΣD(α + 1)`. -/
noncomputable def xiOrd (D : Dilator) (α : Ord) :
    Iio (D.ord α) ↪o Iio ((sigmaDilator D).toDilator.ord (α + 1)) :=
  (D.eta α).toOrderEmbedding.trans
    ((xiEval D.toPreDilator α).trans ((sigmaDilator D).toDilator.eta (α + 1)).symm.toOrderEmbedding)

theorem xiOrd_bounds (D : Dilator) (α : Ord) (γ : Iio (D.ord α)) :
    (sigmaDilator D).toDilator.ord α < (xiOrd D α γ).1 ∧
      (xiOrd D α γ).1 < (sigmaDilator D).toDilator.ord (α + 1) := by
  refine ⟨?_, (xiOrd D α γ).2⟩
  have hmu : (⟨(sigmaDilator D).toDilator.ord α, (sigmaDilator D).ord_strictMono (Order.lt_succ α)⟩ :
      Iio ((sigmaDilator D).toDilator.ord (α + 1))) =
      (sigmaDilator D).muOrd (α + 1) ⟨α, Order.lt_succ α⟩ :=
    Subtype.ext ((sigmaDilator D).ord_eq_muOrd (Order.lt_succ α))
  change (⟨(sigmaDilator D).toDilator.ord α, (sigmaDilator D).ord_strictMono (Order.lt_succ α)⟩ :
      Iio ((sigmaDilator D).toDilator.ord (α + 1))) < xiOrd D α γ
  rw [hmu, ← ((sigmaDilator D).toDilator.eta (α + 1)).lt_iff_lt]
  have h1 : (sigmaDilator D).toDilator.eta (α + 1) ((sigmaDilator D).muOrd (α + 1) ⟨α, Order.lt_succ α⟩) =
      (sigmaPreDilator D.toPreDilator).muEval (α + 1) (toT ⟨α, Order.lt_succ α⟩) :=
    OrderIso.apply_symm_apply _ _
  have h2 : (sigmaDilator D).toDilator.eta (α + 1) (xiOrd D α γ) =
      xiEval D.toPreDilator α (D.eta α γ) :=
    OrderIso.apply_symm_apply _ _
  rw [h1, h2]
  exact (mem_range_xiEval_iff D.toPreDilator α _).mp ⟨D.eta α γ, rfl⟩

theorem rep_xiOrd (D : Dilator) (α : Ord) (γ : Iio (D.ord α)) :
    (sigmaDilator D).rep (xiOrd D α γ).1 =
      (sigmaDilator D).evalToRep (xiEval D.toPreDilator α (D.eta α γ)) := by
  rw [← (sigmaDilator D).evalToRep_eta_eq_rep (xiOrd D α γ).2]
  have h : (sigmaDilator D).toDilator.eta (α + 1) (xiOrd D α γ) =
      xiEval D.toPreDilator α (D.eta α γ) :=
    OrderIso.apply_symm_apply _ _
  simp only [Subtype.coe_eta, h]

/-- Freund Lemma 3.6: `(ξ_α γ)* ≤ δ ↔ supp^D_α(γ) ⊆ Iio δ`. -/
theorem star_xiOrd_le_iff (D : Dilator) (α : Ord) (γ : Iio (D.ord α)) (δ : Ord) :
    (sigmaDilator D).star (xiOrd D α γ).1 ≤ δ ↔
      ∀ x ∈ D.suppOrd α γ, x < δ := by
  rw [(sigmaDilator D).star_le_iff, rep_xiOrd]
  simp only [NormalDilator.evalToRep, xiEval_apply, xiEvalFun, Dilator.suppOrd,
    Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h i
    have h1 := h i.castSucc (by show i.1 + 1 < (D.eta α γ).arity + 1; omega)
    change (ofT (if h : i.castSucc.1 < (D.eta α γ).arity then
      inclToType (le_add_one α) ((D.eta α γ).params ⟨i.castSucc.1, h⟩) else toT ⟨α, lt_add_one α⟩)).1 < δ at h1
    simpa [inclToType, i.2] using h1
  · intro h i hi
    have hi' : i.1 < (D.eta α γ).arity := by omega
    change (ofT (if h : i.1 < (D.eta α γ).arity then
      inclToType (le_add_one α) ((D.eta α γ).params ⟨i.1, h⟩) else toT ⟨α, lt_add_one α⟩)).1 < δ
    simpa [inclToType, hi'] using h ⟨i.1, hi'⟩

/-- Freund Theorem 3.7: If `α ≤₁^{ΣD} ΣD(α + 1)`, then `α` is a Bachmann–Howard fixed point of `D`. -/
theorem bachmannHoward_of_le1_sigma (D : Dilator) (α : Ord)
    (hα : (sigmaDilator D).le1 α ((sigmaDilator D).toDilator.ord (α + 1))) :
    D.BachmannHowardFixedPoint α := by
  let E := sigmaDilator D
  have hE0_le : ∀ γ : Iio (D.ord α), E.toDilator.ord 0 ≤ (xiOrd D α γ).1 := fun γ =>
    le_trans (E.ord_strictMono.monotone zero_le) (le_of_lt (xiOrd_bounds D α γ).1)
  -- Helper: reflection of `(xiOrd D α γ)[ρ]` from `ρ ≤₁^E β` when `β > (xiOrd D α γ)[ρ]`.
  have hrefl : ∀ (γ : Iio (D.ord α)) (ρ β : Ord),
      E.le1 ρ β → E.star (xiOrd D α γ).1 ≤ ρ → E.subst (xiOrd D α γ).1 ρ < β →
      ∃ δ < ρ, E.star (xiOrd D α γ).1 ≤ δ ∧ E.le1 δ (E.subst (xiOrd D α γ).1 δ) := by
    intro γ ρ β hρβ hstar hltβ
    let η := E.subst (xiOrd D α γ).1 ρ
    have hη_bounds := E.subst_bounds (hE0_le γ) hstar
    have hρ_le_η : ρ ≤ η := le_trans (E.le_ord ρ) hη_bounds.1
    have hρ_lt_β : ρ < β := lt_of_le_of_lt hρ_le_η hltβ
    have hρ_le1_η : E.le1 ρ η := E.le1_interval hρβ hρ_le_η (le_of_lt hltβ)
    rcases E.rep_subst (hE0_le γ) hstar with ⟨ha, hc, hp⟩
    -- Let `X` be the earlier parameters of `xiOrd D α γ` (all `< ρ`), and `Y = {ρ, η}`.
    let X : Finset Ord :=
      (Finset.univ.filter (fun i : Fin (E.rep (xiOrd D α γ).1).arity =>
        i.1 + 1 < (E.rep (xiOrd D α γ).1).arity)).image (fun i => (E.rep (xiOrd D α γ).1).params i)
    let Y : Finset Ord := {ρ, η}
    have hX : ∀ x ∈ X, x < ρ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (E.star_le_iff _ ρ).mp hstar i (Finset.mem_filter.mp hi).2
    have hY : ∀ y ∈ Y, ρ ≤ y ∧ y < β := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨le_rfl, hρ_lt_β⟩
      · rw [Finset.mem_singleton.mp hy]; exact ⟨hρ_le_η, hltβ⟩
    rcases ((E.le1_iff ρ β).mp hρβ).2 X Y hX hY with ⟨f, hfX, hfY, hiso⟩
    let δ := f ρ
    have hδ_lt : δ < ρ := hfY ρ (Finset.mem_insert_self _ _)
    have hstar_δ : E.star (xiOrd D α γ).1 ≤ δ := by
      rw [E.star_le_iff]
      intro i hi
      have hmemX : (E.rep (xiOrd D α γ).1).params i ∈ X :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      have hlt_ρ : (E.rep (xiOrd D α γ).1).params i < ρ := hX _ hmemX
      have hflt : f ((E.rep (xiOrd D α γ).1).params i) < f ρ := by
        have h1 := hiso.1 _ (Finset.mem_union_left _ hmemX) ρ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have h2 := hiso.1 ρ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) _ (Finset.mem_union_left _ hmemX)
        exact lt_of_le_of_ne (h1.mpr (le_of_lt hlt_ρ)) (fun heq => not_le_of_gt hlt_ρ (h2.mp (le_of_eq heq.symm)))
      rwa [hfX _ hmemX] at hflt
    -- Show `f η = E.subst (xiOrd D α γ).1 δ` using `RepAt` preservation!
    have hps_mem : ∀ i : Fin (E.rep η).arity, (E.rep η).params i ∈ X ∪ Y := by
      intro i
      rw [hp i]
      split_ifs with hi
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.cast ha i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hrep_fη : E.RepAt (f η) (E.rep η).arity (E.rep η).code (fun i => f ((E.rep η).params i)) :=
      (hiso.2.2 η (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (E.rep η).arity (E.rep η).code (fun i => (E.rep η).params i) hps_mem).mp (E.repAt_self η)
    rcases E.rep_subst (hE0_le γ) hstar_δ with ⟨haδ, hcδ, hpδ⟩
    have hfη_eq : f η = E.subst (xiOrd D α γ).1 δ := by
      apply E.eq_of_repAt (n := (E.rep (xiOrd D α γ).1).arity) (σ := (E.rep (xiOrd D α γ).1).code)
        (ps := fun i => if i.1 + 1 < (E.rep (xiOrd D α γ).1).arity then (E.rep (xiOrd D α γ).1).params i else δ)
      · rcases hrep_fη with ⟨ha', hc', hp'⟩
        refine ⟨ha'.trans ha, hc'.trans hc, fun i => ?_⟩
        rw [hp' i]
        dsimp only
        rw [show (E.rep η).params (Fin.cast ha' i) = _ from hp (Fin.cast ha' i)]
        have hval : (Fin.cast ha (Fin.cast ha' i)).1 = (Fin.cast (ha'.trans ha) i).1 := rfl
        by_cases hi : (Fin.cast (ha'.trans ha) i).1 + 1 < (E.rep (xiOrd D α γ).1).arity
        · rw [if_pos (hval ▸ hi), if_pos hi]
          exact hfX _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        · rw [if_neg (hval ▸ hi), if_neg hi]
      · exact ⟨haδ, hcδ, hpδ⟩
    have hδ_le1 : E.le1 δ (E.subst (xiOrd D α γ).1 δ) := by
      rw [← hfη_eq]
      exact (hiso.2.1 ρ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        η (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).mpr hρ_le1_η
    exact ⟨δ, hδ_lt, hstar_δ, hδ_le1⟩
  -- For every `γ < D(α)`, the set `S γ` is nonempty and has an element `< α`.
  let S : Iio (D.ord α) → Set Ord :=
    fun γ => {δ : Ord | E.star (xiOrd D α γ).1 ≤ δ ∧ E.le1 δ (E.subst (xiOrd D α γ).1 δ)}
  have hS_lt : ∀ γ : Iio (D.ord α), ∃ δ < α, δ ∈ S γ := by
    intro γ
    have hb := xiOrd_bounds D α γ
    have hself := E.subst_self_of_bounds (le_of_lt hb.1) hb.2
    exact hrefl γ α (E.toDilator.ord (α + 1)) hα hself.1 (hself.2.symm ▸ hb.2)
  have hS_nonempty : ∀ γ : Iio (D.ord α), (S γ).Nonempty := fun γ => by
    rcases hS_lt γ with ⟨δ, _, hδ⟩; exact ⟨δ, hδ⟩
  -- Define `ϑ(γ) := sInf (S γ) < α`.
  refine ⟨{
    theta := fun γ => ⟨sInf (S γ), by
      rcases hS_lt γ with ⟨δ, hδα, hδS⟩
      exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hδS) hδα⟩
    supp_lt := fun γ x hx => by
      have hmem : sInf (S γ) ∈ S γ := csInf_mem (hS_nonempty γ)
      exact (star_xiOrd_le_iff D α γ (sInf (S γ))).mp hmem.1 x hx
    mono := fun {γ₁ γ₂} hlt hsupp => by
      have hmem₂ : sInf (S γ₂) ∈ S γ₂ := csInf_mem (hS_nonempty γ₂)
      have hstar₁ : E.star (xiOrd D α γ₁).1 ≤ sInf (S γ₂) :=
        (star_xiOrd_le_iff D α γ₁ (sInf (S γ₂))).mpr hsupp
      have hxi_lt : (xiOrd D α γ₁).1 < (xiOrd D α γ₂).1 := (xiOrd D α).strictMono hlt
      have hb₁ := xiOrd_bounds D α γ₁
      have hb₂ := xiOrd_bounds D α γ₂
      have hsub_lt : E.subst (xiOrd D α γ₁).1 (sInf (S γ₂)) < E.subst (xiOrd D α γ₂).1 (sInf (S γ₂)) :=
        (E.subst_lt_iff (le_of_lt hb₁.1) hb₁.2 (le_of_lt hb₂.1) hb₂.2 (max_le hstar₁ hmem₂.1)).mp hxi_lt
      rcases hrefl γ₁ (sInf (S γ₂)) (E.subst (xiOrd D α γ₂).1 (sInf (S γ₂))) hmem₂.2 hstar₁ hsub_lt with
        ⟨δ₁, hδ₁_lt, hδ₁_star, hδ₁_le1⟩
      exact Subtype.mk_lt_mk.mpr
        (lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show δ₁ ∈ S γ₁ from ⟨hδ₁_star, hδ₁_le1⟩)) hδ₁_lt) }⟩

end


-- ============================================================================
-- Axiom audit
-- ============================================================================
#print axioms NormalDilator.le1_iff_hom
#print axioms sigmaDilator
#print axioms mem_range_xiEval_iff
#print axioms star_xiOrd_le_iff
#print axioms bachmannHoward_of_le1_sigma

end LogicUnity.CrossRepo.RnDilatorBachmannHoward
