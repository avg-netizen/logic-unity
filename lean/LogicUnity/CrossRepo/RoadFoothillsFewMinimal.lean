import Mathlib.Order.WellFounded
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Few minimal solutions of a system of constraints

`R` is a set of tuples `ι → X`, `ι` finite, `X` a well-order; a *box* is the set of tuples `≥ c`.

* `few_iff`: every box of `R` has at most `k` minimal elements if and only if among any `k + 1`
  elements of `R` two have a common lower bound in `R` that is above the meet of all of them.
* `least_iff`: every box that `R` meets has a least element of `R` if and only if `R` is closed under
  the coordinatewise minimum.
* `least_inter`: this last property is kept by intersections.
* `least_endo`: in a well-ordered structure all of whose relations are closed under minima, there is
  a least increasing endomorphism above any given map, if there is one at all.
* `few_step`: "at most `k`" is kept when a new entry `y ≥ f x` is added, `f` monotone.
* `two_not_compare`: it is not kept by one comparison `x 1 ≤ x 0` between two entries, although the
  comparison itself is closed under minima: from "at most two" one gets any finite number.

General facts about ordered tuples; nothing here is about tapes.
-/

namespace LogicUnity.CrossRepo.RoadFoothills

open Set

section general
variable {ι X : Type*}

/-- The minimal elements of `R` in the box above `c`. -/
def boxMin [LE X] (R : Set (ι → X)) (c : ι → X) : Set (ι → X) :=
  {x | Minimal (fun y => y ∈ R ∧ c ≤ y) x}

/-- Among any `k + 1` elements of `R` two have a common lower bound in `R` above every common lower
bound of all of them. -/
def Joins [LE X] (R : Set (ι → X)) (k : ℕ) : Prop :=
  ∀ r : Fin (k+1) → ι → X, (∀ i, r i ∈ R) → ∃ s ∈ R, ∃ i j, i ≠ j ∧ s ≤ r i ∧ s ≤ r j ∧
    ∀ c, (∀ l, c ≤ r l) → c ≤ s

/-- In every box no `k + 1` different minimal elements. -/
def Few [LE X] (R : Set (ι → X)) (k : ℕ) : Prop :=
  ∀ c, ¬ ∃ r : Fin (k+1) → ι → X, Function.Injective r ∧ ∀ i, r i ∈ boxMin R c

variable [LinearOrder X] [WellFoundedLT X] [Finite ι]

omit [WellFoundedLT X] in
omit [Finite ι] in
theorem few_of_joins {R : Set (ι → X)} {k} (h : Joins R k) : Few R k := by
  rintro c ⟨r, inj, m⟩
  obtain ⟨s, sR, i, j, ne, si, sj, low⟩ := h r fun i => (m i).1.1
  have cs := low c fun l => (m l).1.2
  have e : ∀ l, s ≤ r l → r l = s := fun l sl => by
    have ml : Minimal (fun y => y ∈ R ∧ c ≤ y) (r l) := m l
    exact (ml.eq_of_le ⟨sR, cs⟩ sl).symm
  exact ne (inj ((e i si).trans (e j sj).symm))

theorem joins_of_few {R : Set (ι → X)} {k} (h : Few R k) : Joins R k := by
  intro r rR
  classical
  cases nonempty_fintype ι
  let c : ι → X := fun a => Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun l : Fin (k+1) => r l a
  have cr : ∀ l, c ≤ r l := fun l a => Finset.inf'_le _ (Finset.mem_univ l)
  have low : ∀ d, (∀ l, d ≤ r l) → d ≤ c := fun d hd a =>
    Finset.le_inf' _ _ fun l _ => hd l a
  have ex : ∀ l, ∃ s, s ∈ boxMin R c ∧ s ≤ r l := fun l => by
    obtain ⟨s, sl, sm⟩ := exists_minimal_le_of_wellFoundedLT (fun y => y ∈ R ∧ c ≤ y) (r l) ⟨rR l, cr l⟩
    exact ⟨s, sm, sl⟩
  choose s sm sl using ex
  have : ¬ Function.Injective s := fun i => h c ⟨s, i, sm⟩
  simp only [Function.Injective, not_forall] at this
  obtain ⟨i, j, e, ne⟩ := this
  exact ⟨s i, (sm i).1.1, i, j, ne, sl i, e ▸ sl j, fun d hd => (low d hd).trans (sm i).1.2⟩

theorem few_iff {R : Set (ι → X)} {k} : Few R k ↔ Joins R k := ⟨joins_of_few, few_of_joins⟩

/-- Every box that `R` meets has a least element of `R` iff `R` is closed under minima. -/
theorem least_iff {R : Set (ι → X)} :
    (∀ c, (∃ x ∈ R, c ≤ x) → ∃ x, IsLeast {y | y ∈ R ∧ c ≤ y} x) ↔ ∀ x ∈ R, ∀ y ∈ R, x ⊓ y ∈ R := by
  constructor
  · intro h x hx y hy
    obtain ⟨z, ⟨zR, zc⟩, zl⟩ := h (x ⊓ y) ⟨x, hx, inf_le_left⟩
    rwa [(le_inf (zl ⟨hx, inf_le_left⟩) (zl ⟨hy, inf_le_right⟩)).antisymm zc] at zR
  · rintro h c ⟨x, hx, cx⟩
    obtain ⟨m, _, mm⟩ := exists_minimal_le_of_wellFoundedLT (fun y => y ∈ R ∧ c ≤ y) x ⟨hx, cx⟩
    refine ⟨m, mm.1, fun y hy => ?_⟩
    have := mm.eq_of_le (y := m ⊓ y) ⟨h _ mm.1.1 _ hy.1, le_inf mm.1.2 hy.2⟩ inf_le_left
    exact this ▸ inf_le_right

omit [WellFoundedLT X] [Finite ι] in
theorem least_inter {R S : Set (ι → X)} (r : ∀ x ∈ R, ∀ y ∈ R, x ⊓ y ∈ R)
    (s : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) : ∀ x ∈ R ∩ S, ∀ y ∈ R ∩ S, x ⊓ y ∈ R ∩ S :=
  fun x hx y hy => ⟨r x hx.1 y hy.1, s x hx.2 y hy.2⟩

end general

section maps
variable {X A : Type*} [LinearOrder X] {ι : A → Type*}

/-- The strictly increasing maps that keep all relations `R a`. -/
def Endo (R : ∀ a, Set (ι a → X)) : Set (X → X) :=
  {f | StrictMono f ∧ ∀ a, ∀ x ∈ R a, (fun i => f (x i)) ∈ R a}

/-- Minima of two endomorphisms are endomorphisms, if every relation is closed under minima. -/
theorem endo_inf {R : ∀ a, Set (ι a → X)} (cl : ∀ a, ∀ x ∈ R a, ∀ y ∈ R a, x ⊓ y ∈ R a)
    {f g : X → X} (hf : f ∈ Endo R) (hg : g ∈ Endo R) : f ⊓ g ∈ Endo R :=
  ⟨fun _ _ h => min_lt_min (hf.1 h) (hg.1 h), fun a x hx => cl a _ (hf.2 a x hx) _ (hg.2 a x hx)⟩

/-- In a well-ordered structure whose relations have finitely many places and are closed under minima,
among the endomorphisms above a given map there is a least one, if there is any. -/
theorem least_endo [WellFoundedLT X] [∀ a, Finite (ι a)] {R : ∀ a, Set (ι a → X)}
    (cl : ∀ a, ∀ x ∈ R a, ∀ y ∈ R a, x ⊓ y ∈ R a) (c : X → X) (ne : ∃ f ∈ Endo R, c ≤ f) :
    ∃ f, IsLeast {f | f ∈ Endo R ∧ c ≤ f} f := by
  classical
  let M := {f | f ∈ Endo R ∧ c ≤ f}
  have nx : ∀ x, ∃ m, m ∈ (fun f : X → X => f x) '' M ∧ ∀ f ∈ M, m ≤ f x := fun x => by
    obtain ⟨f, hf⟩ := ne
    obtain ⟨m, hm, l⟩ := WellFounded.has_min (wellFounded_lt (α := X))
      ((fun f : X → X => f x) '' M) ⟨_, f, hf, rfl⟩
    exact ⟨m, hm, fun f hf => not_lt.mp (l _ ⟨f, hf, rfl⟩)⟩
  choose g ga gl using nx
  -- every finite part of `g` is a part of some member
  have loc : ∀ s : Finset X, ∃ f ∈ M, ∀ x ∈ s, f x = g x := fun s => by
    induction s using Finset.induction_on with
    | empty => obtain ⟨f, hf⟩ := ne; exact ⟨f, hf, by simp⟩
    | insert y s _ ih =>
      obtain ⟨f, hf, e⟩ := ih
      obtain ⟨h, hh, e'⟩ := ga y
      have hm : f ⊓ h ∈ M := ⟨endo_inf cl hf.1 hh.1, le_inf hf.2 hh.2⟩
      refine ⟨f ⊓ h, hm, fun x hx => ((gl x _ hm).antisymm ?_).symm⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact inf_le_right.trans_eq e'
      · exact inf_le_left.trans_eq (e x hx)
  refine ⟨g, ⟨⟨fun x y h => ?_, fun a x hx => ?_⟩, fun x => ?_⟩, fun f hf x => gl x f hf⟩
  · obtain ⟨f, hf, e⟩ := loc {x, y}
    rw [← e x (by simp), ← e y (by simp)]; exact hf.1.1 h
  · cases nonempty_fintype (ι a)
    obtain ⟨f, hf, e⟩ := loc (Finset.univ.image x)
    have : (fun i => g (x i)) = fun i => f (x i) := funext fun i => (e _ (by simp)).symm
    rw [this]; exact hf.1.2 a x hx
  · obtain ⟨f, hf, e⟩ := loc {x}
    rw [← e x (by simp)]; exact hf.2 x

end maps

section steps
variable {ι X : Type*} [LinearOrder X]

/-- A new entry `y` with the only condition `f x ≤ y`, `f` monotone in the old entries, keeps
"at most `k` minimal elements in every box". -/
theorem few_step {R : Set (ι → X)} {k} (h : Few R k) {f : (ι → X) → X} (mono : Monotone f) :
    Few {x : Option ι → X | (fun i => x (some i)) ∈ R ∧ f (fun i => x (some i)) ≤ x none} k := by
  rintro c ⟨r, inj, m⟩
  let glue : (ι → X) → X → Option ι → X := fun x y o => o.elim y x
  -- the last entry of a minimal element is determined by the others
  have last : ∀ l, r l none ≤ max (f fun i => r l (some i)) (c none) := fun l => by
    have ml : Minimal (fun x : Option ι → X => ((fun i => x (some i)) ∈ R ∧
      f (fun i => x (some i)) ≤ x none) ∧ c ≤ x) (r l) := m l
    have := ml.2 (y := glue (fun i => r l (some i)) (max (f fun i => r l (some i)) (c none)))
      ⟨⟨ml.1.1.1, le_max_left _ _⟩, fun o => by
        cases o with
        | none => exact le_max_right _ _
        | some i => exact ml.1.2 (some i)⟩
      (fun o => by
        cases o with
        | none => exact max_le ml.1.1.2 (ml.1.2 none)
        | some i => exact le_rfl)
    exact this none
  have old : ∀ l l', (fun i => r l (some i)) ≤ (fun i => r l' (some i)) → r l ≤ r l' := fun l l' e o => by
    have ml' : ((fun i => r l' (some i)) ∈ R ∧ f (fun i => r l' (some i)) ≤ r l' none) ∧ c ≤ r l' :=
      (m l').1
    cases o with
    | none => exact (last l).trans (max_le ((mono e).trans ml'.1.2) (ml'.2 none))
    | some i => exact e i
  refine h (fun i => c (some i)) ⟨fun l i => r l (some i), fun l l' e => ?_, fun l => ?_⟩
  · exact inj ((old l l' (le_of_eq e)).antisymm (old l' l (le_of_eq e.symm)))
  · have ml : Minimal (fun x : Option ι → X => ((fun i => x (some i)) ∈ R ∧
      f (fun i => x (some i)) ≤ x none) ∧ c ≤ x) (r l) := m l
    refine ⟨⟨ml.1.1.1, fun i => ml.1.2 (some i)⟩, fun y hy le i => ?_⟩
    have := ml.2 (y := glue y (r l none)) ⟨⟨hy.1, (mono le).trans ml.1.1.2⟩, fun o => by
        cases o with
        | none => exact ml.1.2 none
        | some i => exact hy.2 i⟩
      (fun o => by
        cases o with
        | none => exact le_rfl
        | some i => exact le i)
    exact this (some i)

end steps

section two

/-- The tuple `(p, q, n - l)`. -/
def pt (n p q l : ℕ) : Fin 3 → ℕ := ![p, q, n - l]

/-- All `(p, q, n - l)` with `p < q ≤ l ≤ n` or `p = q = l ≤ n`. -/
def Fan (n : ℕ) : Set (Fin 3 → ℕ) :=
  {x | ∃ p q l, (p < q ∧ q ≤ l ∨ p = q ∧ q = l) ∧ l ≤ n ∧ x = pt n p q l}

theorem pt_le {n p q l p' q' l' : ℕ} (h : l' ≤ n) :
    pt n p q l ≤ pt n p' q' l' ↔ p ≤ p' ∧ q ≤ q' ∧ l' ≤ l := by
  simp only [Pi.le_def, Fin.forall_fin_succ, pt]
  simp; omega

theorem fan_joins (n : ℕ) : Joins (Fan n) 2 := by
  intro r hr
  choose p q l pq ln eq using hr
  -- it is enough to give the indices of the common lower bound
  have fin : ∀ (i j a b c : Fin 3) (P Q L : ℕ), i ≠ j → (P < Q ∧ Q ≤ L ∨ P = Q ∧ Q = L) → L ≤ n →
      (P ≤ p i ∧ Q ≤ q i ∧ l i ≤ L) → (P ≤ p j ∧ Q ≤ q j ∧ l j ≤ L) →
      p a ≤ P → q b ≤ Q → L ≤ l c → ∃ s ∈ Fan n, ∃ i j, i ≠ j ∧ s ≤ r i ∧ s ≤ r j ∧
        ∀ d, (∀ m, d ≤ r m) → d ≤ s := by
    intro i j a b c P Q L ne ok Ln hi hj ha hb hc
    refine ⟨pt n P Q L, ⟨P, Q, L, ok, Ln, rfl⟩, i, j, ne, ?_, ?_, fun d hd x => ?_⟩
    · rw [eq i]; exact (pt_le (ln i)).mpr hi
    · rw [eq j]; exact (pt_le (ln j)).mpr hj
    · have h0 := hd a 0; have h1 := hd b 1; have h2 := hd c 2
      rw [eq a] at h0; rw [eq b] at h1; rw [eq c] at h2
      simp only [pt] at h0 h1 h2 ⊢
      fin_cases x <;> simp at h0 h1 h2 ⊢ <;> omega
  -- the element `c` with the greatest `l`, the others `u`, `v` with `q u ≤ q v`
  obtain ⟨u, v, c, uv, uc, vc, lu, lv, quv⟩ : ∃ u v c : Fin 3, u ≠ v ∧ u ≠ c ∧ v ≠ c ∧
      l u ≤ l c ∧ l v ≤ l c ∧ q u ≤ q v := by
    have : ∃ u v c : Fin 3, u ≠ v ∧ u ≠ c ∧ v ≠ c ∧ l u ≤ l c ∧ l v ≤ l c := by
      rcases le_total (l 0) (l 1) with x|x <;> rcases le_total (l 0) (l 2) with y|y <;>
        rcases le_total (l 1) (l 2) with z|z
      all_goals first
        | exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega⟩
        | exact ⟨0,2,1,by decide,by decide,by decide,by omega,by omega⟩
        | exact ⟨1,2,0,by decide,by decide,by decide,by omega,by omega⟩
    obtain ⟨u, v, c, a, b, d, e, f⟩ := this
    rcases le_total (q u) (q v) with h|h
    · exact ⟨u, v, c, a, b, d, e, f, h⟩
    · exact ⟨v, u, c, a.symm, d, b, f, e, h⟩
  have ou := pq u; have ov := pq v; have oc := pq c; have nc := ln c
  -- the least of the three `p`
  obtain ⟨a, au, av, ac⟩ : ∃ a, p a ≤ p u ∧ p a ≤ p v ∧ p a ≤ p c := by
    rcases le_total (p u) (p v) with x|x <;> rcases le_total (p u) (p c) with y|y <;>
      rcases le_total (p v) (p c) with z|z
    all_goals first
      | exact ⟨u, by omega, by omega, by omega⟩
      | exact ⟨v, by omega, by omega, by omega⟩
      | exact ⟨c, by omega, by omega, by omega⟩
  by_cases h1 : p a < q v ∧ p a < q c
  · rcases le_total (q v) (q c) with h|h
    · exact fin v c a v c (p a) (q v) (l c) vc (by omega) nc (by omega) (by omega) le_rfl le_rfl le_rfl
    · exact fin v c a c c (p a) (q c) (l c) vc (by omega) nc (by omega) (by omega) le_rfl le_rfl le_rfl
  · -- then two of the three are equal
    by_cases h2 : p a < q v
    · exact fin u c u u u (p u) (q u) (l u) uc (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl
    · exact fin u v u u u (p u) (q u) (l u) uv (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl

/-- One comparison between two entries destroys every bound: for each `n` there is a set of triples
with at most two minimal elements in every box, whose elements with `x 1 ≤ x 0` are `n + 1`
pairwise incomparable triples, all minimal. -/
theorem two_not_compare (n : ℕ) : ∃ R : Set (Fin 3 → ℕ), Few R 2 ∧
    ∃ r : Fin (n+1) → Fin 3 → ℕ, Function.Injective r ∧ range r = {x ∈ R | x 1 ≤ x 0} ∧
      ∀ i, r i ∈ boxMin {x ∈ R | x 1 ≤ x 0} 0 := by
  have key : ∀ x ∈ Fan n, x 1 ≤ x 0 → ∃ i ≤ n, x = pt n i i i := by
    rintro x ⟨p, q, l, h, ln, rfl⟩ le
    simp only [pt] at le
    simp at le
    obtain ⟨rfl, rfl⟩ : p = q ∧ q = l := by omega
    exact ⟨p, ln, rfl⟩
  have mem : ∀ i ≤ n, pt n i i i ∈ {x ∈ Fan n | x 1 ≤ x 0} := fun i h =>
    ⟨⟨i, i, i, Or.inr ⟨rfl, rfl⟩, h, rfl⟩, by simp [pt]⟩
  refine ⟨Fan n, few_iff.mpr (fan_joins n), fun i => pt n i i i, ?_, ?_, ?_⟩
  · intro i j h
    have := congrFun h 0
    simp only [pt, Matrix.cons_val_zero] at this
    exact Fin.ext this
  · ext x; constructor
    · rintro ⟨i, rfl⟩; exact mem i (by omega)
    · rintro ⟨h, h'⟩; obtain ⟨i, hi, rfl⟩ := key x h h'; exact ⟨⟨i, by omega⟩, rfl⟩
  · intro i
    refine ⟨⟨mem i (by omega), fun _ => Nat.zero_le _⟩, ?_⟩
    rintro y ⟨⟨hy, hy'⟩, _⟩ le
    obtain ⟨j, hj, rfl⟩ := key y hy hy'
    have := (pt_le (by omega)).mp le
    exact (pt_le hj).mpr ⟨this.2.2, this.2.2, this.1⟩

end two
end LogicUnity.CrossRepo.RoadFoothills

#print axioms LogicUnity.CrossRepo.RoadFoothills.few_iff
#print axioms LogicUnity.CrossRepo.RoadFoothills.least_iff
#print axioms LogicUnity.CrossRepo.RoadFoothills.few_step
#print axioms LogicUnity.CrossRepo.RoadFoothills.least_endo
#print axioms LogicUnity.CrossRepo.RoadFoothills.two_not_compare
