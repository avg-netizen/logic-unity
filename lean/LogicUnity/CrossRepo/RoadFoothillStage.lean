import Mathlib.Order.WellFounded
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# First stage against stage with parameters, in any relational structure on a linear order

A foothill (lane E, 26 December 2026): general statements only, nothing on the systems E and I.

`Sys M` is a family of relations, of any finite arities, on a linear order `M`. Two tuples have the same picture
(`Same`) if they agree on order, equality and all relations, also in the negative.

* `First σ`: every finite tuple has a copy below `σ`.
* `Par σ`: every finite tuple has a copy below `σ` that fixes its points below `σ`.
* `FirstStage S`: `S` is the least `σ` with `First σ`. Then `Par S` says that both stages are equal (`par_iff_least`).

Results.

* `par_of_tail`: `Par S`, if for each finite set `X` below `S` the points from some `t < S` on are seen from `X` in
  one way only. No least copies are needed. Case `par_of_threshold`: colours and finitely many total, monotone,
  inflationary functions, given by `f x ≤ y`.
* `collapse`: for a weakly increasing collapsing function `ψ`, given by its graph, `Par S` holds iff `ψ` is constant from
  some point below `S` on.
* `par_of_control`: with least copies, it is enough that the points of the core see all that `X` sees.
  Case `par_of_no_gap`: every point below `S` is in the core.
* `least_copies`: if copies are closed under pointwise minimum, there are least copies.
* `par_iff_one`: if copies are closed under medians, one parameter at a time is enough.
* `par_iff_above`, `par_iff_above_one`: with copies closed under minimum, a copy that is not smaller at the parameters is
  enough; closed under maximum too, one parameter at a time.
* `Ex.main`: for each `k ≥ 1` a structure of order type `(ω+1)·(k+1)` with colours and one binary relation, closed
  under minimum, in which any fewer than `k` parameters can be fixed, but not `k`. So least copies alone do not give `Par S`, and there is no
  bound for the number of parameters that one has to test.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

/-- Relations of finite arities on `M`. -/
structure Sys (M : Type*) where
  I : Type
  ar : I → ℕ
  rel : ∀ i, (Fin (ar i) → M) → Prop

variable {M : Type*} [LinearOrder M] (L : Sys M)

/-- The same finite picture. -/
def Same {A : Type} (z w : A → M) : Prop :=
  (∀ a b, z a < z b ↔ w a < w b) ∧ ∀ i (v : Fin (L.ar i) → A), L.rel i (z ∘ v) ↔ L.rel i (w ∘ v)

variable {L} {A B : Type}

theorem Same.refl (z : A → M) : Same L z z := ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
theorem Same.symm {z w : A → M} (h : Same L z w) : Same L w z := ⟨fun a b => (h.1 a b).symm, fun i v => (h.2 i v).symm⟩
theorem Same.trans {z w u : A → M} (h : Same L z w) (k : Same L w u) : Same L z u :=
  ⟨fun a b => (h.1 a b).trans (k.1 a b), fun i v => (h.2 i v).trans (k.2 i v)⟩
theorem Same.comp {z w : A → M} (h : Same L z w) (g : B → A) : Same L (z ∘ g) (w ∘ g) :=
  ⟨fun a b => h.1 (g a) (g b), fun i v => h.2 i (g ∘ v)⟩
theorem Same.le {z w : A → M} (h : Same L z w) (a b : A) : z a ≤ z b ↔ w a ≤ w b := by
  rw [← not_lt, ← not_lt, h.1 b a]

variable (L)

/-- Every finite tuple has a copy below `σ`. -/
def First (σ : M) : Prop := ∀ (A : Type) [Finite A] (z : A → M), ∃ w, Same L z w ∧ ∀ a, w a < σ

/-- Every finite tuple has a copy below `σ` that fixes its points below `σ`. -/
def Par (σ : M) : Prop :=
  ∀ (A : Type) [Finite A] (z : A → M), ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ ∀ a, z a < σ → w a = z a

def FirstStage (S : M) : Prop := First L S ∧ ∀ τ, First L τ → S ≤ τ

variable {L}

theorem Par.first {σ : M} (h : Par L σ) : First L σ := fun A _ z => by
  obtain ⟨w, h1, h2, -⟩ := h A z; exact ⟨w, h1, h2⟩

/-- Both stages are equal iff `Par S`. -/
theorem par_iff_least {S : M} (hS : FirstStage L S) : Par L S ↔ IsLeast {κ | Par L κ} S :=
  ⟨fun h => ⟨h, fun _ k => hS.2 _ k.first⟩, fun h => h.1⟩

/-- For `t < S` there is a tuple below `S` all of whose copies reach `t`. -/
theorem FirstStage.reach {S t : M} (hS : FirstStage L S) (ht : t < S) :
    ∃ (B : Type) (_ : Finite B) (p : B → M), (∀ b, p b < S) ∧ ∀ w, Same L p w → ∃ b, t ≤ w b := by
  have : ¬ First L t := fun h => absurd (hS.2 t h) (not_le.2 ht)
  simp only [First, not_forall, not_exists, not_and] at this
  obtain ⟨B, hB, p, hp⟩ := this
  obtain ⟨q, hq, hqS⟩ := hS.1 B p
  refine ⟨B, hB, q, hqS, fun w hw => ?_⟩
  obtain ⟨b, hb⟩ := hp w (hq.trans hw)
  exact ⟨b, not_lt.1 hb⟩

/-- To see `Par S`, treat the points below `S` and the others apart. -/
theorem par_of_split {S : M}
    (h : ∀ (A B : Type) [Finite A] [Finite B] (x : A → M) (y : B → M), (∀ a, x a < S) → (∀ b, S ≤ y b) →
      ∃ y' : B → M, (∀ b, y' b < S) ∧ Same L (Sum.elim x y) (Sum.elim x y')) : Par L S := by
  intro A _ z
  classical
  obtain ⟨y', h1, h2⟩ := h {a // z a < S} {a // ¬ z a < S} (fun a => z a) (fun a => z a) (fun a => a.2) (fun a => not_lt.1 a.2)
  let g : A → {a // z a < S} ⊕ {a // ¬ z a < S} := fun a => if h : z a < S then .inl ⟨a, h⟩ else .inr ⟨a, h⟩
  have e : (Sum.elim (fun a : {a // z a < S} => z a) (fun a : {a // ¬ z a < S} => z a)) ∘ g = z := by
    funext a; by_cases h : z a < S <;> simp [g, h]
  refine ⟨Sum.elim (fun a : {a // z a < S} => z a) y' ∘ g, by have := h2.comp g; rwa [e] at this, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : z a < S
    · simp [g, h]
    · simpa [g, h] using h1 _
  · simp [g, ha]

/-- **One way to be seen.** Suppose that for each finite tuple `x` below `S` there is `t < S` such that the picture of
`x` with points `≥ t` depends only on the picture of these points. Then `Par S`. -/
theorem par_of_tail {S : M} (hS : FirstStage L S)
    (tail : ∀ (A : Type) [Finite A] (x : A → M), (∀ a, x a < S) → ∃ t < S, ∀ (B : Type) [Finite B] (y y' : B → M),
      (∀ b, t ≤ y b) → (∀ b, t ≤ y' b) → Same L y y' → Same L (Sum.elim x y) (Sum.elim x y')) : Par L S := by
  refine par_of_split fun A B _ _ x y hx hy => ?_
  obtain ⟨t, tS, ht⟩ := tail A x hx
  obtain ⟨C, _, p, pS, hp⟩ := hS.reach tS
  obtain ⟨w, hw, wS⟩ := hS.1 (C ⊕ B) (Sum.elim p y)
  obtain ⟨c, hc⟩ := hp (w ∘ Sum.inl) (hw.comp Sum.inl)
  refine ⟨w ∘ Sum.inr, fun b => wS _, ht B y _ (fun b => tS.le.trans (hy b)) (fun b => ?_) (hw.comp Sum.inr)⟩
  exact hc.trans ((hw.1 (.inl c) (.inr b)).1 ((pS c).trans_le (hy b))).le

variable (L)

/-- `u` is the least of its copies, pointwise. -/
def IsLeastCopy (u : A → M) : Prop := ∀ w, Same L u w → u ≤ w

/-- Every finite tuple has a least copy. -/
def LeastCopies : Prop := ∀ (A : Type) [Finite A] (z : A → M), ∃ u, Same L z u ∧ IsLeastCopy L u

variable {L}

/-- With least copies, a least tuple (it lies below `S`) can be fixed when other points are copied. -/
theorem fix_least {S : M} (hS : FirstStage L S) (hL : LeastCopies L) [Finite A] [Finite B] {u : A → M} (hu : IsLeastCopy L u)
    (y : B → M) : ∃ y' : B → M, (∀ b, y' b < S) ∧ Same L (Sum.elim u y) (Sum.elim u y') := by
  obtain ⟨w, hw, hl⟩ := hL (A ⊕ B) (Sum.elim u y)
  obtain ⟨v, hv, vS⟩ := hS.1 (A ⊕ B) (Sum.elim u y)
  have wv : w ≤ v := hl v (hw.symm.trans hv)
  have h1 : u ≤ w ∘ Sum.inl := hu _ (hw.comp Sum.inl)
  have h2 : w ≤ Sum.elim u y := hl _ hw.symm
  have e : w ∘ Sum.inl = u := le_antisymm (fun a => h2 (.inl a)) h1
  refine ⟨w ∘ Sum.inr, fun b => (wv _).trans_lt (vS _), ?_⟩
  have : w = Sum.elim u (w ∘ Sum.inr) := by rw [← e]; exact (Sum.elim_comp_inl_inr w).symm
  rwa [← this]

/-- **The core sees for the gaps.** With least copies: if for each finite tuple `x` below `S` there is a least tuple `u`
such that the picture over `u` decides their picture over `x`, then `Par S`. -/
theorem par_of_control {S : M} (hS : FirstStage L S) (hL : LeastCopies L)
    (ctl : ∀ (A : Type) [Finite A] (x : A → M), (∀ a, x a < S) → ∃ (C : Type) (_ : Finite C) (u : C → M),
      IsLeastCopy L u ∧ ∀ (B : Type) [Finite B] (y y' : B → M), (∀ b, S ≤ y b) → (∀ b, y' b < S) →
        Same L (Sum.elim u y) (Sum.elim u y') → Same L (Sum.elim x y) (Sum.elim x y')) : Par L S := by
  refine par_of_split fun A B _ _ x y hx hy => ?_
  obtain ⟨C, _, u, hu, h⟩ := ctl A x hx
  obtain ⟨y', h1, h2⟩ := fix_least hS hL hu y
  exact ⟨y', h1, h B y y' hy h1 h2⟩

/-- **No gaps.** With least copies: if every point below `S` is in some least tuple, then `Par S`. -/
theorem par_of_no_gap {S : M} (hS : FirstStage L S) (hL : LeastCopies L)
    (core : ∀ s < S, ∃ (C : Type) (_ : Finite C) (u : C → M) (c : C), IsLeastCopy L u ∧ u c = s) : Par L S := by
  refine par_of_control hS hL fun A _ x hx => ?_
  choose C hC u c hu hc using fun a => core (x a) (hx a)
  refine ⟨(a : A) × C a, inferInstance, fun p => u p.1 p.2, fun w hw p => ?_, fun B _ y y' _ _ h => ?_⟩
  · exact hu p.1 _ (hw.comp (Sigma.mk p.1)) p.2
  · have := h.comp (Sum.map (fun a => (⟨a, c a⟩ : (a : A) × C a)) id)
    have e : ∀ q : B → M, Sum.elim (fun p : (a : A) × C a => u p.1 p.2) q ∘ Sum.map (fun a => ⟨a, c a⟩) id = Sum.elim x q := by
      intro q; funext s; cases s <;> simp [hc]
    rwa [e, e] at this

/-- **Closed under minimum**: then there are least copies. -/
theorem least_copies [WellFoundedLT M] (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)) : LeastCopies L := by
  intro A _ z
  have := Fintype.ofFinite A
  classical
  have ex : ∀ a, ∃ w, Same L z w ∧ ∀ v, Same L z v → w a ≤ v a := fun a => by
    obtain ⟨m, ⟨w, hw, rfl⟩, h⟩ := WellFounded.has_min (wellFounded_lt (α := M)) {m | ∃ w, Same L z w ∧ w a = m} ⟨_, z, .refl z, rfl⟩
    exact ⟨w, hw, fun v hv => not_lt.1 (h _ ⟨v, hv, rfl⟩)⟩
  choose W hW hmin using ex
  have key : ∀ s : Finset A, ∃ u, Same L z u ∧ ∀ a ∈ s, u ≤ W a := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, .refl z, by simp⟩
    | insert a s _ ih =>
      obtain ⟨u, hu, h⟩ := ih
      refine ⟨u ⊓ W a, hu.trans (hm A u (W a) (hu.symm.trans (hW a))), fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact inf_le_right
      · exact inf_le_left.trans (h b hb)
  obtain ⟨u, hu, h⟩ := key Finset.univ
  exact ⟨u, hu, fun w hw a => (h a (Finset.mem_univ a) a).trans (hmin a w (hu.trans hw))⟩

/-- The median of three points. -/
def med (a b c : M) : M := max (min a b) (max (min a c) (min b c))

theorem med_left (a b : M) : med a b a = a := by simp [med]
theorem med_right (a b : M) : med b a a = a := by simp [med]
theorem med_two (a b : M) : med a a b = a := by simp [med]
theorem med_lt {a b c s : M} (ha : a < s) (hb : b < s) : med a b c < s := by
  simp only [med, max_lt_iff, min_lt_iff]; exact ⟨.inl ha, .inl ha, .inl hb⟩

/-- **One parameter is enough**, if copies are closed under medians: `Par σ` holds iff each tuple has, for each of its
points below `σ`, a copy below `σ` that fixes this one point. -/
theorem par_iff_one {σ : M} (hf : First L σ)
    (hm : ∀ (A : Type) [Finite A] (z w v : A → M), Same L z w → Same L z v → Same L z (fun a => med (w a) (v a) (z a))) :
    Par L σ ↔ ∀ (A : Type) [Finite A] (z : A → M) (a : A), z a < σ → ∃ w, Same L z w ∧ (∀ b, w b < σ) ∧ w a = z a := by
  refine ⟨fun h A _ z a ha => ?_, fun h A _ z => ?_⟩
  · obtain ⟨w, h1, h2, h3⟩ := h A z; exact ⟨w, h1, h2, h3 a ha⟩
  have := Fintype.ofFinite A
  classical
  have key : ∀ s : Finset A, ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ ∀ a ∈ s, z a < σ → w a = z a := fun s => by
    induction s using Finset.induction_on with
    | empty => obtain ⟨w, h1, h2⟩ := hf A z; exact ⟨w, h1, h2, by simp⟩
    | insert a s _ ih =>
      obtain ⟨w, h1, h2, h3⟩ := ih
      by_cases ha : z a < σ
      · obtain ⟨v, k1, k2, k3⟩ := h A z a ha
        refine ⟨_, hm A z w v h1 k1, fun b => med_lt (h2 b) (k2 b), fun b hb hz => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · simp only [k3, med_right]
        · simp only [h3 b hb hz, med_left]
      · refine ⟨w, h1, h2, fun b hb hz => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd hz ha
        · exact h3 b hb hz
  obtain ⟨w, h1, h2, h3⟩ := key Finset.univ
  exact ⟨w, h1, h2, fun a => h3 a (Finset.mem_univ a)⟩

/-- **Going above is enough**, if copies are closed under pointwise minimum: `Par σ` holds iff each tuple has a copy below
`σ` that is, at the points below `σ`, not smaller than the tuple. -/
theorem par_iff_above {σ : M} (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)) :
    Par L σ ↔ ∀ (A : Type) [Finite A] (z : A → M), ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ ∀ a, z a < σ → z a ≤ w a :=
  ⟨fun h A _ z => by obtain ⟨w, h1, h2, h3⟩ := h A z; exact ⟨w, h1, h2, fun a ha => (h3 a ha).ge⟩,
   fun h A _ z => by
    obtain ⟨w, h1, h2, h3⟩ := h A z
    exact ⟨z ⊓ w, hm A z w h1, fun a => inf_le_right.trans_lt (h2 a), fun a ha => inf_eq_left.2 (h3 a ha)⟩⟩

/-- If copies are closed under minimum and maximum, it is enough to go above one point at a time. -/
theorem par_iff_above_one {σ : M} (hf : First L σ)
    (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w))
    (hx : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊔ w)) :
    Par L σ ↔ ∀ (A : Type) [Finite A] (z : A → M) (a : A), z a < σ → ∃ w, Same L z w ∧ (∀ b, w b < σ) ∧ z a ≤ w a := by
  have m2 : ∀ (A : Type) [Finite A] (z w v : A → M), Same L z w → Same L z v → Same L z (w ⊓ v) := fun A _ z w v h k =>
    h.trans (hm A w v (h.symm.trans k))
  have x2 : ∀ (A : Type) [Finite A] (z w v : A → M), Same L z w → Same L z v → Same L z (w ⊔ v) := fun A _ z w v h k =>
    h.trans (hx A w v (h.symm.trans k))
  rw [par_iff_one hf fun A _ z w v h k =>
    x2 A z _ _ (m2 A z w v h k) (x2 A z _ _ (m2 A z w z h (.refl z)) (m2 A z v z k (.refl z)))]
  refine ⟨fun h A _ z a ha => ?_, fun h A _ z a ha => ?_⟩
  · obtain ⟨w, h1, h2, h3⟩ := h A z a ha; exact ⟨w, h1, h2, h3.ge⟩
  · obtain ⟨w, h1, h2, h3⟩ := h A z a ha
    exact ⟨z ⊓ w, hm A z w h1, fun b => inf_le_right.trans_lt (h2 b), inf_eq_left.2 h3⟩

/-! ## Colours and total monotone functions -/

/-- Colours `P j` and relations `f i x ≤ y`. -/
def thr {J K : Type} (P : J → M → Prop) (f : K → M → M) : Sys M where
  I := J ⊕ K
  ar := Sum.elim (fun _ => 1) (fun _ => 2)
  rel i := match i with
    | .inl j => fun v => P j (v (0 : Fin 1))
    | .inr k => fun v => f k (v (0 : Fin 2)) ≤ v (1 : Fin 2)

theorem thr_same {J K : Type} {P : J → M → Prop} {f : K → M → M} {z w : A → M} : Same (thr P f) z w ↔
    (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ j a, P j (z a) ↔ P j (w a)) ∧ ∀ k a b, f k (z a) ≤ z b ↔ f k (w a) ≤ w b := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun j a => h (.inl j) (fun _ => a), fun k a b => ?_⟩, fun h i v => ?_⟩
  · have := h (.inr k) (fun x : Fin 2 => if x = 0 then a else b)
    simpa [thr] using this
  · match i with
    | .inl j => exact h.1 j (v (0 : Fin 1))
    | .inr k => exact h.2 k (v (0 : Fin 2)) (v (1 : Fin 2))

/-- **Any colours and finitely many total, monotone functions with `x ≤ f x`: both stages are equal.** -/
theorem par_of_threshold {J K : Type} [Finite K] {P : J → M → Prop} {f : K → M → M} (mono : ∀ k, Monotone (f k))
    (infl : ∀ k x, x ≤ f k x) {S : M} (hS : FirstStage (thr P f) S) : Par (thr P f) S := by
  have cl : ∀ k, ∀ x < S, f k x < S := fun k x hx => by
    obtain ⟨B, _, p, pS, hp⟩ := hS.reach hx
    obtain ⟨b₀, -⟩ := hp p (.refl p)
    have : Nonempty B := ⟨b₀⟩
    obtain ⟨m, hm⟩ := Finite.exists_max p
    obtain ⟨w, hw, wS⟩ := hS.1 (Option B) (fun o => o.elim (f k (p m)) p)
    obtain ⟨b, hb⟩ := hp (fun b => w (some b)) (hw.comp some)
    have h1 : w (some b) ≤ w (some m) := (hw.le (some b) (some m)).1 (hm b)
    have h2 : f k (w (some m)) ≤ w none := ((thr_same.1 hw).2.2 k (some m) none).1 le_rfl
    exact ((mono k (hb.trans h1)).trans h2).trans_lt (wS none)
  refine par_of_tail hS fun A _ x hx => ?_
  have hT : ∃ t < S, (∀ a, x a < t) ∧ ∀ k a, f k (x a) ≤ t := by
    by_cases hA : Nonempty A
    swap
    · have hA := not_nonempty_iff.1 hA
      by_cases hs : ∃ t, t < S
      · obtain ⟨t, ht⟩ := hs; exact ⟨t, ht, fun a => (hA.false a).elim, fun _ a => (hA.false a).elim⟩
      · obtain ⟨w, -, h⟩ := hS.1 Unit (fun _ => S); exact (hs ⟨_, h ()⟩).elim
    obtain ⟨m, hm⟩ := Finite.exists_max x
    have hsucc : ∃ s < S, x m < s := by
      obtain ⟨B, _, p, pS, hp⟩ := hS.reach (hx m)
      obtain ⟨w, hw, wS⟩ := hS.1 (Option B) (fun o => o.elim S p)
      obtain ⟨b, hb⟩ := hp (fun b => w (some b)) (hw.comp some)
      exact ⟨w none, wS _, hb.trans_lt ((hw.1 (some b) none).1 (pS b))⟩
    obtain ⟨s, sS, hs⟩ := hsucc
    by_cases hK : Nonempty K
    · obtain ⟨k, hk⟩ := Finite.exists_max fun k => f k s
      exact ⟨f k s, cl k s sS, fun a => ((hm a).trans_lt hs).trans_le (infl k s),
        fun k' a => (mono k' ((hm a).trans hs.le)).trans (hk k')⟩
    · exact ⟨s, sS, fun a => (hm a).trans_lt hs, fun k => (hK ⟨k⟩).elim⟩
  obtain ⟨t, tS, xt, ft⟩ := hT
  refine ⟨t, tS, fun B _ y y' hy hy' h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := thr_same.1 h
  refine thr_same.2 ⟨?_, ?_, ?_⟩
  · rintro (a | a) (b | b)
    · exact Iff.rfl
    · exact iff_of_true ((xt a).trans_le (hy b)) ((xt a).trans_le (hy' b))
    · exact iff_of_false (not_lt.2 ((xt b).le.trans (hy a))) (not_lt.2 ((xt b).le.trans (hy' a)))
    · exact h1 a b
  · rintro j (a | a)
    · exact Iff.rfl
    · exact h2 j a
  · rintro k (a | a) (b | b)
    · exact Iff.rfl
    · exact iff_of_true ((ft k a).trans (hy b)) ((ft k a).trans (hy' b))
    · exact iff_of_false (not_le.2 (((xt b).trans_le (hy a)).trans_le (infl k _))) (not_le.2 (((xt b).trans_le (hy' a)).trans_le (infl k _)))
    · exact h3 k a b

/-! ## Collapsing functions -/

/-- The first stage has no greatest point below it. -/
theorem FirstStage.limit {S x : M} (hS : FirstStage L S) (hx : x < S) : ∃ s < S, x < s := by
  obtain ⟨B, _, p, pS, hp⟩ := hS.reach hx
  obtain ⟨w, hw, wS⟩ := hS.1 (Option B) (fun o => o.elim S p)
  obtain ⟨b, hb⟩ := hp (fun b => w (some b)) (hw.comp some)
  exact ⟨w none, wS _, hb.trans_lt ((hw.1 (some b) none).1 (pS b))⟩

/-- A colour for the points `≥ Ω`, and the graph `x = ψ y` for `y ≥ Ω`. -/
def col (Ω : M) (ψ : M → M) : Sys M where
  I := Bool
  ar b := bif b then 1 else 2
  rel b := match b with
    | true => fun v => Ω ≤ v (0 : Fin 1)
    | false => fun v => Ω ≤ v (1 : Fin 2) ∧ v (0 : Fin 2) = ψ (v (1 : Fin 2))

theorem col_same {Ω : M} {ψ : M → M} {z w : A → M} : Same (col Ω ψ) z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧
    (∀ a, Ω ≤ z a ↔ Ω ≤ w a) ∧ ∀ a b, Ω ≤ z b ∧ z a = ψ (z b) ↔ Ω ≤ w b ∧ w a = ψ (w b) := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun a => h true (fun _ => a), fun a b => ?_⟩, fun h i v => ?_⟩
  · have := h false (fun x : Fin 2 => if x = 0 then a else b)
    simpa [col] using this
  · match i with
    | true => exact h.1 (v (0 : Fin 1))
    | false => exact h.2 (v (0 : Fin 2)) (v (1 : Fin 2))

/-- **Collapsing functions.** Let `ψ` be weakly increasing from the points `≥ Ω` to the points below `Ω`. The first stage is
the stage with parameters iff `ψ` is constant from some point below it on. -/
theorem collapse {Ω : M} {ψ : M → M} (mono : ∀ x y, Ω ≤ x → x ≤ y → ψ x ≤ ψ y) (low : ∀ x, Ω ≤ x → ψ x < Ω) {S : M}
    (hS : FirstStage (col Ω ψ) S) : Par (col Ω ψ) S ↔ ∃ b < S, Ω ≤ b ∧ ∀ a, b ≤ a → ψ a = ψ b := by
  have hΩ : Ω < S := by
    obtain ⟨w, h1, h2⟩ := hS.1 Unit (fun _ => Ω)
    exact (((col_same.1 h1).2.1 ()).1 le_rfl).trans_lt (h2 ())
  constructor
  · intro h
    have key : ∀ a, S ≤ a → ∃ a' < S, Ω ≤ a' ∧ ψ a' = ψ a := fun a ha => by
      have oa := hΩ.le.trans ha
      obtain ⟨w, h1, h2, h3⟩ := h Bool (fun b => bif b then a else ψ a)
      have e := ((col_same.1 h1).2.2 false true).1 ⟨oa, rfl⟩
      exact ⟨w true, h2 _, e.1, e.2.symm.trans (h3 false ((low a oa).trans hΩ))⟩
    obtain ⟨b, bS, ob, e⟩ := key S le_rfl
    refine ⟨b, bS, ob, fun a hab => le_antisymm ?_ (mono b a ob hab)⟩
    rcases lt_or_ge a S with l | l
    · exact (mono a S (ob.trans hab) l.le).trans e.ge
    · obtain ⟨a', h1, h2, h3⟩ := key a l
      exact h3 ▸ (mono a' S h2 h1.le).trans e.ge
  · rintro ⟨b, bS, ob, hb⟩
    refine par_of_tail hS fun A _ x hx => ?_
    have hT : ∃ t < S, b ≤ t ∧ ∀ a, x a < t := by
      by_cases hA : Nonempty A
      · obtain ⟨m, hm⟩ := Finite.exists_max x
        obtain ⟨t, tS, ht⟩ := hS.limit (max_lt bS (hx m))
        exact ⟨t, tS, (le_max_left _ _).trans ht.le, fun a => ((hm a).trans (le_max_right _ _)).trans_lt ht⟩
      · exact ⟨b, bS, le_rfl, fun a => (hA ⟨a⟩).elim⟩
    obtain ⟨t, tS, bt, xt⟩ := hT
    refine ⟨t, tS, fun B _ y y' hy hy' h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := col_same.1 h
    refine col_same.2 ⟨?_, ?_, ?_⟩
    · rintro (a | a) (c | c)
      · exact Iff.rfl
      · exact iff_of_true ((xt a).trans_le (hy c)) ((xt a).trans_le (hy' c))
      · exact iff_of_false (not_lt.2 ((xt c).le.trans (hy a))) (not_lt.2 ((xt c).le.trans (hy' a)))
      · exact h1 a c
    · rintro (a | a)
      · exact Iff.rfl
      · exact h2 a
    · rintro (a | a) (c | c)
      · exact Iff.rfl
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hb _ (bt.trans (hy c)), hb _ (bt.trans (hy' c))]
        exact and_congr_left fun _ => iff_of_true ((ob.trans bt).trans (hy c)) ((ob.trans bt).trans (hy' c))
      · exact iff_of_false
          (fun e => absurd ((low _ e.1).trans_le ((ob.trans bt).trans (hy a))) (by rw [← e.2]; exact lt_irrefl _))
          (fun e => absurd ((low _ e.1).trans_le ((ob.trans bt).trans (hy' a))) (by rw [← e.2]; exact lt_irrefl _))
      · exact h3 a c

/-! ## Any number of parameters may be needed -/

namespace Ex

/-- `k + 1` copies of `ω + 1`, one after the other. -/
abbrev Pt (k : ℕ) := Fin (k + 1) ×ₗ WithTop ℕ

/-- The number of the copy, and the place in it. -/
def cp {k : ℕ} (p : Pt k) : Fin (k + 1) := (ofLex p).1
def ix {k : ℕ} (p : Pt k) : WithTop ℕ := (ofLex p).2

/-- Is place `m` of copy `i < k` joined to place `n` of the last copy? Yes, unless `n < m` and `n ≡ i` mod `k`. For `k = 1`
this is `m ≤ n`. -/
def Adj (k i : ℕ) (m n : WithTop ℕ) : Prop := ∀ r : ℕ, n = r → n < m → r % k ≠ i

/-- Colours for the copies, and one binary relation, from points of the first `k` copies to points of the last one. -/
def sys (k : ℕ) : Sys (Pt k) where
  I := Option (Fin (k + 1))
  ar o := o.elim 2 fun _ => 1
  rel o := match o with
    | some j => fun v => cp (v (0 : Fin 1)) = j
    | none => fun v => cp (v (0 : Fin 2)) < Fin.last k ∧ cp (v (1 : Fin 2)) = Fin.last k ∧
        Adj k (cp (v (0 : Fin 2))) (ix (v (0 : Fin 2))) (ix (v (1 : Fin 2)))

variable {k : ℕ}

theorem lt_iff {p q : Pt k} : p < q ↔ cp p < cp q ∨ cp p = cp q ∧ ix p < ix q := Prod.Lex.lt_iff

theorem same_iff {z w : A → Pt k} : Same (sys k) z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ a, cp (z a) = cp (w a)) ∧
    ∀ a b, cp (z a) < Fin.last k → cp (z b) = Fin.last k →
      (Adj k (cp (z a)) (ix (z a)) (ix (z b)) ↔ Adj k (cp (z a)) (ix (w a)) (ix (w b))) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h o v => ?_⟩
  · have c : ∀ a, cp (z a) = cp (w a) := fun a => ((h (some (cp (z a))) (fun _ => a)).1 rfl).symm
    refine ⟨c, fun a b ha hb => ?_⟩
    have := h none (fun x : Fin 2 => if x = 0 then a else b)
    simp only [sys, Function.comp, if_true, one_ne_zero, if_false] at this
    rw [← c a, ← c b] at this
    exact ⟨fun e => (this.1 ⟨ha, hb, e⟩).2.2, fun e => (this.2 ⟨ha, hb, e⟩).2.2⟩
  · match o with
    | some j =>
      change cp (z (v (0 : Fin 1))) = j ↔ cp (w (v (0 : Fin 1))) = j
      rw [h.1]
    | none =>
      change (cp (z (v (0 : Fin 2))) < Fin.last k ∧ cp (z (v (1 : Fin 2))) = Fin.last k ∧
        Adj k (cp (z (v (0 : Fin 2)))) (ix (z (v (0 : Fin 2)))) (ix (z (v (1 : Fin 2))))) ↔
        (cp (w (v (0 : Fin 2))) < Fin.last k ∧ cp (w (v (1 : Fin 2))) = Fin.last k ∧
        Adj k (cp (w (v (0 : Fin 2)))) (ix (w (v (0 : Fin 2)))) (ix (w (v (1 : Fin 2)))))
      rw [← h.1, ← h.1]
      exact and_congr_right fun e => and_congr_right fun f => h.2 _ _ e f

theorem inf_cases {p q : Pt k} (h : cp p = cp q) : cp (p ⊓ q) = cp p ∧ ix (p ⊓ q) = min (ix p) (ix q) := by
  rcases lt_or_ge p q with l | l
  · rw [inf_eq_left.2 l.le]
    rcases lt_iff.1 l with l | ⟨-, l⟩
    · exact absurd h l.ne
    · exact ⟨rfl, (min_eq_left l.le).symm⟩
  · rw [inf_eq_right.2 l]
    refine ⟨h.symm, (min_eq_right ?_).symm⟩
    by_contra c
    exact absurd (lt_iff.2 (.inr ⟨h, not_le.1 c⟩)) (not_lt.2 l)

theorem adj_min {i : ℕ} {m n m' n' : WithTop ℕ} (h : Adj k i m n ↔ Adj k i m' n') :
    Adj k i m n ↔ Adj k i (min m m') (min n n') := by
  constructor
  · intro a r hr hl
    have a' := h.1 a
    rcases min_choice n n' with e | e <;> rw [e] at hr hl
    · exact a r hr (hl.trans_le (min_le_left _ _))
    · exact a' r hr (hl.trans_le (min_le_right _ _))
  · intro a
    by_contra c
    have c' := mt h.2 c
    simp only [Adj, not_forall, not_not] at c c'
    obtain ⟨r, hr, hl, e⟩ := c
    obtain ⟨r', hr', hl', e'⟩ := c'
    have l : min n n' < min m m' := lt_min ((min_le_left _ _).trans_lt hl) ((min_le_right _ _).trans_lt hl')
    rcases min_choice n n' with f | f
    · exact a r (f.trans hr) l e
    · exact a r' (f.trans hr') l e'

/-- Copies are closed under pointwise minimum. -/
theorem closed (A : Type) (z w : A → Pt k) (h : Same (sys k) z w) : Same (sys k) z (z ⊓ w) := by
  obtain ⟨h1, h2, h3⟩ := same_iff.1 h
  refine same_iff.2 ⟨fun a b => ?_, fun a => (inf_cases (h2 a)).1.symm, fun a b ha hb => ?_⟩
  · simp only [Pi.inf_apply]
    constructor
    · intro l; exact lt_inf_iff.2 ⟨inf_le_left.trans_lt l, inf_le_right.trans_lt ((h1 a b).1 l)⟩
    · intro l; by_contra c
      have c' := mt (h1 a b).2 c
      exact absurd l (not_lt.2 (inf_le_inf (not_lt.1 c) (not_lt.1 c')))
  · simp only [Pi.inf_apply, fun a => (inf_cases (h2 a)).2]
    exact adj_min (h3 a b ha hb)

/-- The last point. -/
def top (k : ℕ) : Pt k := toLex (Fin.last k, ⊤)

theorem lt_top {p : Pt k} : p < top k ↔ ¬ (cp p = Fin.last k ∧ ix p = ⊤) := by
  rw [lt_iff]
  change cp p < Fin.last k ∨ cp p = Fin.last k ∧ ix p < ⊤ ↔ _
  rw [Fin.lt_last_iff_ne_last, WithTop.lt_top_iff_ne_top]
  tauto

/-- **Fewer than `k` parameters can be fixed.** -/
theorem fix_few (A : Type) [Finite A] (z : A → Pt k) (s : Finset (Pt k)) (hs : s.card < k) :
    ∃ w, Same (sys k) z w ∧ (∀ a, w a < top k) ∧ ∀ a, z a < top k → z a ∈ s → w a = z a := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, (toLex (i.castSucc, ⊤) : Pt k) ∉ s := by
    by_contra h
    push Not at h
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) (fun i : Fin k => (toLex (i.castSucc, ⊤) : Pt k)) (fun i _ => h i)
      (fun i _ j _ e => Fin.castSucc_injective _ (congrArg (fun p : Pt k => cp p) e))
    simp at this; omega
  have := Fintype.ofFinite A
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, ix (z a) = ⊤ ∨ ix (z a) < N := by
    refine ⟨(Finset.univ.sup fun a => (ix (z a)).untopD 0) + 1, fun a => ?_⟩
    rcases e : ix (z a) with _ | n
    · exact .inl rfl
    · refine .inr ?_
      have : (ix (z a)).untopD 0 ≤ Finset.univ.sup fun a => (ix (z a)).untopD 0 := Finset.le_sup (f := fun a => (ix (z a)).untopD 0) (Finset.mem_univ a)
      rw [e] at this
      exact WithTop.coe_lt_coe.2 (Nat.lt_succ_of_le this)
  have k0 : 0 < k := by omega
  -- the new places: `N` in copy `i₀`, and `N' ≥ N` with `N' ≡ i₀` in the last copy
  let N' : ℕ := k * N + i₀
  have NN : N ≤ N' := (Nat.le_mul_of_pos_left N k0).trans (Nat.le_add_right _ _)
  have res : N' % k = i₀ := by simp [N', Nat.mod_eq_of_lt i₀.2]
  let np : Fin (k + 1) → WithTop ℕ := fun j => if j = i₀.castSucc then N else if j = Fin.last k then N' else ⊤
  let w : A → Pt k := fun a => if ix (z a) = ⊤ then toLex (cp (z a), np (cp (z a))) else z a
  have wc : ∀ a, cp (w a) = cp (z a) := fun a => by dsimp only [w]; split_ifs <;> rfl
  have w1 : ∀ a, ix (z a) = ⊤ → ix (w a) = np (cp (z a)) := fun a e => by dsimp only [w]; rw [if_pos e]; rfl
  have w2 : ∀ a, ix (z a) ≠ ⊤ → w a = z a := fun a h => by dsimp only [w]; rw [if_neg h]
  have npl : ∀ j, (N : WithTop ℕ) ≤ np j := fun j => by
    dsimp only [np]; split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.2 NN
    · exact le_top
  have np0 : np i₀.castSucc = N := if_pos rfl
  have npL : np (Fin.last k) = N' := by dsimp only [np]; rw [if_neg (Fin.castSucc_lt_last i₀).ne', if_pos rfl]
  have npT : ∀ j, j ≠ i₀.castSucc → j ≠ Fin.last k → np j = ⊤ := fun j h h' => by dsimp only [np]; rw [if_neg h, if_neg h']
  have wlt : ∀ a b, cp (z a) = cp (z b) → (ix (z a) < ix (z b) ↔ ix (w a) < ix (w b)) := fun a b e => by
    rcases hN a with ha | ha <;> rcases hN b with hb | hb
    · rw [w1 a ha, w1 b hb, ha, hb, e]; simp
    · rw [w1 a ha, w2 b hb.ne_top, ha]
      exact iff_of_false not_top_lt (not_lt.2 (hb.le.trans (npl _)))
    · rw [w1 b hb, w2 a ha.ne_top, hb]
      exact iff_of_true (ha.trans_le le_top) (ha.trans_le (npl _))
    · rw [w2 b hb.ne_top, w2 a ha.ne_top]
  refine ⟨w, same_iff.2 ⟨fun a b => ?_, fun a => (wc a).symm, fun a b ha hb => ?_⟩, fun a => ?_, fun a ha has => ?_⟩
  · rw [lt_iff, lt_iff, wc, wc]
    exact or_congr_right (and_congr_right fun e => wlt a b e)
  · rcases hN b with ht | ht
    · refine iff_of_true (fun r hr => absurd (ht.symm.trans hr) (WithTop.coe_ne_top).symm) fun r hr hl e => ?_
      rw [w1 b ht, hb, npL] at hr hl
      obtain rfl : N' = r := WithTop.coe_injective hr
      have hi : cp (z a) = i₀.castSucc := Fin.ext (by rw [← e, res]; rfl)
      rcases hN a with h | h
      · rw [w1 a h, hi, np0] at hl; exact absurd (WithTop.coe_lt_coe.1 hl) (not_lt.2 NN)
      · rw [w2 a h.ne_top] at hl; exact absurd (hl.trans h) (not_lt.2 (WithTop.coe_le_coe.2 NN))
    · rw [w2 b ht.ne_top]
      rcases hN a with h | h
      · rw [w1 a h, h]
        refine forall_congr' fun r => forall_congr' fun _ => ?_
        exact ⟨fun q _ => q (ht.trans_le le_top), fun q _ => q (ht.trans_le (npl _))⟩
      · rw [w2 a h.ne_top]
  · refine lt_top.2 fun ⟨e, f⟩ => ?_
    rw [wc] at e
    by_cases h : ix (z a) = ⊤
    · rw [w1 a h, e, npL] at f; exact WithTop.coe_ne_top f
    · rw [w2 a h] at f; exact h f
  · by_cases h : ix (z a) = ⊤
    · have h1 : cp (z a) ≠ i₀.castSucc := fun m => hi₀ (by
        have : z a = toLex (i₀.castSucc, ⊤) := by rw [← m, ← h]; rfl
        rwa [← this])
      have h2 : cp (z a) ≠ Fin.last k := fun m => lt_top.1 ha ⟨m, h⟩
      dsimp only [w]; rw [if_pos h, npT _ h1 h2, ← h]; rfl
    · exact w2 a h

theorem firstStage (hk : 1 ≤ k) : FirstStage (sys k) (top k) := by
  refine ⟨fun A _ z => ?_, fun τ hτ => not_lt.1 fun h => ?_⟩
  · obtain ⟨w, h1, h2, -⟩ := fix_few A z ∅ (by rw [Finset.card_empty]; omega); exact ⟨w, h1, h2⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p : Pt k, p < τ → cp p = Fin.last k → ix p < n := by
      rcases e : ix τ with _ | n
      · refine ⟨0, fun p hp c => ?_⟩
        rcases lt_iff.1 hp with l | ⟨l, -⟩
        · rw [c] at l; exact absurd l (not_lt.2 (Fin.le_last _))
        · exact absurd ⟨l.symm.trans c, e⟩ (lt_top.1 h)
      · refine ⟨n, fun p hp c => ?_⟩
        rcases lt_iff.1 hp with l | ⟨-, l⟩
        · rw [c] at l; exact absurd l (not_lt.2 (Fin.le_last _))
        · rw [e] at l; exact l
    obtain ⟨w, h1, h2⟩ := hτ (Fin (n + 1)) fun i => toLex (Fin.last k, ((i : ℕ) : WithTop ℕ))
    obtain ⟨o, c, -⟩ := same_iff.1 h1
    have cl : ∀ i, cp (w i) = Fin.last k := fun i => (c i).symm
    have key : ∀ m (hm : m < n + 1), (m : WithTop ℕ) ≤ ix (w ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact bot_le
      | succ m ih =>
        intro hm
        have l : w ⟨m, by omega⟩ < w ⟨m + 1, hm⟩ := (o _ _).1 (lt_iff.2 (.inr ⟨rfl, WithTop.coe_lt_coe.2 (Nat.lt_succ_self m)⟩))
        rcases lt_iff.1 l with l | ⟨-, l⟩
        · rw [cl, cl] at l; exact absurd l (lt_irrefl _)
        · have h' := (ih (by omega)).trans_lt l
          rcases e : ix (w ⟨m + 1, hm⟩) with _ | r
          · exact le_top
          · rw [e] at h'
            exact WithTop.coe_le_coe.2 (Nat.succ_le_of_lt (WithTop.coe_lt_coe.1 h'))
    exact absurd (hn _ (h2 ⟨n, by omega⟩) (cl _)) (not_lt.2 (key n (by omega)))

/-- The last points of all copies. -/
def ends (k : ℕ) : Fin (k + 1) → Pt k := fun i => toLex (i, ⊤)

/-- **`k` parameters cannot be fixed.** -/
theorem not_fix (hk : 1 ≤ k) (w : Fin (k + 1) → Pt k) (h : Same (sys k) (ends k) w) (hw : w (Fin.last k) < top k) :
    ∃ i : Fin k, w i.castSucc ≠ ends k i.castSucc := by
  by_contra c
  push Not at c
  obtain ⟨-, h2, h3⟩ := same_iff.1 h
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ix (w (Fin.last k)) = r := by
    rcases e : ix (w (Fin.last k)) with _ | r
    · exact absurd ⟨(h2 _).symm, e⟩ (lt_top.1 hw)
    · exact ⟨r, rfl⟩
  let i : Fin k := ⟨r % k, Nat.mod_lt _ hk⟩
  have := (h3 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i) rfl).1
    fun s hs => absurd hs.symm WithTop.coe_ne_top
  rw [c i, hr] at this
  exact this r rfl (WithTop.coe_lt_top r) rfl

/-- **Least copies do not make the stages equal, and no number of parameters is enough.** For each `k ≥ 1`: in `sys k`,
on a well-order of type `(ω+1)·(k+1)` with colours and one binary relation, copies are closed under minimum, so there are least copies; the last point is the
first stage; copies below it can fix any fewer than `k` points; `k` points cannot be fixed in general. -/
theorem main (hk : 1 ≤ k) : LeastCopies (sys k) ∧ FirstStage (sys k) (top k) ∧
    (∀ (A : Type) [Finite A] (z : A → Pt k) (s : Finset (Pt k)), s.card < k →
      ∃ w, Same (sys k) z w ∧ (∀ a, w a < top k) ∧ ∀ a, z a < top k → z a ∈ s → w a = z a) ∧
    (∀ i : Fin k, ends k i.castSucc < top k) ∧
    ¬ ∃ w, Same (sys k) (ends k) w ∧ (∀ a, w a < top k) ∧ ∀ i : Fin k, w i.castSucc = ends k i.castSucc := by
  refine ⟨least_copies fun A _ => closed A, firstStage hk, fun A _ => fix_few A, fun i => lt_top.2 fun h => ?_, fun ⟨w, h1, h2, h3⟩ => ?_⟩
  · exact absurd h.1 (Fin.castSucc_lt_last i).ne
  · obtain ⟨i, hi⟩ := not_fix hk w h1 (h2 _); exact hi (h3 i)

theorem not_par (hk : 1 ≤ k) : ¬ Par (sys k) (top k) := fun h => by
  obtain ⟨w, h1, h2, h3⟩ := h _ (ends k)
  exact (main hk).2.2.2.2 ⟨w, h1, h2, fun i => h3 _ ((main hk).2.2.2.1 i)⟩

end Ex

end LogicUnity.CrossRepo.RoadFoothillStage

#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_tail
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_control
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_no_gap
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_threshold
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_iff_one
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Ex.main
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Ex.not_par
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_iff_above
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_iff_above_one
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.collapse
