import Mathlib

/-!
# WEAK BASE, maximal order types, part 1: the definition, and two rules

For a reflexive and transitive relation r on a type X. `Qt r`: X modulo "r in both directions", with the partial order of r.
* `LinTypes r`: the order types of the well-orders on `Qt r` that extend this partial order. **`MaxType r o`**: o is the greatest of them.
* `wo_of_ext`: if each sequence has i < j with r (f i) (f j), then **every** linear order that extends the partial order is a well-order. So nothing is left out by asking for well-orders.
* **`ext_of_map`**: a map g of the ordinals below α to X such that r (g a) (g b) gives a ≤ b: then some linear extension has a type ≥ α.
* `Names r μ`: names with sets and values below μ, such that the part of the set of W into which t is not embedded lies in the set of a name with a smaller value. **`Names.good`**: then r has no bad sequence. **`Names.le`**: then the type of each linear extension is at most μ.
* **`maxType`**: with both, the maximal order type is μ.
Mathlib has well-quasi-orders and the extension of a partial order to a linear one, but not this notion.
-/

namespace LogicUnity.CrossRepo.WeakBase.MaxTy
open Ordinal

set_option autoImplicit false

universe u
variable {X : Type u} (r : X → X → Prop) [IsPreorder X r]

/-- X modulo "r in both directions". -/
def eqv : Setoid X where
  r a b := r a b ∧ r b a
  iseqv := ⟨fun a => ⟨refl a, refl a⟩, fun h => ⟨h.2, h.1⟩, fun h k => ⟨_root_.trans h.1 k.1, _root_.trans k.2 h.2⟩⟩
def Qt : Type u := Quotient (eqv r)
/-- The class of a. -/
def cl (a : X) : Qt r := Quotient.mk (eqv r) a
variable {r} in
theorem cl_eq {a b : X} : cl r a = cl r b ↔ r a b ∧ r b a := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
/-- The partial order on the classes. -/
def le : Qt r → Qt r → Prop := Quotient.lift₂ r fun a b c d (h : r a c ∧ r c a) (k : r b d ∧ r d b) =>
  propext ⟨fun x => _root_.trans h.2 (_root_.trans x k.1), fun x => _root_.trans h.1 (_root_.trans x k.2)⟩
theorem le_cl (a b : X) : le r (cl r a) (cl r b) ↔ r a b := Iff.rfl
instance : IsPartialOrder (Qt r) (le r) where
  refl := by rintro ⟨a⟩; exact refl (r := r) a
  trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h k; exact _root_.trans (r := r) h k
  antisymm := by rintro ⟨a⟩ ⟨b⟩ h k; exact Quotient.sound ⟨h, k⟩

/-- s is a strict order that extends the partial order of r. -/
def Ext (s : Qt r → Qt r → Prop) : Prop := ∀ a b, le r a b → a ≠ b → s a b
/-- **The order types of the well-orders that extend the partial order of r.** -/
def LinTypes : Set Ordinal.{u} := {o | ∃ (s : Qt r → Qt r → Prop) (_ : IsWellOrder (Qt r) s), Ext r s ∧ type s = o}
/-- **o is the maximal order type of r**: the greatest type of a linear extension, modulo "r in both directions". -/
def MaxType (o : Ordinal.{u}) : Prop := IsGreatest (LinTypes r) o
variable {r}
theorem MaxType.unique {o o' : Ordinal.{u}} (h : MaxType r o) (h' : MaxType r o') : o = o' := IsGreatest.unique h h'
/-- **If r has no bad sequence, each linear order that extends r is a well-order.** -/
theorem wo_of_ext (w : ∀ f : ℕ → X, ∃ i j, i < j ∧ r (f i) (f j)) (s : Qt r → Qt r → Prop) [IsStrictTotalOrder (Qt r) s] (e : Ext r s) : IsWellOrder (Qt r) s := by
  have : WellFounded s := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, d⟩ => ?_⟩
    have dn : ∀ i k, s (f (i + k + 1)) (f i) := fun i k => by
      induction k with
      | zero => exact d i
      | succ k ih => exact _root_.trans (d _) ih
    obtain ⟨i, j, l, h⟩ := w fun n => (f n).out
    have h : le r (f i) (f j) := by
      have := (le_cl r _ _).mpr h
      rwa [cl, cl, Quotient.out_eq, Quotient.out_eq] at this
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    by_cases q : f i = f (i + k + 1)
    · have := dn i k; rw [← q] at this; exact irrefl _ this
    · exact asymm (dn i k) (e _ _ h q)
  exact { wf := this }

/-- **The first rule.** A map of the ordinals below α that reflects the order gives a linear extension of type at least α, if r has no bad sequence. -/
theorem ext_of_map (w : ∀ f : ℕ → X, ∃ i j, i < j ∧ r (f i) (f j)) {α : Ordinal.{u}} (g : Set.Iio α → X) (h : ∀ a b, r (g a) (g b) → a ≤ b) : ∃ o ∈ LinTypes r, α ≤ o := by
  have tr {x y z : Qt r} (p : le r x y) (q : le r y z) : le r x z := _root_.trans p q
  have h' {a b : Set.Iio α} (k : le r (cl r (g a)) (cl r (g b))) : a ≤ b := h a b k
  let R (x y : Qt r) : Prop := le r x y ∨ ∃ a b, a ≤ b ∧ le r x (cl r (g a)) ∧ le r (cl r (g b)) y
  haveI : IsPartialOrder (Qt r) R :=
    { refl := fun x => .inl (refl x)
      trans := by
        rintro x y z (p | ⟨a, b, l, p, p'⟩) (q | ⟨c, d, m, q, q'⟩)
        · exact .inl (tr p q)
        · exact .inr ⟨c, d, m, tr p q, q'⟩
        · exact .inr ⟨a, b, l, p, tr p' q⟩
        · exact .inr ⟨a, d, l.trans ((h' (tr p' q)).trans m), p, q'⟩
      antisymm := by
        rintro x y (p | ⟨a, b, l, p, p'⟩) (q | ⟨c, d, m, q, q'⟩)
        · exact antisymm p q
        · have e := le_antisymm m (h' (tr q' (tr p q))); subst e
          exact antisymm p (tr q q')
        · have e := le_antisymm l (h' (tr p' (tr q p))); subst e
          exact antisymm (tr p p') q
        · have e1 : b ≤ c := h' (tr p' q)
          have e2 : d ≤ a := h' (tr q' p)
          have x1 : a = b := le_antisymm l (e1.trans (m.trans e2))
          have x2 : c = d := le_antisymm m (e2.trans (l.trans e1))
          subst x1; subst x2
          exact antisymm (tr p p') (tr q q') }
  obtain ⟨S, hS, e⟩ := extend_partialOrder R
  let s (x y : Qt r) : Prop := S x y ∧ x ≠ y
  haveI : IsStrictTotalOrder (Qt r) s :=
    { trichotomous := fun x y p q => by
        by_contra n
        rcases total_of S x y with k | k
        exacts [p ⟨k, n⟩, q ⟨k, Ne.symm n⟩]
      irrefl := fun x p => p.2 rfl
      trans := fun x y z p q => ⟨_root_.trans p.1 q.1, fun k => p.2 (antisymm p.1 (k ▸ q.1))⟩ }
  have E : Ext r s := fun a b p n => ⟨e _ _ (.inl p), n⟩
  haveI := wo_of_ext w s E
  refine ⟨type s, ⟨s, inferInstance, E, rfl⟩, ?_⟩
  have mono (a b : Set.Iio α) (l : a < b) : s (cl r (g a)) (cl r (g b)) := by
    refine ⟨e _ _ (.inr ⟨a, b, l.le, refl _, refl _⟩), fun k => ?_⟩
    exact absurd (h _ _ (cl_eq.mp k).2) (not_le.mpr l)
  have key : ∀ x : Ordinal.{u}, ∀ l : x < α, x ≤ typein s (cl r (g ⟨x, l⟩)) := fun x => by
    induction x using WellFoundedLT.induction with
    | _ x ih => intro l; exact le_of_forall_lt fun y m => (ih y m (m.trans l)).trans_lt ((typein_lt_typein s).mpr (mono ⟨y, m.trans l⟩ ⟨x, l⟩ m))
  exact le_of_forall_lt fun x l => (key x l).trans_lt (typein_lt_type s _)

/-- **Names for the parts of r**, with values below μ. An element that is below all others has no name to give; so the values are not 0. -/
structure Names (r : X → X → Prop) (μ : Ordinal.{u}) where
  N : Type u
  /-- the set with the name W -/
  In : N → X → Prop
  val : N → Ordinal.{u}
  pos : ∀ W, 0 < val W
  lt : ∀ W, val W < μ
  /-- outside t, at the start -/
  top : ∀ t, (∀ x, r t x) ∨ ∃ W, ∀ x, ¬ r t x → In W x
  /-- outside t, in the set of W: a smaller value -/
  step : ∀ W t, In W t → (∀ x, r t x) ∨ ∃ W', val W' < val W ∧ ∀ x, In W x → ¬ r t x → In W' x
omit [IsPreorder X r] in
/-- **Then there is no bad sequence.** -/
theorem Names.good {μ : Ordinal.{u}} (S : Names r μ) (f : ℕ → X) : ∃ i j, i < j ∧ r (f i) (f j) := by
  by_contra n
  push Not at n
  have key : ∀ v W i, S.val W = v → ¬ ∀ j, i < j → S.In W (f j) := fun v => by
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      rintro W i rfl h
      rcases S.step W (f (i + 1)) (h _ (Nat.lt_succ_self i)) with k | ⟨W', l, k⟩
      · exact n (i + 1) (i + 2) (Nat.lt_succ_self _) (k _)
      · exact ih _ l W' (i + 1) rfl fun j m => k _ (h j ((Nat.lt_succ_self i).trans m)) (n _ _ m)
  rcases S.top (f 0) with k | ⟨W, k⟩
  · exact n 0 1 Nat.zero_lt_one (k _)
  · exact key _ W 0 rfl fun j m => k _ (n _ _ m)
/-- **The second rule.** Each linear extension has at most the type μ. -/
theorem Names.le {μ : Ordinal.{u}} (S : Names r μ) (p : 0 < μ) {o : Ordinal.{u}} (h : o ∈ LinTypes r) : o ≤ μ := by
  obtain ⟨s, _, e, rfl⟩ := h
  -- a list of members of the set of W in the order of s is no longer than the value of W
  let Up (η : Ordinal.{u}) (g : Ordinal.{u} → X) : Prop := ∀ a b, a < b → b < η → s (cl r (g a)) (cl r (g b))
  have out {η : Ordinal.{u}} {g : Ordinal.{u} → X} (k : Up η g) {a b : Ordinal.{u}} (l : a < b) (m : b < η) : ¬ r (g b) (g a) := fun c => by
    have q := k a b l m
    by_cases x : cl r (g b) = cl r (g a)
    · rw [x] at q; exact irrefl _ q
    · exact asymm q (e _ _ c x)
  have key : ∀ v W, S.val W = v → ∀ η g, Up η g → (∀ a < η, S.In W (g a)) → η ≤ v := fun v => by
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      rintro W rfl η g k m
      by_contra l
      rw [not_le] at l
      rcases S.step W (g (S.val W)) (m _ l) with c | ⟨W', l', c⟩
      · exact out k (S.pos W) l (c _)
      · exact absurd (ih _ l' W' rfl (S.val W) g (fun a b x y => k a b x (y.trans l)) fun a x => c _ (m a (x.trans l)) (out k x l)) (not_le.mpr l')
  by_contra l
  rw [not_le] at l
  have ne : Nonempty (Qt r) := by
    by_contra n
    rw [not_nonempty_iff] at n
    rw [type_eq_zero_of_empty] at l; exact not_lt_bot l
  let g (a : Ordinal.{u}) : X := if h : a < type s then (enum s ⟨a, h⟩).out else ne.some.out
  have ge {a : Ordinal.{u}} (h : a < type s) : cl r (g a) = enum s ⟨a, h⟩ := by
    simp only [g, dif_pos h]; exact Quotient.out_eq _
  have k : Up (type s) g := fun a b x y => by rw [ge y, ge (x.trans y)]; exact (enum_lt_enum (r := s)).mpr x
  rcases S.top (g μ) with c | ⟨W, c⟩
  · exact out k p l (c _)
  · exact absurd (key _ W rfl μ g (fun a b x y => k a b x (y.trans l)) fun a x => c _ (out k x l)) (not_le.mpr (S.lt W))
/-- **Both rules together.** -/
theorem maxType {μ : Ordinal.{u}} (S : Names r μ) (p : 0 < μ) (g : Set.Iio μ → X) (h : ∀ a b, r (g a) (g b) → a ≤ b) : MaxType r μ := by
  obtain ⟨o, m, l⟩ := ext_of_map S.good g h
  obtain rfl : o = μ := le_antisymm (S.le p m) l
  exact ⟨m, fun _ k => S.le p k⟩

/-- Names pass along a map that reflects the relation. -/
def Names.pull {Y : Type u} {r' : Y → Y → Prop} {μ : Ordinal.{u}} (S : Names r μ) (f : Y → X) (h : ∀ a b, r (f a) (f b) → r' a b) : Names r' μ where
  N := S.N
  In W y := S.In W (f y)
  val := S.val
  pos := S.pos
  lt := S.lt
  top t := (S.top (f t)).imp (fun k x => h _ _ (k _)) fun ⟨W, k⟩ => ⟨W, fun x n => k _ fun c => n (h _ _ c)⟩
  step W t m := (S.step W (f t) m).imp (fun k x => h _ _ (k _)) fun ⟨W', l, k⟩ => ⟨W', l, fun x a n => k _ a fun c => n (h _ _ c)⟩

end LogicUnity.CrossRepo.WeakBase.MaxTy
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.maxType
