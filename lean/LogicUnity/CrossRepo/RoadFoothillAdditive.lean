import LogicUnity.CrossRepo.RoadFoothillStage
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Additive colourings of pairs: the first stage is the stage with parameters

A foothill (lane E, 26 December 2026), on top of `RoadFoothillStage`; nothing on the systems E and I.

A linear order with any number of colours of points, and a colouring `E` of the pairs `x < y` by a finite semigroup with
`E x z = E x y * E y z` for `x < y < z`. `par_of_additive`: the first stage of this system is the stage with parameters.

Why this is of interest: for a linear order with finitely many colours and a number `n`, let `E x y` be the theory of
quantifier rank `n` of the interval between `x` and `y`. By the composition method this is such a colouring, and two tuples
have the same picture iff they satisfy the same formulas of rank `n`. (This step is not in Lean.)

`Shift.main`: with an infinite group in place of the finite semigroup this is false.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

open Filter

section

variable {M : Type*} [LinearOrder M] {T J : Type} [Semigroup T]

/-- Colours `C j` of points and a colouring `E` of the pairs `x < y`. -/
def adds (E : M → M → T) (C : J → M → Prop) : Sys M where
  I := J ⊕ T
  ar := Sum.elim (fun _ => 1) fun _ => 2
  rel := fun i => match i with
    | .inl j => fun v => C j (v (0 : Fin 1))
    | .inr τ => fun v => v (0 : Fin 2) < v (1 : Fin 2) ∧ E (v (0 : Fin 2)) (v (1 : Fin 2)) = τ

variable {E : M → M → T} {C : J → M → Prop}

omit [Semigroup T] in
theorem adds_same {A : Type} {z w : A → M} : Same (adds E C) z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ j a, C j (z a) ↔ C j (w a)) ∧
    ∀ a b, z a < z b → E (z a) (z b) = E (w a) (w b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j a => h2 (.inl j) fun _ => a, fun a b h => ?_⟩
    exact (((h2 (.inr (E (z a) (z b))) ![a, b]).1 ⟨h, rfl⟩).2).symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i => ?_⟩
    match i with
    | .inl j => exact fun v => h2 j _
    | .inr τ =>
      refine fun v => ⟨fun h => ⟨(h1 _ _).1 h.1, (h3 _ _ h.1).symm.trans h.2⟩, fun h => ?_⟩
      have := (h1 (v (0 : Fin 2)) (v (1 : Fin 2))).2 h.1
      exact ⟨this, (h3 _ _ this).trans h.2⟩

/-- Copies above any `t` below the first stage, for tuples that are high enough. -/
theorem FirstStage.high {L : Sys M} {S t : M} (hS : FirstStage L S) (ht : t < S) : ∃ s < S, t ≤ s ∧
    ∀ (D : Type) [Finite D] (z : D → M), (∀ d, s ≤ z d) → ∃ w, Same L z w ∧ ∀ d, t ≤ w d ∧ w d < S := by
  obtain ⟨B, _, p, pS, hp⟩ := hS.reach ht
  obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option B => o.elim t p
  refine ⟨o.elim t p, by rcases o with _ | b; exacts [ht, pS b], ho none, fun D _ z hz => ?_⟩
  obtain ⟨w, h1, h2⟩ := hS.1 (B ⊕ D) (Sum.elim p z)
  obtain ⟨b, hb⟩ := hp (w ∘ Sum.inl) (h1.comp Sum.inl)
  exact ⟨w ∘ Sum.inr, h1.comp Sum.inr, fun d => ⟨hb.trans ((h1.le (.inl b) (.inr d)).1 ((ho (some b)).trans (hz d))), h2 _⟩⟩

omit [Semigroup T] in
theorem ultra_const {X : Type*} (U : Ultrafilter X) [Finite T] (f : X → T) : ∃ c, ∀ᶠ t in (U : Filter X), f t = c := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := (eventually_all.2 h).exists
  exact ht _ rfl

/-- **Additive colourings: both stages are equal.** -/
theorem par_of_additive [Finite T] (hE : ∀ x y z, x < y → y < z → E x z = E x y * E y z) {S : M}
    (hS : FirstStage (adds E C) S) : Par (adds E C) S := by
  refine par_of_split fun A B _ _ x y hx hy => ?_
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact ⟨y, fun b => hB.elim b, .refl _⟩
  -- `S` is a limit
  have lim : ∀ s < S, ∃ s' < S, s < s' := fun s hs => by
    obtain ⟨s₁, h1, -, h3⟩ := hS.high hs
    obtain ⟨w, w1, w2⟩ := h3 Bool (fun i => if i then y b₀ else s₁) (by
      rintro (_ | _); exacts [le_rfl, h1.le.trans (hy b₀)])
    exact ⟨w true, (w2 true).2, (w2 false).1.trans_lt ((w1.1 false true).1 (h1.trans_le (hy b₀)))⟩
  obtain ⟨w₀, -, hw₀⟩ := hS.1 Unit fun _ => y b₀
  haveI : Nonempty (Set.Iio S) := ⟨⟨w₀ (), hw₀ ()⟩⟩
  let U : Ultrafilter (Set.Iio S) := Ultrafilter.of atTop
  have gt : ∀ s < S, ∀ᶠ t : Set.Iio S in (U : Filter _), s < t := fun s hs => by
    obtain ⟨s', h1, h2⟩ := lim s hs
    exact (Ultrafilter.of_le (atTop : Filter (Set.Iio S))) ((eventually_ge_atTop (⟨s', h1⟩ : Set.Iio S)).mono fun t ht => h2.trans_le ht)
  choose a ha using fun x : Set.Iio S => ultra_const U fun t : Set.Iio S => E x t
  obtain ⟨e, he⟩ := ultra_const U a
  have ae : ∀ x, a x * e = a x := fun x => by
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (((ha x).and he).and (gt x x.2)).exists
    obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (((ha x).and (ha u)).and (gt u u.2)).exists
    have := hE x u v u3 v3
    rw [v1, v2, u1, u2] at this; exact this.symm
  have ee : e * e = e := by
    obtain ⟨u, hu⟩ := he.exists
    have := ae u; rwa [hu] at this
  -- how the points at or above `S` look from below
  have up : ∀ u v : Set.Iio S, a u = e → a v = e → ∀ β, E u (y β) = E v (y β) := fun u v hu hv β => by
    obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, t4⟩ := ((((ha u).and (ha v)).and (gt u u.2)).and (gt v v.2)).exists
    rw [hE u t (y β) t3 (t.2.trans_le (hy β)), hE v t (y β) t4 (t.2.trans_le (hy β)), t1, t2, hu, hv]
  obtain ⟨g, hg⟩ := he.exists
  let b0 : B → T := fun β => E g (y β)
  have eb0 : ∀ β, e * b0 β = b0 β := fun β => by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((ha g).and he).and (gt g g.2)).exists
    have := hE g t (y β) t3 (t.2.trans_le (hy β))
    rw [t1, hg, up t g t2 hg β] at this; exact this.symm
  -- what is seen again and again below `S`
  let Q : (B → T) → Set.Iio S → Prop := fun b t => ∃ y' : B → M, (∀ β, (t : M) < y' β ∧ y' β < S) ∧ Same (adds E C) y y' ∧
    ∀ β, E t (y' β) = b β
  let R : (B → T) → Prop := fun b => ∀ᶠ t in (U : Filter _), Q b t
  have Re : ∀ b, R b → R fun β => e * b β := fun b hb => by
    refine he.mono fun t ht => ?_
    obtain ⟨u, ⟨u1, y', h1, h2, h3⟩, u2⟩ := (((ha t).and hb).and (gt t t.2)).exists
    refine ⟨y', fun β => ⟨u2.trans (h1 β).1, (h1 β).2⟩, h2, fun β => ?_⟩
    rw [hE t u _ u2 (h1 β).1, u1, ht, h3]
  have cp : ∀ t : Set.Iio S, ∃ c, c * e = c ∧ (∃ d, c * d = a t) ∧ ∀ b, (R b ∨ b = b0) → Q (fun β => c * b β) t := fun t => by
    obtain ⟨t', t'S, tt'⟩ := lim t t.2
    obtain ⟨s, sS, -, hs⟩ := hS.high t'S
    obtain ⟨t1, h1, h2⟩ := (he.and (gt s sS)).exists
    have : ∀ᶠ u in (U : Filter _), ∀ b, R b → Q b u := eventually_all.2 fun b => by
      by_cases hb : R b
      · exact Eventually.mono hb fun u hu _ => hu
      · exact .of_forall fun u h => absurd h hb
    obtain ⟨s1, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((ha t1).and he).and this |>.and (gt t1 t1.2)).exists
    have : ∀ b, ∃ y' : B → M, (∀ β, (s1 : M) < y' β) ∧ ((R b ∨ b = b0) → Same (adds E C) y y' ∧ ∀ β, E s1 (y' β) = b β) := fun b => by
      by_cases hb : R b
      · obtain ⟨y', q1, q2⟩ := k3 b hb; exact ⟨y', fun β => (q1 β).1, fun _ => q2⟩
      · refine ⟨y, fun β => s1.2.trans_le (hy β), fun h => ⟨.refl _, fun β => ?_⟩⟩
        rcases h with h | rfl
        · exact absurd h hb
        · exact up s1 g k2 hg β
    choose Y Y1 Y2 using this
    have ss1 : s < s1 := h2.trans k4
    obtain ⟨w, w1, w2⟩ := hs (Bool ⊕ (B → T) × B) (Sum.elim (fun i => if i then (s1 : M) else t1) fun p => Y p.1 p.2) (by
      rintro ((_ | _) | p); exacts [h2.le, ss1.le, (ss1.trans (Y1 _ _)).le])
    have w3 := (adds_same.1 w1)
    have tw : ∀ i, (t : M) < w i := fun i => tt'.trans_le (w2 i).1
    have l1 : w (.inl false) < w (.inl true) := (w3.1 (.inl false) (.inl true)).1 k4
    refine ⟨E t (w (.inl true)), ?_, ⟨a ⟨_, (w2 (.inl true)).2⟩, ?_⟩, fun b hb => ⟨fun β => w (.inr (b, β)), fun β => ⟨tw _, (w2 _).2⟩, ?_, ?_⟩⟩
    · have q := w3.2.2 (.inl false) (.inl true) k4
      have q' : E t1 s1 = e := k1.trans h1
      rw [hE t _ _ (tw (.inl false)) l1, ← q]
      simp only [Sum.elim_inl, if_true, Bool.false_eq_true, if_false]
      rw [q', mul_assoc, ee]
    · obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (((ha t).and (ha ⟨_, (w2 (.inl true)).2⟩)).and (gt _ (w2 (.inl true)).2)).exists
      have := hE t _ v (tw (.inl true)) v3
      rw [v1] at this
      rw [this]
      exact congrArg _ v2.symm
    · exact (Y2 b hb).1.trans (w1.comp fun β => Sum.inr (b, β))
    · intro β
      have l2 : w (.inl true) < w (.inr (b, β)) := (w3.1 (.inl true) (.inr (b, β))).1 (Y1 b β)
      have q := w3.2.2 (.inl true) (.inr (b, β)) (Y1 b β)
      show E t (w (.inr (b, β))) = _
      rw [hE t _ _ (tw (.inl true)) l2, ← q]
      exact congrArg _ ((Y2 b hb).2 β)
  choose cc c1 c2 c3 using cp
  obtain ⟨c, hc⟩ := ultra_const U cc
  obtain ⟨u, hu, hu'⟩ := (hc.and he).exists
  have ce : c * e = c := hu ▸ c1 u
  obtain ⟨d, cd⟩ : ∃ d, c * d = e := by
    obtain ⟨d, h⟩ := c2 u; exact ⟨d, by rw [← hu, h, hu']⟩
  let F : (B → T) → B → T := fun b β => e * (c * b β)
  have RF : ∀ b, (R b ∨ b = b0) → R (F b) := fun b hb => Re _ (hc.mono fun t ht => by have := c3 t b hb; rwa [ht] at this)
  let V := {b : B → T // ∀ β, e * b β = b β}
  have FV : ∀ b, ∀ β, e * F b β = F b β := fun b β => by simp only [F]; rw [← mul_assoc, ee]
  have inj : Function.Injective fun b : V => (⟨F b.1, FV b.1⟩ : V) := by
    refine Finite.injective_iff_surjective.2 fun b => ⟨⟨fun β => e * (d * b.1 β), fun β => by rw [← mul_assoc, ee]⟩, Subtype.ext (funext fun β => ?_)⟩
    show e * (c * (e * (d * b.1 β))) = b.1 β
    rw [← mul_assoc c e, ce, ← mul_assoc c d, cd, ← mul_assoc, ee, b.2]
  let W := {b : V // R b.1}
  have sur : Function.Surjective fun b : W => (⟨⟨F b.1.1, FV b.1.1⟩, RF _ (.inl b.2)⟩ : W) :=
    Finite.surjective_of_injective fun b b' h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨r, hr⟩ := sur ⟨⟨F b0, FV b0⟩, RF _ (.inr rfl)⟩
  have r0 : r.1 = ⟨b0, eb0⟩ := inj (congrArg Subtype.val hr)
  have R0 : R b0 := by have := r.2; rw [r0] at this; exact this
  -- choose a point above the parameters
  obtain ⟨t, ⟨⟨y', h1, h2, h3⟩, t2⟩, t3⟩ := ((Eventually.and R0 he).and (eventually_all.2 fun i : A => gt (x i) (hx i))).exists
  have h2' := adds_same.1 h2
  have ty : ∀ β, (t : M) < y β := fun β => t.2.trans_le (hy β)
  have eq : ∀ i β, E (x i) (y β) = E (x i) (y' β) := fun i β => by
    rw [hE _ t _ (t3 i) (ty β), hE _ t _ (t3 i) (h1 β).1, h3, up t g t2 hg β]
  refine ⟨y', fun β => (h1 β).2, adds_same.2 ⟨?_, ?_, ?_⟩⟩
  · rintro (i | i) (j | j)
    · exact Iff.rfl
    · exact iff_of_true ((t3 i).trans (ty j)) ((t3 i).trans (h1 j).1)
    · exact iff_of_false ((t3 j).trans (ty i)).not_gt ((t3 j).trans (h1 i).1).not_gt
    · exact h2'.1 i j
  · rintro j (i | i)
    · exact Iff.rfl
    · exact h2'.2.1 j i
  · rintro (i | i) (j | j) h
    · rfl
    · exact eq i j
    · exact absurd h ((t3 j).trans (ty i)).not_gt
    · exact h2'.2.2 i j h

end

/-! ### Finiteness is needed -/

namespace Shift

/-- Every natural number is a value again and again; the last point has the value `-1`. -/
def g : WithTop ℕ → ℤ
  | (n : ℕ) => n.unpair.1
  | ⊤ => -1

/-- The additive colouring by differences, with values in the integers. -/
def E (x y : WithTop ℕ) : Multiplicative ℤ := Multiplicative.ofAdd (g y - g x)

def C : Empty → WithTop ℕ → Prop := fun j _ => j.elim

theorem add (x y z : WithTop ℕ) : E x z = E x y * E y z := by
  simp only [E, ← ofAdd_add]; congr 1; ring

def h (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => Nat.pair (u 0) 0
  | n + 1 => Nat.pair (u (n + 1)) (h u n + 1)

theorem h_val (u : ℕ → ℕ) (n : ℕ) : (h u n).unpair.1 = u n := by cases n <;> simp [h]

theorem h_mono (u : ℕ → ℕ) : StrictMono (h u) := strictMono_nat_of_lt_succ fun n => by
  have := Nat.right_le_pair (u (n + 1)) (h u n + 1)
  simp only [h]; omega

/-- Places, with `N` for the last point. -/
def pl (N : ℕ) : WithTop ℕ → ℕ
  | (n : ℕ) => n
  | ⊤ => N

theorem pl_coe (N n : ℕ) : pl N (n : WithTop ℕ) = n := rfl
theorem pl_top (N : ℕ) : pl N ⊤ = N := rfl
theorem lt_coe (m n : ℕ) : ((m : ℕ) : WithTop ℕ) < (n : WithTop ℕ) ↔ m < n := WithTop.coe_lt_coe

theorem first : First (adds E C) ⊤ := fun A _ z => by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a (n : ℕ), z a = n → n < N := by
    have : ∀ a, ∃ k : ℕ, ∀ n : ℕ, z a = n → n < k := fun a => by
      cases hz : z a with
      | top => exact ⟨0, fun n hn => absurd hn (by simp)⟩
      | coe m => exact ⟨m + 1, fun n hn => by have := WithTop.coe_injective hn; simp at this; omega⟩
    choose k hk using this
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.sup k, fun a n hn => (hk a n hn).trans_le (Finset.le_sup (Finset.mem_univ a))⟩
  let u : ℕ → ℕ := fun n => if n < N then n.unpair.1 + 1 else 0
  let v : WithTop ℕ → ℕ := pl N
  have v1 : ∀ a b, z a < z b ↔ v (z a) < v (z b) := fun a b => by
    cases ha : z a with
    | top =>
      cases hb : z b with
      | top => simp
      | coe n =>
        have := hN b n hb
        exact iff_of_false not_top_lt (show ¬ N < n by omega)
    | coe m =>
      cases hb : z b with
      | top => exact iff_of_true (WithTop.coe_lt_top m) (hN a m ha)
      | coe n => exact lt_coe m n
  have v2 : ∀ a, g ((h u (v (z a)) : ℕ) : WithTop ℕ) = g (z a) + 1 := fun a => by
    show (((h u (v (z a))).unpair.1 : ℕ) : ℤ) = _
    rw [h_val]
    cases ha : z a with
    | top => rw [show v ⊤ = N from rfl]; simp [u, g]
    | coe m =>
      show ((u m : ℕ) : ℤ) = (m.unpair.1 : ℤ) + 1
      simp [u, hN a m ha]
  refine ⟨fun a => ((h u (v (z a)) : ℕ) : WithTop ℕ), adds_same.2 ⟨fun a b => ?_, fun j => j.elim, fun a b _ => ?_⟩, fun a => WithTop.coe_lt_top _⟩
  · exact (v1 a b).trans ((h_mono u).lt_iff_lt.symm.trans (lt_coe _ _).symm)
  · simp only [E, v2]; congr 1; ring

/-- An additive colouring by an infinite group whose first stage is not a stage with parameters. -/
theorem main : (∀ x y z, E x z = E x y * E y z) ∧ FirstStage (adds E C) ⊤ ∧ ¬ Par (adds E C) ⊤ := by
  refine ⟨add, ⟨first, fun τ hτ => ?_⟩, fun hp => ?_⟩
  · by_contra c
    obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.1 (not_le.1 c).ne
    obtain ⟨w, h1, h2⟩ := hτ (Fin (n + 1)) fun i => ((i : ℕ) : WithTop ℕ)
    have : ∀ i, ∃ m : ℕ, w i = m ∧ m < n := fun i => by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((h2 i).trans (WithTop.coe_lt_top n)).ne
      exact ⟨m, hm.symm, by have := h2 i; rw [← hm] at this; exact WithTop.coe_lt_coe.1 this⟩
    choose m m1 m2 using this
    have inj : Function.Injective fun i => (⟨m i, m2 i⟩ : Fin n) := fun i j hij => by
      have e : w i = w j := by rw [m1, m1, show m i = m j from congrArg Fin.val hij]
      have l1 := h1.1 i j
      have l2 := h1.1 j i
      rw [e] at l1 l2
      simp only [lt_irrefl, iff_false, not_lt] at l1 l2
      exact Fin.ext (le_antisymm (by exact_mod_cast l2) (by exact_mod_cast l1))
    have := Fintype.card_le_of_injective _ inj
    simp at this
  · obtain ⟨w, h1, h2, h3⟩ := hp Bool fun b => if b then ⊤ else ((0 : ℕ) : WithTop ℕ)
    have e0 : w false = ((0 : ℕ) : WithTop ℕ) := h3 false (WithTop.coe_lt_top 0)
    have e := (adds_same.1 h1).2.2 false true (WithTop.coe_lt_top 0)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (h2 true).ne
    rw [e0, ← hm] at e
    have e' : g ⊤ - g ((0 : ℕ) : WithTop ℕ) = g (m : WithTop ℕ) - g ((0 : ℕ) : WithTop ℕ) := e
    have : g (m : WithTop ℕ) = (m.unpair.1 : ℤ) := rfl
    have t : g ⊤ = -1 := rfl
    omega

end Shift

end LogicUnity.CrossRepo.RoadFoothillStage
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_additive
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Shift.main
