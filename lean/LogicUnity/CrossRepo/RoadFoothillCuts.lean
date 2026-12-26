import LogicUnity.CrossRepo.RoadFoothillAdditive
import LogicUnity.CrossRepo.RoadFoothillTest

/-!
# If the first stage is a clean cut, it is the stage with parameters

A foothill (lane E, 26 December 2026), on top of `RoadFoothillAdditive`; nothing on the systems E and I.

Some points `t` are called clean (`Cl`). At a clean point the structure falls into two parts that are glued in one way only:
the picture of points `x < t` and `y > t` together depends on `y` only through a view `V t y` with finitely many values, and
for clean `t < t'` the view from `t` arises from the view from `t'` by the action of `E t t'`, an element of a finite
semigroup. `par_of_cuts`: if copies respect all this and the first stage is clean, it is the stage with parameters.
Additive colourings are the case in which all points are clean.

Example: colours and total monotone functions with `x ≤ f x`, with the theories of quantifier rank `n ≥ 1` as pictures; `t`
is clean if `f u ≤ t` for all `u < t`. (The passage from this example to the theorem is not in Lean.)
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

open Filter

theorem par_of_cuts {M : Type*} [LinearOrder M] {L : Sys M} {S : M} (hS : FirstStage L S)
    {T : Type} [Semigroup T] [Finite T] (Cl : M → Prop) (E : M → M → T)
    (Ω : Type → Type) (fin : ∀ (B : Type) [Finite B], Finite (Ω B)) (act : ∀ B, T → Ω B → Ω B) (V : ∀ B : Type, M → (B → M) → Ω B)
    (act_mul : ∀ B a b v, act B (a * b) v = act B a (act B b v))
    (hE : ∀ x y z, Cl x → Cl y → Cl z → x < y → y < z → E x z = E x y * E y z)
    (hV : ∀ (B : Type) [Finite B] t t' (y : B → M), Cl t → Cl t' → t < t' → (∀ b, t' < y b) → V B t y = act B (E t t') (V B t' y))
    (sC : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → ∀ a, Cl (z a) → Cl (w a))
    (sE : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → ∀ a b, Cl (z a) → Cl (z b) → z a < z b → E (z a) (z b) = E (w a) (w b))
    (sV : ∀ (A B : Type) [Finite A] [Finite B] (z w : A → M), Same L z w → ∀ (a : A) (b : B → A), Cl (z a) → (∀ i, z a < z (b i)) →
      V B (z a) (z ∘ b) = V B (w a) (w ∘ b))
    (join : ∀ (A B : Type) [Finite A] [Finite B] (x : A → M) (y y' : B → M) t, Cl t → (∀ a, x a < t) → (∀ b, t < y b) → (∀ b, t < y' b) →
      V B t y = V B t y' → Same L (Sum.elim x y) (Sum.elim x y'))
    (clean : Cl S) : Par L S := by
  refine par_of_split fun A B _ _ x y hx hy => ?_
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact ⟨y, fun b => hB.elim b, .refl _⟩
  haveI := fin B
  have lim : ∀ s < S, ∃ s' < S, s < s' := fun s hs => hS.limit hs
  have cof : ∀ s < S, ∃ t < S, Cl t ∧ s < t := fun s hs => by
    obtain ⟨s', h1, h2⟩ := lim s hs
    obtain ⟨w, w1, w2, w3⟩ := hS.far h1 fun _ : Unit => S
    exact ⟨w (), w2 _, sC _ _ _ w1 () clean, h2.trans_le (w3 () le_rfl)⟩
  obtain ⟨w₀, -, hw₀⟩ := hS.1 Unit fun _ => y b₀
  let X := {t : M // t < S ∧ Cl t}
  haveI : Nonempty X := by obtain ⟨t, h1, h2, -⟩ := cof _ (hw₀ ()); exact ⟨⟨t, h1, h2⟩⟩
  let U : Ultrafilter X := Ultrafilter.of atTop
  have gt : ∀ s < S, ∀ᶠ t : X in (U : Filter _), s < t := fun s hs => by
    obtain ⟨s', h1, h2, h3⟩ := cof s hs
    exact (Ultrafilter.of_le (atTop : Filter X)) ((eventually_ge_atTop (⟨s', h1, h2⟩ : X)).mono fun t ht => h3.trans_le ht)
  choose a ha using fun x : X => ultra_const U fun t : X => E x t
  obtain ⟨e, he⟩ := ultra_const U a
  have ae : ∀ x, a x * e = a x := fun x => by
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (((ha x).and he).and (gt x x.2.1)).exists
    obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (((ha x).and (ha u)).and (gt u u.2.1)).exists
    have := hE x u v x.2.2 u.2.2 v.2.2 u3 v3
    rw [v1, v2, u1, u2] at this; exact this.symm
  have ee : e * e = e := by
    obtain ⟨u, hu⟩ := he.exists
    have := ae u; rwa [hu] at this
  have above : ∀ (t : X) β, (t : M) < y β := fun t β => t.2.1.trans_le (hy β)
  have up : ∀ u v : X, a u = e → a v = e → V B u y = V B v y := fun u v hu hv => by
    obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, t4⟩ := ((((ha u).and (ha v)).and (gt u u.2.1)).and (gt v v.2.1)).exists
    rw [hV B u t y u.2.2 t.2.2 t3 (above t), hV B v t y v.2.2 t.2.2 t4 (above t), t1, t2, hu, hv]
  obtain ⟨g, hg⟩ := he.exists
  let b0 : Ω B := V B g y
  have eb0 : act B e b0 = b0 := by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((ha g).and he).and (gt g g.2.1)).exists
    have := hV B g t y g.2.2 t.2.2 t3 (above t)
    rw [t1, hg, up t g t2 hg] at this; exact this.symm
  let Q : Ω B → X → Prop := fun b t => ∃ y' : B → M, (∀ β, (t : M) < y' β ∧ y' β < S) ∧ V B t y' = b
  let R : Ω B → Prop := fun b => ∀ᶠ t in (U : Filter _), Q b t
  have Re : ∀ b, R b → R (act B e b) := fun b hb => by
    refine he.mono fun t ht => ?_
    obtain ⟨u, ⟨u1, y', h1, h3⟩, u2⟩ := (((ha t).and hb).and (gt t t.2.1)).exists
    refine ⟨y', fun β => ⟨u2.trans (h1 β).1, (h1 β).2⟩, ?_⟩
    rw [hV B t u y' t.2.2 u.2.2 u2 fun β => (h1 β).1, u1, ht, h3]
  have cp : ∀ t : X, ∃ c, c * e = c ∧ (∃ d, c * d = a t) ∧ ∀ b, (R b ∨ b = b0) → Q (act B c b) t := fun t => by
    obtain ⟨t', t'S, tt'⟩ := lim t t.2.1
    obtain ⟨s, sS, -, hs⟩ := hS.high t'S
    obtain ⟨t1, h1, h2⟩ := (he.and (gt s sS)).exists
    have : ∀ᶠ u in (U : Filter _), ∀ b, R b → Q b u := eventually_all.2 fun b => by
      by_cases hb : R b
      · exact Eventually.mono hb fun u hu _ => hu
      · exact .of_forall fun u h => absurd h hb
    obtain ⟨s1, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((ha t1).and he).and this |>.and (gt t1 t1.2.1)).exists
    have : ∀ b, ∃ y' : B → M, (∀ β, (s1 : M) < y' β) ∧ ((R b ∨ b = b0) → V B s1 y' = b) := fun b => by
      by_cases hb : R b
      · obtain ⟨y', q1, q2⟩ := k3 b hb; exact ⟨y', fun β => (q1 β).1, fun _ => q2⟩
      · refine ⟨y, above s1, fun h => ?_⟩
        rcases h with h | rfl
        · exact absurd h hb
        · exact up s1 g k2 hg
    choose Y Y1 Y2 using this
    have ss1 : s < s1 := h2.trans k4
    obtain ⟨w, w1, w2⟩ := hs (Bool ⊕ Ω B × B) (Sum.elim (fun i => if i then (s1 : M) else t1) fun p => Y p.1 p.2) (by
      rintro ((_ | _) | p); exacts [h2.le, ss1.le, (ss1.trans (Y1 _ _)).le])
    have tw : ∀ i, (t : M) < w i := fun i => tt'.trans_le (w2 i).1
    have l1 : w (.inl false) < w (.inl true) := (w1.1 (.inl false) (.inl true)).1 k4
    have c0 : Cl (w (.inl false)) := sC _ _ _ w1 (.inl false) t1.2.2
    have c1 : Cl (w (.inl true)) := sC _ _ _ w1 (.inl true) s1.2.2
    let v0 : X := ⟨_, (w2 (.inl true)).2, c1⟩
    refine ⟨E t (w (.inl true)), ?_, ⟨a v0, ?_⟩, fun b hb => ⟨fun β => w (.inr (b, β)), fun β => ⟨tw _, (w2 _).2⟩, ?_⟩⟩
    · have q : E t1 s1 = E (w (.inl false)) (w (.inl true)) := sE _ _ _ w1 (.inl false) (.inl true) t1.2.2 s1.2.2 k4
      rw [hE t _ _ t.2.2 c0 c1 (tw (.inl false)) l1, ← q, k1.trans h1, mul_assoc, ee]
    · obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (((ha t).and (ha v0)).and (gt _ v0.2.1)).exists
      have := hE t _ v t.2.2 c1 v.2.2 (tw (.inl true)) v3
      rw [v1] at this
      rw [this]
      exact congrArg _ v2.symm
    · have l2 : ∀ β, w (.inl true) < w (.inr (b, β)) := fun β => (w1.1 (.inl true) (.inr (b, β))).1 (Y1 b β)
      have q : V B s1 (Y b) = V B (w (.inl true)) fun β => w (.inr (b, β)) :=
        sV _ B _ _ w1 (.inl true) (fun β => .inr (b, β)) s1.2.2 (Y1 b)
      rw [hV B t _ _ t.2.2 c1 (tw (.inl true)) l2, ← q, Y2 b hb]
  choose cc c1 c2 c3 using cp
  obtain ⟨c, hc⟩ := ultra_const U cc
  obtain ⟨u, hu, hu'⟩ := (hc.and he).exists
  have ce : c * e = c := hu ▸ c1 u
  obtain ⟨d, cd⟩ : ∃ d, c * d = e := by
    obtain ⟨d, h⟩ := c2 u; exact ⟨d, by rw [← hu, h, hu']⟩
  let F : Ω B → Ω B := fun b => act B e (act B c b)
  have RF : ∀ b, (R b ∨ b = b0) → R (F b) := fun b hb => Re _ (hc.mono fun t ht => by have := c3 t b hb; rwa [ht] at this)
  let W₁ := {b : Ω B // act B e b = b}
  have FV : ∀ b, act B e (F b) = F b := fun b => by simp only [F]; rw [← act_mul, ee]
  have inj : Function.Injective fun b : W₁ => (⟨F b.1, FV b.1⟩ : W₁) := by
    refine Finite.injective_iff_surjective.2 fun b => ⟨⟨act B e (act B d b.1), by rw [← act_mul, ee]⟩, Subtype.ext ?_⟩
    show act B e (act B c (act B e (act B d b.1))) = b.1
    rw [← act_mul B c e, ce, ← act_mul B c d, cd, ← act_mul, ee, b.2]
  let W := {b : W₁ // R b.1}
  have sur : Function.Surjective fun b : W => (⟨⟨F b.1.1, FV b.1.1⟩, RF _ (.inl b.2)⟩ : W) :=
    Finite.surjective_of_injective fun b b' h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨r, hr⟩ := sur ⟨⟨F b0, FV b0⟩, RF _ (.inr rfl)⟩
  have r0 : r.1 = ⟨b0, eb0⟩ := inj (congrArg Subtype.val hr)
  have R0 : R b0 := by have := r.2; rw [r0] at this; exact this
  obtain ⟨t, ⟨⟨y', h1, h2⟩, t2⟩, t3⟩ := ((Eventually.and R0 he).and (eventually_all.2 fun i : A => gt (x i) (hx i))).exists
  exact ⟨y', fun β => (h1 β).2, join A B x y y' t t.2.2 t3 (above t) (fun β => (h1 β).1) ((up t g t2 hg).trans h2.symm)⟩

end LogicUnity.CrossRepo.RoadFoothillStage
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_of_cuts
