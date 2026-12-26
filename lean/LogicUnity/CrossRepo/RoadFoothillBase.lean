import Mathlib.Order.WellFounded
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Resemblance of order 1 over a coloured order

A foothill (region L, lane E, 26 December 2026); nothing on the systems E and I, nothing on orders 2 and 3.

`M` is a well-order whose points have colours `c x` (any number of colours). `Res c R` says that `R` is the relation `≤₁`
over this base: `R α β` iff `α ≤ β` and every finite tuple below `β` has a copy below `α` that fixes its points below `α`,
where a copy keeps order, colours and `R`, in both directions. `exists_res`, `res_unique`: there is exactly one such `R`.

`Res.iff_recur`: for `α < β`, `R α β` holds iff every finite picture that occurs in `[α, β)` occurs below `α` beyond every
point. So the points below `α` enter only through a lower bound: one parameter is enough, and no colour or relation of it
has to be looked at.

`Res.first_stage`: for each `β` the least `σ ≤₁ β` is the first `σ` below which every tuple below `β` has a copy.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase

variable {M C : Type*} [LinearOrder M]

/-- Same order, same colours, same relation `R`. -/
def Sim (c : M → C) (R : M → M → Prop) {A : Type} (z w : A → M) : Prop :=
  (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ a, c (z a) = c (w a)) ∧ ∀ a b, R (z a) (z b) ↔ R (w a) (w b)

/-- `R` is the relation `≤₁` over the order with the colours `c`. -/
def Res (c : M → C) (R : M → M → Prop) : Prop := ∀ α β, R α β ↔ α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M), (∀ a, z a < β) →
  ∃ w, Sim c R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

variable {c : M → C} {R : M → M → Prop}

theorem Sim.refl {A : Type} (z : A → M) : Sim c R z z := ⟨fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
theorem Sim.trans {A : Type} {z w u : A → M} (h : Sim c R z w) (k : Sim c R w u) : Sim c R z u :=
  ⟨fun a b => (h.1 a b).trans (k.1 a b), fun a => (h.2.1 a).trans (k.2.1 a), fun a b => (h.2.2 a b).trans (k.2.2 a b)⟩
theorem Sim.comp {A B : Type} {z w : A → M} (h : Sim c R z w) (g : B → A) : Sim c R (z ∘ g) (w ∘ g) :=
  ⟨fun _ _ => h.1 _ _, fun _ => h.2.1 _, fun _ _ => h.2.2 _ _⟩

/-! ### There is exactly one such relation -/

theorem sim_congr {R R' : M → M → Prop} {A : Type} {z w : A → M} (h1 : ∀ a b, R (z a) (z b) ↔ R' (z a) (z b))
    (h2 : ∀ a b, R (w a) (w b) ↔ R' (w a) (w b)) : Sim c R z w ↔ Sim c R' z w :=
  and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => by rw [h1, h2]

theorem exists_res [WellFoundedLT M] (c : M → C) : ∃ R, Res c R := by
  classical
  let F : ∀ β : M, (∀ γ, γ < β → M → Prop) → M → Prop := fun β ih α => α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M), (∀ a, z a < β) →
    ∃ w, Sim c (fun x y => ∃ h : y < β, ih y h x) z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a
  let G : M → M → Prop := (wellFounded_lt (α := M)).fix F
  have hG : ∀ β, G β = F β fun γ _ => G γ := fun β => WellFounded.fix_eq _ _ _
  refine ⟨fun α β => G β α, fun α β => ?_⟩
  show G β α ↔ _
  rw [hG]
  refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun hz =>
    exists_congr fun w => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(sim_congr (fun a b => ?_) fun a b => ?_).1 h1, h2, h3⟩
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz b, h⟩⟩
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(h2 b).trans_le l, h⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(sim_congr (fun a b => ?_) fun a b => ?_).2 h1, h2, h3⟩
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz b, h⟩⟩
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(h2 b).trans_le l, h⟩⟩

theorem res_unique [WellFoundedLT M] {R R' : M → M → Prop} (h : Res c R) (h' : Res c R') : R = R' := by
  have : ∀ β α, R α β ↔ R' α β := fun β => by
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro α
      rw [h α β, h' α β]
      refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun hz =>
        exists_congr fun w => ?_
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(sim_congr (fun a b => ih _ (hz b) _) fun a b => ih _ ((h2 b).trans_le l) _).1 h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(sim_congr (fun a b => ih _ (hz b) _) fun a b => ih _ ((h2 b).trans_le l) _).2 h1, h2, h3⟩
  funext α β; exact propext (this β α)

/-! ### First properties -/

theorem Res.le (h : Res c R) {α β : M} (k : R α β) : α ≤ β := ((h α β).1 k).1

theorem Res.refl (h : Res c R) (α : M) : R α α := (h α α).2 ⟨le_rfl, fun _ _ z hz => ⟨z, .refl z, hz, fun _ _ => rfl⟩⟩

theorem Res.mid (h : Res c R) {α β γ : M} (k : R α β) (h1 : α ≤ γ) (h2 : γ ≤ β) : R α γ :=
  (h α γ).2 ⟨h1, fun A _ z hz => ((h α β).1 k).2 A z fun a => (hz a).trans_le h2⟩

theorem Res.trans (h : Res c R) {α β γ : M} (k : R α β) (k' : R β γ) : R α γ := by
  refine (h α γ).2 ⟨(h.le k).trans (h.le k'), fun A _ z hz => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := ((h β γ).1 k').2 A z hz
  obtain ⟨u, g1, g2, g3⟩ := ((h α β).1 k).2 A w h2
  refine ⟨u, h1.trans g1, g2, fun a ha => ?_⟩
  have e := h3 a (ha.trans_le (h.le k))
  rw [g3 a (by rw [e]; exact ha), e]

theorem bounded_below {α ξ : M} (lim : ∀ s < α, ∃ s' < α, s < s') (hξ : ξ < α) {A : Type} [Finite A] (f : A → M) (hf : ∀ a, f a < α) :
    ∃ t < α, ξ < t ∧ ∀ a, f a < t := by
  obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option A => o.elim ξ f
  obtain ⟨t, h1, h2⟩ := lim (o.elim ξ f) (by rcases o with _ | a; exacts [hξ, hf a])
  exact ⟨t, h1, (ho none).trans_lt h2, fun a => (ho (some a)).trans_lt h2⟩

/-- `≤₁` is continuous at limits. -/
theorem Res.limit (h : Res c R) {x α : M} (lim : ∀ s < α, ∃ s' < α, s < s') (hx : x < α) (k : ∀ γ < α, x ≤ γ → R x γ) : R x α := by
  refine (h x α).2 ⟨hx.le, fun A _ z hz => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := bounded_below lim hx z hz
  exact ((h x t).1 (k t h1 h2.le)).2 A z h3

/-! ### The criterion -/

/-- **Only what comes again and again counts.** Over a coloured order, `α ≤₁ β` holds for `α < β` iff `α` is not the least
point and each finite picture from `[α, β)` occurs below `α` beyond every point. -/
theorem Res.iff_recur [WellFoundedLT M] (h : Res c R) {α β : M} (l : α < β) : R α β ↔ (∃ ξ, ξ < α) ∧
    ∀ (B : Type) [Finite B] (y : B → M), (∀ b, α ≤ y b ∧ y b < β) → ∀ ξ < α, ∃ y', Sim c R y y' ∧ ∀ b, ξ < y' b ∧ y' b < α := by
  constructor
  · intro k
    have k' := ((h α β).1 k).2
    refine ⟨?_, fun B _ y hy ξ hξ => ?_⟩
    · obtain ⟨w, -, h2, -⟩ := k' Unit (fun _ => α) fun _ => l
      exact ⟨w (), h2 ()⟩
    · obtain ⟨w, h1, h2, h3⟩ := k' (Option B) (fun o => o.elim ξ y) (by rintro (_ | b); exacts [hξ.trans l, (hy b).2])
      refine ⟨fun b => w (some b), h1.comp some, fun b => ⟨?_, h2 _⟩⟩
      have := (h1.1 none (some b)).1 (hξ.trans_le (hy b).1)
      rwa [h3 none hξ] at this
  · induction β using WellFoundedLT.induction with
    | ind β ih =>
      rintro ⟨⟨ξ₀, hξ₀⟩, H⟩
      have low : ∀ γ < β, α ≤ γ → R α γ := fun γ hγ hα => by
        rcases hα.lt_or_eq with g | rfl
        · exact ih γ hγ g ⟨⟨ξ₀, hξ₀⟩, fun B _ y hy => H B y fun b => ⟨(hy b).1, (hy b).2.trans hγ⟩⟩
        · exact h.refl _
      have lim : ∀ s < α, ∃ s' < α, s < s' := fun s hs => by
        obtain ⟨y', -, k⟩ := H Unit (fun _ => α) (fun _ => ⟨le_rfl, l⟩) s hs
        exact ⟨y' (), (k ()).2, (k ()).1⟩
      refine (h α β).2 ⟨l.le, fun A _ z hz => ?_⟩
      classical
      -- a bound beyond which every parameter `x` that is not `≤₁ α` has lost its relation
      have : ∀ a, ∃ γ < α, z a < α → ¬ R (z a) α → z a ≤ γ ∧ ¬ R (z a) γ := fun a => by
        by_cases k : z a < α ∧ ¬ R (z a) α
        · by_contra n
          push Not at n
          exact k.2 (h.limit lim k.1 fun γ hγ hz' => (n γ hγ).2.2 hz')
        · exact ⟨ξ₀, hξ₀, fun h1 h2 => absurd ⟨h1, h2⟩ k⟩
      choose f f1 f2 using this
      obtain ⟨ξ, g1, g2, g3⟩ := bounded_below lim hξ₀ (Sum.elim f fun a : {a // z a < α} => z a) (by rintro (a | a); exacts [f1 a, a.2])
      obtain ⟨y, y1, y2⟩ := H {a // ¬ z a < α} (fun a => z a) (fun a => ⟨not_lt.1 a.2, hz a⟩) ξ g1
      let w : A → M := fun a => if k : z a < α then z a else y ⟨a, k⟩
      have w1 : ∀ a, z a < α → w a = z a := fun a k => dif_pos k
      have w2 : ∀ a (k : ¬ z a < α), w a = y ⟨a, k⟩ := fun a k => dif_neg k
      have xξ : ∀ a, z a < α → z a < ξ := fun a k => g3 (.inr ⟨a, k⟩)
      have cross : ∀ a b, z a < α → ¬ z b < α → (z a < z b ∧ w a < w b) ∧ (¬ R (z b) (z a) ∧ ¬ R (w b) (w a)) ∧
          (R (z a) (z b) ↔ R (w a) (w b)) := fun a b ha hb => by
        have o1 : z a < z b := ha.trans_le (not_lt.1 hb)
        have o2 : w a < w b := by rw [w1 a ha, w2 b hb]; exact (xξ a ha).trans (y2 _).1
        refine ⟨⟨o1, o2⟩, ⟨fun k => (h.le k).not_gt o1, fun k => (h.le k).not_gt o2⟩, ?_⟩
        rw [w1 a ha, w2 b hb]
        have r1 : R (z a) (z b) ↔ R (z a) α :=
          ⟨fun k => h.mid k ha.le (not_lt.1 hb), fun k => h.trans k (low _ (hz b) (not_lt.1 hb))⟩
        rw [r1]
        constructor
        · exact fun k => h.mid k ((xξ a ha).trans (y2 _).1).le (y2 _).2.le
        · intro k
          by_contra n
          obtain ⟨n1, n2⟩ := f2 a ha n
          exact n2 (h.mid k n1 ((g3 (.inl a)).trans (y2 _).1).le)
      refine ⟨w, ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩, fun a => ?_, w1⟩
      · by_cases ha : z a < α <;> by_cases hb : z b < α
        · rw [w1 a ha, w1 b hb]
        · exact iff_of_true (cross a b ha hb).1.1 (cross a b ha hb).1.2
        · exact iff_of_false (cross b a hb ha).1.1.not_gt (cross b a hb ha).1.2.not_gt
        · rw [w2 a ha, w2 b hb]; exact y1.1 ⟨a, ha⟩ ⟨b, hb⟩
      · by_cases ha : z a < α
        · rw [w1 a ha]
        · rw [w2 a ha]; exact y1.2.1 ⟨a, ha⟩
      · by_cases ha : z a < α <;> by_cases hb : z b < α
        · rw [w1 a ha, w1 b hb]
        · exact (cross a b ha hb).2.2
        · exact iff_of_false (cross b a hb ha).2.1.1 (cross b a hb ha).2.1.2
        · rw [w2 a ha, w2 b hb]; exact y1.2.2 ⟨a, ha⟩ ⟨b, hb⟩
      · by_cases ha : z a < α
        · rw [w1 a ha]; exact ha
        · rw [w2 a ha]; exact (y2 _).2

/-- The first pairs: `α ≤₁ β` for the next point `β` iff the colour of `α` occurs below `α` beyond every point. -/
theorem Res.first_pair [WellFoundedLT M] (h : Res c R) {α β : M} (l : α < β) (next : ∀ x, x < β → x ≤ α) : R α β ↔
    (∃ ξ, ξ < α) ∧ ∀ ξ < α, ∃ x, ξ < x ∧ x < α ∧ c x = c α := by
  rw [h.iff_recur l]
  refine and_congr_right fun _ => ⟨fun H ξ hξ => ?_, fun H B _ y hy ξ hξ => ?_⟩
  · obtain ⟨y', h1, h2⟩ := H Unit (fun _ => α) (fun _ => ⟨le_rfl, l⟩) ξ hξ
    exact ⟨y' (), (h2 ()).1, (h2 ()).2, (h1.2.1 ()).symm⟩
  · obtain ⟨x, h1, h2, h3⟩ := H ξ hξ
    have e : ∀ b, y b = α := fun b => le_antisymm (next _ (hy b).2) (hy b).1
    refine ⟨fun _ => x, ⟨fun a b => ?_, fun b => ?_, fun a b => ?_⟩, fun _ => ⟨h1, h2⟩⟩
    · rw [e, e]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · rw [e, h3]
    · rw [e, e]; exact iff_of_true (h.refl _) (h.refl _)

/-- Every tuple below `β` has a copy below `σ`; nothing is said about parameters. -/
def Stage (c : M → C) (R : M → M → Prop) (β σ : M) : Prop := ∀ (A : Type) [Finite A] (z : A → M), (∀ a, z a < β) →
  ∃ w, Sim c R z w ∧ ∀ a, w a < σ

/-- **The least `σ ≤₁ β` is the first stage below `β`**, over every coloured order: parameters come for free. -/
theorem Res.first_stage [WellFoundedLT M] (h : Res c R) {β σ : M} : (∀ τ, R τ β → σ ≤ τ) ∧ R σ β ↔
    Stage c R β σ ∧ ∀ τ, Stage c R β τ → σ ≤ τ := by
  have st : ∀ τ, R τ β → Stage c R β τ := fun τ hτ A _ z hz => by
    obtain ⟨w, h1, h2, -⟩ := ((h τ β).1 hτ).2 A z hz; exact ⟨w, h1, h2⟩
  have key : ∀ σ, Stage c R β σ → (∀ τ, Stage c R β τ → σ ≤ τ) → R σ β := by
    intro σ s1 s2
    have l : σ ≤ β := s2 β fun A _ z hz => ⟨z, .refl z, hz⟩
    rcases l.lt_or_eq with l | rfl
    · refine (h.iff_recur l).2 ⟨?_, fun B _ y hy ξ hξ => ?_⟩
      · obtain ⟨w, -, hw⟩ := s1 Unit (fun _ => σ) fun _ => l
        exact ⟨w (), hw ()⟩
      · -- a tuple below `β` all of whose copies go beyond `ξ`; its points may be taken below `σ`
        have n : ¬ Stage c R β ξ := fun k => (s2 ξ k).not_gt hξ
        simp only [Stage, not_forall, not_exists, not_and] at n
        obtain ⟨P, hP, p, pβ, hp⟩ := n
        obtain ⟨p', p1, p2⟩ := s1 P p pβ
        obtain ⟨w, w1, w2⟩ := s1 (P ⊕ B) (Sum.elim p' y) (by rintro (a | b); exacts [(p2 a).trans l, (hy b).2])
        obtain ⟨a, ha⟩ := hp (w ∘ Sum.inl) (p1.trans (w1.comp Sum.inl))
        refine ⟨fun b => w (.inr b), w1.comp Sum.inr, fun b => ⟨?_, w2 _⟩⟩
        exact (not_lt.1 ha).trans_lt ((w1.1 (.inl a) (.inr b)).1 ((p2 a).trans_le (hy b).1))
    · exact h.refl _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨st σ h2, fun τ hτ => ?_⟩
    -- the least stage `m` is `≤₁ β`
    obtain ⟨m, m1, m2⟩ := (wellFounded_lt (α := M)).has_min {τ | Stage c R β τ} ⟨τ, hτ⟩
    have m3 : ∀ τ, Stage c R β τ → m ≤ τ := fun τ hτ => not_lt.1 (m2 τ hτ)
    exact (h1 m (key m m1 m3)).trans (m3 τ hτ)
  · rintro ⟨s1, s2⟩
    exact ⟨fun τ hτ => s2 τ (st τ hτ), key σ s1 s2⟩

end LogicUnity.CrossRepo.RoadFoothillBase
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.exists_res
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.res_unique
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Res.iff_recur
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Res.first_pair
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Res.first_stage
