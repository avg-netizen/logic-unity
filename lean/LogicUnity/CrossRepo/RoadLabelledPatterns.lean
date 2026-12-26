import LogicUnity.CrossRepo.RnOrderNPatternWQO
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Labelled patterns of order 2 under coverings

A covering keeps the order, both relations and the labels (up to ≤ in the order of the labels); the image may have more relations.
Main results, for labels from any well-quasi-order:

* `rank_wqo`: patterns of rank ≤ ρ are well-quasi-ordered, for each ρ. The depth of ≤₂ is not bounded; what is bounded is the height
  of complete binary trees in the forest of ≤₂.
* `code_chain_wqo`: patterns that are one chain for ≤₁, with no bound at all.
* `code_depth_wqo`: bounded depth of ≤₂ is a special case.
* `bad_unbounded`: a bad sequence has unbounded rank, and no later member has a ≤₂-chain above the list of labels of an earlier one.

Open here: labelled patterns with no bound on the rank.
-/

namespace LogicUnity.CrossRepo.RoadLabelledPatterns

/-! ### 1. Patterns -/

/-- A finite set X of numbers with two strict relations on ℕ: r1 respects the order, r2 respects r1. The labels are in L. -/
structure Pat (L : Type) where
  X : Finset ℕ
  r1 : ℕ → ℕ → Prop
  r2 : ℕ → ℕ → Prop
  lab : ℕ → L
  lt : ∀ {x y}, r1 x y → x < y
  t1 : ∀ {x y z}, r1 x y → r1 y z → r1 x z
  c1 : ∀ {x y z}, x < y → y < z → r1 x z → r1 x y
  s : ∀ {x y}, r2 x y → r1 x y
  t2 : ∀ {x y z}, r2 x y → r2 y z → r2 x z
  c2 : ∀ {x y z}, r1 x y → r1 y z → r2 x z → r2 x y

variable {L : Type}

/-- The map f preserves the order, both relations and the labels (up to ≤) on X. -/
def IsCov [LE L] (P Q : Pat L) (f : ℕ → ℕ) : Prop :=
  ∀ x ∈ P.X, f x ∈ Q.X ∧ P.lab x ≤ Q.lab (f x) ∧ ∀ y ∈ P.X, (x < y → f x < f y) ∧ (P.r1 x y → Q.r1 (f x) (f y)) ∧ (P.r2 x y → Q.r2 (f x) (f y))

/-- Covering. The image may have more relations. -/
def Cov [LE L] (P Q : Pat L) : Prop := ∃ f, IsCov P Q f

instance [Preorder L] : IsPreorder (Pat L) Cov where
  refl P := ⟨id, fun x hx => ⟨hx, le_rfl, fun _ _ => ⟨id, id, id⟩⟩⟩
  trans := by
    rintro P Q R ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨g ∘ f, fun x hx => ?_⟩
    obtain ⟨a, b, c⟩ := hf x hx
    obtain ⟨a', b', c'⟩ := hg _ a
    refine ⟨a', b.trans b', fun y hy => ?_⟩
    have d := c y hy
    have d' := c' _ (hf y hy).1
    exact ⟨d'.1 ∘ d.1, d'.2.1 ∘ d.2.1, d'.2.2 ∘ d.2.2⟩

/-- The same pattern on another set. -/
def Pat.on (P : Pat L) (Y : Finset ℕ) : Pat L := { P with X := Y }

theorem cov_on [Preorder L] (P : Pat L) {Y : Finset ℕ} (h : Y ⊆ P.X) : Cov (P.on Y) P :=
  ⟨id, fun _ hx => ⟨h hx, le_rfl, fun _ _ => ⟨id, id, id⟩⟩⟩

/-- Other labels. -/
def Pat.re {L' : Type} (P : Pat L) (g : ℕ → L') : Pat L' := { P with lab := g }

/-- **The rank.** Each point has a number s ≤ ρ. Upwards along r2 it does not grow, and the points above x with the number of x form a chain for r2.
Points with number 0 are maximal for r1 and have nothing below them for r2. -/
def Rk (ρ : ℕ) (P : Pat L) : Prop := ∃ s : ℕ → ℕ, ∀ x ∈ P.X, s x ≤ ρ ∧ (s x = 0 → ∀ y ∈ P.X, ¬P.r1 x y ∧ ¬P.r2 y x) ∧
  ∀ y ∈ P.X, P.r2 x y → s y ≤ s x ∧ ∀ z ∈ P.X, P.r2 x z → s y = s x → s z = s x → y < z → P.r2 y z

theorem Rk.on {ρ : ℕ} {P : Pat L} (h : Rk ρ P) {Y : Finset ℕ} (hY : Y ⊆ P.X) : Rk ρ (P.on Y) := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun x hx => ⟨(h x (hY hx)).1, fun e y hy => (h x (hY hx)).2.1 e y (hY hy), fun y hy r => ?_⟩⟩
  have := (h x (hY hx)).2.2 y (hY hy) r
  exact ⟨this.1, fun z hz => this.2 z (hY hz)⟩

theorem Rk.re {ρ : ℕ} {P : Pat L} {L' : Type} (h : Rk ρ P) (g : ℕ → L') : Rk ρ (P.re g) := h

/-- The patterns of rank ≤ ρ with labels in W. -/
def Cl (ρ : ℕ) (W : Set L) : Set (Pat L) := {P | Rk ρ P ∧ ∀ x ∈ P.X, P.lab x ∈ W}

/-- What is proved for each ρ. -/
def H (ρ : ℕ) : Prop := ∀ (L : Type) [Preorder L] (W : Set L), W.PartiallyWellOrderedOn (· ≤ ·) → (Cl ρ W).PartiallyWellOrderedOn Cov

/-! ### 2. Minimal bad sequences -/

theorem min_bad {α : Type} (R : α → α → Prop) [IsPreorder α R] (μ : α → ℕ) (S : Set α) (h : ¬S.PartiallyWellOrderedOn R) :
    ∃ f : ℕ → α, (∀ n, f n ∈ S) ∧ (∀ m n, m < n → ¬R (f m) (f n)) ∧
      {y | y ∈ S ∧ ∃ n, R y (f n) ∧ μ y < μ (f n)}.PartiallyWellOrderedOn R := by
  classical
  rw [Set.partiallyWellOrderedOn_iff_exists_lt] at h
  push Not at h
  obtain ⟨f0, h1, h2⟩ := h
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := Set.PartiallyWellOrderedOn.exists_min_bad_of_exists_bad R μ S ⟨f0, h1, h2⟩
  refine ⟨f, f1, f2, Set.partiallyWellOrderedOn_iff_exists_lt.2 fun g hg => ?_⟩
  by_contra bad
  push Not at bad
  choose N hN using fun k => (hg k).2
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, N k ≤ N l := by
    have e : ∃ n, ∃ k, N k = n := ⟨_, 0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.find_spec e
    exact ⟨k, fun l => hk ▸ Nat.find_min' e ⟨l, rfl⟩⟩
  refine f3 (N k) (fun m => if m < N k then f m else g (k + (m - N k))) (fun m hm => by simp [hm]) (by simpa using (hN k).2) ⟨fun m => ?_, fun m n hmn => ?_⟩
  · by_cases c : m < N k
    · simpa [c] using f1 m
    · simpa [c] using (hg _).1
  · by_cases c : n < N k
    · have c' : m < N k := hmn.trans c
      simpa [c, c'] using f2 m n hmn
    · by_cases c' : m < N k
      · simp only [c, c', if_true, if_false]
        exact fun r => f2 m _ (c'.trans_le (hk _)) (_root_.trans r (hN _).1)
      · simp only [c, c', if_false]
        exact bad _ _ (by omega)

/-- One step for two well-quasi-ordered data. -/
theorem two {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} [IsPreorder α R] {S : Set α} {S' : Set β} (h : S.PartiallyWellOrderedOn R)
    (h' : S'.PartiallyWellOrderedOn R') (f : ℕ → α) (g : ℕ → β) (hf : ∀ n, f n ∈ S) (hg : ∀ n, g n ∈ S') :
    ∃ m n, m < n ∧ R (f m) (f n) ∧ R' (g m) (g n) := by
  obtain ⟨e, he⟩ := h.exists_monotone_subseq hf
  obtain ⟨m, n, hmn, r⟩ := h'.exists_lt (f := g ∘ e) fun n => hg _
  exact ⟨e m, e n, e.lt_iff_lt.2 hmn, he m n hmn.le, r⟩

/-! ### 3. A chain for r2 and what hangs between its points -/

/-- A pattern with a least point for r1 and a chain r 0, …, r k for r2, beginning with it and closed downwards for r2. -/
structure Fr (L : Type) where
  P : Pat L
  k : ℕ
  r : ℕ → ℕ
  mem : ∀ i ≤ k, r i ∈ P.X
  ch : ∀ i j, i < j → j ≤ k → P.r2 (r i) (r j)
  root : ∀ x ∈ P.X, x = r 0 ∨ P.r1 (r 0) x
  sat : ∀ z ∈ P.X, ∀ i ≤ k, P.r2 z (r i) → ∃ j < i, z = r j

namespace Fr

open Classical in
/-- The points above r i that are not in the chain and not above r (i+1). -/
noncomputable def Bl (F : Fr L) (i : ℕ) : Finset ℕ := F.P.X.filter fun w => (∀ j ≤ F.k, w ≠ F.r j) ∧ F.P.r1 (F.r i) w ∧ (i < F.k → ¬F.P.r1 (F.r (i + 1)) w)

theorem mem_Bl {F : Fr L} {i w : ℕ} : w ∈ F.Bl i ↔ w ∈ F.P.X ∧ (∀ j ≤ F.k, w ≠ F.r j) ∧ F.P.r1 (F.r i) w ∧ (i < F.k → ¬F.P.r1 (F.r (i + 1)) w) := by
  classical
  simp [Bl]

/-- F.r i is F.r j or below it for r1. -/
theorem up {F : Fr L} {i j x : ℕ} (h : i ≤ j) (hj : j ≤ F.k) (hx : F.P.r1 (F.r j) x) : F.P.r1 (F.r i) x := by
  rcases h.eq_or_lt with rfl | h
  · exact hx
  · exact F.P.t1 (F.P.s (F.ch _ _ h hj)) hx

variable [Preorder L]

/-- A map of block i into block i' that agrees with the map θ of the chains. -/
def BM (F G : Fr L) (i i' : ℕ) (θ : ℕ → ℕ) : Prop := ∃ f : ℕ → ℕ, ∀ w ∈ F.Bl i, f w ∈ G.Bl i' ∧ F.P.lab w ≤ G.P.lab (f w) ∧
  (∀ j ≤ i, F.P.r2 (F.r j) w → G.P.r2 (G.r (θ j)) (f w)) ∧
  (i < F.k ∧ F.P.r1 w (F.r (i + 1)) → i' < G.k ∧ G.P.r1 (f w) (G.r (i' + 1))) ∧
  (i < F.k ∧ w < F.r (i + 1) → i' < G.k ∧ f w < G.r (i' + 1)) ∧
  (i < F.k ∧ F.r (i + 1) < w → i' < G.k ∧ G.r (i' + 1) < f w) ∧
  ∀ v ∈ F.Bl i, (w < v → f w < f v) ∧ (F.P.r1 w v → G.P.r1 (f w) (f v)) ∧ (F.P.r2 w v → G.P.r2 (f w) (f v))

theorem BM.anti {F G : Fr L} {i i' : ℕ} {θ φ : ℕ → ℕ} (h : BM F G i i' θ) (le : ∀ j ≤ i, φ j ≤ θ j) (b : ∀ j ≤ i, θ j ≤ G.k) : BM F G i i' φ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hf w hw
  refine ⟨a1, a2, fun j hj r => ?_, a4⟩
  rcases (le j hj).eq_or_lt with e | e
  · rw [e]; exact a3 j hj r
  · exact G.P.t2 (G.ch _ _ e (b j hj)) (a3 j hj r)

/-- A map of the chain up to n with the blocks between. -/
def Good (F G : Fr L) (n : ℕ) (θ : ℕ → ℕ) : Prop := (∀ i ≤ n, θ i ≤ G.k) ∧ (∀ i < n, θ i < θ (i + 1)) ∧ (∀ i ≤ n, F.P.lab (F.r i) ≤ G.P.lab (G.r (θ i))) ∧
  ∀ i < n, ∃ i', θ (i + 1) = i' + 1 ∧ BM F G i i' θ

theorem Good.lt {F G : Fr L} {n : ℕ} {θ : ℕ → ℕ} (h : Good F G n θ) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : θ i < θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.2.1 i (by omega)
  | succ j hj' ih => exact (ih (by omega)).trans (h.2.1 j (by omega))

theorem Good.le {F G : Fr L} {n : ℕ} {θ : ℕ → ℕ} (h : Good F G n θ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : θ i ≤ θ j := by
  rcases hij.eq_or_lt with rfl | c
  · exact le_rfl
  · exact (h.lt c hj).le

/-- **Two such maps have a pointwise minimum.** -/
theorem Good.min {F G : Fr L} {n q : ℕ} {θ ψ : ℕ → ℕ} (h : Good F G n θ) (h' : Good F G q ψ) :
    Good F G n fun i => if i ≤ q then min (θ i) (ψ i) else θ i := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have le : ∀ j, (if j ≤ q then Min.min (θ j) (ψ j) else θ j) ≤ θ j := fun j => by split_ifs <;> simp
  refine ⟨fun i hi => (le i).trans (a1 i hi), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := a2 i hi
    by_cases c : i + 1 ≤ q
    · have := b2 i (by omega)
      simp only [c, show i ≤ q by omega, if_true]; omega
    · simp only [c, if_false]; exact (le i).trans_lt this
  · by_cases c : i ≤ q
    · simp only [c, if_true]
      rcases min_choice (θ i) (ψ i) with e | e <;> rw [e]
      · exact a3 i hi
      · exact b3 i c
    · simp only [c, if_false]; exact a3 i hi
  · by_cases c : i + 1 ≤ q ∧ ψ (i + 1) ≤ θ (i + 1)
    · obtain ⟨i', e, f⟩ := b4 i (by omega)
      refine ⟨i', by simp only [c.1, if_true]; rw [min_eq_right c.2, e], f.anti (fun j hj => ?_) fun j hj => b1 j (by omega)⟩
      simp [show j ≤ q by omega]
    · obtain ⟨i', e, f⟩ := a4 i hi
      refine ⟨i', ?_, f.anti (fun j _ => le j) fun j hj => a1 j (by omega)⟩
      by_cases d : i + 1 ≤ q
      · simp only [d, if_true]; rw [min_eq_left (by omega), e]
      · simp only [d, if_false, e]

/-- **There is a least one**, and it is least also on each beginning. -/
theorem Good.least {F G : Fr L} {n : ℕ} {θ : ℕ → ℕ} (h : Good F G n θ) :
    ∃ φ, Good F G n φ ∧ φ n ≤ θ n ∧ ∀ q ≤ n, ∀ ψ, Good F G q ψ → φ q ≤ ψ q := by
  classical
  have e : ∃ m, ∃ φ, Good F G n φ ∧ ∑ i ∈ Finset.range (n + 1), φ i = m := ⟨_, θ, h, rfl⟩
  obtain ⟨φ, h1, h2⟩ := Nat.find_spec e
  have key : ∀ q ≤ n, ∀ ψ, Good F G q ψ → φ q ≤ ψ q := by
    intro q hq ψ g
    by_contra c
    push Not at c
    have g' := h1.min g
    refine Nat.find_min e (m := ∑ i ∈ Finset.range (n + 1), if i ≤ q then Min.min (φ i) (ψ i) else φ i) ?_ ⟨_, g', rfl⟩
    rw [← h2]
    refine Finset.sum_lt_sum (fun i _ => by split_ifs <;> simp) ⟨q, by simp; omega, ?_⟩
    simp only [le_rfl, if_true]; exact (min_le_right _ _).trans_lt c
  exact ⟨φ, h1, key n le_rfl θ h, key⟩

theorem BM.id (F : Fr L) (i : ℕ) : BM F F i i _root_.id := ⟨_root_.id, fun _ hw => ⟨hw, le_rfl, fun _ _ => _root_.id, _root_.id, _root_.id, _root_.id, fun _ _ => ⟨_root_.id, _root_.id, _root_.id⟩⟩⟩

theorem Good.id (F : Fr L) {n : ℕ} (hn : n ≤ F.k) : Good F F n _root_.id :=
  ⟨fun _ hi => hi.trans hn, fun i _ => i.lt_succ_self, fun _ _ => le_rfl, fun i _ => ⟨i, rfl, BM.id F i⟩⟩

theorem BM.comp {F G K : Fr L} {i i' i'' : ℕ} {θ ψ : ℕ → ℕ} (h : BM F G i i' θ) (h' : BM G K i' i'' ψ) (le : ∀ j ≤ i, θ j ≤ i') : BM F K i i'' (ψ ∘ θ) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨g ∘ f, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hf w hw
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hg _ a1
  refine ⟨b1, a2.trans b2, fun j hj r => b3 _ (le j hj) (a3 j hj r), b4 ∘ a4, b5 ∘ a5, b6 ∘ a6, fun v hv => ?_⟩
  obtain ⟨c1, c2, c3⟩ := a7 v hv
  obtain ⟨d1, d2, d3⟩ := b7 _ (hf v hv).1
  exact ⟨d1 ∘ c1, d2 ∘ c2, d3 ∘ c3⟩

end Fr

/-- A chain with a point n on it. -/
def Ctx (L : Type) : Type := Fr L × ℕ

/-- The chain F with the point n. -/
def Ctx.mk (F : Fr L) (n : ℕ) : Ctx L := (F, n)

open Fr

instance [Preorder L] : Preorder (Ctx L) where
  le a b := a.2 ≤ a.1.k → b.2 ≤ b.1.k ∧ ∃ θ, Good a.1 b.1 a.2 θ ∧ θ a.2 ≤ b.2
  le_refl a := fun h => ⟨h, _, Good.id a.1 h, le_rfl⟩
  le_trans := by
    rintro ⟨F, n⟩ ⟨G, m⟩ ⟨K, l⟩ h h' hn
    obtain ⟨hm, θ, g, b⟩ := h hn
    obtain ⟨hl, ψ, g', b'⟩ := h' hm
    simp only at *
    refine ⟨hl, ψ ∘ θ, ⟨fun i hi => g'.1 _ ((g.le hi le_rfl).trans b), fun i hi => g'.lt (g.2.1 i hi) ((g.le hi le_rfl).trans b),
      fun i hi => (g.2.2.1 i hi).trans (g'.2.2.1 _ ((g.le hi le_rfl).trans b)), fun i hi => ?_⟩, (g'.le b le_rfl).trans b'⟩
    obtain ⟨i', e, f⟩ := g.2.2.2 i hi
    have hi' : i' < m := by have := (g.le (show i + 1 ≤ n from hi) le_rfl).trans b; omega
    obtain ⟨i'', e', f'⟩ := g'.2.2.2 i' hi'
    refine ⟨i'', by simp only [Function.comp, e, e'], f.comp f' fun j hj => ?_⟩
    have := g.lt (show j < i + 1 by omega) hi
    omega

namespace Fr
variable [Preorder L]

open Classical in
/-- The point of the chain nearest below w for r2, with all that comes before it. -/
noncomputable def tp (F : Fr L) (i w : ℕ) : WithBot (Ctx L) :=
  if ∃ j ≤ i, F.P.r2 (F.r j) w then (Ctx.mk F (Nat.findGreatest (fun j => F.P.r2 (F.r j) w) i) : WithBot (Ctx L)) else ⊥

/-- Block i as a pattern; the relations to the chain are in the labels. -/
noncomputable def blk (F : Fr L) (i : ℕ) : Pat (L × WithBot (Ctx L) × Prop × Prop × Prop) :=
  (F.P.on (F.Bl i)).re fun w => (F.P.lab w, F.tp i w, i < F.k ∧ F.P.r1 w (F.r (i + 1)), i < F.k ∧ w < F.r (i + 1), i < F.k ∧ F.r (i + 1) < w)

theorem bm_of_cov {F G : Fr L} {i i' : ℕ} (hi : i ≤ F.k) (hi' : i' ≤ G.k) (h : Cov (F.blk i) (G.blk i')) {θ : ℕ → ℕ}
    (hθ : ∀ q ≤ i, ∀ ψ, Good F G q ψ → θ q ≤ ψ q) (mono : ∀ j q, j ≤ q → q ≤ i → θ j ≤ θ q) : BM F G i i' θ := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun w hw => ?_⟩
  obtain ⟨a, b, c⟩ := hf w hw
  obtain ⟨b1, b2, b3, b4, b5⟩ : F.P.lab w ≤ G.P.lab (f w) ∧ F.tp i w ≤ G.tp i' (f w) ∧ _ ∧ _ ∧ _ := ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2⟩
  refine ⟨a, b1, fun j hj r => ?_, b3, b4, b5, c⟩
  have e : ∃ j ≤ i, F.P.r2 (F.r j) w := ⟨j, hj, r⟩
  rw [tp, if_pos e] at b2
  by_cases e' : ∃ j ≤ i', G.P.r2 (G.r j) (f w)
  · rw [tp, if_pos e', WithBot.coe_le_coe] at b2
    set q := Nat.findGreatest (fun j => F.P.r2 (F.r j) w) i with hq
    set q' := Nat.findGreatest (fun j => G.P.r2 (G.r j) (f w)) i' with hq'
    have qi : q ≤ i := Nat.findGreatest_le _
    have qi' : q' ≤ i' := Nat.findGreatest_le _
    obtain ⟨_, ψ, g, le⟩ := b2 (qi.trans hi)
    have jq : j ≤ q := Nat.le_findGreatest (P := fun j => F.P.r2 (F.r j) w) hj r
    have l : θ j ≤ q' := ((mono j q jq qi).trans (hθ q qi ψ g)).trans le
    obtain ⟨j', hj', r'⟩ := e'
    have rq : G.P.r2 (G.r q') (f w) := Nat.findGreatest_spec (P := fun j => G.P.r2 (G.r j) (f w)) hj' r'
    rcases l.eq_or_lt with e | l
    · rw [e]; exact rq
    · exact G.P.t2 (G.ch _ _ l (qi'.trans hi')) rq
  · rw [tp, if_neg e'] at b2
    simp at b2

/-- **The chains and the blocks give the whole pattern.** -/
theorem assemble {F G : Fr L} {θ : ℕ → ℕ} (g : Good F G F.k θ) (e : BM F G F.k G.k θ) : Cov F.P G.P := by
  classical
  -- one target block for each block
  have all : ∀ i, ∃ (i' : ℕ) (f : ℕ → ℕ), i ≤ F.k → i' ≤ G.k ∧ θ i ≤ i' ∧ (i < F.k → θ (i + 1) = i' + 1) ∧ ∀ w ∈ F.Bl i, f w ∈ G.Bl i' ∧ F.P.lab w ≤ G.P.lab (f w) ∧
      (∀ j ≤ i, F.P.r2 (F.r j) w → G.P.r2 (G.r (θ j)) (f w)) ∧
      (i < F.k ∧ F.P.r1 w (F.r (i + 1)) → i' < G.k ∧ G.P.r1 (f w) (G.r (i' + 1))) ∧
      (i < F.k ∧ w < F.r (i + 1) → i' < G.k ∧ f w < G.r (i' + 1)) ∧
      (i < F.k ∧ F.r (i + 1) < w → i' < G.k ∧ G.r (i' + 1) < f w) ∧
      ∀ v ∈ F.Bl i, (w < v → f w < f v) ∧ (F.P.r1 w v → G.P.r1 (f w) (f v)) ∧ (F.P.r2 w v → G.P.r2 (f w) (f v)) := by
    intro i
    by_cases c : i < F.k
    · obtain ⟨i', e', f, hf⟩ := g.2.2.2 i c
      have := g.1 (i + 1) c
      have := g.2.1 i c
      exact ⟨i', f, fun _ => ⟨by omega, by omega, fun _ => e', hf⟩⟩
    · by_cases c' : i = F.k
      · subst c'
        obtain ⟨f, hf⟩ := e
        exact ⟨G.k, f, fun _ => ⟨le_rfl, g.1 _ le_rfl, fun h => absurd h c, hf⟩⟩
      · exact ⟨0, id, fun h => absurd (h.lt_of_ne c') c⟩
  choose b f hb using all
  have ex : ∀ w, ∃ v, w ∈ F.P.X → (∃ i ≤ F.k, w = F.r i ∧ v = G.r (θ i)) ∨ ∃ i ≤ F.k, w ∈ F.Bl i ∧ v = f i w := by
    intro w
    by_cases hw : w ∈ F.P.X
    · by_cases c : ∃ i ≤ F.k, w = F.r i
      · obtain ⟨i, hi, e⟩ := c; exact ⟨_, fun _ => .inl ⟨i, hi, e, rfl⟩⟩
      · push Not at c
        have r0 : F.P.r1 (F.r 0) w := (F.root w hw).resolve_left (c 0 (Nat.zero_le _))
        have sp := Nat.findGreatest_spec (P := fun j => F.P.r1 (F.r j) w) (Nat.zero_le F.k) r0
        set i := Nat.findGreatest (fun j => F.P.r1 (F.r j) w) F.k with hi
        refine ⟨_, fun _ => .inr ⟨i, Nat.findGreatest_le _, mem_Bl.2 ⟨hw, c, sp, fun l r => ?_⟩, rfl⟩⟩
        have := Nat.le_findGreatest (P := fun j => F.P.r1 (F.r j) w) l r
        omega
    · exact ⟨0, fun h => absurd h hw⟩
  choose h hh using ex
  -- a point to the right of r (i+1) lies to the right of all above it
  have right : ∀ {K : Fr L} {i v u : ℕ}, i < K.k → v ∈ K.Bl i → K.r (i + 1) < v → (u = K.r (i + 1) ∨ K.P.r1 (K.r (i + 1)) u) → u < v := by
    intro K i v u hi hv l hu
    have n := (mem_Bl.1 hv).2.2.2 hi
    rcases hu with rfl | hu
    · exact l
    · rcases lt_trichotomy u v with c | rfl | c
      · exact c
      · exact absurd hu n
      · exact absurd (K.P.c1 l c hu) n
  have cc : ∀ {K : Fr L} {i j : ℕ}, i ≤ j → j ≤ K.k → K.r j = K.r i ∨ K.P.r1 (K.r i) (K.r j) := fun {K i j} h hj => by
    rcases h.eq_or_lt with rfl | c
    · exact .inl rfl
    · exact .inr (K.P.s (K.ch _ _ c hj))
  have blt : ∀ {i j}, i < j → j ≤ F.k → b i < b j ∧ θ (i + 1) = b i + 1 ∧ b i + 1 ≤ θ j := fun {i j} l hj => by
    have a := (hb i (by omega)).2.2.1 (by omega)
    have c := g.le (show i + 1 ≤ j from l) hj
    have d := (hb j hj).2.1
    exact ⟨by omega, a, by omega⟩
  refine ⟨h, fun x hx => ?_⟩
  have im : h x ∈ G.P.X ∧ F.P.lab x ≤ G.P.lab (h x) := by
    rcases hh x hx with ⟨i, hi, rfl, e⟩ | ⟨i, hi, hw, e⟩
    · rw [e]; exact ⟨G.mem _ (g.1 i hi), g.2.2.1 i hi⟩
    · rw [e]; have := (hb i hi).2.2.2 x hw; exact ⟨(mem_Bl.1 this.1).1, this.2.1⟩
  refine ⟨im.1, im.2, fun y hy => ?_⟩
  suffices T : x < y → h x < h y ∧ (F.P.r1 x y → G.P.r1 (h x) (h y)) ∧ (F.P.r2 x y → G.P.r2 (h x) (h y)) from
    ⟨fun l => (T l).1, fun r => (T (F.P.lt r)).2.1 r, fun r => (T (F.P.lt (F.P.s r))).2.2 r⟩
  intro xy
  rcases hh x hx with ⟨i, hi, rfl, ex⟩ | ⟨i, hi, hw, ex⟩ <;> rcases hh y hy with ⟨j, hj, rfl, ey⟩ | ⟨j, hj, hv, ey⟩ <;> rw [ex, ey]
  · -- chain, chain
    have ij : i < j := by
      by_contra c
      rcases cc (K := F) (not_lt.1 c) hi with e | e
      · omega
      · have := F.P.lt e; omega
    have r := G.ch _ _ (g.lt ij hj) (g.1 j hj)
    exact ⟨G.P.lt (G.P.s r), fun _ => G.P.s r, fun _ => r⟩
  · -- chain, block
    obtain ⟨bk, tb, tb', H⟩ := hb j hj
    obtain ⟨a1, _, a3, _, _, a6, _⟩ := H y hv
    by_cases ij : i ≤ j
    · have r : G.P.r1 (G.r (θ i)) (f j y) := up ((g.le ij hj).trans tb) bk (mem_Bl.1 a1).2.2.1
      exact ⟨G.P.lt r, fun _ => r, a3 i ij⟩
    · have jk : j < F.k := by omega
      have no : ¬F.P.r1 (F.r i) y := fun r => (mem_Bl.1 hv).2.2.2 jk (up (by omega) hi r)
      refine ⟨?_, fun r => absurd r no, fun r => absurd (F.P.s r) no⟩
      have l : F.r (j + 1) < y := by
        rcases cc (K := F) (show j + 1 ≤ i by omega) hi with e | e
        · omega
        · have := F.P.lt e; omega
      obtain ⟨k', l'⟩ := a6 ⟨jk, l⟩
      have t := (blt (show j < i by omega) hi).2.2
      exact right k' a1 l' (cc t (g.1 i hi))
  · -- block, chain
    obtain ⟨bk, tb, tb', H⟩ := hb i hi
    obtain ⟨a1, _, _, a4, a5, _, _⟩ := H x hw
    have ij : i < j := by
      by_contra c
      have := F.P.lt (up (not_lt.1 c) hi (mem_Bl.1 hw).2.2.1); omega
    have ik : i < F.k := by omega
    have l : x < F.r (i + 1) := by
      rcases lt_trichotomy x (F.r (i + 1)) with c | c | c
      · exact c
      · exact absurd c ((mem_Bl.1 hw).2.1 _ ik)
      · have := right ik hw c (cc (show i + 1 ≤ j from ij) hj); omega
    have t := (blt ij hj).2.2
    have tk := g.1 j hj
    refine ⟨?_, fun r => ?_, fun r => ?_⟩
    · have := (a5 ⟨ik, l⟩).2
      rcases cc t tk with e | e
      · omega
      · have := G.P.lt e; omega
    · have r' : F.P.r1 x (F.r (i + 1)) := by
        rcases cc (K := F) (show i + 1 ≤ j from ij) hj with e | e
        · rw [← e]; exact r
        · exact F.P.c1 l (F.P.lt e) r
      have := (a4 ⟨ik, r'⟩).2
      rcases cc t tk with e | e
      · rw [e]; exact this
      · exact G.P.t1 this e
    · obtain ⟨q, hq, e⟩ := F.sat x hx j hj r
      exact absurd e ((mem_Bl.1 hw).2.1 q (by omega))
  · -- block, block
    rcases lt_trichotomy i j with ij | rfl | ij
    · obtain ⟨_, _, _, H⟩ := hb i hi
      obtain ⟨a1, _, _, a4, a5, _, _⟩ := H x hw
      obtain ⟨bk, _, _, H'⟩ := hb j hj
      have c1 := (H' y hv).1
      have ik : i < F.k := by omega
      have ry : F.P.r1 (F.r (i + 1)) y := up ij hj (mem_Bl.1 hv).2.2.1
      have ry' : G.P.r1 (G.r (b i + 1)) (f j y) := up (blt ij hj).1 bk (mem_Bl.1 c1).2.2.1
      have l : x < F.r (i + 1) := by
        rcases lt_trichotomy x (F.r (i + 1)) with c | c | c
        · exact c
        · exact absurd c ((mem_Bl.1 hw).2.1 _ ik)
        · have := right ik hw c (.inr ry); omega
      refine ⟨(a5 ⟨ik, l⟩).2.trans (G.P.lt ry'), fun r => G.P.t1 (a4 ⟨ik, F.P.c1 l (F.P.lt ry) r⟩).2 ry', fun r => ?_⟩
      have r1 := F.P.c1 l (F.P.lt ry) (F.P.s r)
      obtain ⟨q, hq, e⟩ := F.sat x hx (i + 1) ik (F.P.c2 r1 ry r)
      exact absurd e ((mem_Bl.1 hw).2.1 q (by omega))
    · have := ((hb i hi).2.2.2 x hw).2.2.2.2.2.2 y hv
      exact ⟨this.1 xy, this.2⟩
    · obtain ⟨_, _, _, H⟩ := hb j hj
      obtain ⟨a1, _, _, _, _, a6, _⟩ := H y hv
      obtain ⟨bk, _, _, H'⟩ := hb i hi
      have c1 := (H' x hw).1
      have jk : j < F.k := by omega
      have rx : F.P.r1 (F.r (j + 1)) x := up ij hi (mem_Bl.1 hw).2.2.1
      have rx' : G.P.r1 (G.r (b j + 1)) (f i x) := up (blt ij hi).1 bk (mem_Bl.1 c1).2.2.1
      have no : ¬F.P.r1 x y := fun r => (mem_Bl.1 hv).2.2.2 jk (F.P.t1 rx r)
      obtain ⟨k', l'⟩ := a6 ⟨jk, (F.P.lt rx).trans xy⟩
      exact ⟨right k' a1 l' (.inr rx'), fun r => absurd r no, fun r => absurd (F.P.s r) no⟩

/-- The labels of the points in the blocks. -/
abbrev BL (L : Type) : Type := L × WithBot (Ctx L) × Prop × Prop × Prop

/-- What is asked of a frame: the blocks are in the class 𝒞, and the labels are in W. -/
def Ok (𝒞 : Pat (BL L) → Prop) (W : Set L) (F : Fr L) : Prop := (∀ i ≤ F.k, 𝒞 (F.blk i)) ∧ ∀ x ∈ F.P.X, F.P.lab x ∈ W

/-- The labels of the blocks. -/
def LW (W : Set L) (S : Set (Ctx L)) : Set (BL L) := W ×ˢ (insert ⊥ ((↑) '' S)) ×ˢ Set.univ

theorem bot_pwo {S : Set (Ctx L)} (h : S.PartiallyWellOrderedOn (· ≤ ·)) : (insert ⊥ ((↑) '' S) : Set (WithBot (Ctx L))).PartiallyWellOrderedOn (· ≤ ·) :=
  (h.image_of_monotone_on fun _ _ _ _ r => WithBot.coe_le_coe.2 r).insert _

theorem lw_pwo {W : Set L} {S : Set (Ctx L)} (hW : W.PartiallyWellOrderedOn (· ≤ ·)) (h : S.PartiallyWellOrderedOn (· ≤ ·)) :
    (LW W S).PartiallyWellOrderedOn (· ≤ ·) := by
  have p : (Set.univ : Set (Prop × Prop × Prop)).PartiallyWellOrderedOn (· ≤ ·) := (Set.toFinite _).partiallyWellOrderedOn
  exact hW.prod ((bot_pwo h).prod p)

omit [Preorder L] in
theorem blk_mem {𝒞 : Pat (BL L) → Prop} {W : Set L} {S : Set (Ctx L)} {F : Fr L} (ok : F.Ok 𝒞 W) {i : ℕ} (hi : i ≤ F.k)
    (hS : ∀ q ≤ i, Ctx.mk F q ∈ S) : F.blk i ∈ {P | 𝒞 P ∧ ∀ x ∈ P.X, P.lab x ∈ LW W S} := by
  classical
  refine ⟨ok.1 i hi, fun w hw => ⟨ok.2 w (mem_Bl.1 hw).1, ?_, trivial⟩⟩
  show F.tp i w ∈ _
  unfold tp
  split_ifs with c
  · exact .inr ⟨_, hS _ (Nat.findGreatest_le _), rfl⟩
  · exact .inl rfl

variable {𝒞 : Pat (BL L) → Prop}

/-- **The beginnings of the chains are well-quasi-ordered.** -/
theorem ctx_pwo (h0 : ∀ P : Pat (BL L), P.X = ∅ → 𝒞 P) (ih : ∀ W' : Set (BL L), W'.PartiallyWellOrderedOn (· ≤ ·) → {P | 𝒞 P ∧ ∀ x ∈ P.X, P.lab x ∈ W'}.PartiallyWellOrderedOn Cov) {W : Set L} (hW : W.PartiallyWellOrderedOn (· ≤ ·)) :
    {c : Ctx L | c.2 ≤ c.1.k ∧ c.1.Ok 𝒞 W}.PartiallyWellOrderedOn (· ≤ ·) := by
  classical
  by_contra bad
  obtain ⟨c, h1, h2, h3⟩ := min_bad (α := Ctx L) (· ≤ ·) (fun c => c.2) _ bad
  set S := {y : Ctx L | y ∈ {c : Ctx L | c.2 ≤ c.1.k ∧ c.1.Ok 𝒞 W} ∧ ∃ n, y ≤ c n ∧ y.2 < (c n).2} with hS
  have pre : ∀ n q, q < (c n).2 → Ctx.mk (c n).1 q ∈ S := fun n q hq =>
    ⟨⟨hq.le.trans (h1 n).1, (h1 n).2⟩, n, fun h => ⟨(h1 n).1, _, Good.id _ h, hq.le⟩, hq⟩
  let p : ℕ → WithBot (Ctx L) × L := fun n => (if (c n).2 = 0 then ⊥ else (Ctx.mk (c n).1 ((c n).2 - 1) : WithBot (Ctx L)), (c n).1.P.lab ((c n).1.r (c n).2))
  let B : ℕ → Pat (L × WithBot (Ctx L) × Prop × Prop × Prop) := fun n => if (c n).2 = 0 then ((c n).1.blk 0).on ∅ else (c n).1.blk ((c n).2 - 1)
  have hp : ∀ n, p n ∈ (insert ⊥ ((↑) '' S) : Set (WithBot (Ctx L))) ×ˢ W := fun n => by
    refine ⟨?_, (h1 n).2.2 _ ((c n).1.mem _ (h1 n).1)⟩
    by_cases z : (c n).2 = 0
    · exact .inl (by simp [p, z])
    · exact .inr ⟨_, pre n ((c n).2 - 1) (by omega), by simp [p, z]⟩
  have hB : ∀ n, B n ∈ {P | 𝒞 P ∧ ∀ x ∈ P.X, P.lab x ∈ LW W S} := fun n => by
    by_cases z : (c n).2 = 0
    · simp only [B, z, if_true]
      exact ⟨h0 _ rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    · simp only [B, z, if_false]
      exact blk_mem (h1 n).2 (by have := (h1 n).1; omega) fun q hq => pre n q (by omega)
  obtain ⟨m, n, mn, r, r'⟩ := two (R := fun x y : WithBot (Ctx L) × L => x.1 ≤ y.1 ∧ x.2 ≤ y.2) (R' := Cov) ((bot_pwo h3).prod hW) (ih _ (lw_pwo hW h3)) p B hp hB
  refine h2 m n mn fun hm => ⟨(h1 n).1, ?_⟩
  have hn := (h1 n).1
  obtain ⟨r1, r2⟩ := r
  simp only [p, B] at r1 r2 r'
  generalize c m = a at *
  generalize c n = d at *
  obtain ⟨F, k⟩ := a
  obtain ⟨G, l⟩ := d
  simp only at *
  rcases k with _ | k
  · exact ⟨fun _ => l, ⟨fun _ _ => hn, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => (Nat.le_zero.1 hi) ▸ r2, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, le_rfl⟩
  · rcases l with _ | l
    · simp at r1
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, WithBot.coe_le_coe] at r1 r'
      obtain ⟨_, θ0, g0, b0⟩ := r1 (show k ≤ F.k by omega)
      change Good F G k θ0 at g0
      change θ0 k ≤ l at b0
      obtain ⟨θ, g, b, least⟩ := g0.least
      refine ⟨fun i => if i ≤ k then θ i else l + 1, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, by simp⟩
      · show (if i ≤ k then θ i else l + 1) ≤ G.k
        split_ifs with c
        · exact g.1 i c
        · exact hn
      · by_cases c : i + 1 ≤ k
        · simp only [c, show i ≤ k by omega, if_true]; exact g.2.1 i c
        · obtain rfl : i = k := by omega
          simp; omega
      · by_cases c : i ≤ k
        · simp only [c, if_true]; exact g.2.2.1 i c
        · obtain rfl : i = k + 1 := by omega
          simpa using r2
      · by_cases c : i + 1 ≤ k
        · obtain ⟨i', e, f⟩ := g.2.2.2 i c
          exact ⟨i', by simp [c, e], f.anti (fun j hj => by simp [show j ≤ k by omega]) fun j hj => g.1 j (by omega)⟩
        · obtain rfl : i = k := by omega
          refine ⟨l, by simp, bm_of_cov (by omega) (by omega) r' (fun q hq ψ gψ => by simp only [hq, if_true]; exact least q hq ψ gψ) fun j q hj hq => ?_⟩
          simp only [hq, hj.trans hq, if_true]; exact g.le hj hq

/-- **The patterns with a chain are well-quasi-ordered.** -/
theorem fr_pwo (h0 : ∀ P : Pat (BL L), P.X = ∅ → 𝒞 P) (ih : ∀ W' : Set (BL L), W'.PartiallyWellOrderedOn (· ≤ ·) → {P | 𝒞 P ∧ ∀ x ∈ P.X, P.lab x ∈ W'}.PartiallyWellOrderedOn Cov) {W : Set L} (hW : W.PartiallyWellOrderedOn (· ≤ ·)) (F : ℕ → Fr L) (ok : ∀ n, (F n).Ok 𝒞 W) :
    ∀ {β : Type} {R : β → β → Prop} [IsPreorder β R] {T : Set β}, T.PartiallyWellOrderedOn R → ∀ g : ℕ → β, (∀ n, g n ∈ T) →
      ∃ m n, m < n ∧ R (g m) (g n) ∧ Cov (F m).P (F n).P := by
  intro β R _ T hT g hg
  have hc := ctx_pwo h0 ih hW
  haveI : IsPreorder (β × Ctx L) fun x y => R x.1 y.1 ∧ x.2 ≤ y.2 :=
    { refl := fun x => ⟨_root_.refl _, le_rfl⟩, trans := fun _ _ _ a b => ⟨_root_.trans a.1 b.1, a.2.trans b.2⟩ }
  obtain ⟨m, n, mn, ⟨r0, r⟩, r'⟩ := two (R := fun x y : β × Ctx L => R x.1 y.1 ∧ x.2 ≤ y.2) (R' := Cov) (hT.prod hc) (ih _ (lw_pwo hW hc))
    (fun n => (g n, Ctx.mk (F n) (F n).k)) (fun n => (F n).blk (F n).k) (fun n => ⟨hg n, le_rfl, ok n⟩) fun n => blk_mem (ok n) le_rfl fun q hq => ⟨hq, ok n⟩
  refine ⟨m, n, mn, r0, ?_⟩
  obtain ⟨_, θ0, g0, _⟩ := r le_rfl
  obtain ⟨θ, g, _, least⟩ := g0.least
  exact assemble g (bm_of_cov le_rfl le_rfl r' least fun j q hj hq => g.le hj hq)

end Fr

/-! ### 4. From rank ρ to rank ρ + 1 -/

section Step
open Classical in
/-- The least point r and what lies above it for r2. -/
noncomputable def cone (P : Pat L) (r : ℕ) : Finset ℕ := P.X.filter fun x => x = r ∨ P.r2 r x

open Classical in
/-- The first points above r for r1 that are not above it for r2. -/
noncomputable def exits (P : Pat L) (r : ℕ) : Finset ℕ := P.X.filter fun x => P.r1 r x ∧ ¬P.r2 r x ∧ ∀ y ∈ P.X, P.r1 r y → P.r1 y x → P.r2 r y

open Classical in
/-- All that lies above e for r1. -/
noncomputable def tree (P : Pat L) (e : ℕ) : Finset ℕ := P.X.filter fun x => x = e ∨ P.r1 e x

open Classical in
/-- All that does not lie above r for r1. -/
noncomputable def rest (P : Pat L) (r : ℕ) : Finset ℕ := P.X.filter fun x => x ≠ r ∧ ¬P.r1 r x

theorem mem_cone {P : Pat L} {r x : ℕ} : x ∈ cone P r ↔ x ∈ P.X ∧ (x = r ∨ P.r2 r x) := by classical simp [cone]
theorem mem_exits {P : Pat L} {r x : ℕ} : x ∈ exits P r ↔ x ∈ P.X ∧ P.r1 r x ∧ ¬P.r2 r x ∧ ∀ y ∈ P.X, P.r1 r y → P.r1 y x → P.r2 r y := by
  classical simp [exits]
theorem mem_tree {P : Pat L} {r x : ℕ} : x ∈ tree P r ↔ x ∈ P.X ∧ (x = r ∨ P.r1 r x) := by classical simp [tree]
theorem mem_rest {P : Pat L} {r x : ℕ} : x ∈ rest P r ↔ x ∈ P.X ∧ x ≠ r ∧ ¬P.r1 r x := by classical simp [rest]

/-- The points above r for r1 are cut into a part A and trees above the points of E. -/
structure Split (P : Pat L) (r : ℕ) (A E : Finset ℕ) : Prop where
  a : ∀ x ∈ A, x ∈ P.X ∧ (x = r ∨ P.r1 r x)
  e : ∀ x ∈ E, x ∈ P.X ∧ P.r1 r x
  ra : r ∈ A
  dis : ∀ x ∈ A, x ∉ E
  back : ∀ e ∈ E, ∀ x ∈ A, ¬P.r1 e x
  ex : ∀ e ∈ E, ∀ x ∈ E, ¬P.r1 e x
  two : ∀ e ∈ E, ∀ x ∈ A, ¬P.r2 x e
  all : ∀ x ∈ P.X, P.r1 r x → x ∈ A ∨ ∃ e ∈ E, x = e ∨ P.r1 e x

open Classical in
/-- The part A and the points of E; a point of E carries all that lies above it as a label. -/
noncomputable def core (P : Pat L) (A E : Finset ℕ) : Pat (L ⊕ Pat L) :=
  (P.on (A ∪ E)).re fun x => if x ∈ E then .inr (P.on (tree P x)) else .inl (P.lab x)

/-- The preorder of the patterns. -/
instance patPre [Preorder L] : Preorder (Pat L) where
  le := Cov
  le_refl := _root_.refl
  le_trans _ _ _ := _root_.trans

theorem split (P : Pat L) {r : ℕ} (hr : r ∈ P.X) : Split P r (cone P r) (exits P r) where
  a x h := ⟨(mem_cone.1 h).1, (mem_cone.1 h).2.imp_right P.s⟩
  e x h := ⟨(mem_exits.1 h).1, (mem_exits.1 h).2.1⟩
  ra := mem_cone.2 ⟨hr, .inl rfl⟩
  dis x h e := by
    have e := mem_exits.1 e
    rcases (mem_cone.1 h).2 with rfl | c
    · exact absurd (P.lt e.2.1) (lt_irrefl _)
    · exact e.2.2.1 c
  back e he x hx h := by
    have e' := mem_exits.1 he
    rcases (mem_cone.1 hx).2 with rfl | c
    · exact absurd ((P.lt h).trans (P.lt e'.2.1)) (lt_irrefl _)
    · exact e'.2.2.1 (P.c2 e'.2.1 h c)
  ex e he x hx h := (mem_exits.1 he).2.2.1 ((mem_exits.1 hx).2.2.2 e (mem_exits.1 he).1 (mem_exits.1 he).2.1 h)
  two e he x hx h := by
    refine absurd ?_ (mem_exits.1 he).2.2.1
    rcases (mem_cone.1 hx).2 with rfl | a
    · exact h
    · exact P.t2 a h
  all x hx b := by
    classical
    by_cases a : x ∈ cone P r
    · exact .inl a
    · have nx : ¬P.r2 r x := fun c => a (mem_cone.2 ⟨hx, .inr c⟩)
      have e : ∃ e, e ∈ P.X ∧ P.r1 r e ∧ ¬P.r2 r e ∧ (x = e ∨ P.r1 e x) := ⟨x, hx, b, nx, .inl rfl⟩
      obtain ⟨e1, e2, e3, e4⟩ := Nat.find_spec e
      refine .inr ⟨Nat.find e, mem_exits.2 ⟨e1, e2, e3, fun y hy ry yn => ?_⟩, e4⟩
      by_contra c
      refine Nat.find_min e (P.lt yn) ⟨hy, ry, c, .inr ?_⟩
      rcases e4 with e4 | e4
      · have := yn; rwa [← e4] at this
      · exact P.t1 yn e4

theorem cone_not_exit {P : Pat L} {r x : ℕ} (hr : r ∈ P.X) (h : x ∈ cone P r) : x ∉ exits P r := (split P hr).dis x h
theorem no_back {P : Pat L} {r e x : ℕ} (hr : r ∈ P.X) (he : e ∈ exits P r) (hx : x ∈ cone P r) : ¬P.r1 e x := (split P hr).back e he x hx
theorem no_exit {P : Pat L} {r e x : ℕ} (hr : r ∈ P.X) (he : e ∈ exits P r) (hx : x ∈ exits P r) : ¬P.r1 e x := (split P hr).ex e he x hx

/-- **The core of a pattern has a chain, and outside the chain the rank is smaller.** -/
theorem frame {ρ : ℕ} {P : Pat L} (rk : Rk (ρ + 1) P) {r : ℕ} (hr : r ∈ P.X) (hmin : ∀ x ∈ P.X, r ≤ x) :
    ∃ F : Fr (L ⊕ Pat L), F.P = core P (cone P r) (exits P r) ∧ ∀ i, Rk ρ (F.P.on (F.Bl i)) := by
  suffices ∃ F : Fr (L ⊕ Pat L), F.P = core P (cone P r) (exits P r) ∧ ∃ Y : Finset ℕ, (∀ x ∈ F.P.X, (∀ j ≤ F.k, x ≠ F.r j) → x ∈ Y) ∧ Rk ρ (F.P.on Y) by
    obtain ⟨F, e, Y, hY, rk⟩ := this
    exact ⟨F, e, fun i => rk.on (Y := F.Bl i) fun w hw => hY w (Fr.mem_Bl.1 hw).1 (Fr.mem_Bl.1 hw).2.1⟩
  classical
  obtain ⟨s, hs⟩ := rk
  let C : Finset ℕ := (cone P r).filter fun x => s x = s r
  have hC : ∀ {x}, x ∈ C ↔ x ∈ cone P r ∧ s x = s r := Finset.mem_filter
  have rC : r ∈ C := hC.2 ⟨mem_cone.2 ⟨hr, .inl rfl⟩, rfl⟩
  have pos : 0 < C.card := Finset.card_pos.2 ⟨r, rC⟩
  let g : ℕ → ℕ := fun i => if h : i < C.card then C.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have gC : ∀ i ≤ C.card - 1, g i ∈ C := fun i hi => by
    have : i < C.card := by omega
    simp only [g, this, dif_pos]; exact C.orderEmbOfFin_mem rfl _
  have gm : ∀ i j, i < j → j ≤ C.card - 1 → g i < g j := fun i j h hj => by
    simp only [g, show i < C.card by omega, show j < C.card by omega, dif_pos]
    exact (C.orderEmbOfFin rfl).strictMono h
  have gs : ∀ x ∈ C, ∃ i ≤ C.card - 1, x = g i := fun x hx => by
    have : x ∈ Set.range (C.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, e⟩ := this
    exact ⟨i, by omega, by simp only [g, hi, dif_pos]; exact e.symm⟩
  have g0 : g 0 = r := by
    obtain ⟨i, hi, e⟩ := gs r rC
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact e.symm
    · have := gm 0 i p hi
      have := hmin _ (mem_cone.1 (hC.1 (gC 0 (by omega))).1).1
      omega
  have ch : ∀ x ∈ C, ∀ y ∈ C, x < y → P.r2 x y := fun x hx y hy l => by
    obtain ⟨hx1, hx2⟩ := hC.1 hx
    obtain ⟨hy1, hy2⟩ := hC.1 hy
    obtain ⟨y1, y2⟩ := mem_cone.1 hy1
    obtain ⟨x1, x2⟩ := mem_cone.1 hx1
    have ry : P.r2 r y := y2.resolve_left fun e => by have := hmin x x1; omega
    rcases x2 with rfl | rx
    · exact ry
    · exact ((hs r hr).2.2 x x1 rx).2 y y1 ry hx2 hy2 l
  have sub : ∀ x ∈ (core P (cone P r) (exits P r)).X, x ∈ cone P r ∨ x ∈ exits P r := fun x hx => Finset.mem_union.1 hx
  have sub' : ∀ x ∈ (core P (cone P r) (exits P r)).X, x ∈ P.X := fun x hx => (sub x hx).elim (fun h => (mem_cone.1 h).1) fun h => (mem_exits.1 h).1
  refine ⟨⟨core P (cone P r) (exits P r), C.card - 1, g, fun i hi => Finset.mem_union.2 (.inl (hC.1 (gC i hi)).1), fun i j h hj => ch _ (gC i (by omega)) _ (gC j hj) (gm i j h hj),
    fun x hx => ?_, fun z hz i hi h => ?_⟩, rfl, (core P (cone P r) (exits P r)).X \ C, fun x hx n => Finset.mem_sdiff.2 ⟨hx, fun c => ?_⟩, ?_⟩
  · rw [g0]
    rcases sub x hx with h | h
    · exact (mem_cone.1 h).2.imp_right P.s
    · exact .inr (mem_exits.1 h).2.1
  · -- closed downwards
    change P.r2 z (g i) at h
    have uC := hC.1 (gC i hi)
    have u1 := mem_cone.1 uC.1
    have zX := sub' z hz
    have zu := P.lt (P.s h)
    have ru : P.r2 r (g i) := u1.2.resolve_left fun e => by have := hmin z zX; omega
    have zC : z ∈ C := by
      rcases sub z hz with c | c
      · refine hC.2 ⟨c, ?_⟩
        rcases (mem_cone.1 c).2 with rfl | rz
        · rfl
        · have a := ((hs r hr).2.2 z zX rz).1
          have b := ((hs z zX).2.2 _ u1.1 h).1
          have := uC.2
          omega
      · exact absurd (P.s h) (no_back hr c uC.1)
    obtain ⟨j, hj, e⟩ := gs z zC
    refine ⟨j, ?_, e⟩
    by_contra c
    rcases (not_lt.1 c).eq_or_lt with rfl | c
    · omega
    · have := gm i j c hj; omega
  · obtain ⟨i, hi, e⟩ := gs x c
    exact n i hi e
  · refine ⟨fun x => if x ∈ exits P r then 0 else s x, fun x hx => ?_⟩
    obtain ⟨hx, xC⟩ := Finset.mem_sdiff.1 hx
    have inC : ∀ {y}, y ∈ (core P (cone P r) (exits P r)).X \ C → y ∉ exits P r → y ∈ cone P r ∧ P.r2 r y ∧ s y < s r := fun {y} hy h => by
      obtain ⟨hy, yC⟩ := Finset.mem_sdiff.1 hy
      have a := (sub y hy).resolve_right h
      have b := (mem_cone.1 a).2.resolve_left fun e => yC (e ▸ rC)
      exact ⟨a, b, (((hs r hr).2.2 y (sub' y hy) b).1).lt_of_ne fun e => yC (hC.2 ⟨a, e⟩)⟩
    by_cases xe : x ∈ exits P r
    · have n1 : ∀ y ∈ (core P (cone P r) (exits P r)).X \ C, ¬P.r1 x y := fun y hy => by
        by_cases ye : y ∈ exits P r
        · exact no_exit hr xe ye
        · exact no_back hr xe (inC hy ye).1
      refine ⟨by simp [xe], fun _ y hy => ⟨n1 y hy, fun h => ?_⟩, fun y hy h => absurd (P.s h) (n1 y hy)⟩
      by_cases ye : y ∈ exits P r
      · exact no_exit hr ye xe (P.s h)
      · exact (mem_exits.1 xe).2.2.1 (P.t2 (inC hy ye).2.1 h)
    · obtain ⟨a, b, c⟩ := inC (Finset.mem_sdiff.2 ⟨hx, xC⟩) xe
      have xX := sub' x hx
      have := (hs r hr).1
      refine ⟨by simp only [xe, if_false]; omega, fun e => absurd b ((hs x xX).2.1 (by simpa [xe] using e) r hr).2, fun y hy h => ?_⟩
      have ne : ∀ {y}, P.r2 x y → y ∉ exits P r := fun h ye => (mem_exits.1 ye).2.2.1 (P.t2 b h)
      have t := (hs x xX).2.2 y (sub' y (Finset.mem_sdiff.1 hy).1) h
      simp only [xe, ne h, if_false]
      refine ⟨t.1, fun z hz h' e1 e2 => ?_⟩
      have h' : P.r2 x z := h'
      simp only [ne h', if_false] at e2
      exact t.2 z (sub' z (Finset.mem_sdiff.1 hz).1) h' e1 e2

/-- **The core and the rest give the whole pattern.** -/
theorem glue [Preorder L] {P Q : Pat L} {r q : ℕ} {A E A' E' : Finset ℕ} (sP : Split P r A E) (sQ : Split Q q A' E') (hP : ∀ x ∈ P.X, r ≤ x) (hQ : ∀ x ∈ Q.X, q ≤ x)
    (h : Cov (core P A E) (core Q A' E')) (h' : Cov (P.on (rest P r)) (Q.on (rest Q q))) : Cov P Q := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  have fA : ∀ x ∈ A, f x ∈ A' ∧ P.lab x ≤ Q.lab (f x) := fun x hx => by
    obtain ⟨a, b, _⟩ := hf x (Finset.mem_union.2 (.inl hx))
    have b : (if x ∈ E then Sum.inr (P.on (tree P x)) else Sum.inl (P.lab x) : L ⊕ Pat L) ≤ if f x ∈ E' then .inr (Q.on (tree Q (f x))) else .inl (Q.lab (f x)) := b
    rw [if_neg (sP.dis _ hx)] at b
    by_cases c : f x ∈ E'
    · rw [if_pos c] at b; exact absurd b Sum.not_inl_le_inr
    · rw [if_neg c] at b; exact ⟨(Finset.mem_union.1 a).resolve_right c, Sum.inl_le_inl_iff.1 b⟩
  have fE : ∀ e, ∃ t : ℕ → ℕ, e ∈ E → f e ∈ E' ∧ IsCov (P.on (tree P e)) (Q.on (tree Q (f e))) t := fun e => by
    by_cases he : e ∈ E
    · obtain ⟨a, b, _⟩ := hf e (Finset.mem_union.2 (.inr he))
      have b : (if e ∈ E then Sum.inr (P.on (tree P e)) else Sum.inl (P.lab e) : L ⊕ Pat L) ≤ if f e ∈ E' then .inr (Q.on (tree Q (f e))) else .inl (Q.lab (f e)) := b
      rw [if_pos he] at b
      by_cases c : f e ∈ E'
      · rw [if_pos c] at b
        obtain ⟨t, ht⟩ := Sum.inr_le_inr_iff.1 b
        exact ⟨t, fun _ => ⟨c, ht⟩⟩
      · rw [if_neg c] at b; exact absurd b Sum.not_inr_le_inl
    · exact ⟨id, fun h => absurd h he⟩
  choose t ht using fE
  have cof : ∀ {x y}, x ∈ A ∪ E → y ∈ A ∪ E → (x < y → f x < f y) ∧ (P.r1 x y → Q.r1 (f x) (f y)) ∧ (P.r2 x y → Q.r2 (f x) (f y)) :=
    fun hx hy => (hf _ hx).2.2 _ hy
  have ex : ∀ x, ∃ v, x ∈ P.X → (x ∈ A ∧ v = f x) ∨ (∃ e ∈ E, x ∈ tree P e ∧ v = t e x) ∨ (x ∈ rest P r ∧ v = g x) := by
    intro x
    by_cases hx : x ∈ P.X
    · by_cases a : x ∈ A
      · exact ⟨_, fun _ => .inl ⟨a, rfl⟩⟩
      · by_cases b : P.r1 r x
        · obtain ⟨e, he, h⟩ := (sP.all x hx b).resolve_left a
          exact ⟨_, fun _ => .inr (.inl ⟨e, he, mem_tree.2 ⟨hx, h⟩, rfl⟩)⟩
        · exact ⟨_, fun _ => .inr (.inr ⟨mem_rest.2 ⟨hx, fun c => a (c ▸ sP.ra), b⟩, rfl⟩)⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose k hk using ex
  have er : ∀ {K : Pat L} {r A E e x}, Split K r A E → e ∈ E → x ∈ tree K e → K.r1 r x := fun {K r A E e x} s h h' => by
    rcases (mem_tree.1 h').2 with rfl | c
    · exact (s.e _ h).2
    · exact K.t1 (s.e _ h).2 c
  -- the rest lies to the right
  have rr : ∀ {K : Pat L} {r x y}, (∀ x ∈ K.X, r ≤ x) → (x = r ∨ K.r1 r x) → y ∈ rest K r → x < y := fun {K r x y} hm hx hy => by
    obtain ⟨y1, y2, y3⟩ := mem_rest.1 hy
    have := (hm y y1).lt_of_ne (Ne.symm y2)
    rcases hx with rfl | hx
    · exact this
    · rcases lt_trichotomy x y with c | rfl | c
      · exact c
      · exact absurd hx y3
      · exact absurd (K.c1 this c hx) y3
  -- a tree lies on one side of each point of the core that is not its root
  have side : ∀ {K : Pat L} {r A E e x y}, Split K r A E → e ∈ E → x ∈ tree K e → y ∈ A ∪ E → e < y → x < y := fun {K r A E e x y} s he hx hy l => by
    have n : ¬K.r1 e y := (Finset.mem_union.1 hy).elim (s.back _ he _) (s.ex _ he _)
    rcases (mem_tree.1 hx).2 with rfl | c
    · exact l
    · rcases lt_trichotomy x y with d | rfl | d
      · exact d
      · exact absurd c n
      · exact absurd (K.c1 l d c) n
  have im : ∀ {e x}, e ∈ E → x ∈ tree P e → t e x ∈ tree Q (f e) := fun he hx => ((ht _ he).2 _ hx).1
  have imr : ∀ {x}, x ∈ rest P r → g x ∈ rest Q q := fun hx => (hg _ hx).1
  have tl : ∀ {K : Pat L} {e x}, x ∈ tree K e → e ≤ x := fun h => (mem_tree.1 h).2.elim (fun e => e.ge) fun c => (Pat.lt _ c).le
  refine ⟨k, fun x hx => ?_⟩
  have i1 : k x ∈ Q.X ∧ P.lab x ≤ Q.lab (k x) := by
    rcases hk x hx with ⟨a, e⟩ | ⟨e', he, a, e⟩ | ⟨a, e⟩ <;> rw [e]
    · exact ⟨(sQ.a _ (fA x a).1).1, (fA x a).2⟩
    · exact ⟨(mem_tree.1 (im he a)).1, ((ht _ he).2 _ a).2.1⟩
    · exact ⟨(mem_rest.1 (imr a)).1, (hg _ a).2.1⟩
  refine ⟨i1.1, i1.2, fun y hy => ?_⟩
  suffices T : x < y → k x < k y ∧ (P.r1 x y → Q.r1 (k x) (k y)) ∧ (P.r2 x y → Q.r2 (k x) (k y)) from
    ⟨fun l => (T l).1, fun r => (T (P.lt r)).2.1 r, fun r => (T (P.lt (P.s r))).2.2 r⟩
  intro xy
  rcases hk x hx with ⟨a, ex⟩ | ⟨e, he, a, ex⟩ | ⟨a, ex⟩ <;> rcases hk y hy with ⟨b, ey⟩ | ⟨e', he', b, ey⟩ | ⟨b, ey⟩ <;> rw [ex, ey]
  · have := cof (Finset.mem_union.2 (.inl a)) (Finset.mem_union.2 (.inl b))
    exact ⟨this.1 xy, this.2⟩
  · -- cone, tree
    have l : x < e' := by
      rcases lt_trichotomy x e' with c | rfl | c
      · exact c
      · exact absurd he' (sP.dis _ a)
      · have := side sP he' b (Finset.mem_union.2 (.inl a)) c; omega
    have c := cof (Finset.mem_union.2 (.inl a)) (Finset.mem_union.2 (.inr he'))
    have ty := im he' b
    have low : P.r1 x y → P.r1 x e' := fun h => by
      rcases (mem_tree.1 b).2 with rfl | d
      · exact h
      · exact P.c1 l (P.lt d) h
    refine ⟨(c.1 l).trans_le (tl ty), fun h => ?_, fun h => ?_⟩
    · rcases (mem_tree.1 ty).2 with e | d
      · rw [e]; exact c.2.1 (low h)
      · exact Q.t1 (c.2.1 (low h)) d
    · have d : P.r2 x e' := by
        rcases (mem_tree.1 b).2 with rfl | d
        · exact h
        · exact P.c2 (low (P.s h)) d h
      exact absurd d (sP.two _ he' _ a)
  · have h := (mem_rest.1 b).2.2
    refine ⟨rr hQ (sQ.a _ (fA x a).1).2 (imr b), fun c => absurd ?_ h, fun c => absurd ?_ h⟩
    · exact (sP.a _ a).2.elim (fun e => e ▸ c) fun d => P.t1 d c
    · exact (sP.a _ a).2.elim (fun e => e ▸ P.s c) fun d => P.t1 d (P.s c)
  · -- tree, cone
    have l : e < y := (tl a).trans_lt xy
    have no : ¬P.r1 x y := fun h => sP.back _ he _ b ((mem_tree.1 a).2.elim (fun e => e ▸ h) fun d => P.t1 d h)
    exact ⟨side sQ (ht _ he).1 (im he a) (Finset.mem_union.2 (.inl (fA y b).1)) ((cof (Finset.mem_union.2 (.inr he)) (Finset.mem_union.2 (.inl b))).1 l),
      fun h => absurd h no, fun h => absurd (P.s h) no⟩
  · -- tree, tree
    by_cases ee : e = e'
    · subst ee
      have := ((ht _ he).2 _ a).2.2 y b
      exact ⟨this.1 xy, this.2⟩
    · have l : e < e' := by
        by_contra c
        have := side sP he' b (Finset.mem_union.2 (.inr he)) (lt_of_le_of_ne (not_lt.1 c) (Ne.symm ee))
        have := tl a; omega
      have no : ¬P.r1 x y := fun h => by
        have h : P.r1 e y := (mem_tree.1 a).2.elim (fun e => e ▸ h) fun d => P.t1 d h
        rcases (mem_tree.1 b).2 with e2 | d
        · exact sP.ex _ he _ he' (e2 ▸ h)
        · exact sP.ex _ he _ he' (P.c1 l (P.lt d) h)
      exact ⟨(side sQ (ht _ he).1 (im he a) (Finset.mem_union.2 (.inr (ht _ he').1)) ((cof (Finset.mem_union.2 (.inr he)) (Finset.mem_union.2 (.inr he'))).1 l)).trans_le (tl (im he' b)),
        fun h => absurd h no, fun h => absurd (P.s h) no⟩
  · have h := (mem_rest.1 b).2.2
    exact ⟨rr hQ (.inr (er sQ (ht _ he).1 (im he a))) (imr b), fun c => absurd (P.t1 (er sP he a) c) h, fun c => absurd (P.t1 (er sP he a) (P.s c)) h⟩
  · have := rr hP (sP.a _ b).2 a; omega
  · have := rr hP (.inr (er sP he' b)) a; omega
  · have := (hg _ a).2.2 y b
    exact ⟨this.1 xy, this.2⟩

end Step

theorem H_zero : H 0 := by
  classical
  intro L _ W hW
  by_contra bad
  obtain ⟨f, h1, h2, h3⟩ := min_bad (α := Pat L) Cov (fun P => P.X.card) _ bad
  have ne : ∀ n, (f n).X.Nonempty := fun n => by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    exact h2 n (n + 1) n.lt_succ_self ⟨id, fun x hx => by rw [c] at hx; exact absurd hx (Finset.notMem_empty x)⟩
  let r : ℕ → ℕ := fun n => (f n).X.min' (ne n)
  have hr : ∀ n, r n ∈ (f n).X := fun n => Finset.min'_mem _ _
  obtain ⟨m, n, mn, a, g, hg⟩ := two (R := (· ≤ ·)) (R' := Cov) hW h3 (fun n => (f n).lab (r n)) (fun n => (f n).on ((f n).X.erase (r n)))
    (fun n => (h1 n).2 _ (hr n)) fun n => ⟨⟨(h1 n).1.on (Finset.erase_subset _ _), fun x hx => (h1 n).2 x (Finset.mem_of_mem_erase hx)⟩, n,
      cov_on _ (Finset.erase_subset _ _), Finset.card_erase_lt_of_mem (hr n)⟩
  have no : ∀ {x y}, x ∈ (f m).X → y ∈ (f m).X → ¬(f m).r1 x y := fun {x y} hx hy => by
    obtain ⟨s, hs⟩ := (h1 m).1
    exact ((hs x hx).2.1 (Nat.le_zero.1 (hs x hx).1) y hy).1
  refine h2 m n mn ⟨fun x => if x = r m then r n else g x, fun x hx => ?_⟩
  have im : ∀ {x}, x ∈ (f m).X → x ≠ r m → g x ∈ (f n).X.erase (r n) := fun hx c => (hg _ (Finset.mem_erase.2 ⟨c, hx⟩)).1
  refine ⟨?_, ?_, fun y hy => ⟨fun l => ?_, fun h => absurd h (no hx hy), fun h => absurd ((f m).s h) (no hx hy)⟩⟩
  · by_cases c : x = r m
    · simp only [c, if_true]; exact hr n
    · simp only [c, if_false]; exact Finset.mem_of_mem_erase (im hx c)
  · by_cases c : x = r m
    · simp only [c, if_true]; exact a
    · simp only [c, if_false]; exact (hg _ (Finset.mem_erase.2 ⟨c, hx⟩)).2.1
  · have yr : y ≠ r m := fun e => by have := (f m).X.min'_le x hx; simp only [r] at e; omega
    by_cases c : x = r m
    · simp only [c, yr, if_true, if_false]
      have := im hy yr
      exact lt_of_le_of_ne ((f n).X.min'_le _ (Finset.mem_of_mem_erase this)) (Finset.ne_of_mem_erase this).symm
    · simp only [c, yr, if_false]
      exact ((hg _ (Finset.mem_erase.2 ⟨c, hx⟩)).2.2 y (Finset.mem_erase.2 ⟨yr, hy⟩)).1 l

theorem H_succ {ρ : ℕ} (ih : H ρ) : H (ρ + 1) := by
  classical
  intro L _ W hW
  by_contra bad
  obtain ⟨f, h1, h2, h3⟩ := min_bad (α := Pat L) Cov (fun P => P.X.card) _ bad
  set S := {y : Pat L | y ∈ Cl (ρ + 1) W ∧ ∃ n, Cov y (f n) ∧ y.X.card < (f n).X.card} with hS
  have ne : ∀ n, (f n).X.Nonempty := fun n => by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    exact h2 n (n + 1) n.lt_succ_self ⟨id, fun x hx => by rw [c] at hx; exact absurd hx (Finset.notMem_empty x)⟩
  let r : ℕ → ℕ := fun n => (f n).X.min' (ne n)
  have hr : ∀ n, r n ∈ (f n).X := fun n => Finset.min'_mem _ _
  have hm : ∀ n, ∀ x ∈ (f n).X, r n ≤ x := fun n x hx => Finset.min'_le _ x hx
  have small : ∀ n (Y : Finset ℕ), Y ⊆ (f n).X → r n ∉ Y → (f n).on Y ∈ S := fun n Y hY no =>
    ⟨⟨(h1 n).1.on hY, fun x hx => (h1 n).2 x (hY hx)⟩, n, cov_on _ hY, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hY, fun e => no (by have := hr n; rwa [← show Y = (f n).X from e] at this)⟩)⟩
  have W' : (Sum.inl '' W ∪ Sum.inr '' S : Set (L ⊕ Pat L)).PartiallyWellOrderedOn (· ≤ ·) :=
    (hW.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h).union (h3.image_of_monotone_on fun _ _ _ _ h => Sum.inr_le_inr_iff.2 h)
  choose F hF hY using fun n => frame (h1 n).1 (hr n) (hm n)
  obtain ⟨m, n, mn, a, b⟩ := Fr.fr_pwo (𝒞 := Rk ρ) (fun P e => ⟨fun _ => 0, fun x hx => absurd (e ▸ hx) (Finset.notMem_empty x)⟩) (ih _) W' F (fun n => ⟨fun i _ => (hY n i).re _, by
    rw [hF n]
    intro x hx
    show (if x ∈ exits (f n) (r n) then Sum.inr _ else Sum.inl _ : L ⊕ Pat L) ∈ _
    split_ifs with c
    · have rx := (mem_exits.1 c).2.1
      refine .inr ⟨_, small n _ (fun y hy => (mem_tree.1 hy).1) fun h => ?_, rfl⟩
      have := (f n).lt rx
      rcases (mem_tree.1 h).2 with e | e
      · omega
      · have := (f n).lt e; omega
    · exact .inl ⟨_, (h1 n).2 x ((Finset.mem_union.1 hx).elim (fun h => (mem_cone.1 h).1) fun h => (mem_exits.1 h).1), rfl⟩⟩)
    h3 (fun n => (f n).on (rest (f n) (r n))) fun n => small n _ (fun y hy => (mem_rest.1 hy).1) fun h => (mem_rest.1 h).2.1 rfl
  rw [hF, hF] at b
  exact h2 m n mn (glue (split _ (hr m)) (split _ (hr n)) (hm m) (hm n) b a)

/-- **Patterns of order 2 with labels from a well-quasi-order and with a bounded rank are well-quasi-ordered under coverings.** -/
theorem rank_wqo (ρ : ℕ) : H ρ := by
  induction ρ with
  | zero => exact H_zero
  | succ ρ ih => exact H_succ ih

#print axioms rank_wqo

/-! ### 5. The coded patterns of order 2 -/

section Codes
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnRespectingForestWQO

/-- A coded pattern of order 2 with labels. -/
def ofCode (c : ℕ) (hc : pattern 2 c) (lab : ℕ → L) : Pat L where
  X := Finset.range (size c)
  r1 x y := x < size c ∧ y < size c ∧ x ≠ y ∧ rel c 1 x y
  r2 x y := x < size c ∧ y < size c ∧ x ≠ y ∧ rel c 2 x y
  lab := lab
  lt := fun ⟨a, b, n, r⟩ => lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) a b r) n
  t1 := fun {x y z} ⟨a, b, n, r⟩ ⟨_, b', n', r'⟩ => by
    have h1 := lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) a b r) n
    have h2 := lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) b b' r') n'
    exact ⟨a, b', by omega, pat1_trans (pat2_to_pat1 hc) a b b' r r'⟩
  c1 := fun {x y z} l l' ⟨a, b, _, r⟩ => by
    refine ⟨a, l'.trans b, by omega, ?_⟩
    have := (hc.2 0 (by omega) x a y (l'.trans b) z b).2.2.2
    simp only [rel, if_true, zero_add] at this ⊢
    exact this l.le l'.le (by simpa [rel] using r)
  s := fun ⟨a, b, n, r⟩ => ⟨a, b, n, pat2_sub1 hc a b r⟩
  t2 := fun {x y z} ⟨a, b, n, r⟩ ⟨_, b', n', r'⟩ => by
    have h1 := lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) a b (pat2_sub1 hc a b r)) n
    have h2 := lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) b b' (pat2_sub1 hc b b' r')) n'
    exact ⟨a, b', by omega, (hc.2 1 (by omega) x a y b z b').2.2.1 r r'⟩
  c2 := fun ⟨a, b, n, r⟩ ⟨_, b', _, r'⟩ ⟨_, _, _, r''⟩ => ⟨a, b, n, pat2_respect hc a b b' r r' r''⟩

/-- Covering of labelled codes: order, both relations, and labels up to ≤. -/
def LCov [LE L] (c d : ℕ) (labc labd : ℕ → L) : Prop := ∃ g : Fin (size c) → Fin (size d), StrictMono g ∧ (∀ i : Fin (size c), labc i ≤ labd (g i)) ∧
  ∀ k, 1 ≤ k → k ≤ 2 → ∀ i j : Fin (size c), rel c k i j → rel d k (g i) (g j)

theorem lcov_of_cov [Preorder L] {c d : ℕ} {hc : pattern 2 c} {hd : pattern 2 d} {labc labd : ℕ → L} (h : Cov (ofCode c hc labc) (ofCode d hd labd)) :
    LCov c d labc labd := by
  obtain ⟨f, hf⟩ := h
  have hf' := fun (i : Fin (size c)) => hf i (Finset.mem_range.2 i.2)
  refine ⟨fun i => ⟨f i, Finset.mem_range.1 (hf' i).1⟩, fun i j l => ((hf' i).2.2 j (Finset.mem_range.2 j.2)).1 l, fun i => (hf' i).2.1, fun k k1 k2 i j r => ?_⟩
  by_cases e : i = j
  · subst e
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact (hd.2 k (by omega) _ (Finset.mem_range.1 (hf' i).1) _ (Finset.mem_range.1 (hf' i).1) _ (Finset.mem_range.1 (hf' i).1)).1
  · have ne : (i : ℕ) ≠ j := fun h => e (Fin.ext h)
    have a := ((hf' i).2.2 j (Finset.mem_range.2 j.2)).2
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact (a.1 ⟨i.2, j.2, ne, r⟩).2.2.2
    · exact (a.2 ⟨i.2, j.2, ne, r⟩).2.2.2

/-- **Coded patterns of order 2 of rank ≤ ρ, with labels from any well-quasi-order.** -/
theorem code_rank_wqo [Preorder L] (hL : WellQuasiOrdered (α := L) (· ≤ ·)) (ρ : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → L)
    (h : ∀ n, Rk ρ (ofCode (c n) (hc n) (lab n))) : ∃ i j, i < j ∧ LCov (c i) (c j) (lab i) (lab j) := by
  obtain ⟨i, j, ij, r⟩ := (rank_wqo ρ L Set.univ (Set.partiallyWellOrderedOn_univ_iff.2 hL)).exists_lt (f := fun n => ofCode (c n) (hc n) (lab n))
    fun n => ⟨h n, fun _ _ => trivial⟩
  exact ⟨i, j, ij, lcov_of_cov r⟩

/-- Bounded depth of ≤₂ is a special case. -/
theorem rk_of_depth {c : ℕ} (hc : pattern 2 c) (lab : ℕ → L) {k : ℕ} (h : ∀ x < size c, depth2 c x < k) : Rk k (ofCode c hc lab) := by
  refine ⟨fun x => k - depth2 c x, fun x hx => ⟨Nat.sub_le _ _, fun e => ?_, fun y hy r => ?_⟩⟩
  · have e : k - depth2 c x = 0 := e
    have := h x (Finset.mem_range.1 hx); omega
  · have r : x < size c ∧ y < size c ∧ x ≠ y ∧ rel c 2 x y := r
    have l : depth2 c x < depth2 c y := depth2_lt_of_rel2 hc ((ofCode c hc lab).lt ((ofCode c hc lab).s r)) r.2.1 r.2.2.2
    have := h x r.1
    have := h y r.2.1
    exact ⟨show k - depth2 c y ≤ k - depth2 c x by omega, fun z _ _ (e : k - depth2 c y = k - depth2 c x) => by omega⟩

theorem code_depth_wqo [Preorder L] (hL : WellQuasiOrdered (α := L) (· ≤ ·)) (k : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → L)
    (h : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) : ∃ i j, i < j ∧ LCov (c i) (c j) (lab i) (lab j) :=
  code_rank_wqo hL k c hc lab fun n => rk_of_depth (hc n) (lab n) (h n)

/-- **Patterns that are one chain for ≤₁**, with any depth of ≤₂. -/
theorem code_chain_wqo [Preorder L] (hL : WellQuasiOrdered (α := L) (· ≤ ·)) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → L)
    (h : ∀ n, ∀ i j, i ≤ j → j < size (c n) → rel (c n) 1 i j) : ∃ i j, i < j ∧ LCov (c i) (c j) (lab i) (lab j) := by
  let P : ℕ → Pat L := fun n => ofCode (c n) (hc n) (lab n)
  let Q : ℕ → Pat L := fun n => { P n with
    r1 := (P n).r2
    r2 := fun _ _ => False
    lt := fun r => (P n).lt ((P n).s r)
    t1 := (P n).t2
    c1 := fun {x y z} l l' r => (P n).c2 ⟨r.1, l'.trans r.2.1, l.ne, h n x y l.le (l'.trans r.2.1)⟩ ⟨l'.trans r.2.1, r.2.1, l'.ne, h n y z l'.le r.2.1⟩ r
    s := False.elim
    t2 := fun h => h.elim
    c2 := fun _ _ h => h }
  obtain ⟨i, j, ij, f, hf⟩ := (rank_wqo 1 L Set.univ (Set.partiallyWellOrderedOn_univ_iff.2 hL)).exists_lt (f := Q)
    fun n => ⟨⟨fun _ => 1, fun x _ => ⟨le_rfl, fun e => absurd e one_ne_zero, fun _ _ r => r.elim⟩⟩, fun _ _ => trivial⟩
  refine ⟨i, j, ij, lcov_of_cov (hc := hc i) (hd := hc j) ⟨f, fun x hx => ?_⟩⟩
  obtain ⟨a, b, d⟩ := hf x hx
  refine ⟨a, b, fun y hy => ⟨(d y hy).1, fun r => ?_, (d y hy).2.1⟩⟩
  have l := (d y hy).1 ((P i).lt r)
  have b' := Finset.mem_range.1 (hf y hy).1
  exact ⟨l.trans b', b', l.ne, h j _ _ l.le b'⟩

/-- A finite set of labels, where labels have to be kept exactly. -/
abbrev Exact (l : ℕ) : Preorder (Fin l) where
  le := (· = ·)
  lt a b := a = b ∧ ¬b = a
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

theorem exact_wqo (l : ℕ) : @WellQuasiOrdered (Fin l) (@LE.le _ (Exact l).toLE) := by
  intro f
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i, j, h, e⟩
  · exact ⟨j, i, h, e.symm⟩

/-- Finitely many labels, kept exactly, and bounded rank: the coverings of `RnOrderNPatternWQO`. -/
theorem code_rank_wqo_exact (l ρ : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → Fin l)
    (h : ∀ n, Rk ρ (ofCode (c n) (hc n) (lab n))) :
    ∃ i j, i < j ∧ RnOrderNPatternWQO.LabeledCodeCoversN 2 l (c i) (c j) (fun x => lab i x) (fun x => lab j x) := by
  obtain ⟨i, j, ij, g, g1, g2, g3⟩ := @code_rank_wqo _ (Exact l) (exact_wqo l) ρ c hc lab h
  exact ⟨i, j, ij, g, g1, fun x => (g2 x).symm, g3⟩

/-- One chain for ≤₁, finitely many labels, kept exactly. -/
theorem code_chain_wqo_exact (l : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → Fin l)
    (h : ∀ n, ∀ i j, i ≤ j → j < size (c n) → rel (c n) 1 i j) :
    ∃ i j, i < j ∧ RnOrderNPatternWQO.LabeledCodeCoversN 2 l (c i) (c j) (fun x => lab i x) (fun x => lab j x) := by
  obtain ⟨i, j, ij, g, g1, g2, g3⟩ := @code_chain_wqo _ (Exact l) (exact_wqo l) c hc lab h
  exact ⟨i, j, ij, g, g1, fun x => (g2 x).symm, g3⟩

end Codes

/-! ### 6. What a counterexample would look like -/

/-- If Q has a chain for r2 whose labels lie above all labels of P, in the order of P, then Q covers P. -/
theorem cov_of_chain [LE L] {P Q : Pat L} (g : ℕ → ℕ) (h : ∀ x ∈ P.X, g x ∈ Q.X ∧ P.lab x ≤ Q.lab (g x) ∧ ∀ y ∈ P.X, x < y → Q.r2 (g x) (g y)) : Cov P Q :=
  ⟨g, fun x hx => ⟨(h x hx).1, (h x hx).2.1, fun y hy => ⟨fun l => Q.lt (Q.s ((h x hx).2.2 y hy l)), fun r => Q.s ((h x hx).2.2 y hy (P.lt r)),
    fun r => (h x hx).2.2 y hy (P.lt (P.s r))⟩⟩⟩

/-- **A bad sequence** has unbounded rank, and no later member has a chain for r2 that lies above the list of all labels of the first one. -/
theorem bad_unbounded [Preorder L] (hL : WellQuasiOrdered (α := L) (· ≤ ·)) (f : ℕ → Pat L) (bad : ∀ i j, i < j → ¬Cov (f i) (f j)) :
    (∀ ρ N, ∃ n, N ≤ n ∧ ¬Rk ρ (f n)) ∧ ∀ i j, i < j → ¬∃ g : ℕ → ℕ, ∀ x ∈ (f i).X, g x ∈ (f j).X ∧ (f i).lab x ≤ (f j).lab (g x) ∧
      ∀ y ∈ (f i).X, x < y → (f j).r2 (g x) (g y) := by
  refine ⟨fun ρ N => ?_, fun i j ij ⟨g, h⟩ => bad i j ij (cov_of_chain g h)⟩
  by_contra c
  push Not at c
  obtain ⟨i, j, ij, r⟩ := (rank_wqo ρ L Set.univ (Set.partiallyWellOrderedOn_univ_iff.2 hL)).exists_lt (f := fun n => f (N + n))
    fun n => ⟨c _ (Nat.le_add_right _ _), fun _ _ => trivial⟩
  exact bad _ _ (by omega) r

#print axioms code_rank_wqo
#print axioms code_rank_wqo_exact
#print axioms code_chain_wqo_exact
#print axioms code_depth_wqo
#print axioms code_chain_wqo
#print axioms bad_unbounded

end LogicUnity.CrossRepo.RoadLabelledPatterns
