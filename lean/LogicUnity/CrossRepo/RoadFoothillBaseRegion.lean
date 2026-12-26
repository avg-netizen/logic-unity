import LogicUnity.CrossRepo.RoadFoothillBaseShow

/-!
# Shared parts of the upper bounds, and growth on marked points only

A foothill (region L, lane E, 26 December 2026); order 1 only, nothing on the systems E and I.

`ResP.trans`: `≤₁` over any relation `P` is transitive; `closing`: if `z` loses at `γ`, no point of `(z, γ]` reaches beyond `γ`.
`region`: let `U = [i ⊥, …)` be a segment such that `P x y z` has `y`, `z` both in `U` or both outside, and all `x` below `U`
act on `U` as the least point of `U` does. Then `≤₁` between points of `U`, above the least, is the relation `≤₁` of `U` alone.
`tower_on`: for the tower of collapses `p (x, y)` need grow only on the marked `x`, those with `p (0, x) = x`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Region

open Jump (Cp ResP)

variable {M N : Type*} [LinearOrder M] [LinearOrder N] {P : M → M → M → Prop} {R : M → M → Prop}

theorem refl (h : ResP P R) (α : M) : R α α :=
  (h α α).2 ⟨le_rfl, fun _ _ z hz => ⟨z, ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, hz, fun _ _ => rfl⟩⟩

theorem le (h : ResP P R) {α β : M} (k : R α β) : α ≤ β := ((h α β).1 k).1

theorem trans (h : ResP P R) {α β γ : M} (h1 : R α β) (h2 : R β γ) : R α γ := by
  refine (h α γ).2 ⟨(le h h1).trans (le h h2), fun A _ z hz => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := ((h β γ).1 h2).2 A z hz
  obtain ⟨u, u1, u2, u3⟩ := ((h α β).1 h1).2 A w w2
  refine ⟨u, ⟨fun a b => (w1.1 a b).trans (u1.1 a b), fun a b d => (w1.2.1 a b d).trans (u1.2.1 a b d),
    fun a b => (w1.2.2 a b).trans (u1.2.2 a b)⟩, u2, fun a ha => ?_⟩
  have e := w3 a (ha.trans_le (le h h1))
  exact (u3 a (by rw [e]; exact ha)).trans e

/-- **Closing lemma.** If `z` reaches `γ` and not `δ > γ`, then no `y` with `z < y ≤ γ` reaches `δ`. -/
theorem closing (h : ResP P R) {z y γ δ : M} (h1 : R z γ) (h2 : ¬ R z δ) (zy : z ≤ y) (yγ : y ≤ γ) : ¬ R y δ :=
  fun k => h2 (trans h (h.mid h1 zy yγ) k)

/-- If `c` does not reach `α`, this is seen by a finite set below `α`. -/
theorem lost (h : ResP P R) {c α : M} (cα : c < α) (k : ¬ R c α) : ∃ m < α, ∀ b, m < b → ¬ R c b := by
  classical
  have k' : ∃ (A : Type) (_ : Finite A) (z : A → M), (∀ a, z a < α) ∧
      ¬ ∃ w, Cp P R z w ∧ (∀ a, w a < c) ∧ ∀ a, z a < c → w a = z a := by
    by_contra q
    refine k ((h c α).2 ⟨cα.le, fun A i z hz => ?_⟩)
    by_contra q'
    exact q ⟨A, i, z, hz, q'⟩
  obtain ⟨A, _, z, hz, k2⟩ := k'
  rcases isEmpty_or_nonempty A with e | e
  · exact absurd ⟨z, ⟨fun a => e.elim a, fun a => e.elim a, fun a => e.elim a⟩, fun a => e.elim a, fun a => e.elim a⟩ k2
  · obtain ⟨a, ha⟩ := Finite.exists_max z
    exact ⟨z a, hz a, fun b hb q => k2 (((h c b).1 q).2 A z fun a' => (ha a').trans_lt hb)⟩

variable [OrderBot N] {PN : N → N → N → Prop} {RN : N → N → Prop}

theorem bot_iff (hN : ResP PN RN) (b : N) : RN ⊥ b ↔ b = ⊥ := by
  refine ⟨fun k => ?_, fun e => e ▸ refl hN _⟩
  by_contra q
  obtain ⟨w, -, w2, -⟩ := ((hN ⊥ b).1 k).2 Unit (fun _ => ⊥) fun _ => bot_lt_iff_ne_bot.2 q
  exact not_lt_bot (w2 ())

/-- **Inside a region `≤₁` is the relation of the region alone.** -/
theorem region [WellFoundedLT N] (h : ResP P R) (hN : ResP PN RN) (i : N → M) (hi : StrictMono i)
    (conv : ∀ (a : N) (m : M), i ⊥ ≤ m → m ≤ i a → ∃ b, i b = m)
    (hP : ∀ a b d, PN a b d ↔ P (i a) (i b) (i d))
    (lt : ∀ a b d, P a b d → a < b) (inn : ∀ a b d, P a b d → (∃ x, i x = b) ∨ (∃ x, i x = d) → (∃ x, i x = b) ∧ ∃ x, i x = d)
    (low : ∀ a, a < i ⊥ → ∀ b d, P a (i b) (i d) ↔ P (i ⊥) (i b) (i d)) :
    ∀ β α : N, ⊥ < α → (RN α β ↔ R (i α) (i β)) := by
  classical
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
  intro α hα
  constructor
  · intro k
    have αβ := le hN k
    refine (h _ _).2 ⟨hi.monotone αβ, fun A _ z hz => ?_⟩
    -- names in `N` for the points in the region
    have nm : ∀ a, i ⊥ ≤ z a → ∃ b, i b = z a := fun a ha => conv β _ ha (hz a).le
    -- bounds for the points that do not reach `α`
    have bd : ∀ a, ∃ m : N, m < α ∧ (z a ≤ i ⊥ → ¬ R (z a) (i α) → ∀ b, i m < b → ¬ R (z a) b) := by
      intro a
      by_cases q : z a ≤ i ⊥ ∧ ¬ R (z a) (i α)
      · obtain ⟨m, m1, m2⟩ := lost h (q.1.trans_lt (hi hα)) q.2
        rcases lt_or_ge m (i ⊥) with l | l
        · exact ⟨⊥, hα, fun _ _ b hb => m2 b (l.trans hb)⟩
        · obtain ⟨m', rfl⟩ := conv α m l m1.le
          exact ⟨m', hi.lt_iff_lt.1 m1, fun _ _ b hb => m2 b hb⟩
      · exact ⟨⊥, hα, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
    choose m m1 m2 using bd
    let n : A → N := fun a => if ha : i ⊥ ≤ z a then (nm a ha).choose else ⊥
    have hn : ∀ a, i ⊥ ≤ z a → i (n a) = z a := fun a ha => by
      simp only [n, dif_pos ha]; exact (nm a ha).choose_spec
    have nβ : ∀ a, n a < β := fun a => by
      by_cases ha : i ⊥ ≤ z a
      · exact hi.lt_iff_lt.1 (by rw [hn a ha]; exact hz a)
      · simp only [n, dif_neg ha]; exact hα.trans_le αβ
    obtain ⟨w, w1, w2, w3⟩ := ((hN α β).1 k).2 (Option (A ⊕ A))
      (fun | none => ⊥ | some (.inl a) => n a | some (.inr a) => m a)
      (fun | none => hα.trans_le αβ | some (.inl a) => nβ a | some (.inr a) => (m1 a).trans_le αβ)
    have w0 : w none = ⊥ := w3 none hα
    have wm : ∀ a, w (some (.inr a)) = m a := fun a => w3 (some (.inr a)) (m1 a)
    let W : A → N := fun a => w (some (.inl a))
    have o1 : ∀ a b, n a < n b ↔ W a < W b := fun a b => w1.1 (some (.inl a)) (some (.inl b))
    have o2 : ∀ a b, m a < n b ↔ m a < W b := fun a b => by
      have := w1.1 (some (.inr a)) (some (.inl b)); rwa [wm] at this
    have o3 : ∀ a, ⊥ < n a ↔ ⊥ < W a := fun a => by
      have := w1.1 none (some (.inl a)); rwa [w0] at this
    have p1 : ∀ a b d, PN (n a) (n b) (n d) ↔ PN (W a) (W b) (W d) := fun a b d =>
      w1.2.1 (some (.inl a)) (some (.inl b)) (some (.inl d))
    have p2 : ∀ b d, PN ⊥ (n b) (n d) ↔ PN ⊥ (W b) (W d) := fun b d => by
      have := w1.2.1 none (some (.inl b)) (some (.inl d)); rwa [w0] at this
    have r1 : ∀ a b, RN (n a) (n b) ↔ RN (W a) (W b) := fun a b => w1.2.2 (some (.inl a)) (some (.inl b))
    have Wα : ∀ a, W a < α := fun a => w2 _
    have fx : ∀ a, n a < α → W a = n a := fun a ha => w3 (some (.inl a)) ha
    let u : A → M := fun a => if i ⊥ ≤ z a then i (W a) else z a
    have uin : ∀ a, i ⊥ ≤ z a → u a = i (W a) := fun a ha => if_pos ha
    have uout : ∀ a, ¬ i ⊥ ≤ z a → u a = z a := fun a ha => if_neg ha
    have notin : ∀ a, ¬ i ⊥ ≤ z a → ¬ ∃ x, i x = z a := fun a ha ⟨x, hx⟩ => ha (hx ▸ hi.monotone bot_le)
    -- a point at or below the start of the region sees the copy as it sees the original
    have key : ∀ a b, z a ≤ i ⊥ → i ⊥ ≤ z b → (R (z a) (i (n b)) ↔ R (z a) (i (W b))) := by
      intro a b ha hb
      rcases lt_or_ge (n b) α with l | l
      · rw [fx b l]
      · by_cases q : R (z a) (i α)
        · have r : R (i α) (i (n b)) := (ih _ (nβ b) α hα).1 (hN.mid k l (nβ b).le)
          exact iff_of_true (trans h q r) (h.mid q (ha.trans (hi.monotone bot_le)) (hi.monotone (Wα b).le))
        · refine iff_of_false (m2 a ha q _ (hi ((m1 a).trans_le l))) (m2 a ha q _ (hi ((o2 a b).1 ((m1 a).trans_le l))))
    refine ⟨u, ⟨fun a b => ?_, fun a b d => ?_, fun a b => ?_⟩, fun a => ?_, fun a ha => ?_⟩
    · by_cases ha : i ⊥ ≤ z a <;> by_cases hb : i ⊥ ≤ z b
      · rw [uin a ha, uin b hb, ← hn a ha, ← hn b hb, hi.lt_iff_lt, hi.lt_iff_lt]; exact o1 a b
      · rw [uin a ha, uout b hb]
        exact iff_of_false (fun q => hb (ha.trans q.le)) fun q => hb ((hi.monotone bot_le).trans q.le)
      · rw [uout a ha, uin b hb]
        exact iff_of_true ((not_le.1 ha).trans_le hb) ((not_le.1 ha).trans_le (hi.monotone bot_le))
      · rw [uout a ha, uout b hb]
    · by_cases hb : i ⊥ ≤ z b <;> by_cases hd : i ⊥ ≤ z d
      · by_cases ha : i ⊥ ≤ z a
        · rw [uin a ha, uin b hb, uin d hd, ← hn a ha, ← hn b hb, ← hn d hd, ← hP, ← hP]; exact p1 a b d
        · rw [uout a ha, uin b hb, uin d hd, ← hn b hb, ← hn d hd, low _ (not_le.1 ha), low _ (not_le.1 ha), ← hP, ← hP]
          exact p2 b d
      · rw [uin b hb, uout d hd]
        exact iff_of_false (fun q => notin d hd (inn _ _ _ q (.inl ⟨_, hn b hb⟩)).2)
          fun q => notin d hd (inn _ _ _ q (.inl ⟨_, rfl⟩)).2
      · rw [uout b hb, uin d hd]
        exact iff_of_false (fun q => notin b hb (inn _ _ _ q (.inr ⟨_, hn d hd⟩)).1)
          fun q => notin b hb (inn _ _ _ q (.inr ⟨_, rfl⟩)).1
      · rw [uout b hb, uout d hd]
        by_cases ha : i ⊥ ≤ z a
        · rw [uin a ha]
          exact iff_of_false (fun q => hb (ha.trans (lt _ _ _ q).le))
            fun q => hb ((hi.monotone bot_le).trans (lt _ _ _ q).le)
        · rw [uout a ha]
    · by_cases hb : i ⊥ ≤ z b
      · rw [uin b hb, ← hn b hb]
        by_cases ha : i ⊥ ≤ z a
        · rw [uin a ha]
          rcases eq_or_ne (n a) ⊥ with e | e
          · have e' : z a = i ⊥ := by rw [← hn a ha, e]
            have e2 : W a = ⊥ := (fx a (e ▸ hα)).trans e
            rw [e2, e']
            have := key a b e'.le hb
            rwa [e'] at this
          · have l := bot_lt_iff_ne_bot.2 e
            rw [← hn a ha, ← ih _ (nβ b) _ l, ← ih _ ((Wα b).trans_le αβ) _ ((o3 a).1 l)]
            exact r1 a b
        · rw [uout a ha]; exact key a b (not_le.1 ha).le hb
      · rw [uout b hb]
        by_cases ha : i ⊥ ≤ z a
        · rw [uin a ha]
          exact iff_of_false (fun q => hb (ha.trans (le h q))) fun q => hb ((hi.monotone bot_le).trans (le h q))
        · rw [uout a ha]
    · by_cases ha : i ⊥ ≤ z a
      · rw [uin a ha]; exact hi (Wα a)
      · rw [uout a ha]; exact (not_le.1 ha).trans (hi hα)
    · by_cases ha' : i ⊥ ≤ z a
      · rw [uin a ha', fx a (hi.lt_iff_lt.1 (by rw [hn a ha']; exact ha)), hn a ha']
      · exact uout a ha'
  · intro k
    have αβ : α ≤ β := hi.le_iff_le.1 (le h k)
    refine (hN _ _).2 ⟨αβ, fun A _ z hz => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := ((h _ _).1 k).2 (Option A) (fun | none => i ⊥ | some a => i (z a))
      (fun | none => hi (hα.trans_le αβ) | some a => hi (hz a))
    have w0 : w none = i ⊥ := w3 none (hi hα)
    have o3 : ∀ a, ⊥ < z a ↔ i ⊥ < w (some a) := fun a => by
      have := w1.1 none (some a); rw [w0] at this; exact hi.lt_iff_lt.symm.trans this
    have ge : ∀ a, i ⊥ ≤ w (some a) := fun a => by
      rcases eq_or_ne (z a) ⊥ with e | e
      · have := w3 (some a) (show i (z a) < i α from hi (e ▸ hα))
        rw [this]; exact hi.monotone bot_le
      · exact ((o3 a).1 (bot_lt_iff_ne_bot.2 e)).le
    choose u hu using fun a => conv α _ (ge a) (w2 (some a)).le
    have o4 : ∀ a, ⊥ < z a ↔ ⊥ < u a := fun a => by rw [o3 a, ← hu a, hi.lt_iff_lt]
    have uα : ∀ a, u a < α := fun a => hi.lt_iff_lt.1 (by rw [hu]; exact w2 _)
    have ol : ∀ a b, z a < z b ↔ u a < u b := fun a b => by
      have := w1.1 (some a) (some b); rw [← hu, ← hu, hi.lt_iff_lt, hi.lt_iff_lt] at this; exact this
    refine ⟨u, ⟨ol, fun a b d => ?_, fun a b => ?_⟩, uα, fun a ha => ?_⟩
    · rw [hP, hP, hu, hu, hu]; exact w1.2.1 (some a) (some b) (some d)
    · rcases eq_or_ne (z a) ⊥ with e | e
      · have e2 : u a = ⊥ := by
          by_contra q; exact (bot_lt_iff_ne_bot.1 ((o4 a).2 (bot_lt_iff_ne_bot.2 q))) e
        rw [e, e2, bot_iff hN, bot_iff hN, ← not_iff_not]
        exact (bot_lt_iff_ne_bot.symm.trans (o4 b)).trans bot_lt_iff_ne_bot
      · have l := bot_lt_iff_ne_bot.2 e
        rw [ih _ (hz b) _ l, ih _ ((uα b).trans_le αβ) _ ((o4 a).1 l), hu, hu]
        exact w1.2.2 (some a) (some b)
    · exact hi.injective (by rw [hu]; exact w3 (some a) (hi ha))

/-! ### Growth on marked points only -/

open Tower (Tt Wf Lt On)

/-- At `μ` a value `v` is shown at a marked point beyond a marked point `≥ x`; `x` is marked if `p (κ₀, x) = x`. -/
def Sm (P : M → M → M → Prop) (κ₀ x μ v : M) : Prop :=
  ∃ ξ ξ' y, x ≤ ξ ∧ ξ < ξ' ∧ ξ' < μ ∧ P κ₀ ξ ξ ∧ P κ₀ ξ' ξ' ∧ P ξ μ y ∧ P ξ' μ v ∧ y < v

/-- **Growth on the marked points is enough.** On other `x` nothing is asked of `p (x, y)`. -/
theorem tower_on [WellFoundedLT M] (h : ResP P R) (up : ∀ x y z, P x y z → y ≤ z) {α κ₀ : M}
    (grow : ∀ x x' μ y y', P κ₀ x x → P κ₀ x' x' → x < x' → P x μ y → P x' μ y' → y < y')
    (total : ∀ x μ, P κ₀ x x → P κ₀ μ μ → x < μ → ∃ y, P x μ y)
    (total' : ∀ x x' μ y, P κ₀ x x → P x' μ y → x < x' → ∃ y, P x μ y)
    (big : ∀ m : M, ∃ μ > m, P κ₀ μ μ ∧ ∀ β, μ ≤ β → R μ β)
    (h₀ : ∀ x, κ₀ ≤ x) (h0 : κ₀ < α) (hα : ∀ β, α ≤ β → R α β) (n : ℕ) (hn : 0 < n) :
    ∃ v : Tt → M, (∀ t, Wf n 0 false t → v t < α) ∧ ∀ s t, Wf n 0 false s → Wf n 0 false t → Lt s t → v s < v t := by
  classical
  refine Show.tower_abs (P := Sm P κ₀) (R := R) (fun x y z k => ?_) (fun {z β} hz {S} hS hb => ?_) (fun k k1 k2 => h.mid k k1 k2)
    (fun {z μ} k1 k2 => ?_) (fun m c => ?_) (fun m => ?_) h₀ h0 hα n hn
  · obtain ⟨ξ, ξ', y0, -, -, -, -, -, -, k, -⟩ := k
    exact up _ _ _ k
  · have wt : ∀ a b d : M, ∃ T : Set M, T.Finite ∧ (∀ s ∈ T, s < d) ∧ (Sm P κ₀ a b d → ∃ ξ ∈ T, ∃ ξ' ∈ T, ∃ y ∈ T, κ₀ ∈ T ∧
        a ≤ ξ ∧ ξ < ξ' ∧ ξ' < b ∧ P κ₀ ξ ξ ∧ P κ₀ ξ' ξ' ∧ P ξ b y ∧ P ξ' b d ∧ y < d) := by
      intro a b d
      by_cases k : Sm P κ₀ a b d
      · obtain ⟨ξ, ξ', y, k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
        refine ⟨{ξ, ξ', y, κ₀}, by simp, ?_, fun _ => ⟨ξ, by simp, ξ', by simp, y, by simp, by simp, k1, k2, k3, k4, k5, k6, k7, k8⟩⟩
        rintro s (rfl | rfl | rfl | rfl)
        exacts [(k2.trans k3).trans_le (up _ _ _ k7), k3.trans_le (up _ _ _ k7), k8, (h₀ y).trans_lt k8]
      · exact ⟨∅, Set.finite_empty, by simp, fun q => (k q).elim⟩
    choose W W1 W2 W3 using wt
    obtain ⟨g, g1, g2, g3⟩ := Tower.copy h hz (S := S ∪ ⋃ a ∈ S, ⋃ b ∈ S, ⋃ d ∈ S, W a b d)
      (hS.union (hS.biUnion fun a _ => hS.biUnion fun b _ => hS.biUnion fun d _ => W1 a b d)) (by
        rintro s (hs | hs)
        · exact hb s hs
        · simp only [Set.mem_iUnion] at hs
          obtain ⟨a, _, b, _, d, hd, hs⟩ := hs
          exact (W2 a b d s hs).trans (hb d hd))
    refine ⟨g, ⟨fun a ha b hb => g1.1 a (.inl ha) b (.inl hb), fun a ha b hb d hd k => ?_, fun a ha b hb => g1.2.2 a (.inl ha) b (.inl hb)⟩,
      fun s hs => g2 s (.inl hs), fun s hs => g3 s (.inl hs)⟩
    obtain ⟨ξ, x1, ξ', x2, y, y1, x0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := W3 a b d k
    have mem : ∀ s ∈ W a b d, s ∈ S ∪ ⋃ a ∈ S, ⋃ b ∈ S, ⋃ d ∈ S, W a b d := fun s hs => .inr (by
      simp only [Set.mem_iUnion]; exact ⟨a, ha, b, hb, d, hd, hs⟩)
    have e0 : g κ₀ = κ₀ := g3 _ (mem _ x0) ((h₀ _).trans_lt (g2 _ (mem _ x0)))
    refine ⟨g ξ, g ξ', g y, ?_, g1.1 _ (mem _ x1) _ (mem _ x2) k2, g1.1 _ (mem _ x2) _ (.inl hb) k3, ?_, ?_,
      g1.2.1 _ (mem _ x1) _ (.inl hb) _ (mem _ y1) k6, g1.2.1 _ (mem _ x2) _ (.inl hb) _ (.inl hd) k7, g1.1 _ (mem _ y1) _ (.inl hd) k8⟩
    · rcases k1.lt_or_eq with q | rfl
      · exact (g1.1 _ (.inl ha) _ (mem _ x1) q).le
      · exact le_rfl
    · have := g1.2.1 _ (mem _ x0) _ (mem _ x1) _ (mem _ x1) k4; rwa [e0] at this
    · have := g1.2.1 _ (mem _ x0) _ (mem _ x2) _ (mem _ x2) k5; rwa [e0] at this
  · intro x xz μ₂ zμ y' hy'
    obtain ⟨ν, u, a1, ⟨ξ, ξ', y0, a2, a3, a4, a5, a6, a7, a8, a9⟩, b0⟩ := k1
    have νu := up _ _ _ a8
    have ξμ : ξ < μ := ((a3.trans a4).trans_le νu).trans b0
    obtain ⟨g, g1, g2, g3⟩ := Tower.copy h k2 (S := {x, ξ, κ₀}) (by simp) (by
      rintro s (rfl | rfl | rfl)
      exacts [(xz.trans_le a2).trans ξμ, ξμ, (h₀ _).trans_lt ξμ])
    have e0 : g κ₀ = κ₀ := g3 _ (by simp) ((h₀ x).trans_lt xz)
    have b1 : x < g ξ := by have := g1.1 x (by simp) ξ (by simp) (xz.trans_le a2); rwa [g3 x (by simp) xz] at this
    have b2 : P κ₀ (g ξ) (g ξ) := by have := g1.2.1 κ₀ (by simp) ξ (by simp) ξ (by simp) a5; rwa [e0] at this
    have b3 := g2 ξ (by simp)
    obtain ⟨η, η', y1, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hy'
    obtain ⟨y2, hy2⟩ := total' _ _ _ _ b2 c6 (b3.trans_le c1)
    exact ⟨y1, c8, g ξ, η, y2, b1.le, b3.trans_le c1, c2.trans c3, b2, c4, hy2, c6, grow _ _ _ _ _ b2 c4 (b3.trans_le c1) hy2 c6⟩
  · obtain ⟨ξ, k1, k2, -⟩ := big m
    obtain ⟨ξ', k3, k4, -⟩ := big ξ
    obtain ⟨μ, k5, k6, -⟩ := big (max ξ' c)
    have l := (le_max_left ξ' c).trans_lt k5
    obtain ⟨y, hy⟩ := total ξ μ k2 k6 (k3.trans l)
    obtain ⟨v, hv⟩ := total ξ' μ k4 k6 l
    exact ⟨μ, (le_max_right ξ' c).trans_lt k5, (k1.trans k3).trans l, v, ξ, ξ', y, k1.le, k3, l, k2, k4, hy, hv, grow _ _ _ _ _ k2 k4 k3 hy hv⟩
  · obtain ⟨μ, k1, -, k2⟩ := big m
    exact ⟨μ, k1, k2⟩

/-- `y + f x` for `y ∈ E`, where `f 0 = 0` and `f x = x` for `x ∈ E`; `f` is arbitrary elsewhere, e.g. the last summand of `x`. -/
theorem on_ok (E : Set Ordinal.{0}) (E0 : ∀ y ∈ E, 0 < y) (f : Ordinal.{0} → Ordinal.{0}) (f0 : f 0 = 0) (hf : ∀ x ∈ E, f x = x) :
    let P := Jump.Gr E fun x y => y + f x
    (∀ x, P 0 x x ↔ x ∈ E) ∧ (∀ x y z, P x y z → y ≤ z) ∧
      (∀ x x' μ y y', P 0 x x → P 0 x' x' → x < x' → P x μ y → P x' μ y' → y < y') ∧
      (∀ x μ, P 0 x x → P 0 μ μ → x < μ → ∃ y, P x μ y) ∧ ∀ x x' μ y, P 0 x x → P x' μ y → x < x' → ∃ y, P x μ y := by
  have mk : ∀ x, Jump.Gr E (fun x y => y + f x) 0 x x ↔ x ∈ E := fun x =>
    ⟨fun q => q.2.1, fun q => ⟨E0 x q, q, by show x = x + f 0; rw [f0, add_zero]⟩⟩
  refine ⟨mk, fun x y z q => ?_, fun x x' μ y y' q q' l k k' => ?_, fun x μ _ q' l => ⟨_, l, (mk μ).1 q', rfl⟩,
    fun x x' μ y _ k l => ⟨_, l.trans k.1, k.2.1, rfl⟩⟩
  · rw [q.2.2]; exact le_self_add
  · rw [k.2.2, k'.2.2]
    show μ + f x < μ + f x'
    rw [hf x ((mk x).1 q), hf x' ((mk x').1 q')]; exact (add_lt_add_iff_left μ).2 l

end LogicUnity.CrossRepo.RoadFoothillBase.Region
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Region.closing
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Region.region
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Region.tower_on
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Region.on_ok
