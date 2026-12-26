import LogicUnity.CrossRepo.RoadFoothillsMinimal

/-!
# Copying `N` points at a time is exactly right for pictures with `N + 1` points

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

`ResN N` is resemblance over the order alone, where only sets with at most `N` points above the cut are copied.
`order_few` (in `RoadFoothillsMinimal`) says that every picture with at most `N + 1` points occurs. Here:

* `head_all`: a point that begins a chain of `N` steps `x <₁ x₁ <₁ … <₁ x_N` resembles every later point;
* `sharp`: so there is a picture with `N + 2` points that satisfies the four laws and does not occur.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSharp
open RoadFoothillBase.Jump RoadFoothillsMinimal

variable {N : ℕ} {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R : M → M → Prop}

theorem transN (h : ResN N P R) {α β γ : M} (h1 : R α β) (h2 : R β γ) : R α γ := by
  have c := copN h
  refine (h α γ).2 ⟨(c.le _ _ h1).trans (c.le _ _ h2), fun n z hc hz => ?_⟩
  have card : ∀ (p q : Fin n → Prop), (∀ a, p a → q a) → Nat.card {a // p a} ≤ Nat.card {a // q a} := fun p q hpq =>
    Nat.card_le_card_of_injective (fun a => ⟨a.1, hpq _ a.2⟩) fun a b e => Subtype.ext (congrArg (fun x => x.1) e)
  obtain ⟨w, w1, w2, w3⟩ := ((h β γ).1 h2).2 n z ((card _ _ fun a ha => (c.le _ _ h1).trans ha).trans hc) hz
  obtain ⟨u, u1, u2, u3⟩ := ((h α β).1 h1).2 n w ((card _ _ fun a ha => not_lt.1 fun l => by
    have := w3 a (l.trans_le (c.le _ _ h1)); rw [this] at ha; exact absurd ha (not_le.2 l)).trans hc) w2
  refine ⟨u, ⟨fun a b => (w1.1 a b).trans (u1.1 a b), fun a b d => (w1.2.1 a b d).trans (u1.2.1 a b d),
    fun a b => (w1.2.2 a b).trans (u1.2.2 a b)⟩, u2, fun a ha => ?_⟩
  have e := w3 a (ha.trans_le (c.le _ _ h1))
  rw [u3 a (by rw [e]; exact ha), e]

/-- A point that does not resemble `α` loses at a fixed place below `α`. -/
theorem lostN (h : ResN N P R) {c α : M} (cα : c < α) (k : ¬ R c α) : ∃ m < α, ∀ b, m < b → ¬ R c b := by
  by_contra hn
  push Not at hn
  refine k ((h c α).2 ⟨cα.le, fun n z hc hz => ?_⟩)
  have : ∃ m < α, ∀ a, z a ≤ m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ⟨c, cα, fun a => a.elim0⟩
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      obtain ⟨a, ha⟩ := Finite.exists_max z
      exact ⟨z a, hz a, ha⟩
  obtain ⟨m, m1, m2⟩ := this
  obtain ⟨b, b1, b2⟩ := hn m m1
  exact ((h c b).1 b2).2 n z hc fun a => (m2 a).trans_lt b1

variable [WellFoundedLT M]

/-- Over the order alone a covering beyond every point below `α` is enough for an exact copy. -/
theorem from_covering {R : M → M → Prop} (h : ResN N (fun _ _ _ => False) R) {α β : M} (n : ℕ) (z : Fin n → M)
    (hc : Nat.card {a // α ≤ z a} ≤ N) (hz : ∀ a, z a < β) (hα : ∀ γ, α ≤ γ → γ < β → R α γ)
    (cov : ∀ ξ < α, ∃ w : Fin n → M, (∀ a, α ≤ z a → ξ < w a ∧ w a < α) ∧
      ∀ a b, α ≤ z a → (z a < z b → w a < w b) ∧ (z a = z b → w a = w b) ∧ (R (z a) (z b) → R (w a) (w b))) (h0 : ∃ ξ, ξ < α) :
    ∃ w, Cp (fun _ _ _ => False) R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a := by
  classical
  have c := copN h
  -- a place beyond the parameters and their losses
  have hξ : ∃ ξ < α, ∀ a, z a < α → z a ≤ ξ ∧ (¬ R (z a) α → ∀ b, ξ < b → ¬ R (z a) b) := by
    have : ∀ a, ∃ ξ < α, z a < α → z a ≤ ξ ∧ (¬ R (z a) α → ∀ b, ξ < b → ¬ R (z a) b) := fun a => by
      by_cases ha : z a < α
      · by_cases hR : R (z a) α
        · exact ⟨z a, ha, fun _ => ⟨le_rfl, fun k => absurd hR k⟩⟩
        · obtain ⟨m, m1, m2⟩ := lostN h ha hR
          exact ⟨max m (z a), max_lt m1 ha, fun _ => ⟨le_max_right _ _, fun _ b hb => m2 b ((le_max_left _ _).trans_lt hb)⟩⟩
      · obtain ⟨ξ, k⟩ := h0; exact ⟨ξ, k, fun l => absurd l ha⟩
    choose f f1 f2 using this
    obtain ⟨ξ₀, k₀⟩ := h0
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ⟨ξ₀, k₀, fun a => a.elim0⟩
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      obtain ⟨m, hm⟩ := Finite.exists_max f
      exact ⟨f m, f1 m, fun a ha => ⟨(f2 a ha).1.trans (hm a), fun k b hb => (f2 a ha).2 k b ((hm a).trans_lt hb)⟩⟩
  obtain ⟨ξ, ξα, hξ⟩ := hξ
  let S : Set (Fin n → M) := {w | (∀ a, z a < α → w a = z a) ∧ (∀ a, α ≤ z a → ξ < w a ∧ w a < α) ∧
    ∀ a b, (z a < z b → w a < w b) ∧ (z a = z b → w a = w b) ∧ (R (z a) (z b) → R (w a) (w b))}
  have hS : S.Nonempty := by
    obtain ⟨w, w1, w2⟩ := cov ξ ξα
    let v : Fin n → M := fun a => if z a < α then z a else w a
    have v1 : ∀ a, z a < α → v a = z a := fun a ha => if_pos ha
    have v2 : ∀ a, α ≤ z a → v a = w a := fun a ha => if_neg (not_lt.2 ha)
    refine ⟨v, v1, fun a ha => by rw [v2 a ha]; exact w1 a ha, fun a b => ?_⟩
    rcases lt_or_ge (z a) α with ha | ha
    · rcases lt_or_ge (z b) α with hb | hb
      · rw [v1 a ha, v1 b hb]; exact ⟨id, id, id⟩
      · rw [v1 a ha, v2 b hb]
        have l := (hξ a ha).1.trans_lt (w1 b hb).1
        refine ⟨fun _ => l, fun e => absurd (e ▸ ha) (not_lt.2 hb), fun k => ?_⟩
        exact c.mid _ _ _ (c.mid _ _ _ k ha.le hb) l.le (w1 b hb).2.le
    · rcases lt_or_ge (z b) α with hb | hb
      · have l := hb.trans_le ha
        exact ⟨fun k => absurd k (not_lt.2 l.le), fun e => absurd e l.ne', fun k => absurd (c.le _ _ k) (not_le.2 l)⟩
      · rw [v2 a ha, v2 b hb]; exact w2 a b ha
  obtain ⟨w, ⟨w1, w2, w3⟩, hmin⟩ := (wellFounded_lt (α := Fin n → M)).has_min S hS
  have wlt : ∀ a b, z a < z b ↔ w a < w b := fun a b => ⟨(w3 a b).1, fun l => by
    rcases lt_trichotomy (z a) (z b) with k | k | k
    · exact k
    · exact absurd ((w3 a b).2.1 k) l.ne
    · exact absurd ((w3 b a).1 k) (not_lt.2 l.le)⟩
  have wle : ∀ a b, z a ≤ z b → w a ≤ w b := fun a b l => not_lt.1 fun k => not_lt.2 l ((wlt b a).2 k)
  have wα : ∀ a, w a < α := fun a => by
    rcases lt_or_ge (z a) α with ha | ha
    · rw [w1 a ha]; exact ha
    · exact (w2 a ha).2
  refine ⟨w, ⟨wlt, fun _ _ _ => Iff.rfl, fun p y => ⟨(w3 p y).2.2, fun hR => ?_⟩⟩, wα, w1⟩
  by_contra hn
  have zpy : z p < z y := by
    refine lt_of_le_of_ne (not_lt.1 fun l => absurd (c.le _ _ hR) (not_le.2 ((w3 y p).1 l))) fun e => hn ?_
    rw [e]; exact c.refl _
  rcases lt_or_ge (z p) α with hp | hp
  · -- a parameter
    rcases lt_or_ge (z y) α with hy | hy
    · rw [w1 p hp, w1 y hy] at hR; exact hn hR
    · rw [w1 p hp] at hR
      by_cases k : R (z p) α
      · exact hn (transN h k (hα _ hy (hz y)))
      · exact (hξ p hp).2 k _ (w2 y hy).1 hR
  -- the first point that `z p` does not reach
  obtain ⟨_, ⟨⟨u, rfl⟩, pu, hu⟩, umin⟩ := (wellFounded_lt (α := M)).has_min {x | (∃ u, z u = x) ∧ z p < x ∧ ¬ R (z p) x}
    ⟨z y, ⟨y, rfl⟩, zpy, hn⟩
  have uy : z u ≤ z y := not_lt.1 (umin _ ⟨⟨y, rfl⟩, zpy, hn⟩)
  have hRu : R (w p) (w u) := c.mid _ _ _ hR ((w3 p u).1 pu).le (wle _ _ uy)
  have reach : ∀ a, z p ≤ z a → z a < z u → R (z p) (z a) := fun a h1 h2 => by
    by_contra k
    rcases h1.eq_or_lt with e | l
    · exact k (e ▸ c.refl _)
    · exact umin _ ⟨⟨a, rfl⟩, l, k⟩ h2
  let q : Fin (n + 1) → M := Fin.cons ξ fun a => if z a < z u then w a else w p
  have qlt : ∀ a, q a < w u := fun a => by
    refine Fin.cases ((w2 p hp).1.trans ((w3 p u).1 pu)) (fun a => ?_) a
    simp only [q, Fin.cons_succ]
    split_ifs with l
    · exact (w3 a u).1 l
    · exact (w3 p u).1 pu
  have qc : Nat.card {a // w p ≤ q a} ≤ N := by
    refine le_trans ?_ hc
    have key : ∀ a : {a // w p ≤ q a}, ∃ b : {a // α ≤ z a}, a.1 = b.1.succ := by
      rintro ⟨a, ha⟩
      revert ha
      refine Fin.cases (fun ha => absurd ha (not_le.2 (w2 p hp).1)) (fun a ha => ?_) a
      refine ⟨⟨a, ?_⟩, rfl⟩
      simp only [q, Fin.cons_succ] at ha
      split_ifs at ha with l
      · refine hp.trans (not_lt.1 fun k => absurd ha (not_le.2 ((w3 a p).1 k)))
      · exact hp.trans (pu.le.trans (not_lt.1 l))
    choose f hf using key
    exact Nat.card_le_card_of_injective f fun a b e => Subtype.ext (by rw [hf a, hf b, e])
  obtain ⟨v, v1, v2, v3⟩ := ((h _ _).1 hRu).2 _ q qc qlt
  have q0 : v 0 = ξ := v3 0 (w2 p hp).1
  have qs : ∀ a, z a < z u → q a.succ = w a := fun a l => by simp [q, l]
  let g : Fin n → M := fun a => if z a < z u then v a.succ else w a
  have g1 : ∀ a, z a < z u → g a = v a.succ := fun a l => if_pos l
  have g2 : ∀ a, z u ≤ z a → g a = w a := fun a l => if_neg (not_lt.2 l)
  have low : ∀ a, z a < z p → g a = w a := fun a l => by
    rw [g1 a (l.trans pu), v3 a.succ (by rw [qs a (l.trans pu)]; exact (w3 a p).1 l), qs a (l.trans pu)]
  have gle : ∀ a, g a ≤ w a := fun a => by
    rcases lt_or_ge (z a) (z u) with l | l
    · rcases lt_or_ge (z a) (z p) with k | k
      · exact (low a k).le
      · rw [g1 a l]; exact (v2 _).le.trans (wle _ _ k)
    · exact (g2 a l).le
  have glt : ∀ a b, z a < z b → g a < g b := fun a b l => by
    rcases lt_or_ge (z b) (z u) with hb | hb
    · rw [g1 a (l.trans hb), g1 b hb, ← v1.1, qs a (l.trans hb), qs b hb]; exact (w3 a b).1 l
    · rw [g2 b hb]; exact (gle a).trans_lt ((w3 a b).1 l)
  refine hmin g ⟨fun a ha => ?_, fun a ha => ⟨?_, (gle a).trans_lt (w2 a ha).2⟩, fun a b => ⟨glt a b, fun e => ?_, fun k => ?_⟩⟩
    (Pi.lt_def.2 ⟨gle, p, by rw [g1 p pu]; exact v2 _⟩)
  · rw [low a (ha.trans_le hp), w1 a ha]
  · rcases lt_or_ge (z a) (z u) with l | l
    · rw [g1 a l, ← q0, ← v1.1, qs a l]; exact (w2 a ha).1
    · rw [g2 a l]; exact (w2 a ha).1
  · have e' := (w3 a b).2.1 e
    rcases lt_or_ge (z a) (z u) with l | l
    · rw [g1 a l, g1 b (e ▸ l)]
      exact v1.eq (by rw [qs a l, qs b (e ▸ l), e'])
    · rw [g2 a l, g2 b (e ▸ l), e']
  · have k' := (w3 a b).2.2 k
    rcases (c.le _ _ k).eq_or_lt with e | l
    · have : g a = g b := le_antisymm (not_lt.1 fun hh => ?_) (not_lt.1 fun hh => ?_)
      · rw [this]; exact c.refl _
      all_goals
        have e' := (w3 a b).2.1 e
        rcases lt_or_ge (z a) (z u) with l | l
        · rw [g1 a l, g1 b (e ▸ l), v1.eq (show q a.succ = q b.succ by rw [qs a l, qs b (e ▸ l), e'])] at hh
          exact lt_irrefl _ hh
        · rw [g2 a l, g2 b (e ▸ l), e'] at hh; exact lt_irrefl _ hh
    rcases lt_or_ge (z b) (z u) with hb | hb
    · rw [g1 a (l.trans hb), g1 b hb, ← v1.2.2, qs a (l.trans hb), qs b hb]; exact k'
    · have gb : g a ≤ g b := (glt a b l).le
      have done : g a = w a → R (g a) (g b) := fun e => by
        rw [e] at gb ⊢; exact c.mid _ _ _ k' gb (gle b)
      rcases lt_or_ge (z a) (z u) with ha | ha
      · rcases lt_or_ge (z a) (z p) with hap | hap
        · exact done (low a hap)
        · exact absurd (c.mid _ _ _ (transN h (reach a hap ha) k) pu.le hb) hu
      · exact done (g2 a ha)

/-- `x` begins a chain of `d` steps. -/
def Head (R : M → M → Prop) : ℕ → M → Prop
  | 0, _ => True
  | d + 1, x => ∃ y, x < y ∧ R x y ∧ Head R d y

omit [WellFoundedLT M] in
/-- Below the beginning of a chain of `d` steps, chains with `d` points occur beyond every point. -/
theorem chains (h : ResN N P R) : ∀ d ≤ N, ∀ x, Head R d x → ∀ ξ < x, ∃ w : Fin d → M, StrictMono w ∧
    (∀ i, ξ < w i ∧ w i < x) ∧ ∀ i j, i ≤ j → R (w i) (w j) := by
  have c := copN h
  intro d
  induction d with
  | zero => exact fun _ _ _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ d ih =>
    rintro hd x ⟨y, xy, hxy, hy⟩ ξ hξ
    obtain ⟨w, w1, w2, w3⟩ := ih (by omega) y hy x xy
    let q : Fin (d + 2) → M := Fin.cons ξ (Fin.cons x w)
    have hc : Nat.card {a // x ≤ q a} ≤ N := by
      have key : ∀ a : {a // x ≤ q a}, ∃ b : Fin (d + 1), a.1 = b.succ := by
        rintro ⟨a, ha⟩; revert ha
        exact Fin.cases (fun ha => absurd ha (not_le.2 hξ)) (fun a _ => ⟨a, rfl⟩) a
      choose f hf using key
      refine (Nat.card_le_card_of_injective f fun a b e => Subtype.ext (by rw [hf a, hf b, e])).trans ?_
      simpa using hd
    obtain ⟨v, v1, v2, v3⟩ := ((h _ _).1 hxy).2 _ q hc fun a => by
      refine Fin.cases (hξ.trans xy) (fun a => Fin.cases xy (fun a => (w2 a).2) a) a
    have v0 : v 0 = ξ := v3 0 hξ
    refine ⟨fun i => v i.succ, fun i j hij => (v1.1 _ _).1 ?_, fun i => ⟨?_, v2 _⟩, fun i j hij => (v1.2.2 _ _).1 ?_⟩
    · show (Fin.cons x w : Fin (d + 1) → M) i < (Fin.cons x w : Fin (d + 1) → M) j
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact absurd hij (lt_irrefl _)
      · exact (w2 j).1
      · exact absurd hij (by simp)
      · exact w1 (Fin.succ_lt_succ_iff.1 hij)
    · have : v 0 < v i.succ := (v1.1 _ _).1 (by
        show ξ < (Fin.cons x w : Fin (d + 1) → M) i
        exact Fin.cases hξ (fun i => hξ.trans (w2 i).1) i)
      rwa [v0] at this
    · show R ((Fin.cons x w : Fin (d + 1) → M) i) ((Fin.cons x w : Fin (d + 1) → M) j)
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact c.refl _
      · exact c.mid _ _ _ hxy (w2 j).1.le (w2 j).2.le
      · exact absurd hij (by simp)
      · exact w3 _ _ (Fin.succ_le_succ_iff.1 hij)

/-- **A point that begins a chain of `N` steps resembles every later point.** -/
theorem head_all {R : M → M → Prop} (h : ResN N (fun _ _ _ => False) R) {x : M} (hx : Head R N x) (h0 : ∃ ξ, ξ < x) :
    ∀ β, x ≤ β → R x β := by
  classical
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    intro hβ
    refine (h x β).2 ⟨hβ, fun n z hc hz => from_covering h n z hc hz (fun γ h1 h2 => ih γ h2 h1) (fun ξ hξ => ?_) h0⟩
    obtain ⟨w, w1, w2, w3⟩ := chains h N le_rfl x hx ξ hξ
    -- the place of a point among the values above the cut
    let T : Finset M := (Finset.univ.filter fun a => x ≤ z a).image z
    let r : Fin n → ℕ := fun a => (T.filter (· < z a)).card
    have hT : T.card ≤ N := by
      refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) hc)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have mem : ∀ a, x ≤ z a → z a ∈ T := fun a ha => Finset.mem_image_of_mem _ (by simp [ha])
    have rlt : ∀ a b, x ≤ z a → z a < z b → r a < r b := fun a b ha l => Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun q hq => by
        simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.trans l⟩).2
        ⟨z a, Finset.mem_filter.2 ⟨mem a ha, l⟩, fun k => lt_irrefl _ (Finset.mem_filter.1 k).2⟩)
    have rN : ∀ a, x ≤ z a → r a < N := fun a ha => lt_of_lt_of_le (Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨z a, mem a ha, by simp⟩)) hT
    have re : ∀ a b, z a = z b → r a = r b := fun a b e => by simp only [r, e]
    let v : Fin n → M := fun a => if ha : r a < N then w ⟨r a, ha⟩ else x
    have hv : ∀ a (ha : x ≤ z a), v a = w ⟨r a, rN a ha⟩ := fun a ha => dif_pos (rN a ha)
    refine ⟨v, fun a ha => by rw [hv a ha]; exact w2 _, fun a b ha => ⟨fun l => ?_, fun e => ?_, fun k => ?_⟩⟩
    · rw [hv a ha, hv b (ha.trans l.le)]; exact w1 (rlt a b ha l)
    · simp only [v, re a b e]
    · have l := (copN h).le _ _ k
      rw [hv a ha, hv b (ha.trans l)]
      refine w3 _ _ ?_
      rcases l.eq_or_lt with e | l
      · exact (re a b e).le
      · exact (rlt a b ha l).le

/-- **Not every picture with `N + 2` points occurs**: a chain of `N + 1` points, and then a point that its first point does
not reach. Together with `order_few`: copying `N` points is exactly right for pictures with `N + 1` points. -/
theorem sharp (hN : 0 < N) {R : M → M → Prop} (h : ResN N (fun _ _ _ => False) R) :
    ∃ r : Fin (N + 2) → Fin (N + 2) → Prop, Laws r ∧ ¬ ∃ f : Fin (N + 2) → M, StrictMono f ∧ ∀ p y, r p y ↔ R (f p) (f y) := by
  refine ⟨fun i j => i = j ∨ (i ≤ j ∧ j.1 ≤ N), ⟨fun _ => .inl rfl, ?_, ?_, ?_⟩, ?_⟩
  · rintro x y (rfl | h); exacts [le_rfl, h.1]
  · rintro x y z (rfl | h1) (rfl | h2)
    exacts [.inl rfl, .inr h2, .inr h1, .inr ⟨h1.1.trans h2.1, h2.2⟩]
  · rintro x y z (rfl | h1) h2 h3
    · exact .inl (le_antisymm h2 h3)
    · exact .inr ⟨h2, (show y.1 ≤ z.1 from h3).trans h1.2⟩
  rintro ⟨f, hf, hr⟩
  have hd : ∀ d (i : ℕ) (hi : i + d = N), Head R d (f ⟨i, by omega⟩) := by
    intro d
    induction d with
    | zero => exact fun _ _ => trivial
    | succ d ih =>
      intro i hi
      refine ⟨f ⟨i + 1, by omega⟩, hf (by simp), (hr _ _).1 (.inr ⟨by simp [Fin.le_def], ?_⟩), ih (i + 1) (by omega)⟩
      simp; omega
  have h1 : R (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := (hr _ _).1 (.inr ⟨by simp, by simpa using Nat.succ_le_of_lt hN⟩)
  have l1 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp)
  have h0 : ∃ ξ, ξ < f ⟨0, by omega⟩ := by
    obtain ⟨w, -, w2, -⟩ := ((h _ _).1 h1).2 1 (fun _ => f ⟨0, by omega⟩)
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simpa using Nat.succ_le_of_lt hN)) fun _ => l1
    exact ⟨w 0, w2 0⟩
  have h2 := head_all h (hd N 0 (by omega)) h0 (f ⟨N + 1, by omega⟩) (hf.monotone (by simp))
  rcases (hr _ _).2 h2 with e | ⟨-, e⟩
  · simp [Fin.ext_iff] at e
  · simp at e

#print axioms sharp
end LogicUnity.CrossRepo.RoadFoothillsSharp
