import LogicUnity.CrossRepo.RoadFoothillBaseChain

/-!
# The base with marks: all places at which a power can lose

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `past_gap`: a power that reaches a code of block `a` reaches the end of block `a`.
* `loss_at`: the first point that the power of block `c` does not reach is a value `v a x` with a label `0 < x < a`, or the mark `w a`, or
  a free point `z a 0 d` of the first gap, or the first point `v (b+1) 0` of a next block. No other point is a first loss: not the
  codes, not the later free points, not `n a`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Region (lost bot_iff)
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- Who reaches a code reaches the end of its block. -/
theorem past_gap [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {p : Pt G} {a x : Ordinal.{0}} (x0 : x ≠ 0) (k : Q R p (z a x ⊥)) :
    Q R p (n a) := by
  obtain ⟨_, hx, _⟩ := id k
  exact Q_trans h k (code_end h hS hx x0)

/-- A first loss has a point immediately before it. -/
theorem loss_pred (h : ResP PM R) {c u : Pt G} (hc : ok c) (hu : ok u) (cu : c < u) (nu : ¬ Q R c u)
    (first : ∀ q, ok q → c ≤ q → q < u → Q R c q) : ∃ m, ok m ∧ c ≤ m ∧ m < u ∧ ∀ q, ok q → m < q → u ≤ q := by
  obtain ⟨⟨m, hm⟩, m1, m2⟩ := lost h (c := ⟨c, hc⟩) (α := ⟨u, hu⟩) cu fun k => nu ⟨_, _, k⟩
  have m1 : m < u := m1
  have cm : c ≤ m := by
    by_contra q
    exact m2 ⟨c, hc⟩ (not_le.1 q) (Region.refl h _)
  refine ⟨m, hm, cm, m1, fun q hq l => ?_⟩
  by_contra k
  obtain ⟨_, _, r⟩ := first q hq (cm.trans l.le) (not_le.1 k)
  exact m2 ⟨q, hq⟩ l r

/-- Codes and the end of a block have no point immediately before them. -/
theorem free_lim (hS : Gap S) {a : Ordinal.{0}} {m u : Pt G} (hm : ok m) (un : u ≤ n a) (lu : z a 0 ⊥ < u) (mu : m < u)
    (up : ∀ y (e : G), z a y e < u → ∀ e', z a y e' < u) : ∃ q, ok q ∧ m < q ∧ q < u := by
  rcases lt_or_ge m (z a 0 ⊥) with l | l
  · exact ⟨_, show ok (z a 0 ⊥ : Pt G) from zero_le, l, lu⟩
  · obtain ⟨y, e, rfl⟩ := zone l (mu.trans_le un)
    obtain ⟨f, -, f2, -⟩ := hS.all (ι := PUnit) (r := fun _ _ => True) ⟨fun _ => trivial, fun _ _ _ => le_rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩ e
    exact ⟨z a y (f ⟨⟩), hm, lt_def.2 (by simpa using f2 ⟨⟩), up y e mu _⟩

/-- **All places of a first loss.** -/
theorem loss_at [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {c : Ordinal.{0}} {u : Pt G} (hu : ok u) (cu : v c 0 < u)
    (nu : ¬ Q R (v c 0) u) (first : ∀ q, ok q → v c 0 ≤ q → q < u → Q R (v c 0) q) :
    (∃ a x, x ≠ 0 ∧ x < a ∧ u = v a x) ∨ (∃ a, u = w a) ∨ (∃ a d, u = z a 0 d) ∨ ∃ b, u = v (Order.succ b) 0 := by
  obtain ⟨m, hm, cm, mu, next⟩ := loss_pred h (show ok (v c 0 : Pt G) from .inl rfl) hu cu nu first
  have cb : c ≤ blk u := v_le.1 cu.le
  -- the code of label 1 is not below `u`
  have no : ∀ x, x ≠ 0 → x ≤ blk u → z (blk u) x ⊥ < u → False := fun x x0 hx l =>
    nu (Q_mid h (past_gap h hS x0 (first _ hx (v_le.2 cb) l)) hu cu.le (le_n.2 le_rfl))
  cases u with
  | v a x =>
    rcases eq_or_ne x 0 with rfl | hx
    · have l : blk m < a := lt_v.1 mu
      refine .inr (.inr (.inr ⟨blk m, ?_⟩))
      have : a ≤ Order.succ (blk m) := by
        by_contra q
        have := next (v (Order.succ (blk m)) 0) (.inl rfl) (lt_of_blk (Order.lt_succ _))
        exact q (v_le.1 this)
      rw [le_antisymm this (Order.succ_le_of_lt l)]
    · exact .inl ⟨a, x, hx, hu.resolve_left hx, rfl⟩
  | w a => exact .inr (.inl ⟨a, rfl⟩)
  | z a x d =>
    have hx : x ≤ a := hu
    rcases eq_or_ne x 0 with rfl | x0
    · exact .inr (.inr (.inl ⟨a, d, rfl⟩))
    · exfalso
      by_cases hd : d = ⊥
      · subst hd
        obtain ⟨q, hq, l1, l2⟩ := free_lim hS (a := a) (u := z a x ⊥) hm (le_n.2 le_rfl) (lt_def.2 (by simp [pos_iff_ne_zero, x0])) mu
          fun y e l e' => lt_def.2 (by rw [lt_def] at l; simpa using l)
        exact (next q hq l1).not_gt l2
      · exact no x x0 hx (lt_def.2 (by simpa using bot_lt_iff_ne_bot.2 hd))
  | n a =>
    exfalso
    obtain ⟨q, hq, l1, l2⟩ := free_lim hS (a := a) (u := n a) hm le_rfl (lt_def.2 (by simp)) mu fun y e l e' => lt_def.2 (by simp)
    exact (next q hq l1).not_gt l2

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
