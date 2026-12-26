import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A tie read off normal forms is seen soon or never

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

Every ordinal is written with `0`, `ω^a + b` and epsilon numbers (`rep`). A relation `T x y` is *read off normal forms*
(`Nf T`) if it does not change when the epsilon numbers in the names of `x` and `y` are replaced by others in the same order.
Read `T x y` as "the label of `x` is shown at `y`".

* `soon`: if `T x y₀` holds for one `y₀` beyond the next epsilon number after `x`, then `T x y` holds for some `y` between `μ` and
  the second epsilon number after `μ`, for each `μ` with infinitely many epsilon numbers between `x` and `μ`.
* `short`: an unbounded class of this kind has a point between `μ` and the second epsilon number after `μ`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Short

open Ordinal

/-- Names: an epsilon number, `0`, or `ω^a + b`. -/
inductive Nm
  | ep (x : Ordinal.{0})
  | zero
  | cons (a b : Nm)

/-- The value, if each epsilon number `x` is replaced by `j x`. -/
noncomputable def ev (j : Ordinal.{0} → Ordinal.{0}) : Nm → Ordinal.{0}
  | .ep x => j x
  | .zero => 0
  | .cons a b => ω ^ ev j a + ev j b

def lv : Nm → Set Ordinal.{0}
  | .ep x => {x}
  | .zero => ∅
  | .cons a b => lv a ∪ lv b

def Ep (x : Ordinal.{0}) : Prop := ω ^ x = x

theorem lv_fin : ∀ t, (lv t).Finite
  | .ep _ => Set.finite_singleton _
  | .zero => Set.finite_empty
  | .cons a b => (lv_fin a).union (lv_fin b)

/-- Every ordinal has a name. -/
theorem rep (α : Ordinal.{0}) : ∃ t, ev id t = α ∧ ∀ x ∈ lv t, Ep x := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  by_cases h0 : α = 0
  · exact ⟨.zero, h0.symm, by simp [lv]⟩
  by_cases he : Ep α
  · exact ⟨.ep α, rfl, by simp [lv, he]⟩
  have l1 : ω ^ log ω α ≤ α := opow_log_le_self ω h0
  have l2 : log ω α < α := by
    rcases (right_le_opow (log ω α) one_lt_omega0).trans l1 |>.lt_or_eq with l | l
    · exact l
    · exact absurd (le_antisymm (by rw [l] at l1; exact l1) (right_le_opow α one_lt_omega0)) he
  obtain ⟨b, hb⟩ : ∃ b, α = ω ^ log ω α + b := ⟨α - ω ^ log ω α, (Ordinal.add_sub_cancel_of_le l1).symm⟩
  rcases (show b ≤ α by conv_rhs => rw [hb]
                        exact le_add_self).lt_or_eq with bl | be
  · obtain ⟨t1, e1, k1⟩ := ih _ l2
    obtain ⟨t2, e2, k2⟩ := ih b bl
    exact ⟨.cons t1 t2, by simp only [ev]; rw [e1, e2, ← hb], fun x hx => hx.elim (k1 x) (k2 x)⟩
  · -- `ω^a + α = α` would give `ω^(a+1) ≤ α`
    exfalso
    rw [be] at hb
    have : ω ^ log ω α * ω ≤ α := add_eq_right_iff_mul_omega0_le.1 hb.symm
    rw [← opow_succ] at this
    exact (lt_opow_succ_log_self one_lt_omega0 α).not_ge this

/-- A relation is read off normal forms if it does not depend on which epsilon numbers occur, only on their order. -/
def Nf (T : Ordinal.{0} → Ordinal.{0} → Prop) : Prop := ∀ (s t : Nm) (j : Ordinal.{0} → Ordinal.{0}),
  (∀ x ∈ lv s ∪ lv t, Ep x ∧ Ep (j x)) → StrictMonoOn j (lv s ∪ lv t) → (T (ev id s) (ev id t) ↔ T (ev j s) (ev j t))

theorem ev_ge (j : Ordinal.{0} → Ordinal.{0}) : ∀ t, ∀ x ∈ lv t, j x ≤ ev j t
  | .ep y, x, h => by simp only [lv, Set.mem_singleton_iff] at h; subst h; exact le_rfl
  | .zero, x, h => by simp [lv] at h
  | .cons a b, x, h => by
    rcases h with h | h
    · exact ((ev_ge j a x h).trans (right_le_opow _ one_lt_omega0)).trans le_self_add
    · exact (ev_ge j b x h).trans le_add_self

theorem ev_lt {δ : Ordinal.{0}} (hδ : Ep δ) (δ0 : 0 < δ) (j : Ordinal.{0} → Ordinal.{0}) : ∀ t, (∀ x ∈ lv t, j x < δ) → ev j t < δ
  | .ep y, h => h y rfl
  | .zero, _ => δ0
  | .cons a b, h => by
    have h1 := ev_lt hδ δ0 j a fun x hx => h x (.inl hx)
    have h2 := ev_lt hδ δ0 j b fun x hx => h x (.inr hx)
    have h3 : ω ^ ev j a < δ := by
      have : ω ^ ev j a < ω ^ δ := (opow_lt_opow_iff_right one_lt_omega0).2 h1
      rwa [hδ] at this
    have p := isPrincipal_add_omega0_opow δ
    rw [hδ] at p
    exact p h3 h2

theorem ev_congr {j j' : Ordinal.{0} → Ordinal.{0}} : ∀ t, (∀ x ∈ lv t, j x = j' x) → ev j t = ev j' t
  | .ep y, h => h y rfl
  | .zero, _ => rfl
  | .cons a b, h => by
    simp only [ev]; rw [ev_congr a fun x hx => h x (.inl hx), ev_congr b fun x hx => h x (.inr hx)]

/-- **What is seen late is seen soon, and again and again.** Let `T x y` be read off normal forms, and let it hold for one `y₀`
beyond an epsilon number `e 0 > x`. If there are infinitely many epsilon numbers between `x` and `μ`, then `T x y` holds for
some `y` between `μ` and the second epsilon number after `μ`. -/
theorem soon {T : Ordinal.{0} → Ordinal.{0} → Prop} (hT : Nf T) {x y₀ μ δ₁ δ₂ : Ordinal.{0}} (h1 : Ep δ₁) (h2 : Ep δ₂)
    (l1 : μ < δ₁) (l2 : δ₁ < δ₂) (e : ℕ → Ordinal.{0}) (em : StrictMono e) (ee : ∀ n, Ep (e n)) (eμ : ∀ n, e n ≤ μ)
    (xe : x < e 0) (ye : e 0 ≤ y₀) (h : T x y₀) : ∃ y, T x y ∧ μ < y ∧ y < δ₂ := by
  classical
  obtain ⟨s, rfl, hs⟩ := rep x
  obtain ⟨t, rfl, ht⟩ := rep y₀
  have sl : ∀ z ∈ lv s, z ≤ ev id s := ev_ge id s
  have ne : (lv t \ Set.Iic (ev id s)).Nonempty := by
    by_contra q
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at q
    exact (ev_lt (ee 0) ((zero_le).trans_lt xe) id t fun z hz => (q hz).trans_lt xe).not_ge ye
  obtain ⟨m, ⟨mt, mx⟩, hm⟩ := Set.exists_max_image _ id ((lv_fin t).sdiff) ne
  have mx : ev id s < m := not_le.1 mx
  let c : Ordinal.{0} → ℕ := fun z => ((lv_fin t).toFinset.filter fun z' => ev id s < z' ∧ z' < z).card
  let j : Ordinal.{0} → Ordinal.{0} := fun z => if z ≤ ev id s then z else if z = m then δ₁ else e (c z)
  have j0 : ∀ z, z ≤ ev id s → j z = z := fun z hz => if_pos hz
  have j1 : j m = δ₁ := by simp only [j, if_neg (not_le.2 mx), if_true]
  have j2 : ∀ z, ev id s < z → z ≠ m → j z = e (c z) := fun z hz hz' => by simp only [j, if_neg (not_le.2 hz), if_neg hz']
  have mem : ∀ z ∈ lv s ∪ lv t, ev id s < z → z ∈ lv t := fun z hz l => hz.resolve_left fun q => (sl z q).not_gt l
  have hj : StrictMonoOn j (lv s ∪ lv t) := fun z hz z' hz' l => by
    rcases le_or_gt z' (ev id s) with q' | q'
    · rw [j0 z (l.le.trans q'), j0 z' q']; exact l
    have zt' := mem z' hz' q'
    have big : e 0 ≤ j z' := by
      by_cases q : z' = m
      · rw [q, j1]; exact (eμ 0).trans l1.le
      · rw [j2 z' q' q]; exact em.monotone (Nat.zero_le _)
    rcases le_or_gt z (ev id s) with q | q
    · rw [j0 z q]; exact (q.trans_lt xe).trans_le big
    have zt := mem z hz q
    have zm : z ≠ m := (l.trans_le (hm z' ⟨zt', not_le.2 q'⟩)).ne
    rw [j2 z q zm]
    by_cases r : z' = m
    · rw [r, j1]; exact (eμ _).trans_lt l1
    · rw [j2 z' q' r]
      refine em (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨z, by simp [zt, l, q], by simp⟩))
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, ha.2.2.trans l⟩
  have je : ∀ z, Ep z → Ep (j z) := fun z hz => by
    rcases le_or_gt z (ev id s) with q | q
    · rw [j0 z q]; exact hz
    by_cases r : z = m
    · rw [r, j1]; exact h1
    · rw [j2 z q r]; exact ee _
  have k := (hT s t j (fun z hz => ⟨hz.elim (hs z) (ht z), je z (hz.elim (hs z) (ht z))⟩) hj).1 h
  rw [ev_congr s (j' := id) fun z hz => j0 z (sl z hz)] at k
  refine ⟨ev j t, k, l1.trans_le (j1 ▸ ev_ge j t m mt), ev_lt h2 ((zero_le).trans_lt l2) j t fun z _ => ?_⟩
  rcases le_or_gt z (ev id s) with q | q
  · rw [j0 z q]; exact (q.trans_lt xe).trans_le ((eμ 0).trans (l1.le.trans l2.le))
  by_cases r : z = m
  · rw [r, j1]; exact l2
  · rw [j2 z q r]; exact (eμ _).trans_lt (l1.trans l2)

/-- **Classes read off normal forms have short blocks.** -/
theorem short {D : Set Ordinal.{0}} (hD : Nf fun _ y => y ∈ D) (ub : ∀ m, ∃ y ∈ D, m < y) {μ δ₁ δ₂ : Ordinal.{0}} (h1 : Ep δ₁)
    (h2 : Ep δ₂) (l1 : μ < δ₁) (l2 : δ₁ < δ₂) (e : ℕ → Ordinal.{0}) (em : StrictMono e) (ee : ∀ n, Ep (e n)) (eμ : ∀ n, e n ≤ μ) :
    ∃ y ∈ D, μ < y ∧ y < δ₂ := by
  obtain ⟨y, yD, hy⟩ := ub (e 0)
  have p0 : 0 < e 0 := by
    refine pos_iff_ne_zero.2 fun q => ?_
    have := ee 0
    rw [q, Ep, opow_zero] at this
    exact one_ne_zero this
  exact soon (x := 0) hD h1 h2 l1 l2 e em ee eμ p0 hy.le yD

end LogicUnity.CrossRepo.RoadFoothillBase.Short
