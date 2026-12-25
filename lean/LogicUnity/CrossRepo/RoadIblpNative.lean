import LogicUnity.CrossRepo.RoadIblpDiagram

/-! The native completion of a row, `iblp-trial/HAND.md`, section 2: every old pair is a pair of every
member of the family (2a), the j-th inserted point and the j-th new row form a pair (2b), and the
pivot and the next point of each member are as in the table there. -/
namespace LogicUnity.CrossRepo.RoadIblpNative

open Finset RoadIblpRows RoadIblpDiagram

/-- A row s at place N, not long, with pivot p, next point a, and new points T between them. -/
structure Site (N : ℕ) (s : DRow) (T : Finset ℕ) (p a : ℕ) : Prop where
  top : N ∈ s.pts ∧ ∀ x ∈ s.pts, x ≤ N
  step : 2 ≤ s.step
  notLong : s.pts.card ≤ 2 * s.step
  piv : p ∈ s.pts ∧ cnt s.pts p = s.step
  lim : a ∈ s.pts ∧ cnt s.pts a = s.step - 1
  mid : ∀ x ∈ T, p < x ∧ x < a

/-- number of points of A in (x,y] -/
abbrev seg (A : Finset ℕ) (x y : ℕ) : ℕ := (A.filter fun z => x < z ∧ z ≤ y).card

variable {N : ℕ} {s : DRow} {T : Finset ℕ} {p a : ℕ}

theorem lowest_sub (T : Finset ℕ) (i : ℕ) : lowest T i ⊆ T := filter_subset _ _

/-- the places from below fill an initial segment -/
theorem exists_place (T : Finset ℕ) {k : ℕ} (hk : k < T.card) : ∃ x ∈ T, (T.filter (· < x)).card = k := by
  have inj : Set.InjOn (fun x => (T.filter (· < x)).card) T := by
    intro x hx y hy e
    have aux : ∀ u ∈ T, ∀ v ∈ T, u < v → (T.filter (· < u)).card < (T.filter (· < v)).card := by
      intro u hu v _ l
      refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans l⟩
      · have := h (mem_filter.mpr ⟨hu, l⟩); rw [mem_filter] at this; omega
    rcases lt_trichotomy x y with l | l | l
    · have := aux x hx y hy l; simp only at e; omega
    · exact l
    · have := aux y hy x hx l; simp only at e; omega
  have im : T.image (fun x => (T.filter (· < x)).card) = range T.card := by
    apply eq_of_subset_of_card_le
    · intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      refine mem_range.mpr (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩)
      have := h hx; rw [mem_filter] at this; omega
    · rw [card_range, card_image_of_injOn inj]
  have := im ▸ mem_range.mpr hk
  simpa using this

theorem place_lt {T : Finset ℕ} {x y : ℕ} (hx : x ∈ T) (l : x < y) :
    (T.filter (· < x)).card < (T.filter (· < y)).card := by
  refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans l⟩
  · have := h (mem_filter.mpr ⟨hx, l⟩); rw [mem_filter] at this; omega

theorem card_lowest (T : Finset ℕ) {i : ℕ} (h : i ≤ T.card) : (lowest T i).card = i := by
  rcases Nat.eq_or_lt_of_le h with e | l
  · have : lowest T i = T := by
      refine filter_true_of_mem fun x hx => ?_
      rw [e]
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      have := h hx; rw [mem_filter] at this; omega
    rw [this, e]
  · obtain ⟨x, hx, ex⟩ := exists_place T l
    have : lowest T i = T.filter (· < x) := by
      ext z; simp only [lowest, mem_filter]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun h => ?_⟩
      · by_contra b
        have : (T.filter (· < x)).card ≤ (T.filter (· < z)).card :=
          card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
        omega
      · have := place_lt hz h; omega
    rw [this, ex]

theorem lowest_all (T : Finset ℕ) {i : ℕ} (h : T.card ≤ i) : lowest T i = T := by
  refine filter_true_of_mem fun x hx => lt_of_lt_of_le ?_ h
  refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
  have := h hx; rw [mem_filter] at this; omega

/-- counting in a member: old points, inserted points, new rows -/
theorem seg_union {A B C : Finset ℕ} {x y : ℕ} (h : Disjoint A B) (k : Disjoint (A ∪ B) C) :
    seg (A ∪ B ∪ C) x y = seg A x y + seg B x y + seg C x y := by
  unfold seg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter k), filter_union,
    card_union_of_disjoint (disjoint_filter_filter h)]

theorem seg_erase {A : Finset ℕ} {w x y : ℕ} (hw : w ∈ A) (l : x < w) (m : w ≤ y) :
    seg (A.erase w) x y + 1 = seg A x y := by
  unfold seg
  rw [filter_erase, ← card_erase_add_one (s := A.filter fun z => x < z ∧ z ≤ y) (a := w)
    (mem_filter.mpr ⟨hw, l, m⟩)]

namespace Site
variable (h : Site N s T p a)
include h

theorem limEq : Row.lim s = a := nth_eq h.lim.1 h.lim.2
theorem lt : p < a := lt_of_cnt (A := s.pts) (by have := h.piv.2; have := h.lim.2; have := h.step; omega)

theorem new_not_mem {x : ℕ} (hx : x ∈ T) : x ∉ s.pts := by
  intro m
  have := h.mid x hx
  have := cnt_lt this.1 m; have := cnt_lt (h.mid x hx).2 h.lim.1
  have := h.piv.2; have := h.lim.2; omega

theorem limN : a < N := by
  refine lt_of_le_of_ne (h.top.2 a h.lim.1) fun e => ?_
  have : cnt s.pts a = 0 := by
    rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h.top.2 z hz; omega
  have := h.lim.2; have := h.step; omega

/-- the old points of a member -/
def old (s : DRow) (T : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if s.pts.card < 2 * s.step ∧ i ≠ T.card then s.pts.erase (Row.lim s) else s.pts

omit h in
theorem member_pts (i : ℕ) : (member N s T i).pts = old s T i ∪ lowest T (i + 1) ∪ Ioc N (N + i) := rfl

omit h in
theorem old_sub (i : ℕ) : old s T i ⊆ s.pts := by
  unfold old; split
  · exact erase_subset _ _
  · exact subset_rfl

theorem parts (i : ℕ) : Disjoint (old s T i) (lowest T (i + 1)) ∧
    Disjoint (old s T i ∪ lowest T (i + 1)) (Ioc N (N + i)) := by
  constructor
  · rw [disjoint_left]; intro z hz hw
    exact h.new_not_mem (lowest_sub _ _ hw) (old_sub i hz)
  · rw [disjoint_left]; intro z hz hw
    rw [mem_Ioc] at hw
    rcases mem_union.mp hz with m | m
    · have := h.top.2 z (old_sub i m); omega
    · have := (h.mid z (lowest_sub _ _ m)).2; have := h.limN; omega

/-- **(2a)** -/
theorem old_pair {x y i : ℕ} (hi : i ≤ T.card) (q : Pair s x y) : Pair (member N s T i) x y := by
  have cx := cnt_lt_card q.1
  have nl := h.notLong
  have xy := (q.lt (by have := h.step; omega))
  have xp : x ≤ p := by
    by_contra b
    have := cnt_lt (not_le.mp b) q.1; have := h.piv.2; have := q.2.2; omega
  have ay : a ≤ y := by
    by_contra b
    have := cnt_lt (not_le.mp b) h.lim.1; have := h.lim.2; have := q.2.2; omega
  have yN := h.top.2 y q.2.1
  have pa := h.lt
  have keep : ∀ z ∈ s.pts, z ≠ a ∨ ¬(s.pts.card < 2 * s.step) → z ∈ old s T i := by
    intro z hz c
    unfold old; split
    · next k => exact mem_erase.mpr ⟨by rw [h.limEq]; tauto, hz⟩
    · exact hz
  have mx : x ∈ (member N s T i).pts := mem_union_left _ (mem_union_left _ (keep x q.1 (.inl (by omega))))
  have my : y ∈ (member N s T i).pts := by
    refine mem_union_left _ (mem_union_left _ (keep y q.2.1 ?_))
    by_cases c : s.pts.card < 2 * s.step
    · left; rintro rfl; have := h.lim.2; have := q.2.2; omega
    · exact .inr c
  rw [pair_iff mx my xy.le]
  change seg _ x y = _
  obtain ⟨d1, d2⟩ := h.parts i
  rw [member_pts, seg_union d1 d2]
  have e0 := (pair_iff q.1 q.2.1 xy.le).mp q
  have e1 : seg (lowest T (i + 1)) x y = (lowest T (i + 1)).card := by
    unfold seg; congr 1
    refine filter_true_of_mem fun z hz => ?_
    have := h.mid z (lowest_sub _ _ hz); omega
  have e2 : seg (Ioc N (N + i)) x y = 0 := by
    rw [seg, card_eq_zero, filter_eq_empty_iff]; intro z hz; rw [mem_Ioc] at hz; omega
  rw [e1, e2]
  by_cases last : i = T.card
  · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
    rw [this, lowest_all T (by omega)]
    simp only [member, last, or_true, if_true]
    change seg s.pts x y = _ at e0
    omega
  · rw [card_lowest T (by omega)]
    by_cases c : s.pts.card < 2 * s.step
    · have : old s T i = s.pts.erase a := by unfold old; rw [if_pos ⟨c, last⟩, h.limEq]
      rw [this]
      have := seg_erase h.lim.1 (show x < a by omega) ay
      simp only [member, c, true_or, if_true]
      change seg s.pts x y = _ at e0
      omega
    · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
      rw [this]
      simp only [member, c, last, or_false, if_false]
      change seg s.pts x y = _ at e0
      omega

/-- **(2b)** the point t with j points of T below it (the (j+1)-st) is paired with row N+j+1 -/
theorem new_pair {t i j : ℕ} (hi : i ≤ T.card) (ht : t ∈ T) (pl : (T.filter (· < t)).card = j)
    (ji : j < i) : Pair (member N s T i) t (N + (j + 1)) := by
  have mt := h.mid t ht
  have aN := h.limN
  have tl : t ∈ lowest T (i + 1) := mem_filter.mpr ⟨ht, by omega⟩
  have m1 : t ∈ (member N s T i).pts := mem_union_left _ (mem_union_right _ tl)
  have m2 : N + (j + 1) ∈ (member N s T i).pts := mem_union_right _ (mem_Ioc.mpr (by omega))
  rw [pair_iff m1 m2 (by omega)]
  change seg _ t _ = _
  obtain ⟨d1, d2⟩ := h.parts i
  rw [member_pts, seg_union d1 d2]
  -- old points above t: those from a on
  have e0 : seg s.pts t (N + (j + 1)) = s.step := by
    have : (s.pts.filter fun z => t < z ∧ z ≤ N + (j + 1)) = s.pts.filter (p < ·) := by
      ext z; simp only [mem_filter]
      refine and_congr_right fun hz => ⟨fun c => by omega, fun c => ⟨?_, by have := h.top.2 z hz; omega⟩⟩
      by_contra b
      have l1 : z < a := by omega
      have := cnt_lt c hz; have := cnt_lt l1 h.lim.1
      have := h.piv.2; have := h.lim.2; omega
    rw [seg, this]; exact h.piv.2
  have e2 : seg (Ioc N (N + i)) t (N + (j + 1)) = j + 1 := by
    have : ((Ioc N (N + i)).filter fun z => t < z ∧ z ≤ N + (j + 1)) = Ioc N (N + (j + 1)) := by
      ext z; simp only [mem_filter, mem_Ioc]; omega
    rw [seg, this, Nat.card_Ioc]; omega
  have e1 : seg (lowest T (i + 1)) t (N + (j + 1)) + (j + 1) = (lowest T (i + 1)).card := by
    have low : ((lowest T (i + 1)).filter fun z => ¬(t < z ∧ z ≤ N + (j + 1))) = lowest T (j + 1) := by
      ext z; simp only [mem_filter, lowest]
      constructor
      · rintro ⟨⟨hz, _⟩, c⟩
        have := h.mid z hz
        have zt : z ≤ t := by omega
        have : (T.filter (· < z)).card ≤ (T.filter (· < t)).card :=
          card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
        exact ⟨hz, by omega⟩
      · rintro ⟨hz, c⟩
        refine ⟨⟨hz, by omega⟩, fun b => ?_⟩
        have := place_lt ht b.1; omega
    have := card_filter_add_card_filter_not (s := lowest T (i + 1)) (fun z => t < z ∧ z ≤ N + (j + 1))
    rw [low, card_lowest T (by omega)] at this
    exact this
  rw [e2]
  by_cases last : i = T.card
  · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
    rw [this, e0]
    rw [lowest_all T (by omega)] at e1 ⊢
    simp only [member, last, or_true, if_true]
    omega
  · rw [card_lowest T (by omega)] at e1
    by_cases c : s.pts.card < 2 * s.step
    · have : old s T i = s.pts.erase a := by unfold old; rw [if_pos ⟨c, last⟩, h.limEq]
      rw [this]
      have := seg_erase h.lim.1 mt.2 (show a ≤ N + (j + 1) by omega)
      simp only [member, c, true_or, if_true]
      omega
    · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
      rw [this, e0]
      simp only [member, c, last, or_false, if_false]
      omega

end Site
end LogicUnity.CrossRepo.RoadIblpNative
