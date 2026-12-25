import LogicUnity.CrossRepo.RoadIblpMarks

/-! One row of a ladder under both completions: the core of Lemma 7 of `iblp-trial/HAND.md`.
All members of the family keep the pairs that the row had and those of the finished ladder rows,
their pivots run through the pivot of the row and all inserted points, and the types are as in the table. -/
namespace LogicUnity.CrossRepo.RoadIblpNative

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks

theorem cnt_top {A : Finset ℕ} {N : ℕ} (h : ∀ x ∈ A, x ≤ N) : cnt A N = 0 := by
  rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h z hz; omega

/-- both completions keep the type: twice the step minus the number of points -/
theorem card_markC {r : DRow} {recs : ℕ → Finset ℕ} (f : Fits r recs) :
    (markC r recs).pts.card = r.pts.card + 2 * ∑ b ∈ r.marks, (recs b).card := by
  simp only [markC]
  rw [card_union_of_disjoint, card_biUnion f.disjoint, mul_sum]
  · congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [card_union_of_disjoint, Nat.card_Ioc]
    · omega
    obtain ⟨c0, a, p, gs, gt⟩ := f.mark b hb
    rw [disjoint_left]; intro z hz hw
    rw [mem_Ioc] at hw
    have := (gs z hz).2 b p.2.1 (p.lt f.pos); omega
  · rw [disjoint_left]; intro z hz hw
    obtain ⟨b, hb, h⟩ := mem_biUnion.mp hw
    rcases f.gap hb h with g | ⟨_, _, g⟩ <;> exact g.not_mem hz

namespace Site
variable {N : ℕ} {s : DRow} {T : Finset ℕ} {p a : ℕ} (h : Site N s T p a)
include h

theorem member_top (i : ℕ) : N + i ∈ (member N s T i).pts ∧ ∀ x ∈ (member N s T i).pts, x ≤ N + i := by
  constructor
  · rcases i with _ | i
    · rw [member_pts]
      refine mem_union_left _ (mem_union_left _ ?_)
      unfold old; split
      · exact mem_erase.mpr ⟨by rw [h.limEq]; have := h.limN; omega, h.top.1⟩
      · exact h.top.1
    · rw [member_pts]; exact mem_union_right _ (mem_Ioc.mpr (by omega))
  · intro x hx
    rw [member_pts] at hx
    rcases mem_union.mp hx with m | m
    · rcases mem_union.mp m with m | m
      · have := h.top.2 x (old_sub i m); omega
      · have := (h.mid x (lowest_sub _ _ m)).2; have := h.limN; omega
    · rw [mem_Ioc] at m; omega

theorem card_member {i : ℕ} (hi : i ≤ T.card) :
    2 * (member N s T i).step + s.pts.card =
      (member N s T i).pts.card + 2 * s.step + if s.pts.card = 2 * s.step ∧ i ≠ T.card then 1 else 0 := by
  obtain ⟨d1, d2⟩ := h.parts i
  rw [member_pts, card_union_of_disjoint d2, card_union_of_disjoint d1, Nat.card_Ioc]
  have nl := h.notLong
  by_cases last : i = T.card
  · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
    rw [this, lowest_all T (by omega), if_neg (by tauto)]
    simp only [member, last, or_true, if_true]; omega
  · rw [card_lowest T (by omega)]
    by_cases c : s.pts.card < 2 * s.step
    · have : old s T i = s.pts.erase a := by unfold old; rw [if_pos ⟨c, last⟩, h.limEq]
      have := card_erase_add_one h.lim.1
      rw [‹old s T i = _›, if_neg (by omega)]
      simp only [member, c, true_or, if_true]; omega
    · have : old s T i = s.pts := by unfold old; rw [if_neg (by tauto)]
      rw [this, if_pos ⟨by omega, last⟩]
      simp only [member, c, last, or_false, if_false]; omega

/-- the j-th pivot: p, then the points of T upwards -/
theorem member_pivot {i t : ℕ} (hi : i ≤ T.card)
    (ht : (i = 0 ∧ t = p) ∨ ∃ j, i = j + 1 ∧ t ∈ T ∧ (T.filter (· < t)).card = j) :
    Pair (member N s T i) t (N + i) := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨j, rfl, ht, pl⟩
  · exact h.old_pair hi ⟨h.piv.1, h.top.1, by rw [Nat.add_zero, cnt_top h.top.2, h.piv.2]; omega⟩
  · exact h.new_pair hi ht pl (by omega)

/-- the point after the pivot: the next point of T, and a for the last member -/
theorem member_next {i t u : ℕ} (hi : i ≤ T.card)
    (ht : (i = 0 ∧ t = p) ∨ ∃ j, i = j + 1 ∧ t ∈ T ∧ (T.filter (· < t)).card = j)
    (hu : (i = T.card ∧ u = a) ∨ (u ∈ T ∧ (T.filter (· < u)).card = i)) :
    u ∈ (member N s T i).pts ∧ cnt (member N s T i).pts u = (member N s T i).step - 1 := by
  have P := h.member_pivot hi ht
  have top := h.member_top i
  have ct := P.2.2
  rw [cnt_top top.2, Nat.zero_add] at ct
  have pt : p ≤ t := by
    rcases ht with ⟨_, e⟩ | ⟨j, _, m, _⟩
    · omega
    · exact (h.mid t m).1.le
  have tu : t < u := by
    rcases hu with ⟨e, rfl⟩ | ⟨m, pl⟩
    · rcases ht with ⟨_, rfl⟩ | ⟨j, _, m, _⟩
      · exact h.lt
      · exact (h.mid t m).2
    · rcases ht with ⟨_, rfl⟩ | ⟨j, e, m', pl'⟩
      · exact (h.mid u m).1
      · by_contra b
        have : (T.filter (· < u)).card ≤ (T.filter (· < t)).card :=
          card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
        omega
  have ua : u ≤ a := by
    rcases hu with ⟨_, rfl⟩ | ⟨m, _⟩
    · exact le_rfl
    · exact (h.mid u m).2.le
  have mu : u ∈ (member N s T i).pts := by
    rw [member_pts]
    rcases hu with ⟨e, rfl⟩ | ⟨m, pl⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      unfold old; rw [if_neg (by tauto)]; exact h.lim.1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m, by omega⟩))
  refine ⟨mu, ?_⟩
  have sp := cnt_split (A := (member N s T i).pts) tu.le
  have one : ((member N s T i).pts.filter fun z => t < z ∧ z ≤ u) = {u} := by
    ext z; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, l, m⟩
      rw [member_pts] at hz
      have aN := h.limN
      rcases mem_union.mp hz with k | k
      · rcases mem_union.mp k with k | k
        · have zs := old_sub i k
          have za : z = a := by
            by_contra ne
            have := cnt_lt (show p < z by omega) zs
            have := cnt_lt (show z < a by omega) h.lim.1
            have := h.piv.2; have := h.lim.2; omega
          omega
        · obtain ⟨zT, zl⟩ := mem_filter.mp k
          rcases hu with ⟨e, rfl⟩ | ⟨mU, plU⟩
          · exfalso
            -- all points of T are ≤ t when i = |T|
            rcases ht with ⟨e0, _⟩ | ⟨j, ej, mt, plt⟩
            · have : T = ∅ := card_eq_zero.mp (by omega)
              rw [this] at zT; exact absurd zT (notMem_empty _)
            · have h1 := place_lt mt l
              have h2 : (T.filter (· < z)).card < T.card := by
                refine card_lt_card ⟨filter_subset _ _, fun q => ?_⟩
                have := q zT; rw [mem_filter] at this; omega
              omega
          · by_contra ne
            have h1 := place_lt zT (show z < u by omega)
            rcases ht with ⟨e0, _⟩ | ⟨j, ej, mt, plt⟩
            · omega
            · have := place_lt mt l; omega
      · rw [mem_Ioc] at k; omega
    · rintro rfl; exact ⟨mu, tu, le_rfl⟩
  rw [one, card_singleton] at sp
  omega
end Site

/-- the first point stays -/
def First (r : DRow) (m : ℕ) : Prop := m ∈ r.pts ∧ ∀ x ∈ r.pts, m ≤ x

theorem markC_first {r : DRow} {recs : ℕ → Finset ℕ} (f : Fits r recs) {m : ℕ} (h : First r m) :
    First (markC r recs) m := by
  refine ⟨mem_union_left _ h.1, fun x hx => ?_⟩
  rcases mem_union.mp hx with k | k
  · exact h.2 x k
  obtain ⟨b, hb, k⟩ := mem_biUnion.mp k
  rcases f.gap hb k with g | ⟨d, q, g⟩
  · exact (h.2 b (f.mark_mem hb)).trans g.1.le
  · exact (h.2 d q.1).trans g.1.le

theorem Site.member_first {N : ℕ} {s : DRow} {T : Finset ℕ} {p a m : ℕ} (h : Site N s T p a)
    (hm : First s m) (i : ℕ) : First (member N s T i) m := by
  have mp := hm.2 p h.piv.1
  have pa := h.lt
  constructor
  · rw [Site.member_pts]
    refine mem_union_left _ (mem_union_left _ ?_)
    unfold Site.old; split
    · exact mem_erase.mpr ⟨by rw [h.limEq]; omega, hm.1⟩
    · exact hm.1
  · intro x hx
    rw [Site.member_pts] at hx
    rcases mem_union.mp hx with k | k
    · rcases mem_union.mp k with k | k
      · exact hm.2 x (Site.old_sub i k)
      · have := h.mid x (lowest_sub _ _ k); omega
    · rw [mem_Ioc] at k; have := h.top.2 p h.piv.1; omega

/-- **One ladder row.**  r is the renamed row at place N, with marks completed by `recs`; T is what the
native completion then inserts between its pivot p and its next point a.  Every member of the family keeps
the pairs of r, has the pairs of all rows inserted for its marks, and has these rows as marks. -/
theorem ladder_row {N : ℕ} {r : DRow} {recs : ℕ → Finset ℕ} {T : Finset ℕ} {p a : ℕ}
    (f : Fits r recs) (step : 2 ≤ r.step)
    (top : N ∈ r.pts ∧ ∀ x ∈ r.pts, x ≤ N)
    (hp : p ∈ r.pts ∧ cnt r.pts p = r.step) (ha : a ∈ r.pts ∧ cnt r.pts a = r.step - 1)
    (mid : ∀ x ∈ T, p < x ∧ x < a) :
    Site N (markC r recs) T p a ∧
    ∀ i ≤ T.card,
      (∀ x y, Pair r x y → Pair (member N (markC r recs) T i) x y) ∧
      (∀ b ∈ r.marks, b ∈ (member N (markC r recs) T i).marks ∧
        ∀ s ∈ recs b, ∀ j, ((recs b).filter (· < s)).card = j →
          Pair (member N (markC r recs) T i) s (b + (j + 1)) ∧
          b + (j + 1) ∈ (member N (markC r recs) T i).marks) ∧
      (∀ t ∈ T, ∀ j < i, (T.filter (· < t)).card = j → Pair (member N (markC r recs) T i) t (N + (j + 1))) ∧
      (∀ j < i, N + j ∈ (member N (markC r recs) T i).marks) := by
  have e := markC_site f top hp ha
  have S : Site N (markC r recs) T p a :=
    { top := markC_top f top
      step := by simp only [markC]; omega
      notLong := by rw [card_markC f]; have := f.notLong; simp only [markC]; omega
      piv := ⟨mem_union_left _ hp.1, e.1⟩
      lim := ⟨mem_union_left _ ha.1, e.2⟩
      mid := mid }
  refine ⟨S, fun i hi => ⟨fun x y q => S.old_pair hi (markC_pair f q), ?_, ?_, ?_⟩⟩
  · intro b hb
    refine ⟨mem_union_left _ (mem_union_left _ hb), fun s hs j pl => ?_⟩
    obtain ⟨_, d, q, _⟩ := f.mark b hb
    refine ⟨S.old_pair hi (markC_new_pair f hb q hs pl), ?_⟩
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem_Ioc.mpr ⟨by omega, ?_⟩⟩))
    have : ((recs b).filter (· < s)).card < (recs b).card := by
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      have := h hs; rw [mem_filter] at this; omega
    omega
  · intro t ht j ji pl; exact S.new_pair hi ht pl ji
  · intro j ji; exact mem_union_right _ (mem_Ico.mpr (by omega))

end LogicUnity.CrossRepo.RoadIblpNative
