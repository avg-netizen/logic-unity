import LogicUnity.CrossRepo.RoadIblpNative

/-! The new pairs of a completion by marks: the j-th point of the record of a mark b is paired with
b+j (`markC_new_pair`).  And the pivot and the next point of a row under both completions. -/
namespace LogicUnity.CrossRepo.RoadIblpMarks

open Finset RoadIblpRows RoadIblpDiagram RoadIblpNative

section
variable {r : DRow} {recs : ℕ → Finset ℕ} (f : Fits r recs)
include f

theorem seg_markC (x y : ℕ) : seg (markC r recs).pts x y =
    seg r.pts x y + ∑ b ∈ r.marks, seg (recs b ∪ Ioc b (b + (recs b).card)) x y := by
  unfold seg; simp only [markC]
  rw [filter_union, card_union_of_disjoint, filter_biUnion, card_biUnion]
  · intro b hb c hc ne
    exact (f.disjoint hb hc ne).mono (filter_subset _ _) (filter_subset _ _)
  · rw [disjoint_left]; intro z hz hw
    rw [mem_filter, mem_biUnion] at hw
    obtain ⟨⟨b, hb, h⟩, _⟩ := hw
    rcases f.gap hb h with g | ⟨_, _, g⟩
    · exact g.not_mem (mem_filter.mp hz).1
    · exact g.not_mem (mem_filter.mp hz).1

/-- the new pairs -/
theorem markC_new_pair {a b s j : ℕ} (hb : b ∈ r.marks) (p : Pair r a b) (hs : s ∈ recs b)
    (pl : ((recs b).filter (· < s)).card = j) : Pair (markC r recs) s (b + (j + 1)) := by
  obtain ⟨c0, a', q, gs, gt⟩ := f.mark b hb
  have ea : a' = a := cnt_inj q.1 p.1 (by have := p.2.2; have := q.2.2; omega)
  subst ea
  have mb := f.mark_mem hb
  have jq : j < (recs b).card := by
    rw [← pl]
    refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
    have := h hs; rw [mem_filter] at this; omega
  have g1 := gs s hs
  have g2 := gt (j + 1) (by omega) (by omega)
  have ab := p.lt f.pos
  have sb : s < b := g1.2 b mb ab
  have m1 : s ∈ (markC r recs).pts :=
    mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem_union_left _ hs⟩)
  have m2 : b + (j + 1) ∈ (markC r recs).pts :=
    mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem_union_right _ (mem_Ioc.mpr (by omega))⟩)
  rw [pair_iff m1 m2 (by omega)]
  change seg _ _ _ = r.step + _
  rw [seg_markC f]
  have e0 : seg r.pts s (b + (j + 1)) = r.step := by
    have : (r.pts.filter fun z => s < z ∧ z ≤ b + (j + 1)) = r.pts.filter fun z => a' < z ∧ z ≤ b := by
      ext z; simp only [mem_filter]
      refine and_congr_right fun hz => ⟨fun c => ⟨by have := g1.1; omega, ?_⟩, fun c => ⟨g1.2 z hz c.1, by omega⟩⟩
      by_contra k
      have := g2.2 z hz (by omega); omega
    rw [seg, this]; exact (pair_iff p.1 mb ab.le).mp p
  rw [e0]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  by_cases e : c = b
  · subst e
    have up : ((recs c ∪ Ioc c (c + (recs c).card)).filter fun z => s < z ∧ z ≤ c + (j + 1))
        = (recs c).filter (s < ·) ∪ Ioc c (c + (j + 1)) := by
      ext z; simp only [mem_filter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact .inl ⟨h, h1⟩
        · exact .inr ⟨h.1, h2⟩
      · rintro (⟨h, h1⟩ | h)
        · have := (gs z h).2 c mb ab; exact ⟨.inl h, h1, by omega⟩
        · exact ⟨.inr (by omega), by omega, h.2⟩
    rw [seg, up, card_union_of_disjoint, Nat.card_Ioc]
    · have h1 := card_filter_add_card_filter_not (s := recs c) (· < s)
      have h2 : (recs c).filter (fun z => ¬ z < s) = insert s ((recs c).filter (s < ·)) := by
        ext z; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h, k⟩
          rcases Nat.eq_or_lt_of_le (not_lt.mp k) with e | l
          · exact .inl e.symm
          · exact .inr ⟨h, l⟩
        · rintro (rfl | ⟨h, k⟩)
          · exact ⟨hs, by omega⟩
          · exact ⟨h, by omega⟩
      rw [h2, card_insert_of_notMem (by simp), pl] at h1
      omega
    · rw [disjoint_left]; intro z hz hw
      rw [mem_filter] at hz; rw [mem_Ioc] at hw
      have := (gs z hz.1).2 c mb ab; omega
  · refine Eq.trans ?_ (f.half hc p)
    unfold seg; congr 1
    ext z; simp only [mem_filter]
    refine and_congr_right fun hz => ?_
    -- the gap of z starts neither at the source nor at the mark b
    have key : ∃ g ∈ r.pts, g ≠ a' ∧ g ≠ b ∧ Gap r.pts g z := by
      rcases f.gap hc hz with g | ⟨d, q', g⟩
      · refine ⟨c, f.mark_mem hc, ?_, e, g⟩
        obtain ⟨_, d, q', _⟩ := f.mark c hc
        exact f.source_ne hb p q'
      · refine ⟨d, q'.1, ?_, (f.source_ne hc q' p).symm, g⟩
        rintro rfl
        exact e (cnt_inj (f.mark_mem hc) mb (by have := p.2.2; have := q'.2.2; omega))
    obtain ⟨g, hg, na, nb, G⟩ := key
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by have := g1.1; omega, ?_⟩
      by_contra k
      have : b < g := by
        by_contra k'
        have : z < b := G.2 b mb (by omega)
        omega
      have := g2.2 g hg this; have := G.1; omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      have : a' < g := by
        by_contra k
        have : z < a' := G.2 a' p.1 (by omega)
        omega
      have := g1.2 g hg this; have := G.1; omega

/-- the last point stays the last one -/
theorem markC_top {N : ℕ} (h : N ∈ r.pts ∧ ∀ x ∈ r.pts, x ≤ N) :
    N ∈ (markC r recs).pts ∧ ∀ x ∈ (markC r recs).pts, x ≤ N := by
  refine ⟨mem_union_left _ h.1, fun x hx => ?_⟩
  rcases mem_union.mp hx with m | m
  · exact h.2 x m
  obtain ⟨b, hb, m⟩ := mem_biUnion.mp m
  obtain ⟨c0, a, p, _⟩ := f.mark b hb
  have cN : cnt r.pts N = 0 := by
    rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h.2 z hz; omega
  have lt : ∀ z ∈ r.pts, 0 < cnt r.pts z → z < N := fun z hz c =>
    lt_of_cnt (A := r.pts) (by omega)
  rcases f.gap hb m with g | ⟨d, q, g⟩
  · exact (g.2 N h.1 (lt b (f.mark_mem hb) c0)).le
  · exact (g.2 N h.1 (lt d q.1 (by have := q.2.2; have := f.pos; omega))).le

/-- pivot and next point stay -/
theorem markC_site {N p a : ℕ} (h : N ∈ r.pts ∧ ∀ x ∈ r.pts, x ≤ N)
    (hp : p ∈ r.pts ∧ cnt r.pts p = r.step) (ha : a ∈ r.pts ∧ cnt r.pts a = r.step - 1) :
    cnt (markC r recs).pts p = (markC r recs).step ∧
    cnt (markC r recs).pts a = (markC r recs).step - 1 := by
  have top := markC_top f h
  have zero : ∀ A : Finset ℕ, (∀ x ∈ A, x ≤ N) → cnt A N = 0 := fun A hA => by
    rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := hA z hz; omega
  have pr : Pair r p N := ⟨hp.1, h.1, by rw [zero _ h.2, hp.2]; omega⟩
  have e := (markC_pair f pr).2.2
  rw [zero _ top.2, Nat.zero_add] at e
  refine ⟨e, ?_⟩
  have pos := f.pos
  have pa : p < a := lt_of_cnt (A := r.pts) (by omega)
  have sp := cnt_split (A := (markC r recs).pts) pa.le
  have one : ((markC r recs).pts.filter fun z => p < z ∧ z ≤ a) = {a} := by
    ext z; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, l, m⟩
      have next : ∀ w ∈ r.pts, p < w → a ≤ w := by
        intro w hw k
        by_contra b
        have := cnt_lt k hw; have := cnt_lt (not_le.mp b) ha.1; omega
      rcases mem_union.mp hz with k | k
      · have := next z k l; omega
      exfalso
      obtain ⟨b, hb, k⟩ := mem_biUnion.mp k
      obtain ⟨c0, d, q, _⟩ := f.mark b hb
      have main : ∀ g ∈ r.pts, g ≠ p → Gap r.pts g z → False := by
        intro g hg ne G
        rcases lt_trichotomy g p with l' | l' | l'
        · have := G.2 p hp.1 l'; omega
        · exact ne l'
        · have := next g hg l'; have := G.1; omega
      rcases f.gap hb k with G | ⟨d', q', G⟩
      · refine main b (f.mark_mem hb) ?_ G
        rintro rfl
        exact f.source_ne hb q q (by
          have := cnt_lt_card q.1; have := q.2.2; have := f.notLong; omega)
      · refine main d' q'.1 ?_ G
        rintro rfl
        have := q'.2.2; omega
    · rintro rfl; exact ⟨mem_union_left _ ha.1, pa, le_rfl⟩
  rw [one, card_singleton] at sp
  omega
end
end LogicUnity.CrossRepo.RoadIblpMarks
