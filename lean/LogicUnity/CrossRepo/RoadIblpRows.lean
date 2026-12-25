import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Rows of iBLP diagrams as finite sets of points, own definitions
(from the published text, `sources/qi-repo-definitions-of-iblp.txt`).
The place of a point is counted from the top: `cnt A x` is the number of points above x.
Main result: a completion by marks that only inserts new points into gaps keeps every pair
(`markC_pair`).  This is Lemma 3 of `iblp-trial/HAND.md`. -/
namespace LogicUnity.CrossRepo.RoadIblpRows

open Finset

/-- number of points of A above x -/
def cnt (A : Finset ℕ) (x : ℕ) : ℕ := (A.filter (x < ·)).card

/-- A row: its points, its step, its marks. -/
structure DRow where
  pts : Finset ℕ
  step : ℕ
  marks : Finset ℕ

/-- (x,y) is a pair: y stands step places above x. -/
def Pair (r : DRow) (x y : ℕ) : Prop := x ∈ r.pts ∧ y ∈ r.pts ∧ cnt r.pts x = cnt r.pts y + r.step

theorem cnt_mono {A : Finset ℕ} {x y : ℕ} (h : x ≤ y) : cnt A y ≤ cnt A x :=
  card_le_card fun z hz => by
    rw [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩

theorem cnt_lt {A : Finset ℕ} {x y : ℕ} (h : x < y) (m : y ∈ A) : cnt A y < cnt A x := by
  refine card_lt_card ⟨fun z hz => ?_, fun s => ?_⟩
  · rw [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  · have := s (mem_filter.mpr ⟨m, h⟩)
    rw [mem_filter] at this; omega

theorem lt_of_cnt {A : Finset ℕ} {x y : ℕ} (h : cnt A y < cnt A x) : x < y := by
  by_contra b
  exact absurd (cnt_mono (A := A) (not_lt.mp b)) (by omega)

theorem cnt_inj {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (h : cnt A x = cnt A y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · have := cnt_lt l hy; omega
  · exact l
  · have := cnt_lt l hx; omega

theorem cnt_lt_card {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : cnt A x < A.card := by
  refine card_lt_card ⟨filter_subset _ _, fun s => ?_⟩
  have := s hx
  rw [mem_filter] at this; omega

theorem cnt_split {A : Finset ℕ} {x y : ℕ} (h : x ≤ y) :
    cnt A x = (A.filter fun z => x < z ∧ z ≤ y).card + cnt A y := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1; ext z; simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨a, b⟩
      by_cases c : z ≤ y
      · exact .inl ⟨a, b, c⟩
      · exact .inr ⟨a, by omega⟩
    · rintro (⟨a, b, _⟩ | ⟨a, b⟩)
      · exact ⟨a, b⟩
      · exact ⟨a, by omega⟩
  · rw [disjoint_left]; intro z hz hw
    rw [mem_filter] at hz hw; omega

theorem Pair.lt {r : DRow} {x y : ℕ} (h : Pair r x y) (pos : 0 < r.step) : x < y :=
  lt_of_cnt (A := r.pts) (by have := h.2.2; omega)

theorem pair_iff {r : DRow} {x y : ℕ} (hx : x ∈ r.pts) (hy : y ∈ r.pts) (l : x ≤ y) :
    Pair r x y ↔ (r.pts.filter fun z => x < z ∧ z ≤ y).card = r.step := by
  have := cnt_split (A := r.pts) l
  constructor
  · intro h; have := h.2.2; omega
  · intro h; exact ⟨hx, hy, by omega⟩

/-- z lies in the gap of A after a -/
def Gap (A : Finset ℕ) (a z : ℕ) : Prop := a < z ∧ ∀ w ∈ A, a < w → z < w

theorem Gap.unique {A : Finset ℕ} {a b z : ℕ} (h : Gap A a z) (k : Gap A b z) (ha : a ∈ A) (hb : b ∈ A) :
    a = b := by
  rcases lt_trichotomy a b with l | l | l
  · have := h.2 b hb l; have := k.1; omega
  · exact l
  · have := k.2 a ha l; have := h.1; omega

theorem Gap.not_mem {A : Finset ℕ} {a z : ℕ} (h : Gap A a z) : z ∉ A :=
  fun m => (lt_irrefl z) (h.2 z m h.1)

/-- Completion by marks: mark b has the record `recs b` (empty: nothing happens at b). -/
def markC (r : DRow) (recs : ℕ → Finset ℕ) : DRow where
  pts := r.pts ∪ r.marks.biUnion fun b => recs b ∪ Ioc b (b + (recs b).card)
  step := r.step + ∑ b ∈ r.marks, (recs b).card
  marks := r.marks ∪ r.marks.biUnion fun b => Ioc b (b + (recs b).card)

/-- What (Strict) gives for the records of the marks of a row: the mark is a target and not the
last point, its record lies in the gap after its source, the new points in the gap after the mark. -/
structure Fits (r : DRow) (recs : ℕ → Finset ℕ) : Prop where
  pos : 0 < r.step
  notLong : r.pts.card ≤ 2 * r.step
  mark : ∀ b ∈ r.marks, 0 < cnt r.pts b ∧ ∃ a, Pair r a b ∧ (∀ s ∈ recs b, Gap r.pts a s) ∧
    ∀ i, 0 < i → i ≤ (recs b).card → Gap r.pts b (b + i)

section
variable {r : DRow} {recs : ℕ → Finset ℕ} (f : Fits r recs)
include f

/-- sources of marks are not targets -/
theorem Fits.source_ne {a b c d : ℕ} (hb : b ∈ r.marks) (p : Pair r a b) (q : Pair r c d) : d ≠ a := by
  rintro rfl
  have := (f.mark b hb).1
  have := cnt_lt_card q.1
  have := p.2.2; have := q.2.2; have := f.notLong
  omega

theorem Fits.gap {b z : ℕ} (hb : b ∈ r.marks) (hz : z ∈ recs b ∪ Ioc b (b + (recs b).card)) :
    Gap r.pts b z ∨ ∃ a, Pair r a b ∧ Gap r.pts a z := by
  obtain ⟨_, a, p, s, t⟩ := f.mark b hb
  rcases mem_union.mp hz with h | h
  · exact .inr ⟨a, p, s z h⟩
  · rw [mem_Ioc] at h
    have := t (z - b) (by omega) (by omega)
    rw [show b + (z - b) = z by omega] at this
    exact .inl this

theorem Fits.mark_mem {b : ℕ} (hb : b ∈ r.marks) : b ∈ r.pts :=
  let ⟨_, _, p, _⟩ := f.mark b hb; p.2.1

theorem Fits.disjoint : Set.PairwiseDisjoint (r.marks : Set ℕ)
    fun b => recs b ∪ Ioc b (b + (recs b).card) := by
  intro b hb c hc ne
  rw [Function.onFun, disjoint_left]
  intro z hz hw
  have mb := f.mark_mem hb; have mc := f.mark_mem hc
  rcases f.gap hb hz with g | ⟨a, p, g⟩ <;> rcases f.gap hc hw with k | ⟨d, q, k⟩
  · exact ne (g.unique k mb mc)
  · obtain ⟨_, a, p, _⟩ := f.mark b hb
    exact f.source_ne hc q p (g.unique k mb q.1)
  · obtain ⟨_, d, q, _⟩ := f.mark c hc
    exact f.source_ne hb p q (k.unique g mc p.1)
  · have e := g.unique k p.1 q.1
    subst e
    exact ne (cnt_inj mb mc (by have := p.2.2; have := q.2.2; omega))

/-- the points inserted at one mark, between the ends of an old pair: exactly one half of them -/
theorem Fits.half {b x y : ℕ} (hb : b ∈ r.marks) (p : Pair r x y) :
    ((recs b ∪ Ioc b (b + (recs b).card)).filter fun z => x < z ∧ z ≤ y).card = (recs b).card := by
  obtain ⟨c0, a, q, s, t⟩ := f.mark b hb
  have bx := cnt_lt_card p.1; have bq := cnt_lt_card q.1
  have ep := p.2.2; have eq := q.2.2; have nl := f.notLong; have ps := f.pos
  rcases le_or_gt x a with l | l
  · have yb : y ≤ b := by
      by_contra h
      have := cnt_lt (not_le.mp h) p.2.1
      have := cnt_mono (A := r.pts) l; omega
    have ay : a < y := lt_of_cnt (A := r.pts) (by omega)
    congr 1; ext z; simp only [mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h | h, h1, h2⟩
      · exact h
      · omega
    · intro h
      have g := s z h
      exact ⟨.inl h, by have := g.1; omega, (g.2 y p.2.1 ay).le⟩
  · have by' : b < y := by
      have := cnt_lt l p.1
      exact lt_of_cnt (A := r.pts) (by omega)
    have xb : x ≤ b := by
      by_contra h
      have := cnt_lt (not_le.mp h) p.1; omega
    have e : ((recs b ∪ Ioc b (b + (recs b).card)).filter fun z => x < z ∧ z ≤ y)
        = Ioc b (b + (recs b).card) := by
      ext z; simp only [mem_filter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · have := (s z h).2 x p.1 l; omega
        · exact h
      · intro h
        have g := (t (z - b) (by omega) (by omega)).2 y p.2.1 by'
        exact ⟨.inr h, by omega, by omega⟩
    rw [e, Nat.card_Ioc]; omega

/-- **Lemma 3.** Every old pair is a pair after the completion by marks. -/
theorem markC_pair {x y : ℕ} (p : Pair r x y) : Pair (markC r recs) x y := by
  have hx : x ∈ (markC r recs).pts := mem_union_left _ p.1
  have hy : y ∈ (markC r recs).pts := mem_union_left _ p.2.1
  have l := (p.lt f.pos).le
  rw [pair_iff hx hy l]
  have old := (pair_iff p.1 p.2.1 l).mp p
  simp only [markC]
  rw [filter_union, card_union_of_disjoint, old, filter_biUnion, card_biUnion]
  · congr 1; exact sum_congr rfl fun b hb => f.half hb p
  · intro b hb c hc ne
    exact (f.disjoint hb hc ne).mono (filter_subset _ _) (filter_subset _ _)
  · rw [disjoint_left]; intro z hz hw
    rw [mem_filter, mem_biUnion] at hw
    obtain ⟨⟨b, hb, h⟩, _⟩ := hw
    rcases f.gap hb h with g | ⟨_, _, g⟩
    · exact g.not_mem (mem_filter.mp hz).1
    · exact g.not_mem (mem_filter.mp hz).1

end
end LogicUnity.CrossRepo.RoadIblpRows
