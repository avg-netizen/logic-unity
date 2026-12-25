import LinkRow

/-! Translation of the two completions: records, completion by marks, native completion, families. -/
namespace LogicUnity.CrossRepo.IblpLink

open Finset RoadIblpRows RoadIblpDiagram RoadIblpNative

def bk (b : IBLP.Book) : List (Finset ℕ) := b.map List.toFinset

theorem shape_T {r : IBLP.Line} {N : ℕ} (s : IBLP.Shape r N) : RoadIblpFacts.Shape (T r) N := by
  have a := s.sum; have k := s.kind
  refine ⟨⟨⟨?_, fun x hx => s.bounded (List.mem_toFinset.mp hx)⟩, s.pos, ?_⟩, ?_⟩
  · have := s.final
    rw [← this]; exact mem_T s (by have := s.longer; omega)
  · rw [card_T s]; exact s.len
  · rw [card_T s]; change r.period = 1 ∨ _ = 2 * r.period ∨ _ = 2 * r.period; omega

theorem window_T {r : IBLP.Line} {N b : ℕ} (s : IBLP.Shape r N) (w : IBLP.Interior r b) :
    b ∈ (T r).pts ∧ 0 < cnt (T r).pts b ∧ cnt (T r).pts b + (T r).step < (T r).pts.card := by
  obtain ⟨i, lo, hi, rfl⟩ := w
  have := s.sum
  have h : r.period + i < r.pts.length := by omega
  refine ⟨mem_T s h, ?_, ?_⟩
  · rw [cnt_T s h]; omega
  · rw [cnt_T s h, card_T s]; change _ + r.period < _; omega

section
variable {X : IBLP.Diagram} {r : IBLP.Line} {N : ℕ} {book : IBLP.Book}

theorem lastD (l : List ℕ) : l.getLastD 0 = l.getLast?.getD 0 := by cases l <;> rfl

theorem record_T (h : IBLP.Rows X) (s : IBLP.Shape r N) {b : ℕ} (w : IBLP.Interior r b) :
    recordOf (TX X) (bk book) (T r) b = (IBLP.record X book r b).toFinset := by
  unfold recordOf IBLP.record bk
  rw [trace_T h s w, lastD, List.getD_eq_getElem?_getD, List.getElem?_map]
  dsimp only
  cases book[_ - 1]? <;> rfl

theorem mem_ordered {l : List ℕ} {x : ℕ} : x ∈ IBLP.ordered l ↔ x ∈ l := List.mem_mergeSort

theorem Ioc_range (a n : ℕ) : Ioc a (a + n) = (List.range' (a + 1) n).toFinset := by
  ext x; simp only [mem_Ioc, List.mem_toFinset, List.mem_range'_1]; omega

theorem Ico_range (a n : ℕ) : Ico a (a + n) = (List.range' a n).toFinset := by
  ext x; simp only [mem_Ico, List.mem_toFinset, List.mem_range'_1]

theorem sum_rec {l : List ℕ} (nd : l.Nodup) {f : ℕ → List ℕ} (h : ∀ b ∈ l, (f b).Nodup) :
    ∑ b ∈ l.toFinset, (f b).toFinset.card = (l.flatMap f).length := by
  rw [List.sum_toFinset _ nd, List.length_flatMap]
  congr 1
  exact List.map_congr_left fun b hb => List.toFinset_card_of_nodup (h b hb)

theorem markC_T (h : IBLP.Rows X) (s : IBLP.Shape r N) (nd : r.marks.Nodup)
    (w : ∀ b ∈ r.marks, IBLP.Interior r b) (rn : ∀ b ∈ r.marks, (IBLP.record X book r b).Nodup) :
    markC (T r) (recordOf (TX X) (bk book) (T r)) = T (IBLP.markCompletion X book r) := by
  have e : ∀ b ∈ (T r).marks, recordOf (TX X) (bk book) (T r) b = (IBLP.record X book r b).toFinset :=
    fun b hb => record_T h s (w b (List.mem_toFinset.mp hb))
  have c : ∀ b ∈ (T r).marks, (recordOf (TX X) (bk book) (T r) b).card = (IBLP.record X book r b).length :=
    fun b hb => by rw [e b hb, List.toFinset_card_of_nodup (rn b (List.mem_toFinset.mp hb))]
  unfold IBLP.markCompletion
  split
  · next z =>
    have z' : (T r).marks = ∅ := by simp [T, List.isEmpty_iff.mp z]
    exact RoadIblpScan.markC_none z' _
  unfold markC
  have p1 : (T r).marks.biUnion (fun b => recordOf (TX X) (bk book) (T r) b ∪
      Ioc b (b + (recordOf (TX X) (bk book) (T r) b).card)) =
      (T r).marks.biUnion (fun b => (IBLP.record X book r b).toFinset ∪
        (List.range' (b + 1) (IBLP.record X book r b).length).toFinset) :=
    biUnion_congr rfl fun b hb => by rw [c b hb, e b hb, Ioc_range]
  have p2 : (T r).marks.biUnion (fun b => Ioc b (b + (recordOf (TX X) (bk book) (T r) b).card)) =
      (T r).marks.biUnion (fun b => (List.range' (b + 1) (IBLP.record X book r b).length).toFinset) :=
    biUnion_congr rfl fun b hb => by rw [c b hb, Ioc_range]
  rw [p1, p2]
  have p3 : ∑ b ∈ (T r).marks, (recordOf (TX X) (bk book) (T r) b).card = (r.marks.flatMap (IBLP.record X book r)).length := by
    rw [← sum_rec nd rn]; exact sum_congr rfl fun b hb => by rw [e b hb]
  rw [p3]
  simp only [T, DRow.mk.injEq, true_and]
  constructor
  · ext x
    simp only [mem_union, mem_biUnion, List.mem_toFinset, mem_ordered, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (a | ⟨b, m, a | a⟩)
      · exact .inl (.inl a)
      · exact .inl (.inr ⟨b, m, a⟩)
      · exact .inr ⟨b, m, a⟩
    · rintro ((a | ⟨b, m, a⟩) | ⟨b, m, a⟩)
      · exact .inl a
      · exact .inr ⟨b, m, .inl a⟩
      · exact .inr ⟨b, m, .inr a⟩
  · ext x
    simp only [mem_union, mem_biUnion, List.mem_toFinset, mem_ordered, List.mem_append, List.mem_flatMap]

theorem erase_T (s : IBLP.Shape r N) (short : r.pts.length < 2 * r.period) :
    (T r).pts.erase (Row.lim (T r)) = (r.pts.take r.count ++ r.pts.drop r.period).toFinset := by
  have a := s.sum; have k := s.kind; have l := s.len
  have e := s.splitPoints (by omega)
  have st : r.stub = [r.center] := by unfold IBLP.Line.stub; rw [if_neg (by omega)]
  rw [st] at e
  have nd : (r.lefts ++ [r.center] ++ r.rights).Nodup := e ▸ s.inc.imp fun h => ne_of_lt h
  rw [lim_T s]
  change r.pts.toFinset.erase _ = (r.lefts ++ r.rights).toFinset
  rw [e]
  ext x
  simp only [mem_erase, List.mem_toFinset, List.mem_append, List.mem_singleton]
  rw [List.nodup_append, List.nodup_append] at nd
  obtain ⟨⟨_, _, d1⟩, _, d2⟩ := nd
  constructor
  · rintro ⟨n, (a | a) | a⟩
    · exact .inl a
    · exact absurd a n
    · exact .inr a
  · rintro (a | a)
    · exact ⟨d1 x a _ (by simp), .inl (.inl a)⟩
    · exact ⟨(d2 _ (by simp) x a).symm, .inr a⟩

theorem member_T (s : IBLP.Shape r N) {G : List ℕ} (o : G.Pairwise (· < ·)) {i : ℕ} :
    member N (T r) G.toFinset i = T (IBLP.member N r G i) := by
  have cg := card_list o
  have ct := card_T s
  unfold member IBLP.member
  simp only [ct, cg]
  simp only [T, DRow.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [RoadIblpRuleM.inc_lowest o, Ioc_range]
    have : (if r.pts.length < 2 * r.period ∧ i ≠ G.length then (T r).pts.erase (Row.lim (T r)) else (T r).pts) =
        (if (decide (r.pts.length < 2 * r.period) && !decide (i = G.length)) = true then
          r.pts.take r.count ++ r.pts.drop r.period else r.pts).toFinset := by
      by_cases a : r.pts.length < 2 * r.period
      · by_cases b : i = G.length
        · simp [a, b, T]
        · rw [if_pos ⟨a, b⟩, erase_T s a]; simp [a, b]
      · simp [a, T]
    refine (congrArg (fun z => z ∪ _ ∪ _) this).trans ?_
    ext x
    simp only [mem_union, List.mem_toFinset, mem_ordered, List.mem_append]
  · by_cases a : r.pts.length < 2 * r.period <;> by_cases b : i = G.length <;> simp [a, b]
  · rw [Ico_range, List.toFinset_append]

theorem family_T (s : IBLP.Shape r N) {G : List ℕ} (o : G.Pairwise (· < ·)) :
    family N (T r) G.toFinset = TX (IBLP.family N r G) := by
  unfold family IBLP.family TX
  rcases G with _ | ⟨g, G⟩
  · rfl
  · rw [if_neg (by simp), card_list o, if_neg (by simp), List.map_map]
    exact List.map_congr_left fun i _ => member_T s o

theorem push_T (f g : ℕ → ℕ) (r : IBLP.Line) :
    RoadIblpScan.mapR g (T (IBLP.pushLine f r)) = T (IBLP.pushLine (g ∘ f) r) := by
  unfold RoadIblpScan.mapR T IBLP.pushLine
  simp only [DRow.mk.injEq, true_and]
  constructor <;> (rw [image_T (g := g) (fun _ _ => rfl), List.map_map])
end
end LogicUnity.CrossRepo.IblpLink
