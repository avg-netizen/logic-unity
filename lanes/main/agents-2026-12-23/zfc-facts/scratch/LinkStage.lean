import LinkDone

/-! The stages of an expansion of a sound diagram: `Sound` of the outside file gives `MarkFacts`
at every stage, and the expansion commutes with the translation. -/
namespace LogicUnity.CrossRepo.IblpLink

open Finset RoadIblpRows RoadIblpDiagram RoadIblpNative RoadIblpMarks RoadIblpScan
open IBLP.WF030 (Sound Checked Indexed Complete)

section lists
theorem nd_of {l : List ℕ} (o : l.Pairwise (· < ·)) : l.Nodup := o.imp fun h => ne_of_lt h

theorem sorted_ordered {l : List ℕ} (h : (IBLP.ordered l).Nodup) : (IBLP.ordered l).Pairwise (· < ·) := by
  have a : (IBLP.ordered l).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (by simp; omega) (by simp; omega) _
  exact (a.and h).imp fun ⟨h, k⟩ => by have := of_decide_eq_true h; omega

theorem last_of_max {l : List ℕ} {N : ℕ} (o : l.Pairwise (· < ·)) (m : N ∈ l) (b : ∀ x ∈ l, x ≤ N) :
    l.getLast? = some N := by
  have ne : l ≠ [] := List.ne_nil_of_mem m
  rw [List.getLast?_eq_some_getLast ne]
  congr 1
  refine le_antisymm (b _ (List.getLast_mem ne)) ?_
  rw [← List.dropLast_concat_getLast ne] at m o
  rcases List.mem_append.mp m with h | h
  · exact (o.rel_of_mem_append h (by simp)).le
  · exact (List.mem_singleton.mp h).le
end lists

/-- a checked row with marks has step at least 2 -/
theorem step_two {Z : IBLP.Diagram} {r : IBLP.Line} {N b : ℕ} (rows : IBLP.Rows Z) (s : IBLP.Shape r N)
    (N1 : N ≤ Z.length) (c : Checked Z r) (m : b ∈ r.marks) : 1 < r.period := by
  by_contra k
  have pos := s.pos
  have one : r.period = 1 := by omega
  obtain ⟨t, path, cen, big⟩ := c.exact b m
  have w := c.window b m
  have d := w.data s
  obtain ⟨i, lo, hi, rfl⟩ := w
  rw [s.nextAt (by omega)] at cen
  have e := path.ends
  have h1 : r.atN (r.period + i) = r.atN (i + 1) := by rw [one, Nat.add_comm]
  rw [h1] at e d
  have T := rows t (by omega) (by omega)
  have := T.beforeEnd (j := (IBLP.line Z t).count) (by have := T.sum; omega)
  unfold IBLP.Line.center at cen
  omega

section
variable {X : IBLP.Diagram} (S : Sound X) (p : 0 < (IBLP.active X).pivot)
include S p

theorem bareX : IBLP.Bare X X.length := (Complete.mk S S.indexed).bare (S.ready p)

theorem outSound (k : ℕ) : Sound (IBLP.cursor X k).out := by
  rcases k with _ | k
  · exact S.prefix (List.dropLast_prefix X)
  · have h := bareX S p
    have := S.next (k + 2)
    rw [h.ready.opExpand] at this
    exact this.prefix (h.finished (k + 1))

variable {v : ℕ} (lo : X.length ≤ v)
include lo

theorem outN : (IBLP.stage X v).out.length + 1 = IBLP.pin X v := (bareX S p).before lo

theorem shiftShape : IBLP.Shape (IBLP.shifted X v) (IBLP.pin X v) :=
  (bareX S p).raisedShape (Nat.lt_of_lt_of_le (bareX S p).ne lo)

theorem shiftWindow : ∀ b ∈ (IBLP.shifted X v).marks, ∃ u ∈ (IBLP.bareRow X v).marks, IBLP.pin X u = b ∧
    IBLP.Interior (IBLP.shifted X v) b := by
  intro b hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
  have h := bareX S p
  have pos := Nat.lt_of_lt_of_le h.ne lo
  exact ⟨u, hu, rfl, ((⟨rfl, rfl⟩ : IBLP.Mapped (IBLP.pin X) (IBLP.bareRow X v) (IBLP.shifted X v)).star
    (h.bareShape pos) (h.raisedShape pos) ((h.rawStars lo).window u hu)).1⟩

theorem shiftNodup : (IBLP.shifted X v).marks.Nodup := by
  have h := bareX S p
  refine List.Nodup.map (fun a b e => ?_) (h.rawStars lo).distinct
  rcases lt_trichotomy a b with l | l | l
  · have := h.rising l; omega
  · exact l
  · have := h.rising l; omega

/-- the finished rows of one family -/
theorem packRow {i : ℕ} (hi : i ≤ (IBLP.ins X v).length) :
    IBLP.Shape (IBLP.native (IBLP.pin X v) (IBLP.enhanced X v) (IBLP.ins X v) i) (IBLP.pin X v + i) ∧
    Checked (IBLP.stage X (v + 1)).out (IBLP.native (IBLP.pin X v) (IBLP.enhanced X v) (IBLP.ins X v) i) ∧
    IBLP.pin X v + i ≤ (IBLP.stage X (v + 1)).out.length := by
  have h := bareX S p
  have st := h.rawStars lo
  have Z : Sound (IBLP.stage X (v + 1)).out := outSound S p _
  have len := h.itemLen lo st
  have N := outN S p lo
  have a := h.nextRows lo st
  have L : IBLP.pin X v + i ≤ (IBLP.stage X (v + 1)).out.length := by rw [a, List.length_append, len]; omega
  have e : IBLP.line (IBLP.stage X (v + 1)).out (IBLP.pin X v + i) =
      IBLP.native (IBLP.pin X v) (IBLP.enhanced X v) (IBLP.ins X v) i := by
    have q := IBLP.lineApp (IBLP.stage X v).out (IBLP.packet X v) rfl i
    rw [N] at q; rw [a]; exact q
  have pos : 0 < IBLP.pin X v + i := by omega
  exact ⟨e ▸ Z.rows _ pos L, e ▸ Z.indexed _ pos L, L⟩

omit S p lo in
theorem enh_none (e : (IBLP.shifted X v).marks = []) : IBLP.enhanced X v = IBLP.shifted X v := by
  unfold IBLP.enhanced IBLP.markCompletion; rw [e]; rfl

/-- the completed row before its native completion is well formed, and rows with marks are not long -/
theorem enhShape : IBLP.Shape (IBLP.enhanced X v) (IBLP.pin X v) ∧
    ((IBLP.shifted X v).marks ≠ [] → 1 < (IBLP.shifted X v).period ∧ (IBLP.shifted X v).count ≤ (IBLP.shifted X v).period) := by
  have R := shiftShape S p lo
  by_cases m : (IBLP.shifted X v).marks = []
  · rw [enh_none m]; exact ⟨R, fun h => absurd m h⟩
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ m
  obtain ⟨u, hu, rfl, w⟩ := shiftWindow S p lo b hb
  have c3 := (w.data R).2.2.2.2.2.2.2
  obtain ⟨top, chk, le⟩ := packRow S p lo le_rfl
  have ndS : (IBLP.enhanced X v).pts.Nodup := IBLP.nativeTopNodup (nd_of top.inc)
  have D : IBLP.Frozen (IBLP.shifted X v) (IBLP.enhanced X v) _ := IBLP.freeze R _ _
  have cE := D.count R
  have pE := D.per
  have form : IBLP.enhanced X v = IBLP.markCompletion (IBLP.stage X v).out (IBLP.stage X v).book (IBLP.shifted X v) := rfl
  have ne : (IBLP.shifted X v).marks.isEmpty = false := by simpa [List.isEmpty_iff] using m
  have so : (IBLP.enhanced X v).pts.Pairwise (· < ·) := by
    rw [form] at ndS ⊢
    unfold IBLP.markCompletion at ndS ⊢
    rw [ne] at ndS ⊢
    exact sorted_ordered ndS
  have big : (IBLP.enhanced X v).count ≤ (IBLP.enhanced X v).period := by
    by_cases g : IBLP.ins X v = []
    · rw [g] at top chk le
      have two := step_two (b := IBLP.pin X u) (outSound S p _).rows top le chk (by
        change _ ∈ (IBLP.enhanced X v).marks
        rw [form]; unfold IBLP.markCompletion; rw [ne]
        exact mem_ordered.mpr (List.mem_append_left _ hb))
      have := top.kind
      change 1 < (IBLP.enhanced X v).period at two
      change (IBLP.enhanced X v).period = 1 ∨ _ at this
      rcases this with a | a | a
      · omega
      · exact a.le
      · change (IBLP.enhanced X v).count + 1 = (IBLP.enhanced X v).period at a; omega
    · by_contra k
      apply g
      unfold IBLP.ins IBLP.gap
      rw [if_pos (.inr (by unfold IBLP.Line.count at k; omega))]
  have r2 : (IBLP.shifted X v).count ≤ (IBLP.shifted X v).period := by omega
  refine ⟨D.shape R (by omega) so (last_of_max so ?_ ?_), fun _ => ⟨by omega, r2⟩⟩
  · refine D.pts.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_of_getLast? R.last
  · intro x hx
    by_cases g : IBLP.ins X v = []
    · rw [g] at top; exact top.bounded hx
    rw [IBLP.nativeAt g le_rfl] at top
    have q := top.inc
    have f : (IBLP.member (IBLP.pin X v) (IBLP.enhanced X v) (IBLP.ins X v) (IBLP.ins X v).length).pts =
        IBLP.ordered ((IBLP.enhanced X v).pts ++ (IBLP.ins X v).take ((IBLP.ins X v).length + 1) ++
          List.range' (IBLP.pin X v + 1) (IBLP.ins X v).length) := by
      unfold IBLP.member; simp
    have hb := top.bounded (a := x) (by rw [f]; exact mem_ordered.mpr (by simp [hx]))
    by_contra l
    rw [f] at q
    have nd := (List.mergeSort_perm _ _).nodup_iff.mp (nd_of q)
    rw [List.nodup_append] at nd
    exact nd.2.2 x (by simp [hx]) x (List.mem_range'_1.mpr (by omega)) rfl

theorem insGap : IBLP.InGap (IBLP.enhanced X v) (IBLP.ins X v) := by
  have := (enhShape S p lo).1
  rw [← outN S p lo] at this
  exact IBLP.inGap (outSound S p _).rows this

/-- what holds at one stage -/
structure Fit (X : IBLP.Diagram) (v : ℕ) : Prop where
  recs : ∀ b ∈ (IBLP.shifted X v).marks, (IBLP.reads X v b).Nodup
  facts : RoadIblpFacts.MarkFacts (TX (IBLP.stage X v).out) (bk (IBLP.stage X v).book) (T (IBLP.shifted X v))
  pivot : (IBLP.enhanced X v).pivot = (IBLP.shifted X v).pivot
  center : (IBLP.enhanced X v).center = (IBLP.shifted X v).center

theorem mark_eq (rn : ∀ b ∈ (IBLP.shifted X v).marks, (IBLP.reads X v b).Nodup) :
    markC (T (IBLP.shifted X v)) (recordOf (TX (IBLP.stage X v).out) (bk (IBLP.stage X v).book) (T (IBLP.shifted X v))) =
      T (IBLP.enhanced X v) :=
  markC_T (outSound S p _).rows (shiftShape S p lo) (shiftNodup S p lo)
    (fun b hb => let ⟨_, _, _, w⟩ := shiftWindow S p lo b hb; w) rn

/-- the first row of a family has the pivot of the row before completion -/
theorem first_pivot (f : Fit X v) : (IBLP.stream X (IBLP.pin X v)).pivot = IBLP.pin X (IBLP.bareRow X v).pivot := by
  have h := bareX S p
  have pos := Nat.lt_of_lt_of_le h.ne lo
  have m : (IBLP.shifted X v).pivot = IBLP.pin X (IBLP.bareRow X v).pivot :=
    (⟨rfl, rfl⟩ : IBLP.Mapped (IBLP.pin X) (IBLP.bareRow X v) (IBLP.shifted X v)).pivot (h.bareShape pos)
  have r := h.readRow (i := 0) lo (h.rawStars lo) (Nat.zero_le _)
  rw [Nat.add_zero] at r
  rw [r, ← m, ← f.pivot]
  change (IBLP.native (IBLP.pin X v) (IBLP.enhanced X v) (IBLP.ins X v) 0).pivot = _
  by_cases g : IBLP.ins X v = []
  · rw [g]; rfl
  have E := (enhShape S p lo).1
  have G := insGap S p lo
  have F := (packRow S p lo (Nat.zero_le _)).1
  rw [IBLP.nativeAt g (Nat.zero_le _)] at F ⊢
  have c : ¬((IBLP.enhanced X v).period = 1 ∨ 2 * (IBLP.enhanced X v).period < (IBLP.enhanced X v).pts.length) := by
    intro c; apply g; unfold IBLP.ins IBLP.gap; rw [if_pos c]
  have E' := shape_T E
  have site : Site (IBLP.pin X v) (T (IBLP.enhanced X v)) (IBLP.ins X v).toFinset
      (Row.pivot (T (IBLP.enhanced X v))) (Row.lim (T (IBLP.enhanced X v))) :=
    { top := E'.top
      step := by have := E.pos; change 2 ≤ (IBLP.enhanced X v).period; omega
      notLong := by rw [card_T E]; change _ ≤ 2 * (IBLP.enhanced X v).period; omega
      piv := E'.pivot
      lim := E'.lim
      mid := fun x hx => by rw [pivot_T E, lim_T E]; exact G.bounds x (List.mem_toFinset.mp hx) }
  have q := site.member_pivot (i := 0) (Nat.zero_le _) (.inl ⟨rfl, rfl⟩)
  rw [member_T E G.sorted] at q
  rw [← pivot_T F, ← pivot_T E]
  refine nth_eq q.1 ?_
  have := q.2.2
  rw [cnt_top (shape_T F).top.2] at this
  omega

theorem fit_of (ih : ∀ t, X.length ≤ t → t < v → Fit X t) : Fit X v := by
  have h := bareX S p
  have R := shiftShape S p lo
  have O : IBLP.Rows (IBLP.stage X v).out := (outSound S p (v - X.length)).rows
  have look : ∀ b ∈ (IBLP.shifted X v).marks, (IBLP.reads X v b).Nodup ∧
      ∀ s ∈ IBLP.reads X v b, (IBLP.shifted X v).paired b < s ∧ s < (IBLP.shifted X v).afterPaired b := by
    intro b hb
    obtain ⟨u, hu, rfl, w⟩ := shiftWindow S p lo b hb
    rcases h.lookup lo (fun t a c => first_pivot S p a (ih t a c)) hu with e | ⟨t, a, c, e1, e2, _, e⟩
    · rw [e]; exact ⟨List.nodup_nil, fun s hs => absurd hs (List.not_mem_nil)⟩
    · rw [e, ← e1, ← e2, ← (ih t a c).pivot, ← (ih t a c).center]
      have G := insGap S p a
      exact ⟨nd_of G.sorted, G.bounds⟩
  have rn := fun b hb => (look b hb).1
  have e := mark_eq S p lo rn
  have E := enhShape S p lo
  have facts : RoadIblpFacts.MarkFacts (TX (IBLP.stage X v).out) (bk (IBLP.stage X v).book) (T (IBLP.shifted X v)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [TX_length, outN S p lo]; exact shape_T R
    · intro b hb
      obtain ⟨_, _, _, w⟩ := shiftWindow S p lo b (List.mem_toFinset.mp hb)
      exact window_T R w
    · by_cases m : (IBLP.shifted X v).marks = []
      · left; simp [T, m]
      · right
        have := (E.2 m).2; have := R.sum
        rw [card_T R]; change _ ≤ 2 * (IBLP.shifted X v).period; omega
    · intro b hb s hs
      have hb' := List.mem_toFinset.mp hb
      obtain ⟨_, _, _, w⟩ := shiftWindow S p lo b hb'
      rw [record_T O R w] at hs
      rw [(source_T R w).1, (source_T R w).2]
      exact (look b hb').2 s (List.mem_toFinset.mp hs)
    · rw [e, card_T E.1, card_T R]
      have D : IBLP.Frozen (IBLP.shifted X v) (IBLP.enhanced X v) (IBLP.reads X v) := IBLP.freeze R _ _
      have l := D.pts.length_eq
      rw [IBLP.unionPts, List.length_append, List.length_append, IBLP.rightLength] at l
      rw [l, ← sum_rec (shiftNodup S p lo) rn]
      have : ∀ b ∈ (T (IBLP.shifted X v)).marks,
          (recordOf (TX (IBLP.stage X v).out) (bk (IBLP.stage X v).book) (T (IBLP.shifted X v)) b).card =
            (IBLP.reads X v b).toFinset.card := by
        intro b hb
        obtain ⟨_, _, _, w⟩ := shiftWindow S p lo b (List.mem_toFinset.mp hb)
        rw [record_T O R w]; rfl
      rw [sum_congr rfl this]
      change _ = _ + 2 * ∑ b ∈ (IBLP.shifted X v).marks.toFinset, _
      omega
  have ok := facts.ok
  have key : (IBLP.enhanced X v).pivot = (IBLP.shifted X v).pivot ∧
      (IBLP.enhanced X v).center = (IBLP.shifted X v).center := by
    rcases ok.fits with m | f
    · have m' : (IBLP.shifted X v).marks = [] := by simpa [T] using m
      rw [enh_none m']; exact ⟨rfl, rfl⟩
    · have R' := shape_T R
      have q := markC_site f R'.top R'.pivot R'.lim
      rw [e] at q
      rw [← pivot_T E.1, ← lim_T E.1, ← pivot_T R, ← lim_T R]
      have sub : ∀ x ∈ (T (IBLP.shifted X v)).pts, x ∈ (T (IBLP.enhanced X v)).pts := by
        intro x hx; rw [← e]; exact mem_union_left _ hx
      exact ⟨nth_eq (sub _ R'.pivot.1) q.1, nth_eq (sub _ R'.lim.1) q.2⟩
  exact ⟨rn, facts, key.1, key.2⟩

theorem fit : Fit X v := by
  induction v using Nat.strongRecOn with
  | ind v ih => exact fit_of S p lo fun t a c => ih t c a

end

section
variable {X : IBLP.Diagram} (S : Sound X) (p : 0 < (IBLP.active X).pivot)
include S p

/-- **The scan commutes with the translation, and `MarkFacts` holds at every stage.** -/
theorem scan_T : ∀ m k,
    Stages native RoadIblpFacts.MarkFacts m (TX (IBLP.cursor X k).out) (bk (IBLP.cursor X k).book)
      (TX (((List.range' (X.length + k) m).map (IBLP.bareRow X)).map (IBLP.pushLine (IBLP.cursor X k).addr))) ∧
    scan m (TX (IBLP.cursor X k).out) (bk (IBLP.cursor X k).book)
      (TX (((List.range' (X.length + k) m).map (IBLP.bareRow X)).map (IBLP.pushLine (IBLP.cursor X k).addr))) =
      TX (IBLP.cursor X (k + m)).out := by
  have h := bareX S p
  intro m
  induction m with
  | zero => exact fun k => ⟨trivial, rfl⟩
  | succ m ih =>
    intro k
    have lo : X.length ≤ X.length + k := Nat.le_add_right _ _
    have st : IBLP.stage X (X.length + k) = IBLP.cursor X k := by unfold IBLP.stage; rw [Nat.add_sub_cancel_left]
    have R := shiftShape S p lo
    have row1 : IBLP.pushLine (IBLP.cursor X k).addr (IBLP.bareRow X (X.length + k)) = IBLP.shifted X (X.length + k) := by
      have sh := h.bareShape (Nat.lt_of_lt_of_le h.ne lo)
      have a : ∀ w ∈ (IBLP.bareRow X (X.length + k)).pts, (IBLP.cursor X k).addr w = IBLP.pin X w :=
        fun w g => h.finalAddr (sh.bounded g)
      have b : ∀ w ∈ (IBLP.bareRow X (X.length + k)).marks, (IBLP.cursor X k).addr w = IBLP.pin X w :=
        fun w g => a _ (((h.rawStars lo).window _ g).data sh).1
      simp only [IBLP.shifted, IBLP.pushLine, List.map_congr_left a, List.map_congr_left b]
    have F := fit S p lo
    have E := (enhShape S p lo).1
    have O := (outSound S p k).rows
    have N := outN S p lo
    have me := mark_eq S p lo F.recs
    have mf := F.facts
    have fe := h.fillEq lo (h.rawStars lo)
    have nr := h.nextRows lo (h.rawStars lo)
    have nb := congrArg IBLP.Editor.book (IBLP.stageNext lo)
    have na := congrArg IBLP.Editor.addr (IBLP.stageNext lo)
    have st' : IBLP.stage X (X.length + k + 1) = IBLP.cursor X (k + 1) := by
      unfold IBLP.stage; congr 1; omega
    rw [st'] at nr nb na
    rw [st] at N me mf nr nb na fe
    simp only [IBLP.Editor.add] at nb na
    rw [fe] at nb na
    have ge : IBLP.gap (IBLP.cursor X k).out (IBLP.enhanced X (X.length + k)) = IBLP.ins X (X.length + k) := by
      unfold IBLP.ins; rw [st]
    have G := (insGap S p lo).sorted
    have nat := native_T O E
    rw [ge] at nat
    have cG := card_list G
    rw [List.range'_succ, List.map_cons, List.map_cons, row1]
    have rest : ((((List.range' (X.length + k + 1) m).map (IBLP.bareRow X)).map
        (IBLP.pushLine (IBLP.cursor X k).addr)).map T).map (raise (IBLP.pin X (X.length + k)) (IBLP.ins X (X.length + k)).length)
        = TX (((List.range' (X.length + (k + 1)) m).map (IBLP.bareRow X)).map (IBLP.pushLine (IBLP.cursor X (k + 1)).addr)) := by
      unfold TX
      rw [List.map_map, List.map_map, List.map_map, List.map_map, List.map_map, Nat.add_assoc]
      apply List.map_congr_left
      intro w _
      simp only [Function.comp]
      rw [raise_eq, push_T, na, N]
      rfl
    have out' : TX (IBLP.cursor X k).out ++ family (IBLP.pin X (X.length + k)) (T (IBLP.enhanced X (X.length + k)))
        (IBLP.ins X (X.length + k)).toFinset = TX (IBLP.cursor X (k + 1)).out := by
      rw [family_T E G, nr]; exact (List.map_append ..).symm
    have book' : bk (IBLP.cursor X k).book ++ ((IBLP.ins X (X.length + k)).toFinset ::
        List.replicate (IBLP.ins X (X.length + k)).length ∅) = bk (IBLP.cursor X (k + 1)).book := by
      rw [nb]; unfold bk; rw [List.map_append, List.map_cons, List.map_replicate]; rfl
    have len : (TX (IBLP.cursor X k).out).length + 1 = IBLP.pin X (X.length + k) := by rw [TX_length, N]
    obtain ⟨i1, i2⟩ := ih (k + 1)
    unfold TX at i1 i2 out' len me nat mf ⊢
    rw [List.map_cons]
    constructor
    · rw [Stages]
      refine ⟨mf, ?_⟩
      try dsimp only
      rw [me, nat, cG, len, out', book', rest]
      exact i1
    · rw [scan]
      try dsimp only
      rw [me, nat, cG, len, out', book', rest]
      refine i2.trans ?_
      rw [show k + 1 + m = k + (m + 1) by omega]

omit S p in
theorem push_id (l : IBLP.Diagram) : l.map (IBLP.pushLine id) = l := by
  rw [show IBLP.pushLine id = id from funext fun r => by simp [IBLP.pushLine], List.map_id]

theorem fresh_T (n : ℕ) : RoadIblpFacts.fresh (TX X) n = TX (((List.range' (X.length + 0)
    ((IBLP.copies X n).length - X.length)).map (IBLP.bareRow X)).map (IBLP.pushLine (IBLP.cursor X 0).addr)) := by
  have h := bareX S p
  unfold RoadIblpFacts.fresh
  rw [copies_T h, TX_length]
  change _ = TX (List.map (IBLP.pushLine id) _)
  rw [push_id, Nat.add_zero, ← h.raw]
  unfold TX; rw [List.map_drop, List.map_dropLast]

/-- **Facts, field `stage`**, for one sound diagram -/
theorem stage_T (n : ℕ) : Stages native RoadIblpFacts.MarkFacts (RoadIblpFacts.fresh (TX X) n).length (TX X).dropLast
    (List.replicate ((TX X).length - 1) ∅) (RoadIblpFacts.fresh (TX X) n) := by
  have := (scan_T S p ((IBLP.copies X n).length - X.length) 0).1
  rw [← fresh_T S p] at this
  have len : (RoadIblpFacts.fresh (TX X) n).length = (IBLP.copies X n).length - X.length := by
    rw [fresh_T S p]; simp [TX]
  rw [len]
  convert this using 1
  · unfold TX; rw [← List.map_dropLast]; rfl
  · rw [TX_length]; change _ = bk (List.replicate (X.length - 1) []); unfold bk; rw [List.map_replicate]; rfl

theorem expand_T (n : ℕ) : expand (TX X) n = TX (IBLP.expand X n) := by
  have h := bareX S p
  have := (scan_T S p ((IBLP.copies X n).length - X.length) 0).2
  rw [← fresh_T S p, Nat.zero_add, ← h.read] at this
  have len : (RoadIblpFacts.fresh (TX X) n).length = (IBLP.copies X n).length - X.length := by
    rw [fresh_T S p]; simp [TX]
  rw [← this, ← len]
  unfold expand RoadIblpFacts.fresh
  dsimp only
  congr 1
  · unfold TX; rw [← List.map_dropLast]; rfl
  · rw [TX_length]; change _ = bk (List.replicate (X.length - 1) []); unfold bk; rw [List.map_replicate]; rfl
end

/-- **The operation commutes with the translation**, for sound diagrams -/
theorem op_T {X : IBLP.Diagram} (S : Sound X) (n : ℕ) : op (TX X) n = TX (IBLP.op X n) := by
  have pe : Row.pivot (last (TX X)) = (IBLP.active X).pivot := by
    rw [last_T]; refine pivot_ok ?_
    rw [← IBLP.activeLine]; exact line_ok S.rows _
  unfold op IBLP.op
  rw [pe]
  split
  · unfold TX; rw [List.map_dropLast]
  · next c =>
    have p : 0 < (IBLP.active X).pivot := by omega
    split
    · rw [expand_T S p, TX_length]; unfold TX; rw [List.map_take]
    · exact expand_T S p _
end LogicUnity.CrossRepo.IblpLink
