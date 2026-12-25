import LogicUnity.CrossRepo.RoadIblpCall

/-! The limit rule (Lemma 8 of `iblp-trial/HAND.md`): repeated copies by a control row {a, n} of step 1.
The diagram may complete rows here; the covering allows it, so nothing has to be shown about that. -/
namespace LogicUnity.CrossRepo.RoadIblpLimit

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall

/-- the completions on both sides, for any bare rows -/
theorem cover_go {D Y P : Diagram} {src : List DRow} {φ : ℕ → ℕ} {k : ℕ} (F : Facts D) (rY : Reach D Y)
    (pY : 0 < Row.pivot (last Y)) (k0 : 0 < k) (N2 : 2 ≤ Y.length) (neP : P ≠ [])
    (fA : ∀ v, 0 < v → v ≤ (P ++ src).length → Fine (row (P ++ src) v) v) (mA : ∀ v, (row (P ++ src) v).marks = ∅)
    (sB : ∀ v, 0 < v → v ≤ (Y.dropLast ++ fresh Y k).length → Shape (row (Y.dropLast ++ fresh Y k) v) v ∧
      (row (Y.dropLast ++ fresh Y k) v).marks ⊆ (row (Y.dropLast ++ fresh Y k) v).pts)
    (c : Cov φ (P ++ src) (Y.dropLast ++ fresh Y k)) (hn : φ (P.length + 1) = Y.length) :
    ∃ φ', Cov φ' (strip (scanG nativeT src.length P (List.replicate P.length ∅) src)) (op Y (k + 1)) ∧
      Tape (strip (scanG nativeT src.length P (List.replicate P.length ∅) src)) := by
  have tA : ∀ v, 0 < v → v ≤ P.length → Fine (row P v) v := by
    intro v a b
    rw [← row_append_left (Y := src) a b]; exact fA v a (by rw [List.length_append]; omega)
  have rA : ∀ i, row (P ++ src) (P.length + 1 + i) = src_ src i := fun i => row_append_right i
  obtain ⟨stA, fA'⟩ := tape_scan src.length src rfl P (List.replicate P.length ∅) neP tA
    (fun i hi => by rw [← rA i]; exact ⟨mA _, fA _ (by omega) (by rw [List.length_append]; omega)⟩)
  set A' := scanG nativeT src.length P (List.replicate P.length ∅) src with hA'
  obtain ⟨ψA, UA, recA, dA, _⟩ := scan_done steady_nativeT src.length src rfl P (List.replicate P.length ∅)
    neP (by simp)
    (fun i hi x hx => by rw [← rA i] at hx; exact (fA _ (by omega) (by rw [List.length_append]; omega)).shape.top.2 x hx)
    (fun i hi => by rw [← rA i, mA]; exact empty_subset _)
    (fun v a b => (fA' v a b).shape.top) stA
  have CA := comp_of_done neP dA
  set srcB := fresh Y k with hsB
  have neY : Y.dropLast ≠ [] := by
    intro q; have := congrArg List.length q; rw [List.length_dropLast, List.length_nil] at this; omega
  have lY1 : Y.dropLast.length + 1 = Y.length := by rw [List.length_dropLast]; omega
  have eZ : op Y (k + 1) = scanG native srcB.length Y.dropLast (List.replicate (Y.length - 1) ∅) srcB := by
    unfold op
    rw [if_neg (by omega)]
    by_cases e : k = 0
    · omega
    · rw [if_neg (by omega)]; exact scan_eq _ _ _ _
  set Z := op Y (k + 1) with hZ
  have rZ : Reach D Z := .next rY (k + 1)
  have shZ := F.shape Z rZ
  have rB : ∀ i, row (Y.dropLast ++ srcB) (Y.dropLast.length + 1 + i) = src_ srcB i := fun i => row_append_right i
  have stB := Stages.imp (fun _ _ _ m => MarkFacts.ok m) _ _ _ _ (F.stage Y rY pY k k0)
  rw [← hsB] at stB
  obtain ⟨ψB, UB, recB, dB, _⟩ := scan_done steady_native srcB.length srcB rfl Y.dropLast (List.replicate (Y.length - 1) ∅)
    neY (by simp)
    (fun i hi x hx => by rw [← rB i] at hx; exact (sB _ (by omega) (by rw [List.length_append]; omega)).1.top.2 x hx)
    (fun i hi => by rw [← rB i]; exact (sB _ (by omega) (by rw [List.length_append]; omega)).2)
    (by rw [← eZ]; exact fun v a b => (shZ v a b).top) stB
  have CB := comp_of_done neY dB
  rw [← eZ] at CB
  obtain ⟨φ₂, c2, _⟩ := cover_scan CA CB c (hn.trans lY1.symm) mA (fun v a b => (fA v a b).shape) (fun v a b => (sB v a b).1)
    (fun v a b => (fA' v a b).shape) shZ (fun v a b => (fA' v a b).plump) (F.ways Z rZ)
  refine ⟨φ₂, c2.strip, fun v a b => ?_, fun v => by rw [row_strip]⟩
  have l : (strip A').length = A'.length := by simp [strip]
  rw [row_strip]
  have := fA' v a (by rwa [l] at b)
  exact ⟨⟨this.shape.top, this.shape.pos, this.shape.len, this.shape.kind⟩, this.plump⟩

/-- the last row is {lo, n} with step 1 -/
structure Ends (X : Diagram) (lo : ℕ) : Prop where
  pts : (last X).pts = {lo, X.length}
  step : (last X).step = 1
  pos : 0 < lo
  lt : lo < X.length

section
variable {X : Diagram} {lo : ℕ} (e : Ends X lo)
include e

theorem Ends.cnts : cnt (last X).pts lo = 1 ∧ cnt (last X).pts X.length = 0 := by
  rw [e.pts]
  have := e.lt
  constructor
  · rw [cnt, card_eq_one]; refine ⟨X.length, ?_⟩
    ext z; simp only [mem_filter, mem_insert, mem_singleton]; omega
  · rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz
    simp only [mem_insert, mem_singleton] at hz; omega

theorem Ends.pivot : Row.pivot (last X) = lo :=
  nth_eq (by rw [e.pts]; simp) (by rw [e.step]; exact e.cnts.1)

theorem Ends.lim : Row.lim (last X) = X.length :=
  nth_eq (by rw [e.pts]; simp) (by rw [e.step]; exact e.cnts.2)

theorem Ends.low : Row.low (last X) = lo := by
  refine nth_eq (by rw [e.pts]; simp) ?_
  rw [e.cnts.1, e.pts, card_pair (by have := e.lt; omega)]

theorem Ends.shape : Shape (last X) X.length := by
  have := e.lt
  refine ⟨⟨by rw [e.pts]; simp, fun x hx => ?_⟩, by rw [e.step]; omega, ?_, .inl e.step⟩
  · rw [e.pts] at hx; simp only [mem_insert, mem_singleton] at hx; omega
  · rw [e.pts, e.step, card_pair (by omega)]; omega

theorem Ends.good (P : Finset ℕ) : Good (last X) P := by
  intro x _ a b; rw [e.low] at a; rw [e.pivot] at b; omega

theorem Ends.first {m : ℕ} (h : First (last X) m) : m = lo := by
  refine h.uniq ⟨by rw [e.pts]; simp, fun x hx => ?_⟩
  rw [e.pts] at hx; simp only [mem_insert, mem_singleton] at hx; have := e.lt; omega

theorem Ends.pair {x y : ℕ} (h : Pair (last X) x y) : x = lo ∧ y = X.length := by
  have l := h.lt (by rw [e.step]; omega)
  have a := h.1; have b := h.2.1
  rw [e.pts] at a b
  simp only [mem_insert, mem_singleton] at a b; have := e.lt; omega

theorem Ends.is_pair : Pair (last X) lo X.length :=
  ⟨by rw [e.pts]; simp, by rw [e.pts]; simp, by rw [e.cnts.1, e.cnts.2, e.step]⟩

theorem Ends.is_first : First (last X) lo :=
  ⟨by rw [e.pts]; simp, fun x hx => by
    rw [e.pts] at hx; simp only [mem_insert, mem_singleton] at hx; have := e.lt; omega⟩

theorem Ends.copy_eq : copy X = bareCopy X (X.length - lo) ++ [transfer X (last X) (last X)] := by
  unfold copy bareCopy
  rw [List.append_assoc]; congr 1
  rw [e.pivot]
  have := e.lt; have := e.pos
  have h1 : ((X.drop (lo - 1)).map (transfer X (last X))).length = X.length - lo + 1 := by simp; omega
  apply List.ext_getElem
  · rw [h1]; simp; omega
  · intro i a b
    rw [h1] at a
    rw [List.getElem_append]
    split
    · simp
    · next h =>
      have : i = X.length - lo := by simp at h; omega
      simp only [List.getElem_map, List.getElem_drop, List.getElem_singleton]
      congr 1
      refine Eq.trans ?_ (List.getD_eq_getElem X _ (show X.length - 1 < X.length by omega)).symm
      congr 1; omega

theorem Ends.copy_len : (copy X).length = X.length + (X.length - lo) := by
  have := e.lt; have := e.pos
  rw [e.copy_eq, List.length_append, bare_length (by rw [e.pivot]; omega) (by rw [e.pivot]; exact e.pos)]
  simp; omega

theorem Ends.copy_dropLast : (copy X).dropLast = bareCopy X (X.length - lo) := by
  rw [e.copy_eq, List.dropLast_concat]

theorem Ends.copy_last : last (copy X) = transfer X (last X) (last X) := by
  have l := e.copy_len
  unfold last row
  have := e.lt
  rw [List.getD_eq_getElem _ _ (by omega)]
  have : (copy X)[(copy X).length - 1]'(by omega) = (copy X).getLast (by intro h; rw [h] at l; simp at l; omega) :=
    (List.getLast_eq_getElem _).symm
  rw [this]
  simp only [e.copy_eq, List.getLast_append_singleton]; rfl

theorem Ends.next : Ends (copy X) X.length := by
  have := e.lt
  have h1 : Row.ren (last X) X.length lo = X.length := by
    rw [ren_high e.shape (by rw [e.pivot]), e.pivot]; omega
  have h2 : Row.ren (last X) X.length X.length = (copy X).length := by
    rw [ren_high e.shape (by rw [e.pivot]; omega), e.pivot, e.copy_len]
  refine ⟨?_, ?_, by omega, by rw [e.copy_len]; omega⟩
  · rw [e.copy_last]
    change (last X).pts.image _ = _
    rw [e.pts, image_insert, image_singleton, h1, h2]
  · rw [e.copy_last]; exact e.step

theorem Ends.row_old {v : ℕ} (a : 0 < v) (b : v < (copy X).length) :
    row (copy X) v = row (bareCopy X (X.length - lo)) v := by
  rw [← e.copy_dropLast]
  unfold row
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [List.length_dropLast]; omega), List.getElem_dropLast]

/-- every row of the copy, except the last, is an old row or a renamed one -/
theorem Ends.rows {G : DRow → ℕ → Prop} (old : ∀ v, 0 < v → v < X.length → G (row X v) v)
    (new : ∀ w, lo ≤ w → w < X.length → G (transfer X (last X) (row X w)) (w + (X.length - lo))) :
    ∀ v, 0 < v → v < (copy X).length → G (row (copy X) v) v := by
  intro v a b
  have := e.lt; have := e.pos
  rw [e.row_old a b]
  rw [e.copy_len] at b
  by_cases o : v < X.length
  · rw [bare_old a o]; exact old v a o
  · have h := bare_new (X := X) (k := X.length - lo) (by omega) (by rw [e.pivot]; exact e.pos) (i := v - X.length) (by omega)
      (by rw [e.pivot]; omega)
    rw [show X.length + (v - X.length) = v by omega, e.pivot] at h
    rw [h]
    have := new (lo + (v - X.length)) (by omega) (by omega)
    rwa [show lo + (v - X.length) + (X.length - lo) = v by omega] at this
end

theorem Ends.shift {X : Diagram} {lo : ℕ} (e : Ends X lo) {w : ℕ} (a : lo ≤ w) :
    Row.ren (last X) X.length w = w + (X.length - lo) := by
  rw [ren_high e.shape (by rw [e.pivot]; exact a), e.pivot]

/-- the state after k copies on both sides -/
structure Run (φ₀ : ℕ → ℕ) (n : ℕ) (T X : Diagram) : Prop where
  ends : ∃ φ lo, Ends T lo ∧ Ends X (φ lo) ∧ PreCov φ T X ∧ φ T.length = X.length ∧ ∀ x ≤ n, φ x = φ₀ x
  le : n ≤ T.length
  fine : ∀ v, 0 < v → v < T.length → Fine (row T v) v ∧ (row T v).marks = ∅
  shape : ∀ v, 0 < v → v < X.length → Shape (row X v) v ∧ (row X v).marks ⊆ (row X v).pts
  two : 2 ≤ T.length

theorem Run.bare {φ₀ : ℕ → ℕ} {n : ℕ} {T X : Diagram} (R : Run φ₀ n T X) :
    ∃ φ, Cov φ (copy T).dropLast (copy X).dropLast ∧ (∀ x ≤ n, φ x = φ₀ x) ∧
      φ (copy T).length = (copy X).length ∧ ∃ lo, Ends T lo ∧ Ends X (φ lo) ∧ φ T.length = X.length := by
  obtain ⟨φ, lo, eT, eX, pc, hN, ag⟩ := R.ends
  have T0 : 0 < T.length := by have := R.two; omega
  have shT : ∀ v, 0 < v → v ≤ T.length → Shape (row T v) v := fun v a b => by
    rcases Nat.eq_or_lt_of_le b with q | q
    · rw [q]; exact eT.shape
    · exact (R.fine v a q).1.shape
  have shX : ∀ v, 0 < v → v ≤ X.length → Shape (row X v) v := fun v a b => by
    rcases Nat.eq_or_lt_of_le b with q | q
    · rw [q]; exact eX.shape
    · exact (R.shape v a q).1
  obtain ⟨φ', c, o, o2⟩ := cover_bare pc T0 hN shT shX (by rw [eT.pivot]; exact eT.pos) (fun v _ _ => eT.good _) (fun v _ _ => eX.good _)
  rw [eT.lim, eT.pivot, eX.pivot, ← eT.copy_dropLast, ← eX.copy_dropLast] at c
  have ol : φ' lo = φ lo := o lo (by have := eT.lt; omega)
  -- the end of the new map
  have last : φ' (copy T).length = (copy X).length := by
    have := o2 T.length (by rw [eT.pivot]; exact eT.lt.le)
    rwa [eT.pivot, eX.pivot, ← eT.copy_len, hN, ← eX.copy_len] at this
  exact ⟨φ', c, fun x hx => (o x (by have := R.le; omega)).trans (ag x hx), last, lo, eT, ol ▸ eX, (o _ le_rfl).trans hN⟩

theorem row_dropLast {X : Diagram} {v : ℕ} (a : 0 < v) (b : v < X.length) : row X.dropLast v = row X v := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by rw [List.length_dropLast]; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]

theorem Run.step {φ₀ : ℕ → ℕ} {n : ℕ} {T X : Diagram} (R : Run φ₀ n T X) : Run φ₀ n (copy T) (copy X) := by
  obtain ⟨φ, c, ag, hl, lo, eT, eX, hN⟩ := R.bare
  have nT := eT.next
  have nX := eX.next
  have l1 : (copy T).dropLast.length = (copy T).length - 1 := List.length_dropLast
  have sT : ∀ w, w < T.length → 0 < w → (transfer T (last T) (row T w)).marks = ∅ := fun w a b => by
    change ((row T w).marks.filter _).image _ = ∅
    rw [(R.fine w b a).2]; rfl
  refine ⟨⟨φ, T.length, nT, hN ▸ nX, ⟨c.mono, c.zero, c.one, fun v a b => ?_, ?_, ?_⟩, hl, ag⟩, ?_, ?_, ?_, ?_⟩
  · have shv : Shape (row (copy T).dropLast v) v := by
      rw [row_dropLast a b]
      refine (eT.rows (G := fun r v => Shape r v) (fun v a b => (R.fine v a b).1.shape) (fun w a b => ?_)) v a b
      have := (moved_transfer T (last T) (row T w)).shape (ren_mono eT.shape (eT.good _)) (R.fine w (by have := eT.pos; omega) b).1.shape
      rwa [eT.shift a] at this
    refine (c.rows v a (by omega)).congr shv (fun _ _ => rfl) (row_dropLast a b).symm (c.mono (Nat.lt_succ_self v)) fun w w1 w2 => ?_
    have := c.mono a; have := c.mono.monotone (show v + 1 ≤ (copy T).length from b)
    exact (row_dropLast (by omega) (by omega)).symm
  · intro m hm
    rw [nT.first hm, hl, hN]; exact nX.is_first
  · intro x y p
    obtain ⟨rfl, rfl⟩ := nT.pair p
    rw [hl, hN]; exact nX.is_pair
  · have := R.le; rw [eT.copy_len]; omega
  · refine eT.rows (G := fun r v => Fine r v ∧ r.marks = ∅) R.fine fun w a b => ?_
    have w0 : 0 < w := by have := eT.pos; omega
    have mo := ren_mono eT.shape (eT.good (row T w).pts)
    have m := moved_transfer T (last T) (row T w)
    have := m.shape mo (R.fine w w0 b).1.shape
    rw [eT.shift a] at this
    exact ⟨⟨this, m.plump mo (R.fine w w0 b).1.plump⟩, sT w b w0⟩
  · refine eX.rows (G := fun r v => Shape r v ∧ r.marks ⊆ r.pts) R.shape fun w a b => ?_
    have w0 : 0 < w := by have := eX.pos; omega
    have := (moved_transfer X (last X) (row X w)).shape (ren_mono eX.shape (eX.good (row X w).pts)) (R.shape w w0 b).1
    rw [eX.shift a] at this
    exact ⟨this, image_subset_image ((filter_subset _ _).trans (R.shape w w0 b).2)⟩
  · have := R.two; rw [eT.copy_len]; omega

theorem Run.copies {φ₀ : ℕ → ℕ} {n : ℕ} {T X : Diagram} (R : Run φ₀ n T X) :
    ∀ k, Run φ₀ n (copies T k) (copies X k) ∧ T.dropLast <+: (RoadIblpDiagram.copies T k).dropLast ∧
      X.dropLast <+: (RoadIblpDiagram.copies X k).dropLast := by
  intro k
  induction k with
  | zero => exact ⟨R, List.prefix_refl _, List.prefix_refl _⟩
  | succ k ih =>
    obtain ⟨S, p, q⟩ := ih
    obtain ⟨φ, lo, eT, eX, _⟩ := S.ends
    refine ⟨S.step, p.trans ?_, q.trans ?_⟩
    · change _ <+: (copy _).dropLast; rw [eT.copy_dropLast]; exact List.prefix_append _ _
    · change _ <+: (copy _).dropLast; rw [eX.copy_dropLast]; exact List.prefix_append _ _

theorem drop_prefix {α : Type*} {A B : List α} (h : A <+: B) : A ++ B.drop A.length = B := by
  obtain ⟨C, rfl⟩ := h; simp

/-- the control row put in for the limit rule -/
def withEnd (T : Diagram) (a : ℕ) : Diagram := T.dropLast ++ [⟨{a, T.length}, 1, ∅⟩]

/-- the limit rule with k further blocks: 2 ^ m - 1 for the call with number m -/
def callE (T : Diagram) (a k : ℕ) : Diagram :=
  let src := (copies (withEnd T a) k).dropLast.drop (T.length - 1)
  strip (scanG nativeT src.length T.dropLast (List.replicate T.dropLast.length ∅) src)

theorem Ends.withEnd_ends {T : Diagram} {a : ℕ} (T0 : 0 < T.length) (a0 : 0 < a) (l : a < T.length) : Ends (withEnd T a) a := by
  have hl : (RoadIblpLimit.withEnd T a).length = T.length := by simp [RoadIblpLimit.withEnd]; omega
  have : last (RoadIblpLimit.withEnd T a) = ⟨{a, T.length}, 1, ∅⟩ := by
    unfold last; rw [hl]
    have := row_append_right (X := T.dropLast) (Y := [(⟨{a, T.length}, 1, ∅⟩ : DRow)]) 0
    rw [List.length_dropLast, show T.length - 1 + 1 + 0 = T.length by omega] at this
    exact this
  exact ⟨by rw [this, hl], by rw [this], a0, by rw [hl]; exact l⟩

end LogicUnity.CrossRepo.RoadIblpLimit
