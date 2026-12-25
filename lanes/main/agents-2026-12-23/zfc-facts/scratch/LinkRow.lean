import IBLPX
import LogicUnity.CrossRepo.RoadIblpRuleE

/-! Translation of one row: lists of the outside file (cited as `IBLP.…`) to our finite sets. -/
namespace LogicUnity.CrossRepo.IblpLink

open Finset RoadIblpRows RoadIblpDiagram RoadIblpNative

/-- the translation of a row and of a diagram -/
def T (r : IBLP.Line) : DRow := ⟨r.pts.toFinset, r.period, r.marks.toFinset⟩
def TX (X : IBLP.Diagram) : Diagram := X.map T

theorem T_default : T default = ⟨∅, 0, ∅⟩ := rfl

theorem TX_length (X : IBLP.Diagram) : (TX X).length = X.length := List.length_map ..

theorem row_T (X : IBLP.Diagram) (v : ℕ) : row (TX X) v = T (IBLP.line X v) := by
  unfold row IBLP.line TX
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, ← T_default]
  cases X[v - 1]? <;> rfl

theorem last_T (X : IBLP.Diagram) : last (TX X) = T (IBLP.active X) := by
  unfold last; rw [row_T, TX_length, IBLP.activeLine]

theorem cnt_list {l : List ℕ} (o : l.Pairwise (· < ·)) {i : ℕ} (h : i < l.length) :
    cnt l.toFinset l[i] = l.length - 1 - i := by
  have ord := List.pairwise_iff_getElem.mp o
  have : l.toFinset.filter (l[i] < ·) = (l.drop (i + 1)).toFinset := by
    ext x; simp only [mem_filter, List.mem_toFinset, List.mem_iff_getElem, List.length_drop, List.getElem_drop]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, c⟩
      have : i < j := by
        by_contra b
        rcases Nat.eq_or_lt_of_le (not_lt.mp b) with e | q
        · subst e; omega
        · have := ord j i hj h q; omega
      exact ⟨j - (i + 1), by omega, by congr 1; omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨i + 1 + j, by omega, rfl⟩, ord i _ h _ (by omega)⟩
  rw [cnt, this, List.toFinset_card_of_nodup, List.length_drop]
  · omega
  · exact (o.imp fun h => ne_of_lt h).sublist (List.drop_sublist _ _)

theorem card_list {l : List ℕ} (o : l.Pairwise (· < ·)) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup (o.imp fun h => ne_of_lt h)

section
variable {r C : IBLP.Line} {N M x b k i : ℕ}

theorem mem_T (s : IBLP.Shape r N) (h : i < r.pts.length) : r.atN i ∈ (T r).pts := List.mem_toFinset.mpr (r.idxMem h)

theorem cnt_T (s : IBLP.Shape r N) (h : i < r.pts.length) : cnt (T r).pts (r.atN i) = r.pts.length - 1 - i := by
  rw [r.idx h]; exact cnt_list s.inc h

theorem cnt_idx (s : IBLP.Shape r N) (h : x ∈ r.pts) : cnt (T r).pts x = r.pts.length - 1 - r.pts.idxOf x := by
  have := cnt_T s (List.idxOf_lt_length_of_mem h)
  rwa [IBLP.Line.indexValue h] at this

theorem nth_T (s : IBLP.Shape r N) (h : k < r.pts.length) : nth (T r).pts k = r.atN (r.pts.length - 1 - k) :=
  nth_eq (mem_T s (by omega)) (by rw [cnt_T s (by omega)]; omega)

theorem card_T (s : IBLP.Shape r N) : (T r).pts.card = r.pts.length := card_list s.inc

theorem pivot_T (s : IBLP.Shape r N) : Row.pivot (T r) = r.pivot := by
  have := s.len
  rw [Row.pivot, show (T r).step = r.period from rfl, nth_T s this]
  unfold IBLP.Line.pivot IBLP.Line.count; congr 1; omega

theorem lim_T (s : IBLP.Shape r N) : Row.lim (T r) = r.center := by
  have := s.len; have := s.pos
  rw [Row.lim, show (T r).step = r.period from rfl, nth_T s (by omega)]
  unfold IBLP.Line.center IBLP.Line.count; congr 1; omega

theorem father_T (s : IBLP.Shape r N) : Row.father (T r) = r.father := by
  have := s.longer
  rw [Row.father, nth_T s (by omega)]
  unfold IBLP.Line.father; congr 1

theorem low_T (s : IBLP.Shape r N) : Row.low (T r) = r.minPt := by
  have := s.longer
  rw [Row.low, card_T s, nth_T s (by omega)]
  unfold IBLP.Line.minPt; congr 1; omega

/-- a row of a diagram, or no row -/
def OK (r : IBLP.Line) : Prop := r = default ∨ ∃ N, IBLP.Shape r N

theorem pivot_ok (h : OK r) : Row.pivot (T r) = r.pivot := by
  rcases h with rfl | ⟨N, s⟩
  · rfl
  · exact pivot_T s

theorem father_ok (h : OK r) : Row.father (T r) = r.father := by
  rcases h with rfl | ⟨N, s⟩
  · rfl
  · exact father_T s

theorem source_T (s : IBLP.Shape r N) (w : IBLP.Interior r b) :
    Row.source (T r) b = r.paired b ∧ Row.after (T r) b = r.afterPaired b := by
  obtain ⟨i, lo, hi, rfl⟩ := w
  have := s.sum; have := s.pos
  rw [s.pairedAt (by omega), s.nextAt (by omega)]
  unfold Row.source Row.after
  rw [cnt_T s (by omega), show (T r).step = r.period from rfl, nth_T s (by omega), nth_T s (by omega)]
  constructor <;> (congr 1; omega)

theorem ren_T (s : IBLP.Shape C N) (c : IBLP.CanSend C x) : Row.ren (T C) M x = C.ap M x := by
  unfold Row.ren IBLP.Line.ap
  rw [low_T s, pivot_T s]
  split
  · rfl
  split
  · rfl
  have m := List.mem_of_mem_take (c (by omega) (by omega))
  have q := s.oldLoc m (by omega)
  have := s.sum
  rw [cnt_idx s m, show (T C).step = C.period from rfl, nth_T s (by omega)]
  congr 1; omega
end

section
variable {X : IBLP.Diagram}

theorem line_ok (h : IBLP.Rows X) (v : ℕ) : OK (IBLP.line X v) := by
  by_cases l : v ≤ X.length
  · rcases v with _ | v
    · by_cases e : X.length = 0
      · left; rw [List.eq_nil_of_length_eq_zero e]; rfl
      · exact .inr ⟨1, h 1 le_rfl (by omega)⟩
    · exact .inr ⟨_, h _ (by omega) l⟩
  · left; unfold IBLP.line; rw [List.getElem?_eq_none (by omega)]; rfl

theorem chase_T (h : IBLP.Rows X) (stop : ℕ) : ∀ f x, chase (TX X) stop f x = IBLP.chase X stop f x := by
  intro f
  induction f with
  | zero => exact fun _ => rfl
  | succ f ih => intro x; rw [chase, IBLP.chase, row_T, pivot_ok (line_ok h x), ih]

theorem trace_T (h : IBLP.Rows X) {r : IBLP.Line} {N b : ℕ} (s : IBLP.Shape r N) (w : IBLP.Interior r b) :
    trace (TX X) (T r) b = IBLP.trace X r b := by
  unfold trace IBLP.trace; rw [(source_T s w).1, chase_T h]

theorem between_T (h : IBLP.Rows X) (stop : ℕ) :
    ∀ f x, between (TX X) stop f x = (IBLP.inside X stop f x).toFinset := by
  intro f
  induction f with
  | zero => exact fun _ => rfl
  | succ f ih =>
    intro x
    simp only [between, IBLP.inside, row_T, father_ok (line_ok h x), ih]
    split
    · rfl
    · simp

theorem native_T (h : IBLP.Rows X) {r : IBLP.Line} {N : ℕ} (s : IBLP.Shape r N) :
    native (TX X) (T r) = (IBLP.gap X r).toFinset := by
  unfold native IBLP.gap
  rw [card_T s, pivot_T s, lim_T s, between_T h]
  simp only [T]
  split
  · rfl
  · simp

/-- the first point of a trace below the pivot of the control row can be renamed -/
theorem find_can (h : IBLP.Frame X) {stop : ℕ} : ∀ f x, x ≤ X.length → IBLP.CanSend (IBLP.active X) x →
    ∀ z, (IBLP.chase X stop f x).find? (fun y => decide (y < (IBLP.active X).pivot)) = some z →
      IBLP.CanSend (IBLP.active X) z := by
  intro f
  induction f with
  | zero => intro x _ _ z e; simp [IBLP.chase] at e
  | succ f ih =>
    intro x lx c z e
    rw [IBLP.chase] at e
    split at e
    · simp at e
    rw [List.find?_cons] at e
    split at e
    · cases e; exact c
    · next d =>
      have lo : (IBLP.active X).pivot ≤ x := by simpa using d
      have sh := h.rows x (Nat.lt_of_lt_of_le h.pos lo) lx
      refine ih _ (sh.pivotLt.le.trans lx) (h.dom lo lx ?_) z e
      exact (IBLP.line X x).idxMem (by have := sh.within; omega)

theorem survives_T (h : IBLP.Frame X) {v b : ℕ} (lo : (IBLP.active X).pivot ≤ v) (hi : v ≤ X.length)
    (w : IBLP.Interior (IBLP.line X v) b) :
    survives (TX X) (T (IBLP.active X)) (T (IBLP.line X v)) b = IBLP.survives X (IBLP.active X) (IBLP.line X v) b := by
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have d := w.data sh
  have c := h.ctrl
  unfold survives IBLP.survives
  rw [trace_T h.rows sh w, pivot_T c, low_T c, (source_T sh w).2, TX_length, ren_T c (h.dom lo hi d.2.2.2.1)]
  have key := find_can h (stop := (IBLP.line X v).paired b) b b (d.2.1.le.trans hi) (h.dom lo hi d.1)
  unfold IBLP.trace
  cases e : (IBLP.chase X ((IBLP.line X v).paired b) b b).find? (fun y => decide (y < (IBLP.active X).pivot)) with
  | none => rfl
  | some z =>
    dsimp only
    rw [ren_T c (key z e)]
    congr 2
    simp only [T, List.mem_toFinset, List.contains_eq_mem]

theorem image_T {f g : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, f x = g x) : l.toFinset.image f = (l.map g).toFinset := by
  ext x; simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (h y hy).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, h y hy⟩

theorem transfer_T {m : ℕ} (h : IBLP.Bare X m) {v : ℕ} (lo : (IBLP.active X).pivot ≤ v) (hi : v ≤ X.length) :
    transfer (TX X) (T (IBLP.active X)) (T (IBLP.line X v)) = T (IBLP.transfer X (IBLP.active X) (IBLP.line X v)) := by
  have F := h.toFrame
  have sh := F.rows v (Nat.lt_of_lt_of_le F.pos lo) hi
  have W := (h.ink v lo hi).window
  unfold transfer IBLP.transfer T
  simp only [DRow.mk.injEq, true_and]
  constructor
  · rw [show (TX X).length = X.length from TX_length X]
    exact image_T fun x hx => ren_T F.ctrl (F.dom lo hi hx)
  · have e : (IBLP.line X v).marks.toFinset.filter (fun b => survives (TX X) (T (IBLP.active X)) (T (IBLP.line X v)) b = true)
        = ((IBLP.line X v).marks.filter (IBLP.survives X (IBLP.active X) (IBLP.line X v))).toFinset := by
      ext b; simp only [mem_filter, List.mem_toFinset, List.mem_filter]
      constructor
      · rintro ⟨a, c⟩; exact ⟨a, by rwa [survives_T F lo hi (W b a)] at c⟩
      · rintro ⟨a, c⟩; exact ⟨a, by rwa [survives_T F lo hi (W b a)]⟩
    rw [show (TX X).length = X.length from TX_length X]
    refine (congrArg (Finset.image _) e).trans ?_
    refine image_T fun x hx => ren_T F.ctrl (F.dom lo hi ?_)
    exact ((W x (List.mem_of_mem_filter hx)).data sh).1

theorem copy_T {m : ℕ} (h : IBLP.Bare X m) : copy (TX X) = TX (IBLP.copy X) := by
  have F := h.toFrame
  unfold copy IBLP.copy
  rw [last_T, pivot_T F.ctrl]
  unfold TX
  rw [List.map_append, List.map_dropLast, ← List.map_drop, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rw [List.length_drop] at hj
  have p := F.pos
  have e : (X.drop ((IBLP.active X).pivot - 1))[j]'(by rw [List.length_drop]; exact hj) = IBLP.line X ((IBLP.active X).pivot + j) := by
    rw [List.getElem_drop, IBLP.line, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega
  simp only [Function.comp]
  rw [e]
  exact transfer_T h (by omega) (by omega)

theorem copies_T {m : ℕ} (h : IBLP.Bare X m) (n : ℕ) : copies (TX X) n = TX (IBLP.copies X n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih, IBLP.copies, copy_T (h.all n)]
end
end LogicUnity.CrossRepo.IblpLink
