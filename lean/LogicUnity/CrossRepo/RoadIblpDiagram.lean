import Mathlib.Data.List.GetD
import LogicUnity.CrossRepo.RoadIblpRows

/-! Diagrams of the iBLP system and their operation, own definitions from the published text
(`sources/qi-repo-definitions-of-iblp.txt`, Definitions 6 to 15, with the reading of
`matrix-tapes/scratch/iblp.py`: no condition (3) in Definition 13).
Main result: `way_before_native`, the step from (W) to (Wm). -/
namespace LogicUnity.CrossRepo.RoadIblpDiagram

open Finset RoadIblpRows

/-- the point of A with k points above it (0 if there is none) -/
def nth (A : Finset ℕ) (k : ℕ) : ℕ := (A.filter fun x => cnt A x = k).sup id

namespace Row
def pivot (r : DRow) : ℕ := nth r.pts r.step
def lim (r : DRow) : ℕ := nth r.pts (r.step - 1)
/-- the last point but one -/
def father (r : DRow) : ℕ := nth r.pts 1
def low (r : DRow) : ℕ := nth r.pts (r.pts.card - 1)
/-- the source of a target b, and the point after the source -/
def source (r : DRow) (b : ℕ) : ℕ := nth r.pts (cnt r.pts b + r.step)
def after (r : DRow) (b : ℕ) : ℕ := nth r.pts (cnt r.pts b + r.step - 1)
/-- the renaming by the control row C, which stands at place N -/
def ren (C : DRow) (N x : ℕ) : ℕ :=
  if x < low C then x else if pivot C ≤ x then x + (N - pivot C) else nth C.pts (cnt C.pts x - C.step)
end Row

abbrev Diagram := List DRow

def row (X : Diagram) (v : ℕ) : DRow := X.getD (v - 1) ⟨∅, 0, ∅⟩
def last (X : Diagram) : DRow := row X X.length

/-- down the pivots from x, as long as the place is above `stop` -/
def chase (X : Diagram) (stop : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x ≤ stop then [] else x :: chase X stop f (Row.pivot (row X x))

def trace (X : Diagram) (r : DRow) (b : ℕ) : List ℕ := chase X (Row.source r b) b b

/-- Definition 10: does the mark b of row r survive the copy by C? -/
def survives (X : Diagram) (C r : DRow) (b : ℕ) : Bool :=
  match (trace X r b).find? (fun x => decide (x < Row.pivot C)) with
  | none => true
  | some v => decide (v < Row.low C) ||
      (decide (Row.ren C X.length (Row.after r b) ≤ Row.low C) && decide (Row.ren C X.length v ∈ C.marks))

def transfer (X : Diagram) (C r : DRow) : DRow :=
  ⟨r.pts.image (Row.ren C X.length), r.step,
    (r.marks.filter fun b => survives X C r b = true).image (Row.ren C X.length)⟩

def copy (X : Diagram) : Diagram :=
  X.dropLast ++ (X.drop (Row.pivot (last X) - 1)).map (transfer X (last X))

def copies (X : Diagram) : ℕ → Diagram
  | 0 => X
  | n + 1 => copy (copies X n)

/-- the record of a mark: that of the last row of its trace -/
def recordOf (X : Diagram) (book : List (Finset ℕ)) (r : DRow) (b : ℕ) : Finset ℕ :=
  book.getD ((trace X r b).getLastD 0 - 1) ∅

/-- points of the way of x, without x, above `stop` -/
def between (X : Diagram) (stop : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | f + 1, x => let y := Row.father (row X x)
    if y ≤ stop then ∅ else insert y (between X stop f y)

/-- the points that the native completion of r inserts -/
def native (X : Diagram) (r : DRow) : Finset ℕ :=
  if r.step = 1 ∨ 2 * r.step < r.pts.card then ∅
  else between X (Row.pivot r) (Row.lim r) (Row.lim r)

/-- the lowest i points of T -/
def lowest (T : Finset ℕ) (i : ℕ) : Finset ℕ := T.filter fun x => (T.filter (· < x)).card < i

/-- member i of the family of the row r at place N -/
def member (N : ℕ) (r : DRow) (T : Finset ℕ) (i : ℕ) : DRow :=
  let short := r.pts.card < 2 * r.step
  { pts := (if short ∧ i ≠ T.card then r.pts.erase (Row.lim r) else r.pts) ∪ lowest T (i + 1) ∪ Ioc N (N + i)
    step := (if short ∨ i = T.card then r.step else r.step + 1) + i
    marks := r.marks ∪ Ico N (N + i) }

def family (N : ℕ) (r : DRow) (T : Finset ℕ) : Diagram :=
  if T = ∅ then [r] else (List.range (T.card + 1)).map (member N r T)

def raise (N a : ℕ) (r : DRow) : DRow :=
  let f := fun v => if N < v then v + a else v
  ⟨r.pts.image f, r.step, r.marks.image f⟩

/-- completion of the rows `src`, the first one first -/
def scan : ℕ → Diagram → List (Finset ℕ) → List DRow → Diagram
  | 0, X, _, _ => X
  | _ + 1, X, _, [] => X
  | f + 1, X, book, r :: rest =>
    let s := markC r (recordOf X book r)
    let N := X.length + 1
    let T := native X s
    scan f (X ++ family N s T) (book ++ (T :: List.replicate T.card ∅)) (rest.map (raise N T.card))

def expand (X : Diagram) (n : ℕ) : Diagram :=
  let src := (copies X n).dropLast.drop (X.length - 1)
  scan src.length X.dropLast (List.replicate (X.length - 1) ∅) src

def op (X : Diagram) (n : ℕ) : Diagram :=
  if n = 0 ∨ Row.pivot (last X) = 0 then X.dropLast
  else if n = 1 then (expand X 1).take X.length else expand X (n - 1)

/-- y is on the way of v -/
inductive OnWay (X : Diagram) : ℕ → ℕ → Prop
  | here (v) : OnWay X v v
  | step {v y} (a : 0 < v) (b : v ≤ X.length) (p : OnWay X (Row.father (row X v)) y) : OnWay X v y

/-- the law (W) -/
def Ways (X : Diagram) : Prop := ∀ v, 0 < v → v ≤ X.length → ∀ x ∈ (row X v).pts, OnWay X v x

/-- row v ends with the point v -/
def Tops (X : Diagram) : Prop := ∀ v, 0 < v → v ≤ X.length → v ∈ (row X v).pts ∧ ∀ x ∈ (row X v).pts, x ≤ v

theorem nth_eq {A : Finset ℕ} {x k : ℕ} (hx : x ∈ A) (h : cnt A x = k) : nth A k = x := by
  have : (A.filter fun y => cnt A y = k) = {x} := by
    ext y; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨a, b⟩ => cnt_inj a hx (b.trans h.symm), fun e => e ▸ ⟨hx, h⟩⟩
  simp [nth, this]

theorem nth_mem_or {A : Finset ℕ} (k : ℕ) : (nth A k ∈ A ∧ cnt A (nth A k) = k) ∨ nth A k = 0 := by
  rcases (A.filter fun y => cnt A y = k).eq_empty_or_nonempty with e | ⟨x, hx⟩
  · right; simp [nth, e]
  · left; rw [mem_filter] at hx; rw [nth_eq hx.1 hx.2]; exact hx

theorem father_lt {X : Diagram} (t : Tops X) {v : ℕ} (a : 0 < v) (b : v ≤ X.length) :
    Row.father (row X v) < v := by
  rcases nth_mem_or (A := (row X v).pts) 1 with ⟨m, c⟩ | e
  · refine lt_of_le_of_ne ((t v a b).2 _ m) fun e => ?_
    have : cnt (row X v).pts v = 0 := by
      rw [cnt, card_eq_zero, filter_eq_empty_iff]
      intro z hz; have := (t v a b).2 z hz; omega
    unfold Row.father at e; rw [e] at c; omega
  · unfold Row.father; omega

theorem row_append_left {X Y : Diagram} {v : ℕ} (a : 0 < v) (b : v ≤ X.length) : row (X ++ Y) v = row X v := by
  unfold row; rw [List.getD_append _ _ _ _ (by omega)]

theorem row_append_right {X Y : Diagram} (i : ℕ) : row (X ++ Y) (X.length + 1 + i) = Y.getD i ⟨∅, 0, ∅⟩ := by
  unfold row
  rw [show X.length + 1 + i - 1 = X.length + i by omega, List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem OnWay.append {X : Diagram} (Y : Diagram) {v y : ℕ} (h : OnWay X v y) : OnWay (X ++ Y) v y := by
  induction h with
  | here v => exact .here v
  | step a b _ ih =>
    refine .step a (by simp; omega) ?_
    rwa [row_append_left a b]

theorem OnWay.restrict {X Y : Diagram} (t : Tops X) {v y : ℕ} (h : OnWay (X ++ Y) v y) (l : v ≤ X.length) :
    OnWay X v y := by
  induction h with
  | here v => exact .here v
  | step a b _ ih =>
    rw [row_append_left a l] at ih
    exact .step a l (ih ((father_lt t a l).le.trans l))

/-- What is known of a row s at place N after its completion by marks, when it has a native one. -/
structure Ripe (N : ℕ) (s : DRow) (T : Finset ℕ) : Prop where
  top : N ∈ s.pts ∧ ∀ x ∈ s.pts, x ≤ N
  step : 2 ≤ s.step
  /-- at least two sources -/
  size : s.step + 2 ≤ s.pts.card
  below : ∀ x ∈ T, x < Row.lim s

section
variable {N : ℕ} {s : DRow} {T : Finset ℕ}

theorem Ripe.exists_cnt (h : Ripe N s T) : ∀ k, k < s.pts.card → ∃ x ∈ s.pts, cnt s.pts x = k := by
  have inj : Set.InjOn (cnt s.pts) s.pts := fun x hx y hy e => cnt_inj hx hy e
  have im : s.pts.image (cnt s.pts) = range s.pts.card := by
    apply eq_of_subset_of_card_le
    · intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (cnt_lt_card hx)
    · rw [card_range, card_image_of_injOn inj]
  intro k hk
  have := im ▸ mem_range.mpr hk
  simpa using this

theorem Ripe.father_zero (h : Ripe N s T) (ne : T.card ≠ 0) :
    Row.father (member N s T 0) = Row.father s := by
  obtain ⟨q, hq, cq⟩ := h.exists_cnt 1 (by have := h.size; omega)
  obtain ⟨a, ha, ca⟩ := h.exists_cnt (s.step - 1) (by have := h.size; omega)
  have la : Row.lim s = a := nth_eq ha ca
  have aq : a ≤ q := by
    by_contra b; have := cnt_lt (not_le.mp b) ha; have := h.step; omega
  have qN : q < N := by
    refine lt_of_le_of_ne (h.top.2 q hq) fun e => ?_
    subst e
    have : cnt s.pts q = 0 := by
      rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h.top.2 z hz; omega
    omega
  rw [show Row.father s = q from nth_eq hq cq]
  have only : ∀ z ∈ s.pts, q < z → z = N := by
    intro z hz l
    by_contra ne
    have : 1 < cnt s.pts q := by
      rw [cnt, one_lt_card]
      exact ⟨z, mem_filter.mpr ⟨hz, l⟩, N, mem_filter.mpr ⟨h.top.1, qN⟩, ne⟩
    omega
  have mem : ∀ z, z ∈ (member N s T 0).pts →
      z ∈ s.pts ∨ z ∈ T := by
    intro z hz
    simp only [member, mem_union, Nat.add_zero, Ioc_self, notMem_empty, or_false] at hz
    rcases hz with hz | hz
    · split at hz
      · exact .inl (mem_of_mem_erase hz)
      · exact .inl hz
    · exact .inr (mem_filter.mp hz).1
  have keep : ∀ z ∈ s.pts, z ≠ a ∨ ¬ s.pts.card < 2 * s.step → z ∈ (member N s T 0).pts := by
    intro z hz c
    simp only [member, mem_union]
    refine .inl (.inl ?_)
    split
    · next k => exact mem_erase.mpr ⟨by rw [la]; tauto, hz⟩
    · exact hz
  have hq' : q ∈ (member N s T 0).pts := by
    refine keep q hq ?_
    by_cases c : s.pts.card < 2 * s.step
    · left; rintro rfl; have := h.size; omega
    · exact .inr c
  have hN' : N ∈ (member N s T 0).pts := keep N h.top.1 (.inl (by omega))
  refine nth_eq hq' ?_
  rw [cnt, card_eq_one]
  refine ⟨N, ?_⟩
  ext z; simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hz, l⟩
    rcases mem z hz with m | m
    · exact only z m l
    · have := h.below z m; omega
  · rintro rfl; exact ⟨hN', qN⟩

theorem Ripe.father_succ (h : Ripe N s T) (i : ℕ) :
    Row.father (member N s T (i + 1)) = N + i := by
  have le : ∀ z ∈ (member N s T (i + 1)).pts, z ≤ N + (i + 1) := by
    intro z hz
    simp only [member, mem_union, mem_Ioc] at hz
    have c : z ∈ s.pts → z ≤ N + (i + 1) := fun m => by have := h.top.2 z m; omega
    rcases hz with (hz | hz) | hz
    · split at hz
      · exact c (mem_of_mem_erase hz)
      · exact c hz
    · have l := h.below z (mem_filter.mp hz).1
      rcases nth_mem_or (A := s.pts) (s.step - 1) with ⟨m, _⟩ | e
      · have := h.top.2 _ m; unfold Row.lim at l; omega
      · unfold Row.lim at l; omega
    · omega
  have top : N + (i + 1) ∈ (member N s T (i + 1)).pts := by
    simp only [member, mem_union, mem_Ioc]; right; omega
  have own : N + i ∈ (member N s T (i + 1)).pts := by
    simp only [member, mem_union, mem_Ioc]
    rcases i with _ | i
    · left; left
      split
      · refine mem_erase.mpr ⟨fun e => ?_, h.top.1⟩
        have hN : cnt s.pts N = 0 := by
          rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h.top.2 z hz; omega
        obtain ⟨a, ha, ca⟩ := h.exists_cnt (s.step - 1) (by have := h.size; omega)
        rw [show Row.lim s = a from nth_eq ha ca] at e
        have := h.step
        rw [show N + 0 = N by omega] at e; subst e; omega
      · exact h.top.1
    · right; omega
  refine nth_eq own ?_
  rw [cnt, card_eq_one]
  refine ⟨N + (i + 1), ?_⟩
  ext z; simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hz, l⟩; have := le z hz; omega
  · rintro rfl; exact ⟨top, by omega⟩

/-- **From (W) to (Wm).** If the diagram with the whole family of s has the law (W), so has the
diagram with s itself, before the native completion. -/
theorem way_before_native {X : Diagram} (t : Tops X) (h : Ripe (X.length + 1) s T)
    (w : Ways (X ++ family (X.length + 1) s T)) :
    ∀ x ∈ s.pts, x = X.length + 1 ∨ OnWay X (Row.father s) x := by
  intro x hx
  by_cases e : x = X.length + 1
  · exact .inl e
  right
  have xl : x < X.length + 1 := lt_of_le_of_ne (h.top.2 x hx) e
  have fl : Row.father s ≤ X.length := by
    obtain ⟨q, hq, cq⟩ := h.exists_cnt 1 (by have := h.size; omega)
    rw [show Row.father s = q from nth_eq hq cq]
    have : q ≠ X.length + 1 := by
      rintro rfl
      have : cnt s.pts (X.length + 1) = 0 := by
        rw [cnt, card_eq_zero, filter_eq_empty_iff]; intro z hz; have := h.top.2 z hz; omega
      omega
    have := h.top.2 q hq; omega
  by_cases ne : T = ∅
  · simp only [family, ne, if_true] at w
    have r := row_append_right (X := X) (Y := [s]) 0
    have := w (X.length + 1) (by omega) (by simp) x (by rw [Nat.add_zero] at r; rw [r]; exact hx)
    cases this with
    | here => omega
    | step _ _ p =>
      rw [Nat.add_zero] at r; rw [r] at p
      exact p.restrict t fl
  have c0 : T.card ≠ 0 := by rwa [Ne, card_eq_zero]
  rw [family, if_neg ne] at w
  set F := (List.range (T.card + 1)).map (member (X.length + 1) s T) with hF
  have rw' : ∀ i ≤ T.card, row (X ++ F) (X.length + 1 + i) = member (X.length + 1) s T i := by
    intro i hi
    rw [row_append_right, hF, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have down : ∀ i ≤ T.card, OnWay (X ++ F) (X.length + 1 + i) x → OnWay (X ++ F) (X.length + 1) x := by
    intro i
    induction i with
    | zero => exact fun _ p => p
    | succ i ih =>
      intro hi p
      generalize hv : X.length + 1 + (i + 1) = v at p
      cases p with
      | here => omega
      | step _ _ p =>
        rw [← hv, rw' _ hi, h.father_succ] at p
        exact ih (by omega) p
  have top := w (X.length + 1 + T.card) (by omega) (by simp [hF]; omega) x (by
    rw [rw' _ le_rfl]
    simp only [member, mem_union]
    left; left; rw [if_neg (by simp)]; exact hx)
  have p := down _ le_rfl top
  cases p with
  | here => omega
  | step _ _ p =>
    have := rw' 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, h.father_zero c0] at p
    exact p.restrict t fl
end
end LogicUnity.CrossRepo.RoadIblpDiagram
