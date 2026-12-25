import LogicUnity.CrossRepo.RoadIblpScan

/-! The four outside facts, as hypotheses in our own words, and what they give at every stage of a scan.
Outside statements are named after the file `IBLP030.lean` (commit e293216); it is cited, not copied. -/
namespace LogicUnity.CrossRepo.RoadIblpFacts

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan

/-- reached by calls -/
inductive Reach (D : Diagram) : Diagram → Prop
  | here : Reach D D
  | next {X} (h : Reach D X) (n : ℕ) : Reach D (op X n)

def Child (Y X : Diagram) : Prop := X ≠ [] ∧ ∃ n, Y = op X n

/-- last point = place, step > 0, more points than the step -/
structure Form (r : DRow) (N : ℕ) : Prop where
  top : N ∈ r.pts ∧ ∀ x ∈ r.pts, x ≤ N
  pos : 0 < r.step
  len : r.step < r.pts.card

/-- Outside `Shape`: strictly increasing points, last point = place, step > 0, more points than the step,
and step 1, medium, or short. -/
structure Shape (r : DRow) (N : ℕ) : Prop extends Form r N where
  kind : r.step = 1 ∨ r.pts.card = 2 * r.step ∨ r.pts.card + 1 = 2 * r.step

theorem Shape.notLong {r : DRow} {N : ℕ} (h : Shape r N) (two : 2 ≤ r.step) : r.pts.card ≤ 2 * r.step := by
  have := h.kind; omega

/-- Outside `Ready`, (U): every point of a copied row between the first point of the control row and its
pivot is a source of the control row. -/
structure Ready (X : Diagram) : Prop where
  pos : 0 < Row.pivot (last X)
  lt : Row.pivot (last X) < X.length
  src : ∀ v, Row.pivot (last X) ≤ v → v ≤ X.length → ∀ x ∈ (row X v).pts,
    Row.low (last X) ≤ x → x < Row.pivot (last X) → x ∈ (last X).pts ∧ (last X).step ≤ cnt (last X).pts x

/-- (Strict): what holds at one stage of a scan, for the row r with the rows X finished.
- `base`: outside `Bare.raisedShape` (`Shape` of the shifted row).
- `window`: outside `RawStars.window` (`Interior`).
- `slim`: marks only in rows that are not long; from the outside `Shape` and `Checked` of the finished row.
- `look`: the record read lies between the source and the point after it; outside `Bare.lookup`.
- `strict`: all inserted points are new and distinct; from the outside `Shape.inc` of the last row of the family. -/
structure MarkFacts (X : Diagram) (book : List (Finset ℕ)) (r : DRow) : Prop where
  base : Shape r (X.length + 1)
  window : ∀ b ∈ r.marks, b ∈ r.pts ∧ 0 < cnt r.pts b ∧ cnt r.pts b + r.step < r.pts.card
  slim : r.marks = ∅ ∨ r.pts.card ≤ 2 * r.step
  look : ∀ b ∈ r.marks, ∀ s ∈ recordOf X book r b, Row.source r b < s ∧ s < Row.after r b
  strict : (markC r (recordOf X book r)).pts.card = r.pts.card + 2 * ∑ b ∈ r.marks, (recordOf X book r b).card

/-- the rows that an expansion completes -/
def fresh (X : Diagram) (k : ℕ) : List DRow := (copies X k).dropLast.drop (X.length - 1)

/-- **The outside facts for a diagram D.** -/
structure Facts (D : Diagram) : Prop where
  /-- outside `acc030` -/
  acc : Acc Child D
  /-- outside `sound030.ofPath`, `Sound.rows` -/
  shape : ∀ X, Reach D X → ∀ v, 0 < v → v ≤ X.length → Shape (row X v) v
  /-- outside `Sound.indexed`, `Checked.window`: marks are points of their row -/
  marks : ∀ X, Reach D X → ∀ v, 0 < v → v ≤ X.length → (row X v).marks ⊆ (row X v).pts
  /-- (U): outside `Sound.always` (`Allowed`) with `Ready` -/
  ready : ∀ X, Reach D X → 0 < Row.pivot (last X) → ∀ m, Ready (copies X m)
  /-- (Strict): outside `allRows030`, `allCopies030`, `Bare.lookup`; see `MarkFacts` -/
  stage : ∀ X, Reach D X → 0 < Row.pivot (last X) → ∀ k, 0 < k →
    Stages native MarkFacts (fresh X k).length X.dropLast (List.replicate (X.length - 1) ∅) (fresh X k)
  /-- (W): only `ways030` of the private changed copy, not a published statement -/
  ways : ∀ X, Reach D X → Ways X

theorem exists_cnt {A : Finset ℕ} {k : ℕ} (hk : k < A.card) : ∃ x ∈ A, cnt A x = k := by
  have inj : Set.InjOn (cnt A) A := fun x hx y hy e => cnt_inj hx hy e
  have im : A.image (cnt A) = range A.card := by
    apply eq_of_subset_of_card_le
    · intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (cnt_lt_card hx)
    · rw [card_range, card_image_of_injOn inj]
  have := im ▸ mem_range.mpr hk
  simpa using this

/-- when all inserted points are new and distinct, the finite unions are disjoint -/
theorem strict_parts {r : DRow} {recs : ℕ → Finset ℕ}
    (h : (markC r recs).pts.card = r.pts.card + 2 * ∑ b ∈ r.marks, (recs b).card) :
    ∀ b ∈ r.marks, Disjoint r.pts (recs b ∪ Ioc b (b + (recs b).card)) := by
  set P := fun b => recs b ∪ Ioc b (b + (recs b).card) with hP
  have le : ∀ b, (P b).card ≤ 2 * (recs b).card := fun b => by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ioc]; omega
  have s1 : (r.marks.biUnion P).card ≤ 2 * ∑ b ∈ r.marks, (recs b).card := by
    refine card_biUnion_le.trans ?_
    rw [mul_sum]; exact sum_le_sum fun b _ => le b
  have e := card_union_add_card_inter r.pts (r.marks.biUnion P)
  change (r.pts ∪ r.marks.biUnion P).card = _ at h
  have z : (r.pts ∩ r.marks.biUnion P).card = 0 := by omega
  intro b hb
  rw [disjoint_left]; intro x hx hy
  have : x ∈ r.pts ∩ r.marks.biUnion P := mem_inter.mpr ⟨hx, mem_biUnion.mpr ⟨b, hb, hy⟩⟩
  rw [card_eq_zero.mp z] at this; exact absurd this (notMem_empty _)

/-- **(Strict) gives `Fits`.** -/
theorem MarkFacts.ok {X : Diagram} {book} {r : DRow} (h : MarkFacts X book r) : StageOK X book r := by
  refine ⟨h.base.top, fun b hb => (h.window b hb).1, h.base.pos, ?_⟩
  rcases h.slim with e | sl
  · exact .inl e
  right
  refine ⟨h.base.pos, sl, fun b hb => ?_⟩
  obtain ⟨mb, c0, cl⟩ := h.window b hb
  obtain ⟨a, ha, ca⟩ := exists_cnt cl
  obtain ⟨x, hx, cx⟩ := exists_cnt (A := r.pts) (k := cnt r.pts b + r.step - 1) (by omega)
  have ea : Row.source r b = a := nth_eq ha ca
  have ex : Row.after r b = x := nth_eq hx cx
  have dis := strict_parts h.strict b hb
  refine ⟨c0, a, ⟨ha, mb, ca⟩, fun s hs => ?_, fun i i0 il => ⟨by omega, fun w hw l => ?_⟩⟩
  · have := h.look b hb s hs
    rw [ea, ex] at this
    refine ⟨this.1, fun w hw l => ?_⟩
    by_contra k
    have := cnt_lt l hw
    have := cnt_lt (show w < x by omega) hx
    have := h.base.pos
    omega
  · by_contra k
    exact disjoint_left.mp dis hw (mem_union_right _ (mem_Ioc.mpr (by omega)))

theorem Stages.imp {nat} {P Q : Diagram → List (Finset ℕ) → DRow → Prop} (pq : ∀ X b r, P X b r → Q X b r) :
    ∀ f X book src, Stages nat P f X book src → Stages nat Q f X book src := by
  intro f
  induction f with
  | zero => exact fun _ _ _ _ => trivial
  | succ f ih =>
    intro X book src h
    cases src with
    | nil => trivial
    | cons r rest => exact ⟨pq _ _ _ h.1, ih _ _ _ h.2⟩

end LogicUnity.CrossRepo.RoadIblpFacts
