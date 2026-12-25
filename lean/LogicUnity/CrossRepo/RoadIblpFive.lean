import LogicUnity.CrossRepo.RoadIblpRuleE

/-! The covered five-row tapes of `zfc-iblp`, section 4: a decidable form of the covering, and the 37 tapes that were on
the list without a theorem.  Each comes with the calls that lead from D to the covering diagram, the map, and the ladders;
the kernel checks them (`decide +kernel`, no axiom).  Data: `lanes/main/agents-2026-12-23/zfc-facts/scratch/gen37.py`. -/
namespace LogicUnity.CrossRepo.RoadIblpFive

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD RoadIblpRaw RoadIblpOrder
  RoadIblpRuleM RoadIblpRuleE
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder CheckedRawCallOrder OmegaLinedSeeds RawNumericLeaves RawMacroLeaves

deriving instance DecidableEq for DRow

instance (r : DRow) (x y : ℕ) : Decidable (Pair r x y) := by unfold Pair; infer_instance
instance (r : DRow) (m : ℕ) : Decidable (First r m) := by unfold First; infer_instance
instance (r : DRow) : Decidable (Med r) := by unfold Med; infer_instance

/-- the map given by a list, going on by 1 after its last entry -/
def mapOf (l : List ℕ) (x : ℕ) : ℕ := if x < l.length then l.getD x 0 else l.getLastD 0 + (x + 1 - l.length)

theorem mapOf_mono {l : List ℕ} (h : ∀ i < l.length - 1, l.getD i 0 < l.getD (i + 1) 0) : StrictMono (mapOf l) := by
  refine strictMono_nat_of_lt_succ fun x => ?_
  unfold mapOf
  by_cases a : x + 1 < l.length
  · rw [if_pos (by omega), if_pos a]; exact h x (by omega)
  rw [if_neg a]
  by_cases b : x < l.length
  · rw [if_pos b]
    have e : l.getD x 0 = l.getLastD 0 := by
      rw [List.getD_eq_getElem _ _ b, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]; congr 1; omega
    omega
  · rw [if_neg b]; omega

/-- a decidable form of `Ladder` -/
def LadderB (φ : ℕ → ℕ) (T X : Diagram) (v m : ℕ) (S : Finset ℕ) : Prop :=
  φ v ∈ S ∧ (∀ R ∈ S, φ v ≤ R ∧ R < φ (v + 1)) ∧ (∀ R ∈ S, First (row X R) (φ m)) ∧
  (∀ R ∈ S, ∀ x ∈ (row T v).pts, ∀ y ∈ (row T v).pts, Pair (row T v) x y → y < v → Pair (row X R) (φ x) (φ y)) ∧
  (∀ G ∈ S, ∀ R ∈ S, G ≤ R → Pair (row X R) (Row.pivot (row X G)) G) ∧
  (∀ G ∈ S, ∀ R ∈ S, G < R → G ∈ (row X R).marks) ∧
  Row.pivot (row X (φ v)) = φ (Row.pivot (row T v)) ∧ (∀ R ∈ S, 2 ≤ (row X R).step) ∧
  ∀ R ∈ S, (Row.lim (row X R) = φ (Row.lim (row T v)) ∧ (row X R).pts.card = 2 * (row X R).step ∧ ∀ R' ∈ S, R' ≤ R) ∨
    ((row X R).pts.card + 1 = 2 * (row X R).step ∧ ∃ R' ∈ S, R < R' ∧ (∀ G ∈ S, G ≤ R ∨ R' ≤ G) ∧
      Row.pivot (row X R') = Row.lim (row X R))

instance (φ T X v m S) : Decidable (LadderB φ T X v m S) := by unfold LadderB; infer_instance

/-- a decidable form of `RowOK` -/
def RowB (φ : ℕ → ℕ) (T X : Diagram) (S : Finset ℕ) (v : ℕ) : Prop :=
  (∀ m ∈ (row T v).pts, First (row T v) m → First (row X (φ v)) (φ m) ∧ (Med (row T v) → LadderB φ T X v m S)) ∧
  ∀ x ∈ (row T v).pts, ∀ y ∈ (row T v).pts, Pair (row T v) x y → Pair (row X (φ v)) (φ x) (φ y)

instance (φ T X S v) : Decidable (RowB φ T X S v) := by unfold RowB; infer_instance

theorem RowB.ok {φ : ℕ → ℕ} {T X : Diagram} {S : Finset ℕ} {v : ℕ} (h : RowB φ T X S v) : RowOK φ T X v := by
  refine ⟨fun m hm => (h.1 m hm.1 hm).1, fun x y p => h.2 x p.1 y p.2.1 p, fun md m hm => ⟨S, ?_⟩⟩
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := (h.1 m hm.1 hm).2 md
  exact ⟨a, b, c, fun R hR x y ⟨x', y', p, l, ex, ey⟩ => ex ▸ ey ▸ d R hR x' p.1 y' p.2.1 p l, e, f, g, i, j⟩

/-- the calls `is`, one after the other -/
def run (X : Diagram) (is : List ℕ) : Diagram := is.foldl op X

theorem run_reach {D : Diagram} : ∀ (is : List ℕ) {X : Diagram}, Reach D X → Reach D (run X is) := by
  intro is
  induction is with
  | nil => exact fun h => h
  | cons n is ih => exact fun h => ih (.next h n)

/-- a tape with its covering -/
structure Case where
  tape : Pat
  calls : List ℕ
  map : List ℕ
  ladders : List (List ℕ)

/-- everything that has to be checked; `X` is the covering diagram -/
def Good (c : Case) (X : Diagram) : Prop :=
  patternSyntax c.tape = true ∧ (∀ v < c.tape.length, nativeT (dg c.tape) (row (dg c.tape) (v + 1)) = ∅) ∧
  (∀ i < c.map.length - 1, c.map.getD i 0 < c.map.getD (i + 1) 0) ∧ mapOf c.map 0 = 0 ∧ mapOf c.map 1 = 1 ∧
  mapOf c.map ((dg c.tape).length + 1) ≤ X.length + 1 ∧
  ∀ v < c.tape.length, RowB (mapOf c.map) (dg c.tape) X (c.ladders.getD v []).toFinset (v + 1)

instance (c : Case) (X : Diagram) : Decidable (Good c X) := by unfold Good; infer_instance

theorem Good.ranked {c : Case} (F : Facts D) (h : Good c (run D c.calls)) : Ranked c.tape := by
  obtain ⟨a, b, m, z, o, l, r⟩ := h
  refine covered_ranked F ⟨valid_iff_syntax.mpr a, fun v p q => ?_⟩ ⟨mapOf c.map, _, run_reach _ .here, mapOf_mono m, z, o, l, fun v p q => ?_⟩
  · rw [dg_length] at q
    have := b (v - 1) (by omega); rwa [show v - 1 + 1 = v by omega] at this
  · rw [dg_length] at q
    have := r (v - 1) (by omega); rw [show v - 1 + 1 = v by omega] at this; exact this.ok

/-- **A covered tape has no long row of step 2 or more.**  So the former condition `Slim` (no row with 2l+2 > 4 entries
and step l) followed from the covering; without it the theorems are simpler, but they reach no further tape. -/
theorem covered_not_long {D T : Diagram} (F : Facts D) (c : Covered D T) {v : ℕ} (a : 0 < v) (b : v ≤ T.length)
    (two : 2 ≤ (row T v).step) : (row T v).pts.card ≤ 2 * (row T v).step := by
  by_contra long
  obtain ⟨φ, X, h, c⟩ := c
  have R := c.rows v a b
  obtain ⟨x2, m2, e2⟩ := exists_cnt (A := (row T v).pts) (k := 2 * (row T v).step) (by omega)
  obtain ⟨x1, m1, e1⟩ := exists_cnt (A := (row T v).pts) (k := (row T v).step) (by omega)
  obtain ⟨x0, m0, e0⟩ := exists_cnt (A := (row T v).pts) (k := 0) (by omega)
  obtain ⟨y, my, ey⟩ := exists_cnt (A := (row T v).pts) (k := 2 * (row T v).step - 1) (by omega)
  obtain ⟨z, mz, ez⟩ := exists_cnt (A := (row T v).pts) (k := (row T v).step - 1) (by omega)
  have p := R.pair x2 x1 ⟨m2, m1, by omega⟩
  have q := R.pair x1 x0 ⟨m1, m0, by omega⟩
  have r := R.pair y z ⟨my, mz, by omega⟩
  have sh := F.shape X h (φ v) (by have := c.mono a; omega)
    (by have := c.mono (show v < T.length + 1 by omega); have := c.last; omega)
  have l1 := cnt_lt (c.mono (lt_of_cnt (A := (row T v).pts) (show cnt _ y < cnt _ x2 by omega))) r.1
  have l2 := cnt_lt (c.mono (lt_of_cnt (A := (row T v).pts) (show cnt _ x1 < cnt _ y by omega))) q.1
  have := cnt_lt_card p.1
  have := p.2.2; have := q.2.2; have := sh.kind; have := sh.pos
  omega

/-- Q comes from P by one call, or by cutting off the last row (at least two rows stay) -/
def CallOrCut (Q P : Pat) : Prop := StepR rawStep Q P ∨ (2 < P.length ∧ Q = P.dropLast)

theorem CallOrCut.keeps {D : Diagram} (F : Facts D) {P Q : Pat} (h : CallOrCut Q P) (g : Good' P) (c : Covered D (dg P)) :
    Good' Q ∧ Covered D (dg Q) := by
  have tP := dg_tape g.valid
  have main : Call (dg Q) (dg P) ∧ Good' Q := by
    rcases h with ⟨j, h⟩ | ⟨size, rfl⟩
    · exact raw_call g h
    · have e : dg P.dropLast = (dg P).dropLast := by simp [dg, List.map_dropLast]
      exact ⟨e ▸ .drop (by rw [dg_length]; exact size), g.valid.dropLast size,
        by rw [e]; exact settled_prefix tP (List.dropLast_prefix _) g.settled⟩
  obtain ⟨φ, X, h, c⟩ := c
  obtain ⟨φ', X', h', _, c', _⟩ := call_covered F h c tP main.1
  exact ⟨main.2, φ', X', h', c'⟩

/-- **Every tape reached by calls and cuts from a covered one has a rank.** -/
theorem calls_and_cuts_ranked {D : Diagram} (F : Facts D) {P Q : Pat} (g : Good' P) (c : Covered D (dg P))
    (h : Relation.ReflTransGen CallOrCut Q P) : Ranked Q := by
  have key : Good' Q ∧ Covered D (dg Q) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨g, c⟩
    | head s _ ih => exact s.keeps F ih.1 ih.2
  exact covered_ranked F key.1 key.2

/-- the 37 tapes -/
def five : List Case := [
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 5, 6], 1)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3), ([1, 5, 6], 1)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3), ([2, 5, 6], 1)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2), ([0, 1, 5, 6], 1)], [0, 0, 1, 1, 3, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2), ([1, 5, 6], 1)], [0, 0, 1, 1, 3, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2), ([2, 5, 6], 1)], [0, 0, 1, 1, 3, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 4, 5], 1), ([0, 1, 2, 4, 5, 6], 3)], [0, 0, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 2, 3, 4, 5], 2), ([2, 5, 6], 1)], [0, 0, 3, 0, 0, 1, 1, 1, 1, 1], [0, 1, 2, 3, 5, 6, 7], [[1], [2], [3], [5], [6]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1), ([0, 1, 2, 3, 5, 6], 3)], [0, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1), ([0, 1, 2, 4, 5, 6], 3)], [0, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1), ([0, 1, 3, 4, 5, 6], 3)], [0, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1), ([0, 1, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1), ([1, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1), ([2, 4, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1), ([2, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1), ([4, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([3, 4, 5], 1), ([0, 1, 5, 6], 1)], [0, 0, 1, 2, 0, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([3, 4, 5], 1), ([1, 5, 6], 1)], [0, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([3, 4, 5], 1), ([2, 5, 6], 1)], [0, 0, 1, 2, 0, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6], [[1], [2], [3], [4], [5]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3)], [0, 0, 1, 1, 3, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 4, 5, 6], 3)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 3, 4, 5, 6], 3)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 3, 5, 6], 2)], [0, 0, 1, 1, 3, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 5, 6], 1)], [0, 0, 1, 1, 1, 1, 3, 0], [0, 1, 2, 4, 5, 6, 7], [[1], [2], [4], [5], [6]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([1, 5, 6], 1)], [0, 0, 1, 1, 1, 1, 3, 0, 1], [0, 1, 2, 4, 5, 6, 7], [[1], [2], [4], [5], [6]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1)], [0, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([3, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3), ([4, 5, 6], 1)], [0, 0, 1, 2, 0, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([0, 1, 2, 3, 5, 6], 3)], [0, 0, 1, 1, 3, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([0, 1, 2, 4, 5, 6], 3)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([0, 1, 3, 4, 5, 6], 3)], [0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([0, 1, 3, 5, 6], 2)], [0, 0, 1, 1, 3, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([0, 1, 5, 6], 1)], [0, 0, 1, 1, 1, 1, 3, 0], [0, 1, 2, 4, 5, 6, 7], [[1], [2], [4], [5], [6]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([1, 5, 6], 1)], [0, 0, 1, 1, 1, 1, 3, 0, 1], [0, 1, 2, 4, 5, 6, 7], [[1], [2], [4], [5], [6]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([3, 4, 5, 6], 1)], [0, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([3, 5, 6], 1)], [0, 0, 1, 1, 1, 2, 0, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩,
  ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2), ([4, 5, 6], 1)], [0, 0, 1, 2, 0, 1, 1, 1, 1, 2], [0, 1, 2, 5, 6, 7, 8], [[1], [2], [5], [6], [7]]⟩
]

theorem five_length : five.length = 37 := rfl

theorem five_tapes_nodup : (five.map (·.tape)).Nodup := by decide +kernel

theorem five_good : ∀ c ∈ five, Good c (run D c.calls) := by decide +kernel

/-- **The 37 five-row tapes have ranks**, from the outside facts for D. -/
theorem five_ranked (F : Facts D) : ∀ c ∈ five, Ranked c.tape := fun c h => (five_good c h).ranked F

/-- the same for D itself and all that it reaches by calls and cuts -/
theorem D_calls_and_cuts_ranked (F : Facts D) {Q : Pat} (h : Relation.ReflTransGen CallOrCut Q rawD) : Ranked Q :=
  calls_and_cuts_ranked F rawD_good (by rw [rawD_dg]; exact ⟨id, D, .here, cov_self D_tape⟩) h

end LogicUnity.CrossRepo.RoadIblpFive
