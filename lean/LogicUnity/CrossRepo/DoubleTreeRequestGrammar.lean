import LogicUnity.CrossRepo.DotDoubleTreeLiveParentSync
import LogicUnity.CrossRepo.DotConeForestValuationCalibrate
import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# DOUBLETREE on the General Request Grammar (`DotConeForest.Term`)

Advances `ROADMAP.md` Queue target `DOUBLETREE` (the general request grammar half after
A-R1523 `DotDoubleTreeLiveParent*` and `DoubleTreeLiveParentWqo`):

1. **Exact raw-row typed decoder (`rawKind`, `trueParent`, `frameCut`).**
   Reads head kind (`.node`, `.unit`, `.mark`, `.reqCopy`), true live parent address, and
   request/copy frame cut directly from raw Qi rows `Row × ℕ`, with exact agreement on
   every scoped `DotConeForest.Term.rows` (`typedTags_actual`).

2. **Untyped live-parent obstruction on `DotConeForest.Roots`.**
   Both `DotDoubleTreeLiveParent.liveParent` and the repaired `trueParent` fail rank
   monotonicity on `DotConeForest.Roots`, even with identical parent lists (`f = id`):
   5-row `compactRoot 1` (rank `gain 1 ≥ ε₀`) maps identically into 5-row ordinary tapes
   of rank `ω ^ ω + ω` (under `liveParent`) and `ω ^ (ω ^ (ω ^ ω))` (under `trueParent`).
   Both sub-`ε₀` ranks are verified via `R1Calculator.endpoint` / `intervalCheck` (`by decide`).

3. **Positive WQO for the typed Kruskal cover `ReqTermCover` on all `DotConeForest.Term z`.**
   Encoding `DotConeForest.Term z` into `GTree 6 ℕ` and applying `RnRespectingForestWQO.gTree_wqo`
   yields `reqTermCover_wqo`. On the ordinary-forest fragment `ofOrdinary : F → Roots`,
   `(ofOrdinary x).rows = pat x` and `ReqTermCover` implies `Blocks` and rank monotonicity.

4. **Sharp negative obstruction: exact frame-pointer preservation fails WQO.**
   Any cover `FramePointerCover` on scoped `DotConeForest.Roots` preserving strict row order,
   `.unit`/`.reqCopy` kind, and exact `frameCut` pointers is not a WQO, witnessed by an
   explicit scoped infinite antichain `zTerm : ℕ → Roots` (`zTerm_ok`,
   `zTerm_framePointerCover_eq`, `framePointerCover_not_wqo`).
-/

namespace LogicUnity.CrossRepo.DoubleTreeRequestGrammar

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)
open LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open LogicUnity.CrossRepo.DotConeForest
open LogicUnity.CrossRepo.DotConeForestValue
open LogicUnity.CrossRepo.DotConeForestValuationCalibrate
open LogicUnity.CrossRepo.RnRespectingForestWQO
open scoped Ordinal

/-! ### 1. Exact Raw-Row Typed Decoder on `DotConeForest.Term` -/

/-- Coarse head kind recoverable directly from a raw Qi row `Row × ℕ`.
Note: in raw Qi rows, a `.copy` head and a `.req c` targeting the innermost frame produce
the exact same row shape (`r.2 = 3`, `r.1[2] = unit_cut ≥ 3`), so raw rows distinguish
`.node`, `.unit`, `.mark`, and `.reqCopy`. -/
inductive RowKind
  | node
  | unit
  | mark
  | reqCopy
  deriving DecidableEq, Repr

/-- Decode head kind from a raw row `r : Row × ℕ`. -/
def rawKind (r : Row × ℕ) : RowKind :=
  if r.2 = 1 then .unit
  else if r.2 = 2 then
    if fromEnd r.1 3 = 2 then .node else .mark
  else if r.2 = 3 then
    if r.1.getD 2 0 = 2 then .node else .reqCopy
  else .node

/-- True live parent address of a raw row (fixing `.mark` to report `e.p` rather than `0`,
while keeping `0` for root `nodeRow 0 j = ([0, 1, 2, j, j + 1], 2)`). -/
def trueParent (r : Row × ℕ) : ℕ :=
  if r.2 = 2 ∧ fromEnd r.1 3 = 2 then 0 else fromEnd r.1 3

/-- Frame-cut pointer of a `.copy` or `.req c` row (`some unit_cut`), `none` otherwise. -/
def frameCut (r : Row × ℕ) : Option ℕ :=
  if r.2 = 3 ∧ r.1.getD 2 0 ≠ 2 then some (r.1.getD 2 0) else none

/-- Combined raw-row tag `(rawKind, trueParent, frameCut)`. -/
def rowTag (r : Row × ℕ) : RowKind × ℕ × Option ℕ :=
  (rawKind r, trueParent r, frameCut r)

/-- Raw-row decoding lemmas for each `DotConeForest.Head`. -/
theorem rowTag_node (p j : ℕ) :
    rowTag (nodeRow p j) = (.node, p, none) := by
  by_cases hp : p = 0
  · subst hp
    simp [rowTag, rawKind, trueParent, frameCut, nodeRow, fromEnd, List.getD]
  · simp [rowTag, rawKind, trueParent, frameCut, nodeRow, hp, fromEnd, List.getD]

theorem rowTag_unit (e : Regs) (st : List Fr) (j : ℕ) :
    rowTag (Head.unit.row e st j) = (.unit, e.p, none) := by
  simp [rowTag, rawKind, trueParent, frameCut, Head.row, fromEnd, List.getD]

theorem rowTag_mark (e : Regs) (st : List Fr) (j : ℕ) (hp : e.p ≠ 2) :
    rowTag (Head.mark.row e st j) = (.mark, e.p, none) := by
  simp [rowTag, rawKind, trueParent, frameCut, Head.row, fromEnd, List.getD, hp]

theorem rowTag_copy (e : Regs) (st : List Fr) (j : ℕ) (hq : e.q ≠ 2) :
    rowTag (Head.copy.row e st j) = (.reqCopy, e.p, some e.q) := by
  simp [rowTag, rawKind, trueParent, frameCut, Head.row, fromEnd, List.getD, hq]

theorem rowTag_req (c : ℕ) (e : Regs) (st : List Fr) (j : ℕ) (hc : (look st c).c ≠ 2) :
    rowTag ((Head.req c).row e st j) = (.reqCopy, e.p, some (look st c).c) := by
  simp [rowTag, rawKind, trueParent, frameCut, Head.row, reqRow, fromEnd, List.getD, hc]

/-- Structural tag recursion mirroring `FWord.emit` on `DotConeForest.Term`. -/
def termTags : {z : Zone} → Term z → Regs → List Fr → ℕ → List (RowKind × ℕ × Option ℕ)
  | _, .nil, _, _, _ => []
  | _, .node i k, e, st, j =>
      let j' := j + i.width
      termTags i e st j ++ (.node, e.p, none) :: termTags k ⟨j', e.p, 0, 0⟩ st (j' + 1)
  | _, .unit i l, e, st, j =>
      let j' := j + i.width
      termTags i e st j ++ (.unit, e.p, none) ::
        termTags l ⟨j', e.p, e.q, 0⟩ (st ++ [⟨e.q, e.p, j'⟩]) (j' + 1)
  | _, .mark l b, e, st, j =>
      let j' := j + l.width
      termTags l e st j ++ (.mark, e.p, none) :: termTags b ⟨j', e.p, e.q, e.r⟩ st (j' + 1)
  | _, .copy b k, e, st, j =>
      let j' := j + b.width
      termTags b e st j ++ (.reqCopy, e.p, some e.q) :: termTags k ⟨j', e.p, 0, 0⟩ st (j' + 1)
  | _, .req c i k, e, st, j =>
      let j' := j + i.width
      termTags i e st j ++ (.reqCopy, e.p, some (look st c).c) ::
        termTags k ⟨j', e.p, 0, 0⟩ st (j' + 1)
  | _, .om i, e, st, j =>
      let j' := j + i.width
      termTags i e st j ++ [(.unit, e.p, none), (.mark, j', none), (.unit, j' + 1, none)]
  | _, .kf, e, _, j =>
      [(.mark, e.p, none), (.unit, j, none)]
  | _, .donors n, e, _, j =>
      (List.range (n + 2)).flatMap fun m =>
        [(.mark, e.p, none), (.unit, j + 2 * m, none)]

/-- Invariant ensuring `.mark`, `.copy`, and `.req` never collide with `2`. -/
def TagSafe (z : Zone) (e : Regs) (st : List Fr) (j : ℕ) : Prop :=
  3 ≤ j ∧
  (z = .forest ∨ z = .body → 3 ≤ e.p) ∧
  (z = .body → 3 ≤ e.q) ∧
  (∀ f ∈ st, 3 ≤ f.c)

private theorem donorWord_tags (n : ℕ) (e : Regs) (st : List Fr) (j : ℕ) (hp : 3 ≤ e.p) :
    ((FWord.donorWord n).emit e st j).map rowTag =
      (List.range n).flatMap fun m => [(.mark, e.p, none), (.unit, j + 2 * m, none)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FWord.donorWord_succ, FWord.join, List.map_append, ih, FWord.donorWord_size,
      List.range_succ, List.flatMap_append]
    congr 1
    simp only [FWord.headed, FWord.empty, List.map_cons, List.map_nil, List.flatMap_singleton]
    rw [rowTag_mark e st (j + 2 * n) (by omega), rowTag_unit]
    rfl

private theorem look_ge_three {st : List Fr} (hst : ∀ f ∈ st, 3 ≤ f.c) {c : ℕ}
    (hc : c < st.length) : 3 ≤ (look st c).c := by
  unfold look
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  exact hst _ (List.getElem_mem hc)

/-- Exact agreement between raw-row decoding and structural `termTags` on every scoped term. -/
theorem termTags_actual : ∀ {z : Zone} (t : Term z) (e : Regs) (st : List Fr) (j : ℕ)
    {A : ℕ → Prop}, t.Ok A st.length → (∀ r, A r → r < st.length) →
    TagSafe z e st j →
    (t.word.emit e st j).map rowTag = termTags t e st j
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | z, .node i k, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    simp only [Term.word, FWord.join, FWord.headed, List.map_append, List.map_cons,
      Term.word_size, termTags, Head.down, Head.push]
    have hi := termTags_actual i e st j hok.1 hA hs
    have hk := termTags_actual k ⟨j + i.width, e.p, 0, 0⟩ st (j + i.width + 1) hok.2 hA
      ⟨by omega, fun hz => (Term.under_inner z hz).elim, fun hz => (Term.under_inner z (.inr hz)).elim,
        hs.2.2.2⟩
    rw [hi, Head.row, rowTag_node, hk]
  | _, .unit i l, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    simp only [Term.word, FWord.join, FWord.headed, List.map_append, List.map_cons,
      Term.word_size, termTags, Head.down, Head.push]
    have hi := termTags_actual i e st j hok.1 hA hs
    have hst' : ∀ f ∈ st ++ [⟨e.q, e.p, j + i.width⟩], 3 ≤ f.c := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hs.2.2.2 f hf
      · simp only [List.mem_singleton] at hf; subst hf; dsimp; omega
    have hl := termTags_actual l ⟨j + i.width, e.p, e.q, 0⟩ (st ++ [⟨e.q, e.p, j + i.width⟩])
      (j + i.width + 1) (by simpa using hok.2)
      (fun r hr => by have := hA r hr; simp; omega)
      ⟨by omega, fun _ => by dsimp; omega, by simp, hst'⟩
    rw [hi, rowTag_unit, hl]
  | _, .mark l b, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    have hp : 3 ≤ e.p := hs.2.1 (.inl rfl)
    simp only [Term.word, FWord.join, FWord.headed, List.map_append, List.map_cons,
      Term.word_size, termTags, Head.down, Head.push]
    have hl := termTags_actual l e st j hok.1 hA hs
    have hA' : ∀ r, (A r ∨ r + 1 = st.length) → r < st.length := by
      intro r hr
      rcases hr with hr | hr
      · exact hA r hr
      · omega
    have hb := termTags_actual b ⟨j + l.width, e.p, e.q, e.r⟩ st (j + l.width + 1) hok.2 hA'
      ⟨by omega, fun _ => by dsimp; omega, fun _ => hp, hs.2.2.2⟩
    rw [hl, rowTag_mark e st (j + l.width) (by omega), hb]
  | _, .copy b k, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    have hq : 3 ≤ e.q := hs.2.2.1 rfl
    simp only [Term.word, FWord.join, FWord.headed, List.map_append, List.map_cons,
      Term.word_size, termTags, Head.down, Head.push]
    have hb := termTags_actual b e st j hok.1 hA hs
    have hk := termTags_actual k ⟨j + b.width, e.p, 0, 0⟩ st (j + b.width + 1) hok.2 hA
      ⟨by omega, by simp, by simp, hs.2.2.2⟩
    rw [hb, rowTag_copy e st (j + b.width) (by omega), hk]
  | _, .req c i k, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    have hc : 3 ≤ (look st c).c := look_ge_three hs.2.2.2 (hA c hok.1)
    simp only [Term.word, FWord.join, FWord.headed, List.map_append, List.map_cons,
      Term.word_size, termTags, Head.down, Head.push]
    have hi := termTags_actual i e st j hok.2.1 hA hs
    have hk := termTags_actual k ⟨j + i.width, e.p, 0, 0⟩ st (j + i.width + 1) hok.2.2 hA
      ⟨by omega, by simp, by simp, hs.2.2.2⟩
    rw [hi, rowTag_req c e st (j + i.width) (by omega), hk]
  | _, .om i, e, st, j, A, hok, hA, hs => by
    have hj : 3 ≤ j := hs.1
    simp only [Term.word, FWord.join, FWord.headed, FWord.empty, List.map_append, List.map_cons,
      List.map_nil, Term.word_size, termTags, Head.down, Head.push]
    have hi := termTags_actual i e st j hok hA hs
    rw [hi, rowTag_unit, rowTag_mark _ _ _ (by dsimp; omega), rowTag_unit]
  | _, .kf, e, st, j, A, _, _, hs => by
    have hp : 3 ≤ e.p := hs.2.1 (.inl rfl)
    simp only [Term.word, FWord.headed, FWord.empty, List.map_cons, List.map_nil, termTags,
      Head.down, Head.push]
    rw [rowTag_mark _ _ _ (by omega), rowTag_unit]
  | _, .donors n, e, st, j, A, _, _, hs => by
    have hp : 3 ≤ e.p := hs.2.1 (.inl rfl)
    exact donorWord_tags (n + 2) e st j hp

/-- Exact raw-row decoding on any scoped root term `t : Roots`. -/
theorem typedTags_actual (t : Roots) (ht : t.Ok Top 0) :
    (t.rows.drop 2).map rowTag = termTags t emptyRegs [] 3 := by
  simp only [Term.rows, base]
  exact termTags_actual t emptyRegs [] 3 ht (fun _ h => h.elim) ⟨le_rfl, by simp, by simp, by simp⟩


/-! ### 2. Untyped Live-Parent Obstruction on `DotConeForest.Roots` -/

/-- True parent list of a raw tape (using `trueParent` instead of `liveParent`). -/
def TrueTapeParents (P : Pat) : List ℕ := (P.drop 2).map trueParent

/-- Positive live-parent cover using `trueParent` (repaired `.mark` parent). -/
def TrueRawPositive (P Q : Pat) (f : ℕ → ℕ) : Prop :=
  (∀ i < (TrueTapeParents P).length, f i < (TrueTapeParents Q).length) ∧
  (∀ i j, i < j → j < (TrueTapeParents P).length → f i < f j) ∧
  (∀ i j, i < (TrueTapeParents P).length → j < (TrueTapeParents P).length →
    LiveAnc (TrueTapeParents P) 3 i j → LiveAnc (TrueTapeParents Q) 3 (f i) (f j))

theorem rawPositive_id_of_eq {P Q : Pat} (h : TapeParents P = TapeParents Q) :
    RawPositive P Q id := by
  refine ⟨fun i hi => h ▸ hi, fun i j hij _ => hij, fun i j _ _ ha => h ▸ ha⟩

theorem trueRawPositive_id_of_eq {P Q : Pat} (h : TrueTapeParents P = TrueTapeParents Q) :
    TrueRawPositive P Q id := by
  refine ⟨fun i hi => h ▸ hi, fun i j hij _ => hij, fun i j _ _ ha => h ▸ ha⟩

/-- Ordinary 5-row forest whose `liveParent` list `[0, 3, 4, 0, 6]` equals that of `compactRoot 1`. -/
def fLive : F :=
  .snoc (.snoc .nil (.snoc .nil (.snoc .nil .nil))) (.snoc .nil .nil)

/-- Ordinary 5-row chain whose `trueParent` list `[0, 3, 4, 5, 6]` equals that of `compactRoot 1`. -/
def fTrue : F :=
  .snoc .nil (.snoc .nil (.snoc .nil (.snoc .nil (.snoc .nil .nil))))

theorem fLive_o : fLive.o = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) + ω := by
  simp [fLive, F.o]

theorem fTrue_o : fTrue.o = (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0}))) := by
  simp [fTrue, F.o]

theorem compactRoot_one_tapeParents_eq :
    TapeParents (compactRoot 1).rows = TapeParents (pat fLive) := by
  decide

theorem compactRoot_one_trueTapeParents_eq :
    TrueTapeParents (compactRoot 1).rows = TrueTapeParents (pat fTrue) := by
  decide

theorem compactRoot_one_rank :
    HasRankRaw (compactRoot 1).rows (BOCutSeries.gain 1) := by
  rw [compactRoot_rows]
  exact BOGainLimit.compact_rank 0

theorem eps0_le_gain_one : ε_ (0 : Ordinal.{0}) ≤ BOCutSeries.gain 1 := by
  have h1 : (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) ^ donorOp 1 0 ≤ BOCutSeries.gain 1 :=
    gain_lower 0
  have heps : (ω : Ordinal.{0}) ^ donorOp 1 0 = donorOp 1 0 := donor_epsilon 0 0
  rw [heps, heps] at h1
  have hle : ε_ (0 : Ordinal.{0}) ≤ donorOp 1 0 := by
    apply le_of_forall_lt
    intro α hα
    obtain ⟨n, hn⟩ := Ordinal.lt_epsilon_zero.mp hα
    have hiter : ∀ m : ℕ, (fun x : Ordinal.{0} => (ω : Ordinal.{0}) ^ x)^[m] 0 < donorOp 1 0 := by
      intro m
      induction m with
      | zero =>
        by_contra h0
        have h0' : donorOp 1 0 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        rw [h0', opow_zero] at heps
        exact one_ne_zero heps
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ← heps]
        exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr ihm
    exact hn.trans (hiter n)
  exact hle.trans h1

/-- **Obstruction (a):** `DotDoubleTreeLiveParent.RawPositive` fails rank monotonicity on
`DotConeForest.Roots`, even for the identity map `id` with identical `TapeParents`. -/
theorem liveParent_not_rank_monotone :
    RawPositive (compactRoot 1).rows (pat fLive) id ∧
    HasRankRaw (compactRoot 1).rows (BOCutSeries.gain 1) ∧
    HasRankRaw (pat fLive) ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) + ω) ∧
    (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) + ω < BOCutSeries.gain 1 := by
  refine ⟨rawPositive_id_of_eq compactRoot_one_tapeParents_eq, compactRoot_one_rank, ?_, ?_⟩
  · rw [← fLive_o]
    exact RankLowerBounds.repr_ofF fLive ▸ RankLowerBounds.forest_rank_is_notation fLive
  · rw [← fLive_o]
    exact (o_lt_eps fLive).trans_le eps0_le_gain_one

/-- **Obstruction (b):** Repairing `.mark` via `trueParent` still fails rank monotonicity on
`DotConeForest.Roots`, even for `id` with identical `TrueTapeParents`. -/
theorem trueParent_not_rank_monotone :
    TrueRawPositive (compactRoot 1).rows (pat fTrue) id ∧
    HasRankRaw (compactRoot 1).rows (BOCutSeries.gain 1) ∧
    HasRankRaw (pat fTrue) ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})))) ∧
    (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0}))) < BOCutSeries.gain 1 := by
  refine ⟨trueRawPositive_id_of_eq compactRoot_one_trueTapeParents_eq, compactRoot_one_rank, ?_, ?_⟩
  · rw [← fTrue_o]
    exact RankLowerBounds.repr_ofF fTrue ▸ RankLowerBounds.forest_rank_is_notation fTrue
  · rw [← fTrue_o]
    exact (o_lt_eps fTrue).trans_le eps0_le_gain_one

/-! ### `R1Calculator` Corroboration Below `ε₀` -/

section R1Checks
open R1Calculator

private def n0 : ONote := .zero
private def n1 : ONote := .oadd n0 1 n0
private def nω : ONote := .oadd n1 1 n0
private def nωω : ONote := .oadd nω 1 n0
private def nFLive : ONote := .oadd nω 1 nω
private def nFTrue : ONote := .oadd (.oadd nωω 1 n0) 1 n0

private def nFLiveNF : NONote := ⟨nFLive, by decide⟩
private def nFTrueNF : NONote := ⟨nFTrue, by decide⟩

theorem r1calc_obstruction_ranks :
    endpoint nFLive = .oadd nω 1 (.oadd n1 1 n1) ∧
    intervalCheck nFLiveNF nFTrueNF = false ∧
    endpoint nFTrue = .oadd (.oadd nωω 1 n0) 1 (.oadd nωω 1 (.oadd nω 1 (.oadd n1 1 n1))) := by
  decide

end R1Checks

/-! ### 3. Positive WQO on `DotConeForest.Term` (`ReqTermCover`) & Ordinary-Forest Rank Safety -/

/-- Encode any `DotConeForest.Term z` into a finite-label gap-condition tree `GTree 6 ℕ`.
Leaves carry `0` (`.nil`), `1` (`.kf`), `n + 2` (`.donors n`), or request level `c` inside `.req`.
Internal nodes carry constructor tags `0..5` (`.node`, `.unit`, `.mark`, `.copy`, `.om`, `.req`). -/
def toGTree : {z : Zone} → Term z → GTree 6 ℕ
  | _, .nil => .leaf 0
  | _, .kf => .leaf 1
  | _, .donors n => .leaf (n + 2)
  | _, .node i k => .node ⟨0, by omega⟩ [toGTree i, toGTree k]
  | _, .unit i l => .node ⟨1, by omega⟩ [toGTree i, toGTree l]
  | _, .mark l b => .node ⟨2, by omega⟩ [toGTree l, toGTree b]
  | _, .copy b k => .node ⟨3, by omega⟩ [toGTree b, toGTree k]
  | _, .om i => .node ⟨4, by omega⟩ [toGTree i]
  | _, .req c i k => .node ⟨5, by omega⟩ [.leaf c, toGTree i, toGTree k]

/-- Typed Kruskal covering relation on `DotConeForest.Term z`. -/
def ReqTermCover {z : Zone} (t₁ t₂ : Term z) : Prop :=
  GEmb (k := 6) (· ≤ ·) (toGTree t₁) (toGTree t₂)

theorem nat_le_wqo : WellQuasiOrdered (fun (a b : ℕ) => a ≤ b) := by
  intro f
  by_contra hnot
  push Not at hnot
  have hdec : ∀ n, f (n + 1) < f n := fun n => hnot n (n + 1) (Nat.lt_succ_self n)
  have hbound : ∀ n, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hdec n; omega
  have := hbound (f 0 + 1)
  omega

/-- **Positive WQO:** `ReqTermCover` is a well-quasi-order on `DotConeForest.Term z`
for every zone `z`. -/
theorem reqTermCover_wqo (z : Zone) : WellQuasiOrdered (ReqTermCover (z := z)) := by
  intro f
  have hwqo := gTree_wqo 6 nat_le_wqo le_refl (fun _ _ _ => le_trans)
  obtain ⟨i, j, hij, h⟩ := hwqo (fun n => toGTree (f n))
  exact ⟨i, j, hij, h⟩

/-- Embed ordinary forests `F` into any zone `z` of `DotConeForest.Term`. -/
def ofOrdinary {z : Zone} : F → Term z
  | .nil => .nil
  | .snoc i k => .node (ofOrdinary i) (ofOrdinary k)

theorem ofOrdinary_width {z : Zone} (x : F) : (ofOrdinary (z := z) x).width = size x := by
  induction x generalizing z with
  | nil => rfl
  | snoc i k hi hk =>
    simp [ofOrdinary, Term.width, size, hi, hk]
    omega

theorem ofOrdinary_emit {z : Zone} (x : F) (e : Regs) (st : List Fr) (j : ℕ) :
    (ofOrdinary (z := z) x).word.emit e st j = enc x e.p j := by
  induction x generalizing z e st j with
  | nil => rfl
  | snoc i k hi hk =>
    simp only [ofOrdinary, Term.word, FWord.join, FWord.headed, Term.word_size,
      ofOrdinary_width, Head.row, Head.down, Head.push, enc]
    rw [hi, hk]

theorem ofOrdinary_rows (x : F) : (ofOrdinary (z := .roots) x).rows = pat x := by
  simp only [Term.rows, pat, ofOrdinary_emit, emptyRegs]

private theorem blocks_snoc_left {x i k : F} (h : Blocks x i) : Blocks x (.snoc i k) := by
  have : append x .nil = x := rfl
  rw [← this]
  exact Blocks.join h (Blocks.nil (unit k))

private theorem blocks_snoc_right {x i k : F} (h : Blocks x k) : Blocks x (.snoc i k) := by
  have hnil : ∀ y : F, append .nil y = y := by
    intro y
    induction y with
    | nil => rfl
    | snoc a b ih => change F.snoc (append .nil a) b = F.snoc a b; rw [ih]
  rw [← hnil x]
  exact Blocks.join (Blocks.nil i) (Blocks.hide h)

/-- On ordinary forests, `ReqTermCover` implies `DotDoubleTreeLiveParent.Blocks`. -/
theorem reqTermCover_ordinary_blocks : ∀ {z₁ z₂ : Zone} {x y : F},
    GEmb (k := 6) (· ≤ ·) (toGTree (ofOrdinary (z := z₁) x)) (toGTree (ofOrdinary (z := z₂) y)) →
    Blocks x y
  | _, _, .nil, y, _ => Blocks.nil y
  | _, _, .snoc _ _, .nil, h => by cases h
  | z₁, _, .snoc i₁ k₁, .snoc i₂ k₂, h => by
    cases h with
    | diveNode _ hmem hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact blocks_snoc_left (reqTermCover_ordinary_blocks (z₁ := z₁) (x := .snoc i₁ k₁) hsub)
      · exact blocks_snoc_right (reqTermCover_ordinary_blocks (z₁ := z₁) (x := .snoc i₁ k₁) hsub)
    | matchNode hsub =>
      cases hsub with
      | cons hi hsub' =>
        cases hsub' with
        | cons hk _ =>
          have hbi : Blocks i₁ i₂ := reqTermCover_ordinary_blocks hi
          have hbk : Blocks k₁ k₂ := reqTermCover_ordinary_blocks hk
          have hbu : Blocks (unit k₁) (unit k₂) := Blocks.keep (r := .nil) hbk
          exact Blocks.join hbi hbu
        | cons_right hsub'' => cases hsub''
      | cons_right hsub' =>
        cases hsub' with
        | cons _ hsub'' => cases hsub''
        | cons_right hsub'' => cases hsub''

/-- Rank monotonicity of `ReqTermCover` on the ordinary-forest fragment. -/
theorem reqTermCover_ordinary_rank {x y : F}
    (h : ReqTermCover (ofOrdinary (z := .roots) x) (ofOrdinary (z := .roots) y))
    {α β : Ordinal.{0}} (hx : HasRankRaw (ofOrdinary (z := .roots) x).rows α)
    (hy : HasRankRaw (ofOrdinary (z := .roots) y).rows β) : α ≤ β := by
  rw [ofOrdinary_rows] at hx hy
  have lx := hasRankRaw_unique hx (RankLowerBounds.repr_ofF x ▸ RankLowerBounds.forest_rank_is_notation x)
  have ly := hasRankRaw_unique hy (RankLowerBounds.repr_ofF y ▸ RankLowerBounds.forest_rank_is_notation y)
  simpa only [lx, ly] using (reqTermCover_ordinary_blocks h).rank


/-! ### 4. Sharp Negative Obstruction: Exact Frame-Pointer Preservation Fails WQO -/

/-- A raw-row cover on `DotConeForest` tapes preserving strict row order, `.unit` and
`.reqCopy` head kinds, and exact `frameCut` pointers (shifted by `+3` for raw row addresses).
Note: any stronger cover that also preserves `LiveAnc`, `.node`/`.mark` kinds, or copy-history
synchronization implies `FramePointerCover` and therefore also fails WQO. -/
def FramePointerCover (P Q : Pat) : Prop :=
  ∃ (f : ℕ → ℕ) (hlt : ∀ i < (P.drop 2).length, f i < (Q.drop 2).length),
    (∀ i j, i < j → j < (P.drop 2).length → f i < f j) ∧
    (∀ i (hi : i < (P.drop 2).length),
      rawKind ((P.drop 2)[i]'hi) = .unit →
      rawKind ((Q.drop 2)[f i]'(hlt i hi)) = .unit) ∧
    (∀ i (hi : i < (P.drop 2).length) (c : ℕ),
      frameCut ((P.drop 2)[i]'hi) = some (c + 3) →
      c < (P.drop 2).length ∧
      frameCut ((Q.drop 2)[f i]'(hlt i hi)) = some (f c + 3))

/-- Prefix items before the `k`-th unit in the antichain spine `zTerm`. -/
def zPrefix : ℕ → Items
  | 0 => .nil
  | 1 => .node .nil .nil
  | k + 2 => .req k .nil .nil

/-- Spine of `rem` nested units starting at depth `k`, ending with `.req 0` followed by `.req (N - 1)`. -/
def zSpine (N : ℕ) : ℕ → ℕ → Items
  | _, 0 => .req (N - 1) (.req 0 .nil .nil) .nil
  | k, rem + 1 =>
      .unit (zPrefix k) (.mark .nil (.copy .nil (zSpine N (k + 1) rem)))

/-- Scoped infinite antichain `zTerm : ℕ → Roots` (with `N = n + 2`, `n + 3` nested units). -/
def zTerm (n : ℕ) : Roots :=
  .node .nil (.node .nil (zSpine (n + 2) 0 (n + 3)))

private theorem zPrefix_ok (k : ℕ) : (zPrefix k).Ok (fun r => r < k) k := by
  match k with
  | 0 => trivial
  | 1 => exact ⟨trivial, trivial⟩
  | k + 2 => exact ⟨by omega, trivial, trivial⟩

private theorem zSpine_ok (N : ℕ) : ∀ (k rem : ℕ), k + rem = N + 1 → 2 ≤ N →
    (zSpine N k rem).Ok (fun r => r < k) k
  | k, 0, hk, hN => by
    simp only [zSpine, Term.Ok]
    exact ⟨by omega, ⟨by omega, trivial, trivial⟩, trivial⟩
  | k, rem + 1, hk, hN => by
    simp only [zSpine, Term.Ok]
    refine ⟨zPrefix_ok k, trivial, trivial, ?_⟩
    have ih := zSpine_ok N (k + 1) rem (by omega) hN
    exact Term.Ok.mono ih (fun r hr => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl)

/-- Every `zTerm n` is a valid scoped root term (`Ok Top 0`). -/
theorem zTerm_ok (n : ℕ) : (zTerm n).Ok Top 0 := by
  simp only [zTerm, Term.Ok]
  refine ⟨trivial, trivial, Term.Ok.mono (zSpine_ok (n + 2) 0 (n + 3) (by omega) (by omega)) ?_⟩
  intro r hr; omega

/-- Closed-form `(rawKind, frameCut)` specification for `zTerm n` (`N = n + 2`) at raw address `j`. -/
def zTagSpec (N j : ℕ) : RowKind × Option ℕ :=
  if j = 3 ∨ j = 4 ∨ j = 8 then (.node, none)
  else if j = 4 * N + 8 then (.reqCopy, some 5)
  else if j = 4 * N + 9 then (.reqCopy, some (4 * (N - 1) + 5))
  else if j % 4 = 1 then (.unit, none)
  else if j % 4 = 2 then (.mark, none)
  else if j % 4 = 3 then (.reqCopy, some (j - 2))
  else (.reqCopy, some (j - 7))

private def zSpineSpec (N k rem : ℕ) : List (RowKind × Option ℕ) :=
  let j0 := if k = 0 then 5 else 4 * k + 4
  let len := if k = 0 then 4 * rem + 1 else 4 * rem + 2
  (List.range len).map fun i => zTagSpec N (j0 + i)

private theorem zSpine_tags_spec (N : ℕ) (hN : 2 ≤ N) :
    ∀ (rem k : ℕ) (e : Regs) (st : List Fr),
      k + rem = N + 1 →
      st.length = k →
      (∀ r < k, (look st r).c = 4 * r + 5) →
      (termTags (zSpine N k rem) e st (if k = 0 then 5 else 4 * k + 4)).map
        (fun x => (x.1, x.2.2)) = zSpineSpec N k rem := by
  intro rem
  induction rem with
  | zero =>
    intro k e st hk hlen hst
    have hk0 : k ≠ 0 := by omega
    have hkN : k = N + 1 := by omega
    subst hkN
    simp only [zSpine, termTags, zSpineSpec, hk0, ↓reduceIte,
      List.map_append, List.map_cons, List.map_nil, List.nil_append, List.range_succ,
      List.range_zero]
    have h0 : (look st 0).c = 5 := by simpa using hst 0 (by omega)
    have h1 : (look st (N - 1)).c = 4 * (N - 1) + 5 := hst (N - 1) (by omega)
    rw [h0, h1]
    have e1 : 4 * (N + 1) + 4 + 0 = 4 * N + 8 := by omega
    have e2 : 4 * (N + 1) + 4 + 1 = 4 * N + 9 := by omega
    have hL : zTagSpec N (4 * (N + 1) + 4 + 0) = (.reqCopy, some 5) := by
      rw [e1]; unfold zTagSpec; simp only [show ¬ (4 * N + 8 = 3 ∨ 4 * N + 8 = 4 ∨ 4 * N + 8 = 8) by omega, ↓reduceIte]
    have hR : zTagSpec N (4 * (N + 1) + 4 + 1) = (.reqCopy, some (4 * (N - 1) + 5)) := by
      rw [e2]; unfold zTagSpec
      simp only [show ¬ (4 * N + 9 = 3 ∨ 4 * N + 9 = 4 ∨ 4 * N + 9 = 8) by omega,
        show 4 * N + 9 ≠ 4 * N + 8 by omega, ↓reduceIte]
    simp [hL, hR]
  | succ rem ih =>
    intro k e st hk hlen hst
    let fr : Fr := ⟨e.q, e.p, 4 * k + 5⟩
    have hst' : ∀ r < k + 1, (look (st ++ [fr]) r).c = 4 * r + 5 := by
      intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · rw [look, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        exact hst r hlt
      · rw [look, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hlen, fr]
    have hlen' : (st ++ [fr]).length = k + 1 := by simp [hlen]
    have hrec := ih (k + 1) ⟨4 * k + 7, 4 * k + 6, 0, 0⟩ (st ++ [fr])
      (by omega) hlen' hst'
    dsimp only [fr] at hrec
    match k with
    | 0 =>
      simp only [zSpine, zPrefix, termTags, Term.width, Nat.add_zero, ↓reduceIte,
        List.nil_append, List.map_cons] at hrec ⊢
      simp only [show (4 * 0 + 5 : ℕ) = 5 from rfl, show (4 * 0 + 6 : ℕ) = 6 from rfl,
        show (4 * 0 + 7 : ℕ) = 7 from rfl, show (4 * 1 + 4 : ℕ) = 8 from rfl,
        Nat.succ_ne_zero, ↓reduceIte] at hrec ⊢
      rw [hrec]
      simp only [zSpineSpec, ↓reduceIte, Nat.succ_ne_zero]
      have hlen_eq : 4 * (rem + 1) + 1 = 3 + (4 * rem + 2) := by omega
      rw [hlen_eq, @List.range_add 3 (4 * rem + 2), List.map_append]
      have hpref : (List.range 3).map (fun i => zTagSpec N (5 + i)) =
          [(.unit, none), (.mark, none), (.reqCopy, some 5)] := by
        simp [List.range_succ, zTagSpec]
      rw [hpref]
      simp only [List.cons_append, List.nil_append, List.map_map]
      congr 3
      apply List.map_congr_left
      intro i _
      exact congrArg (zTagSpec N) (by dsimp; omega)
    | 1 =>
      simp only [zSpine, zPrefix, termTags, Term.width, Nat.add_zero, Nat.succ_ne_zero,
        ↓reduceIte, List.nil_append, List.map_cons, List.map_append, List.map_nil] at hrec ⊢
      simp only [show (4 * 1 + 4 : ℕ) = 8 from rfl, show (8 + 1 : ℕ) = 9 from rfl,
        show (9 + 1 : ℕ) = 10 from rfl, show (10 + 1 : ℕ) = 11 from rfl,
        show (11 + 1 : ℕ) = 12 from rfl] at hrec ⊢
      rw [hrec]
      simp only [zSpineSpec, Nat.succ_ne_zero, ↓reduceIte]
      have hlen_eq : 4 * (rem + 1) + 2 = 4 + (4 * rem + 2) := by omega
      rw [hlen_eq, @List.range_add 4 (4 * rem + 2), List.map_append]
      have hpref : (List.range 4).map (fun i => zTagSpec N (4 * 1 + 4 + i)) =
          [(.node, none), (.unit, none), (.mark, none), (.reqCopy, some 9)] := by
        simp [List.range_succ, zTagSpec]
        refine ⟨by omega, by omega, ?_⟩
        split_ifs <;> first | rfl | omega
      rw [hpref]
      simp only [List.cons_append, List.nil_append, List.map_map]
      congr 4
      apply List.map_congr_left
      intro i _
      exact congrArg (zTagSpec N) (by dsimp; omega)
    | k + 2 =>
      simp only [zSpine, zPrefix, termTags, Term.width, Nat.add_zero, Nat.succ_ne_zero,
        ↓reduceIte, List.nil_append, List.map_cons, List.map_append, List.map_nil] at hrec ⊢
      have hcut : (look st k).c = 4 * k + 5 := hst k (by omega)
      rw [hcut]
      have ea : 4 * (k + 2) + 4 + 1 = 4 * (k + 2) + 5 := by omega
      have eb : 4 * (k + 2) + 5 + 1 = 4 * (k + 2) + 6 := by omega
      have ec : 4 * (k + 2) + 6 + 1 = 4 * (k + 2) + 7 := by omega
      have ed : 4 * (k + 2) + 7 + 1 = 4 * (k + 2 + 1) + 4 := by omega
      rw [ea, eb, ec, ed]
      rw [hrec]
      simp only [zSpineSpec, Nat.succ_ne_zero, ↓reduceIte]
      have hlen_eq : 4 * (rem + 1) + 2 = 4 + (4 * rem + 2) := by omega
      rw [hlen_eq, @List.range_add 4 (4 * rem + 2), List.map_append]
      have hpref : (List.range 4).map (fun i => zTagSpec N (4 * (k + 2) + 4 + i)) =
          [(.reqCopy, some (4 * k + 5)), (.unit, none), (.mark, none),
           (.reqCopy, some (4 * (k + 2) + 5))] := by
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil]
        have h1 : zTagSpec N (4 * (k + 2) + 4 + 0) = (.reqCopy, some (4 * k + 5)) := by
          unfold zTagSpec; split_ifs <;> first | exact congrArg (fun x => (RowKind.reqCopy, some x)) (by omega) | omega
        have h2 : zTagSpec N (4 * (k + 2) + 4 + 1) = (.unit, none) := by
          unfold zTagSpec; split_ifs <;> first | rfl | omega
        have h3 : zTagSpec N (4 * (k + 2) + 4 + 2) = (.mark, none) := by
          unfold zTagSpec; split_ifs <;> first | rfl | omega
        have h4 : zTagSpec N (4 * (k + 2) + 4 + 3) = (.reqCopy, some (4 * (k + 2) + 5)) := by
          unfold zTagSpec; split_ifs <;> first | exact congrArg (fun x => (RowKind.reqCopy, some x)) (by omega) | omega
        rw [h1, h2, h3, h4]
      rw [hpref]
      simp only [List.cons_append, List.nil_append, List.map_map]
      congr 4
      apply List.map_congr_left
      intro i _
      exact congrArg (zTagSpec N) (by dsimp; omega)

/-- Complete row-by-row `(rawKind, frameCut)` table of `(zTerm n).rows.drop 2`. -/
theorem zTerm_tags_spec (n : ℕ) :
    ((zTerm n).rows.drop 2).map (fun r => (rawKind r, frameCut r)) =
      (List.range (4 * (n + 2) + 7)).map (fun i => zTagSpec (n + 2) (i + 3)) := by
  have h1 := typedTags_actual (zTerm n) (zTerm_ok n)
  have h2 := congrArg (List.map (fun x : RowKind × ℕ × Option ℕ => (x.1, x.2.2))) h1
  simp only [List.map_map, Function.comp_def, rowTag] at h2
  rw [h2]
  simp only [zTerm, termTags, Term.width, Nat.add_zero, List.nil_append, List.map_cons]
  have hs := zSpine_tags_spec (n + 2) (by omega) (n + 3) 0 ⟨4, 3, 0, 0⟩ [] (by omega) rfl
    (fun r hr => by omega)
  simp only [↓reduceIte, zSpineSpec] at hs
  change (.node, none) :: (.node, none) ::
      (termTags (zSpine (n + 2) 0 (n + 3)) ⟨4, 3, 0, 0⟩ [] 5).map (fun x => (x.1, x.2.2)) = _
  rw [hs]
  have hlen : 4 * (n + 2) + 7 = 2 + (4 * (n + 3) + 1) := by omega
  rw [hlen, @List.range_add 2 (4 * (n + 3) + 1), List.map_append]
  have h0 : (List.range 2).map (fun i => zTagSpec (n + 2) (i + 3)) =
      [(.node, none), (.node, none)] := by
    simp [List.range_succ, zTagSpec]
  rw [h0]
  simp only [List.cons_append, List.nil_append, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  exact congrArg (zTagSpec (n + 2)) (by dsimp; omega)

theorem zTerm_length (n : ℕ) : ((zTerm n).rows.drop 2).length = 4 * (n + 2) + 7 := by
  have h := congrArg List.length (zTerm_tags_spec n)
  simpa using h

theorem zTerm_getElem_spec (n i : ℕ) (hi : i < ((zTerm n).rows.drop 2).length) :
    (rawKind (((zTerm n).rows.drop 2)[i]'hi), frameCut (((zTerm n).rows.drop 2)[i]'hi)) =
      zTagSpec (n + 2) (i + 3) := by
  have h := congrArg (fun l => l[i]?) (zTerm_tags_spec n)
  have hi' : i < 4 * (n + 2) + 7 := by rwa [zTerm_length] at hi
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    List.getElem?_map, List.getElem?_range hi', Option.map_some] at h
  exact Option.some.inj h

/-- **Rigidity theorem:** `zTerm m` embeds into `zTerm n` under `FramePointerCover` iff `m = n`. -/
theorem zTerm_framePointerCover_eq {m n : ℕ}
    (h : FramePointerCover (zTerm m).rows (zTerm n).rows) : m = n := by
  obtain ⟨f, hlt, hmono, hunit, hcut⟩ := h
  set M := m + 2 with hM_def
  set N := n + 2 with hN_def
  have hM : 2 ≤ M := by omega
  have hN : 2 ≤ N := by omega
  have hlenM : ((zTerm m).rows.drop 2).length = 4 * M + 7 := zTerm_length m
  have hlenN : ((zTerm n).rows.drop 2).length = 4 * N + 7 := zTerm_length n
  -- Every unit index `4 * k + 2` (`0 ≤ k ≤ M`, raw address `4 * k + 5`) maps to a unit index `4 * p k + 2`
  have hu_ex : ∀ k ≤ M, ∃ p ≤ N, f (4 * k + 2) = 4 * p + 2 := by
    intro k hk
    have hi : 4 * k + 2 < ((zTerm m).rows.drop 2).length := by omega
    have hspM := zTerm_getElem_spec m (4 * k + 2) hi
    have hruM : rawKind (((zTerm m).rows.drop 2)[4 * k + 2]'hi) = .unit := by
      have h1 := congrArg Prod.fst hspM
      dsimp at h1; rw [h1, ← hM_def]; unfold zTagSpec
      have c1 : ¬ (4 * k + 2 + 3 = 3 ∨ 4 * k + 2 + 3 = 4 ∨ 4 * k + 2 + 3 = 8) := by omega
      have c2 : 4 * k + 2 + 3 ≠ 4 * M + 8 := by omega
      have c3 : 4 * k + 2 + 3 ≠ 4 * M + 9 := by omega
      have c4 : (4 * k + 2 + 3) % 4 = 1 := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte]
    have hf := hlt (4 * k + 2) hi
    have hruN := hunit (4 * k + 2) hi hruM
    have hspN := zTerm_getElem_spec n (f (4 * k + 2)) hf
    have h1 := congrArg Prod.fst hspN
    dsimp at h1; rw [hruN, ← hN_def] at h1
    set j := f (4 * k + 2) + 3 with hj_def
    have hj_lt : j ≤ 4 * N + 9 := by omega
    have hc : j % 4 = 1 ∧ j ≠ 4 * N + 9 := by
      unfold zTagSpec at h1
      split_ifs at h1
      exact ⟨‹_›, ‹_›⟩
    exact ⟨(j - 5) / 4, by omega, by omega⟩
  -- Define `p k := (f (4 * k + 2) - 2) / 4`
  let p : ℕ → ℕ := fun k => (f (4 * k + 2) - 2) / 4
  have hp_eq : ∀ k ≤ M, f (4 * k + 2) = 4 * p k + 2 ∧ p k ≤ N := by
    intro k hk
    obtain ⟨q, hqN, hqf⟩ := hu_ex k hk
    have hqp : p k = q := by simp only [p, hqf]; omega
    rw [hqp]; exact ⟨hqf, hqN⟩
  have hp_strict : ∀ a b, a < b → b ≤ M → p a < p b := by
    intro a b hab hb
    have ha := (hp_eq a (by omega)).1
    have hbe := (hp_eq b hb).1
    have hfm := hmono (4 * a + 2) (4 * b + 2) (by omega) (by omega)
    omega
  -- Step 1: For every `1 ≤ k ≤ M - 1`, `req (k - 1)` at `4 * (k + 1) + 1` forces `p k = p (k - 1) + 1`.
  have hp_step : ∀ k, 1 ≤ k → k ≤ M - 1 → p k = p (k - 1) + 1 := by
    intro k hk1 hkM
    have hi : 4 * (k + 1) + 1 < ((zTerm m).rows.drop 2).length := by omega
    have hspM := zTerm_getElem_spec m (4 * (k + 1) + 1) hi
    have hcutM : frameCut (((zTerm m).rows.drop 2)[4 * (k + 1) + 1]'hi) =
        some ((4 * (k - 1) + 2) + 3) := by
      have h2 := congrArg Prod.snd hspM
      dsimp at h2; rw [h2, ← hM_def]; unfold zTagSpec
      have c1 : ¬ (4 * (k + 1) + 1 + 3 = 3 ∨ 4 * (k + 1) + 1 + 3 = 4 ∨ 4 * (k + 1) + 1 + 3 = 8) := by omega
      have c2 : 4 * (k + 1) + 1 + 3 ≠ 4 * M + 8 := by omega
      have c3 : 4 * (k + 1) + 1 + 3 ≠ 4 * M + 9 := by omega
      have c4 : ¬ ((4 * (k + 1) + 1 + 3) % 4 = 1) := by omega
      have c5 : ¬ ((4 * (k + 1) + 1 + 3) % 4 = 2) := by omega
      have c6 : ¬ ((4 * (k + 1) + 1 + 3) % 4 = 3) := by omega
      simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]
      congr 1; omega
    have hcutN := (hcut (4 * (k + 1) + 1) hi (4 * (k - 1) + 2) hcutM).2
    have hfi : f (4 * (k + 1) + 1) < ((zTerm n).rows.drop 2).length := hlt _ hi
    have hspN := zTerm_getElem_spec n (f (4 * (k + 1) + 1)) hfi
    have h2 := congrArg Prod.snd hspN
    dsimp at h2; rw [hcutN, ← hN_def] at h2
    have hlo : 4 * p k + 2 < f (4 * (k + 1) + 1) := by
      rw [← (hp_eq k (by omega)).1]
      exact hmono (4 * k + 2) (4 * (k + 1) + 1) (by omega) hi
    have hhi : f (4 * (k + 1) + 1) < 4 * p (k + 1) + 2 := by
      rw [← (hp_eq (k + 1) (by omega)).1]
      exact hmono (4 * (k + 1) + 1) (4 * (k + 1) + 2) (by omega) (by omega)
    have hpN : p (k + 1) ≤ N := (hp_eq (k + 1) (by omega)).2
    have hlt_pk : p (k - 1) < p k := hp_strict (k - 1) k (by omega) (by omega)
    have hlt_pk1 : p k < p (k + 1) := hp_strict k (k + 1) (by omega) (by omega)
    have htarget : f (4 * (k - 1) + 2) = 4 * p (k - 1) + 2 := (hp_eq (k - 1) (by omega)).1
    rw [htarget] at h2
    unfold zTagSpec at h2
    split_ifs at h2 <;> simp only [Option.some.injEq] at h2 <;> first | cases h2 | omega
  -- Hence `p k = p 0 + k` for all `k ≤ M - 1`
  have hp_lin : ∀ k ≤ M - 1, p k = p 0 + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hp_step (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at h1
      have h2 := ih (by omega)
      omega
  -- Step 2: Final `req 0` at `4 * M + 5` (raw address `4 * M + 8`) must map to final `req 0` at `4 * N + 5`, forcing `p 0 = 0`.
  have hi0 : 4 * M + 5 < ((zTerm m).rows.drop 2).length := by omega
  have hcut0M : frameCut (((zTerm m).rows.drop 2)[4 * M + 5]'hi0) = some (2 + 3) := by
    have h2 := congrArg Prod.snd (zTerm_getElem_spec m (4 * M + 5) hi0)
    dsimp at h2; rw [h2, ← hM_def]; unfold zTagSpec
    have c1 : ¬ (4 * M + 5 + 3 = 3 ∨ 4 * M + 5 + 3 = 4 ∨ 4 * M + 5 + 3 = 8) := by omega
    have c2 : 4 * M + 5 + 3 = 4 * M + 8 := by omega
    simp only [c1, c2, ↓reduceIte]
  have hcut0N := (hcut (4 * M + 5) hi0 2 hcut0M).2
  have hfi0 : f (4 * M + 5) < ((zTerm n).rows.drop 2).length := hlt _ hi0
  have h2_0 := congrArg Prod.snd (zTerm_getElem_spec n (f (4 * M + 5)) hfi0)
  dsimp at h2_0; rw [hcut0N, ← hN_def] at h2_0
  have htarget0 : f 2 = 4 * p 0 + 2 := by simpa using (hp_eq 0 (by omega)).1
  rw [htarget0] at h2_0
  have hlo0 : 4 * p M + 2 < f (4 * M + 5) := by
    rw [← (hp_eq M le_rfl).1]
    exact hmono (4 * M + 2) (4 * M + 5) (by omega) hi0
  have hpM_gt : p 0 + 1 < p M := by
    have h1 := hp_lin (M - 1) le_rfl
    have h2 := hp_strict (M - 1) M (by omega) le_rfl
    omega
  have hpM_le : p M ≤ N := (hp_eq M le_rfl).2
  have hf0_eq : f (4 * M + 5) = 4 * N + 5 ∧ p 0 = 0 := by
    unfold zTagSpec at h2_0
    split_ifs at h2_0 <;> simp only [Option.some.injEq] at h2_0 <;> first | cases h2_0 | exact ⟨by omega, by omega⟩
  -- Step 3: Final `req (M - 1)` at `4 * M + 6` must map strictly after `4 * N + 5`, so to `4 * N + 6`, forcing `p (M - 1) = N - 1`.
  have hi1 : 4 * M + 6 < ((zTerm m).rows.drop 2).length := by omega
  have hcut1M : frameCut (((zTerm m).rows.drop 2)[4 * M + 6]'hi1) = some ((4 * (M - 1) + 2) + 3) := by
    have h2 := congrArg Prod.snd (zTerm_getElem_spec m (4 * M + 6) hi1)
    dsimp at h2; rw [h2, ← hM_def]; unfold zTagSpec
    have c1 : ¬ (4 * M + 6 + 3 = 3 ∨ 4 * M + 6 + 3 = 4 ∨ 4 * M + 6 + 3 = 8) := by omega
    have c2 : 4 * M + 6 + 3 ≠ 4 * M + 8 := by omega
    have c3 : 4 * M + 6 + 3 = 4 * M + 9 := by omega
    simp only [c1, c2, c3, ↓reduceIte]
  have hcut1N := (hcut (4 * M + 6) hi1 (4 * (M - 1) + 2) hcut1M).2
  have hfi1 : f (4 * M + 6) < ((zTerm n).rows.drop 2).length := hlt _ hi1
  have hf1_gt : 4 * N + 5 < f (4 * M + 6) := by
    rw [← hf0_eq.1]
    exact hmono (4 * M + 5) (4 * M + 6) (by omega) hi1
  have hf1_eq : f (4 * M + 6) = 4 * N + 6 := by omega
  have h2_1 := congrArg Prod.snd (zTerm_getElem_spec n (f (4 * M + 6)) hfi1)
  dsimp at h2_1; rw [hcut1N, hf1_eq, (hp_eq (M - 1) (by omega)).1, ← hN_def] at h2_1
  unfold zTagSpec at h2_1
  have c1 : ¬ (4 * N + 6 + 3 = 3 ∨ 4 * N + 6 + 3 = 4 ∨ 4 * N + 6 + 3 = 8) := by omega
  have c2 : 4 * N + 6 + 3 ≠ 4 * N + 8 := by omega
  have c3 : 4 * N + 6 + 3 = 4 * N + 9 := by omega
  simp only [c1, c2, c3, ↓reduceIte] at h2_1
  have h2_1' : 4 * p (M - 1) + 2 + 3 = 4 * (N - 1) + 5 := Option.some.inj h2_1
  have hpM1 := hp_lin (M - 1) le_rfl
  omega

/-- **Negative WQO Obstruction:** Exact frame-pointer preservation (`FramePointerCover`)
is not a well-quasi-order on scoped `DotConeForest.Roots`. -/
theorem framePointerCover_not_wqo :
    ¬ WellQuasiOrdered (fun (t₁ t₂ : {t : Roots // t.Ok Top 0}) =>
      FramePointerCover t₁.1.rows t₂.1.rows) := by
  intro hwqo
  obtain ⟨i, j, hij, hcov⟩ := hwqo (fun n => ⟨zTerm n, zTerm_ok n⟩)
  exact hij.ne (zTerm_framePointerCover_eq hcov)

#print axioms typedTags_actual
#print axioms liveParent_not_rank_monotone
#print axioms trueParent_not_rank_monotone
#print axioms r1calc_obstruction_ranks
#print axioms reqTermCover_wqo
#print axioms ofOrdinary_rows
#print axioms reqTermCover_ordinary_blocks
#print axioms reqTermCover_ordinary_rank
#print axioms zTerm_ok
#print axioms zTerm_tags_spec
#print axioms zTerm_framePointerCover_eq
#print axioms framePointerCover_not_wqo

end LogicUnity.CrossRepo.DoubleTreeRequestGrammar
