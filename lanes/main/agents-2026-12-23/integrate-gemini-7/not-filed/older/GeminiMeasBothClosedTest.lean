import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-!
# An Intrinsic Primitive Recursive Closedness Test for Order, Sums, and Movers

Resolves open item #5 of `movers-sums/NOTE.md`:
> "With sums, 'closed' means 'given by seeds and names' (`gen D v N` with `D` closed).
>  It is not a test on an arbitrary list of facts. For order and movers alone `Closed` is
>  a primitive recursive test."

We define an intrinsic syntactic predicate `JClosed : JDat → Prop` on arbitrary encoded
patterns `P : JDat` (facts + movers, with no external `D, v, N` witness) and prove:

1. `jClosed_primrec`: `JClosed` is primitive recursive (`PrimrecPred JClosed`).
2. `jClosed_copy`, `jClosed_least`, `jClosed_along`, `jClosed_high`, `jClosed_occA`:
   every `JClosed` pattern has copies given precisely by strict-monotone `Ext`-preserving
   seed placements `ρ` of its extracted seed-mover pattern `seedData P`, has a unique
   pointwise-least copy along every nonempty ordinal `α` carrying a copy (with order-independent
   names), occurs along every `α ≥ ω^ω`, and has primitive recursive occurrence along every
   `α < ω^ω`.
3. `gen_jClosed` and `jClosed_in`: every `gen r h D v N` (with `Closed D`, `Pw N (v ++ sds D.1)`)
   passes `JClosed`, so every copy of any `JPat n` along any nonempty ordinal lies inside a
   copy of a `JClosed` pattern containing it.
4. Sharpness counterexamples:
   - `isFull_and_closed_not_least_unpinned`: `IsFull P.1 ∧ Closed (seedData P)` does NOT
     guarantee least copies (movers can act on unpinned indecomposables).
   - `pinned_and_closed_not_least_unrecorded_mover`: even adding `SeedsOrdered ∧ TermsBuilt ∧
     IsCp` (all points syntactically pinned to terms over visible seeds) plus `Closed (seedData P)`
     does NOT guarantee least copies without `MoversOk` (movers can constrain `κ_i · ω` without
     recording the induced edges on the seeds `κ_i`).
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothClosedTest

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext box mem_box pr_all pr_ex pr_all_lt pr_ex_lt
  pr_imp pr_lt pr_le pr_eq pr_box pr_get)
open LogicUnity.CrossRepo.MainMeasBoth
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

theorem pr_if {α β : Type*} [Primcodable α] [Primcodable β] {P : α → Prop} [DecidablePred P]
    {f g : α → β} (hP : PrimrecPred P) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if P a then f a else g a :=
  Primrec.ite hP hf hg

theorem pr_iff {α : Type*} [Primcodable α] {P Q : α → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun a => P a ↔ Q a :=
  ((pr_imp hP hQ).and (pr_imp hQ hP)).of_eq fun _ => iff_iff_implies_and_implies.symm

/-! ### 1. Encoded patterns (`JDat`) -/

/-- A raw encoded pattern with facts (`Dat`) and movers (lists of triples `(a, b, sign)`). -/
abbrev JDat := Dat × List (List (ℕ × ℕ × Bool))

/-- Decode a `JDat` into a `JPat P.1.1` (filtering mover triples to in-range indices). -/
def toJPat (P : JDat) : JPat P.1.1 where
  facts := patx P.1
  movs := P.2.map fun l => l.filterMap fun q =>
    if h : q.1 < P.1.1 ∧ q.2.1 < P.1.1 then some (⟨q.1, h.1⟩, ⟨q.2.1, h.2⟩, q.2.2) else none

/-- Encode any `JPat n` into a `JDat`. -/
def encodeJPat {n : ℕ} (P : JPat n) : JDat :=
  ((n, P.facts.map fun f => (codex f.1, f.2)),
   P.movs.map fun l => l.map fun q => (q.1.val, q.2.1.val, q.2.2))

theorem mem_toJPat_mov {P : JDat} {l : List (ℕ × ℕ × Bool)} {q : Fin P.1.1 × Fin P.1.1 × Bool} :
    q ∈ l.filterMap (fun r =>
      if h : r.1 < P.1.1 ∧ r.2.1 < P.1.1 then some (⟨r.1, h.1⟩, ⟨r.2.1, h.2⟩, r.2.2) else none) ↔
    (q.1.val, q.2.1.val, q.2.2) ∈ l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, s⟩, hr, h⟩
    split_ifs at h with hab
    · simp only [Option.some.injEq] at h
      obtain ⟨rfl⟩ := h
      exact hr
  · intro h
    refine ⟨(q.1.val, q.2.1.val, q.2.2), h, ?_⟩
    simp [q.1.2, q.2.1.2]

theorem toJPat_encodeJPat {n : ℕ} (P : JPat n) : toJPat (encodeJPat P) = P := by
  cases P with
  | mk facts movs =>
    simp only [toJPat, encodeJPat, JPat.mk.injEq]
    constructor
    · exact patx_code facts
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id movs]
      refine List.map_congr_left fun l hl => ?_
      clear hl
      change (l.map fun q => (q.1.val, q.2.1.val, q.2.2)).filterMap _ = l
      induction l with
      | nil => rfl
      | cons q l ih =>
        simp only [List.map_cons, List.filterMap_cons, q.1.2, q.2.1.2, and_self, ↓reduceDIte,
          Fin.eta, ih]

/-! ### 2. Syntactic fact queries and visible seeds -/

def HasLt (D : Dat) (a b : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ f.2 = s

def HasSum (D : Dat) (a b c : ℕ) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 1 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ f.1.2.2.2 = c ∧ f.2 = true

def HasClosed (D : Dat) (a : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 2 ∧ f.1.2.1 = a ∧ f.2 = s

def HasOne (D : Dat) (a : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 3 ∧ f.1.2.1 = a ∧ f.2 = s

def HasInd (D : Dat) (a : ℕ) (s : Bool) : Prop :=
  ∃ f ∈ D.2, In D.1 f.1 ∧ f.1.1 = 4 ∧ f.1.2.1 = a ∧ f.2 = s

def HasEq (D : Dat) (a b : ℕ) : Prop :=
  HasLt D a b false ∧ HasLt D b a false

/-- Syntactically visible seed: in-range, closed, not 1, and indecomposable (so not 0). -/
def IsVisSeed (D : Dat) (a : ℕ) : Prop :=
  a < D.1 ∧ HasClosed D a true ∧ HasOne D a false ∧ HasInd D a true

/-- Canonical representative of a visible seed: least index in its `HasEq`-class. -/
def IsCanonSeed (D : Dat) (a : ℕ) : Prop :=
  IsVisSeed D a ∧ ∀ b < a, IsVisSeed D b → ¬ HasEq D b a

section PrimFacts
variable {α : Type*} [Primcodable α]

theorem pr_in {n : α → ℕ} {c : α → Cd} (hn : Primrec n) (hc : Primrec c) :
    PrimrecPred fun x => In (n x) (c x) :=
  (pr_lt (Primrec.fst.comp (Primrec.snd.comp hc)) hn).and
    ((pr_lt (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn).and
      (pr_lt (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn))

theorem pr_hasLt {D : α → Dat} {a b : α → ℕ} {s : α → Bool}
    (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) (hs : Primrec s) :
    PrimrecPred fun x => HasLt (D x) (a x) (b x) (s x) := by
  refine pr_ex (P := fun x (f : Cd × Bool) =>
      In (D x).1 f.1 ∧ f.1.1 = 0 ∧ f.1.2.1 = a x ∧ f.1.2.2.1 = b x ∧ f.2 = s x)
    (Primrec.snd.comp hD) ?_
  have cf : Primrec fun p : α × (Cd × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (pr_in (Primrec.fst.comp (hD.comp Primrec.fst)) cf).and
    ((pr_eq (Primrec.fst.comp cf) (Primrec.const 0)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp cf)) (ha.comp Primrec.fst)).and
        ((pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp cf))) (hb.comp Primrec.fst)).and
          (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst)))))

theorem pr_hasSum {D : α → Dat} {a b c : α → ℕ}
    (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    PrimrecPred fun x => HasSum (D x) (a x) (b x) (c x) := by
  refine pr_ex (P := fun x (f : Cd × Bool) =>
      In (D x).1 f.1 ∧ f.1.1 = 1 ∧ f.1.2.1 = a x ∧ f.1.2.2.1 = b x ∧ f.1.2.2.2 = c x ∧ f.2 = true)
    (Primrec.snd.comp hD) ?_
  have cf : Primrec fun p : α × (Cd × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (pr_in (Primrec.fst.comp (hD.comp Primrec.fst)) cf).and
    ((pr_eq (Primrec.fst.comp cf) (Primrec.const 1)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp cf)) (ha.comp Primrec.fst)).and
        ((pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp cf))) (hb.comp Primrec.fst)).and
          ((pr_eq (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp cf))) (hc.comp Primrec.fst)).and
            (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))))))

theorem pr_hasClosed {D : α → Dat} {a : α → ℕ} {s : α → Bool}
    (hD : Primrec D) (ha : Primrec a) (hs : Primrec s) :
    PrimrecPred fun x => HasClosed (D x) (a x) (s x) := by
  refine pr_ex (P := fun x (f : Cd × Bool) =>
      In (D x).1 f.1 ∧ f.1.1 = 2 ∧ f.1.2.1 = a x ∧ f.2 = s x)
    (Primrec.snd.comp hD) ?_
  have cf : Primrec fun p : α × (Cd × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (pr_in (Primrec.fst.comp (hD.comp Primrec.fst)) cf).and
    ((pr_eq (Primrec.fst.comp cf) (Primrec.const 2)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp cf)) (ha.comp Primrec.fst)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst))))

theorem pr_hasOne {D : α → Dat} {a : α → ℕ} {s : α → Bool}
    (hD : Primrec D) (ha : Primrec a) (hs : Primrec s) :
    PrimrecPred fun x => HasOne (D x) (a x) (s x) := by
  refine pr_ex (P := fun x (f : Cd × Bool) =>
      In (D x).1 f.1 ∧ f.1.1 = 3 ∧ f.1.2.1 = a x ∧ f.2 = s x)
    (Primrec.snd.comp hD) ?_
  have cf : Primrec fun p : α × (Cd × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (pr_in (Primrec.fst.comp (hD.comp Primrec.fst)) cf).and
    ((pr_eq (Primrec.fst.comp cf) (Primrec.const 3)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp cf)) (ha.comp Primrec.fst)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst))))

theorem pr_hasInd {D : α → Dat} {a : α → ℕ} {s : α → Bool}
    (hD : Primrec D) (ha : Primrec a) (hs : Primrec s) :
    PrimrecPred fun x => HasInd (D x) (a x) (s x) := by
  refine pr_ex (P := fun x (f : Cd × Bool) =>
      In (D x).1 f.1 ∧ f.1.1 = 4 ∧ f.1.2.1 = a x ∧ f.2 = s x)
    (Primrec.snd.comp hD) ?_
  have cf : Primrec fun p : α × (Cd × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  exact (pr_in (Primrec.fst.comp (hD.comp Primrec.fst)) cf).and
    ((pr_eq (Primrec.fst.comp cf) (Primrec.const 4)).and
      ((pr_eq (Primrec.fst.comp (Primrec.snd.comp cf)) (ha.comp Primrec.fst)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst))))

theorem pr_hasEq {D : α → Dat} {a b : α → ℕ}
    (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => HasEq (D x) (a x) (b x) :=
  (pr_hasLt hD ha hb (Primrec.const false)).and (pr_hasLt hD hb ha (Primrec.const false))

theorem pr_isVisSeed {D : α → Dat} {a : α → ℕ} (hD : Primrec D) (ha : Primrec a) :
    PrimrecPred fun x => IsVisSeed (D x) (a x) :=
  (pr_lt ha (Primrec.fst.comp hD)).and
    ((pr_hasClosed hD ha (Primrec.const true)).and
      ((pr_hasOne hD ha (Primrec.const false)).and (pr_hasInd hD ha (Primrec.const true))))

theorem pr_isCanonSeed {D : α → Dat} {a : α → ℕ} (hD : Primrec D) (ha : Primrec a) :
    PrimrecPred fun x => IsCanonSeed (D x) (a x) := by
  refine (pr_isVisSeed hD ha).and ?_
  exact pr_all_lt (P := fun x b => IsVisSeed (D x) b → ¬ HasEq (D x) b (a x)) ha
    (pr_imp (pr_isVisSeed (hD.comp Primrec.fst) Primrec.snd)
      ((pr_hasEq (hD.comp Primrec.fst) Primrec.snd (ha.comp Primrec.fst)).not))

end PrimFacts

open Classical in
/-- All canonical visible seeds of `D`, in index order. -/
noncomputable def canonSeeds (D : Dat) : List ℕ :=
  (List.range D.1).filter fun a => decide (IsCanonSeed D a)

open Classical in
/-- Rank of `a` among `canonSeeds D` by syntactic `HasLt _ _ true`. -/
noncomputable def seedRank (D : Dat) (a : ℕ) : ℕ :=
  ((canonSeeds D).filter fun b => decide (HasLt D b a true)).length

open Classical in
/-- The first canonical seed of rank `i` (or `0` if none). -/
noncomputable def seedAt (D : Dat) (i : ℕ) : ℕ :=
  ((canonSeeds D).filter fun a => decide (seedRank D a = i)).headI

open Classical in
/-- The canonical visible seeds ordered by `seedRank`. -/
noncomputable def seedList (D : Dat) : List ℕ :=
  (List.range (canonSeeds D).length).map fun i => seedAt D i

/-- The canonical visible seeds are strictly linearly ordered by `HasLt`. -/
def SeedsOrdered (D : Dat) : Prop :=
  (∀ i < (canonSeeds D).length, seedAt D i ∈ canonSeeds D ∧ seedRank D (seedAt D i) = i) ∧
  (∀ i < (canonSeeds D).length - 1, HasLt D (seedAt D i) (seedAt D (i + 1)) true)

theorem mem_canonSeeds {D : Dat} {a : ℕ} : a ∈ canonSeeds D ↔ IsCanonSeed D a := by
  classical
  simp only [canonSeeds, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem seedList_length (D : Dat) : (seedList D).length = (canonSeeds D).length := by
  simp [seedList]

theorem seedList_getD (D : Dat) {i : ℕ} (hi : i < (canonSeeds D).length) :
    (seedList D).getD i 0 = seedAt D i := by
  simp [seedList, List.getD_eq_getElem?_getD, hi]

theorem canonSeeds_primrec : Primrec canonSeeds := by
  classical
  have R : PrimrecRel fun (a : ℕ) (D : Dat) => IsCanonSeed D a :=
    pr_isCanonSeed Primrec.snd Primrec.fst
  exact (R.listFilter.comp (Primrec.list_range.comp Primrec.fst) Primrec.id).of_eq fun D => by
    unfold canonSeeds; congr

theorem seedRank_primrec : Primrec₂ seedRank := by
  classical
  have R : PrimrecRel fun (b : ℕ) (p : Dat × ℕ) => HasLt p.1 b p.2 true :=
    pr_hasLt (Primrec.fst.comp Primrec.snd) Primrec.fst (Primrec.snd.comp Primrec.snd) (Primrec.const true)
  exact (Primrec.list_length.comp
    (R.listFilter.comp (canonSeeds_primrec.comp Primrec.fst) Primrec.id)).of_eq fun p => by
    unfold seedRank; congr

theorem seedAt_primrec : Primrec₂ seedAt := by
  classical
  have R : PrimrecRel fun (a : ℕ) (p : Dat × ℕ) => seedRank p.1 a = p.2 :=
    pr_eq (seedRank_primrec.comp (Primrec.fst.comp Primrec.snd) Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_headI.comp
    (R.listFilter.comp (canonSeeds_primrec.comp Primrec.fst) Primrec.id)).of_eq fun p => by
    unfold seedAt; congr

theorem seedList_primrec : Primrec seedList := by
  classical
  have step : Primrec₂ fun (D : Dat) (i : ℕ) => seedAt D i := seedAt_primrec
  have := Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp canonSeeds_primrec))
    (step.comp Primrec.fst Primrec.snd)
  exact this.of_eq fun D => rfl

theorem seedsOrdered_primrec : PrimrecPred SeedsOrdered := by
  classical
  have len : Primrec fun D : Dat => (canonSeeds D).length :=
    Primrec.list_length.comp canonSeeds_primrec
  have p1 : PrimrecPred fun D : Dat =>
      ∀ i < (canonSeeds D).length, seedAt D i ∈ canonSeeds D ∧ seedRank D (seedAt D i) = i := by
    refine pr_all_lt (P := fun (D : Dat) i => seedAt D i ∈ canonSeeds D ∧ seedRank D (seedAt D i) = i) len ?_
    exact (pr_mem (seedAt_primrec.comp Primrec.fst Primrec.snd) (canonSeeds_primrec.comp Primrec.fst)).and
      (pr_eq (seedRank_primrec.comp Primrec.fst (seedAt_primrec.comp Primrec.fst Primrec.snd)) Primrec.snd)
  have p2 : PrimrecPred fun D : Dat =>
      ∀ i < (canonSeeds D).length - 1, HasLt D (seedAt D i) (seedAt D (i + 1)) true := by
    refine pr_all_lt (P := fun (D : Dat) i => HasLt D (seedAt D i) (seedAt D (i + 1)) true)
      (Primrec.nat_sub.comp len (Primrec.const 1)) ?_
    exact pr_hasLt Primrec.fst
      (seedAt_primrec.comp Primrec.fst Primrec.snd)
      (seedAt_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (Primrec.const true)
  exact p1.and p2

/-! ### 3. Syntactic term reconstruction -/

/-- Every seed index occurring in `L : Tm ℕ` is `< m`. -/
def SeedsLt (m : ℕ) (L : Tm ℕ) : Prop :=
  ∀ t ∈ L, ∀ i, t.1 = some i → i < m

/-- Lift a `Tm ℕ` to `Tm (Fin m)` (clamping out-of-range seeds to `none`). -/
def liftTm (m : ℕ) (L : Tm ℕ) : Tm (Fin m) :=
  L.map fun t => (t.1.bind fun i => if h : i < m then some ⟨i, h⟩ else none, t.2)

theorem liftTm_map_val {m : ℕ} {L : Tm ℕ} (h : SeedsLt m L) :
    (liftTm m L).map (ren (Fin.val : Fin m → ℕ)) = L := by
  unfold liftTm
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨_ | i, l⟩ := t
  · rfl
  · have hi : i < m := h _ ht i rfl
    simp [ren, hi]

theorem seedsLt_nil (m : ℕ) : SeedsLt m [] := fun _ h => absurd h List.not_mem_nil

theorem seedsLt_one (m : ℕ) : SeedsLt m [(none, [])] := by
  intro t ht i hi
  rw [List.mem_singleton.mp ht] at hi
  exact absurd hi (by simp)

theorem seedsLt_seed {m i : ℕ} (hi : i < m) : SeedsLt m [(some i, [])] := by
  intro t ht j hj
  rw [List.mem_singleton.mp ht] at hj
  exact Option.some.inj hj ▸ hi

theorem seedsLt_append {m : ℕ} {L₁ L₂ : Tm ℕ} (h₁ : SeedsLt m L₁) (h₂ : SeedsLt m L₂) :
    SeedsLt m (L₁ ++ L₂) := by
  intro t ht i hi
  rcases List.mem_append.mp ht with h | h
  · exact h₁ t h i hi
  · exact h₂ t h i hi

theorem mem_of_mem_nrm {I : Type*} [LinearOrder I] :
    ∀ (L : Tm I) {t : Nm I}, t ∈ nrm L → ∃ u ∈ L, t.1 = u.1
  | [], _, ht => absurd ht List.not_mem_nil
  | x :: xs, t, ht => by
    have hput : ∀ (y : Nm I) (M : Tm I) {z : Nm I}, z ∈ MainMeasSum.put (nlt (I := I)) y M → z = y ∨ z ∈ M := by
      intro y M
      cases M with
      | nil => intro z hz; exact .inl (List.mem_singleton.mp hz)
      | cons a M =>
        intro z hz
        dsimp only [MainMeasSum.put] at hz
        split_ifs at hz
        · exact .inr hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact .inl rfl
          · exact .inr hz
    have ht' : t ∈ MainMeasSum.put (nlt (I := I)) (nf x) (nrm xs) := ht
    rcases hput (nf x) (nrm xs) ht' with rfl | hm
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, he⟩ := mem_of_mem_nrm xs hm
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

theorem seedsLt_nrm {m : ℕ} {L : Tm ℕ} (h : SeedsLt m L) : SeedsLt m (nrm L) := by
  intro t ht i hi
  obtain ⟨u, hu, he⟩ := mem_of_mem_nrm L ht
  exact h u hu i (he.symm.trans hi)

theorem seedsLt_mulN {m : ℕ} (j : ℕ) {L : Tm ℕ} (h : SeedsLt m L) : SeedsLt m (mulN j L) := by
  intro t ht i hi
  unfold mulN at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have hu' : u ∈ nrm L := List.mem_of_mem_take hu
  have : u.1 = some i := by simpa [mj, nf] using hi
  exact seedsLt_nrm h u hu' i this

open Classical in
/-- One-point syntactic reconstruction step. -/
noncomputable def reconOne (D : Dat) (s : List ℕ) (acc : List (Option (Tm ℕ))) (a : ℕ) :
    Option (Tm ℕ) :=
  match acc.getD a none with
  | some K => some K
  | none =>
    if HasSum D a a a then some []
    else if HasOne D a true then some [(none, [])]
    else match ((List.range s.length).filter fun i => decide (s.getD i 0 = a)).head? with
      | some i => some [(some i, [])]
      | none =>
        match ((List.range D.1).filter fun b =>
            decide ((acc.getD b none).isSome = true ∧ HasEq D b a)).head? with
        | some b => acc.getD b none
        | none =>
          match (D.2.filter fun f =>
              decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
                (acc.getD f.1.2.1 none).isSome = true)).head? with
          | some f => some (mulN (f.1.1 - 5) ((acc.getD f.1.2.1 none).getD []))
          | none =>
            match (D.2.filter fun f =>
                decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
                  (acc.getD f.1.2.1 none).isSome = true ∧
                  (acc.getD f.1.2.2.1 none).isSome = true)).head? with
            | some f =>
              some (nrm (((acc.getD f.1.2.1 none).getD []) ++ ((acc.getD f.1.2.2.1 none).getD [])))
            | none => none

open Classical in
/-- One full pass of syntactic term reconstruction over all `a < D.1`. -/
noncomputable def reconStep (D : Dat) (s : List ℕ) (acc : List (Option (Tm ℕ))) :
    List (Option (Tm ℕ)) :=
  (List.range D.1).map fun a => reconOne D s acc a

open Classical in
/-- `k` rounds of syntactic term reconstruction. -/
noncomputable def recon (D : Dat) : ℕ → List (Option (Tm ℕ))
  | 0 => List.replicate D.1 none
  | k + 1 => reconStep D (seedList D) (recon D k)

open Classical in
/-- Extracted terms for all `a < D.1` after `D.1` rounds. -/
noncomputable def reconTerms (D : Dat) : List (Tm ℕ) :=
  (recon D D.1).map fun o => o.getD []

/-- Every point `a < D.1` receives a syntactically reconstructed term. -/
def TermsBuilt (D : Dat) : Prop :=
  ∀ a < D.1, ((recon D D.1).getD a none).isSome = true

theorem recon_length (D : Dat) (k : ℕ) : (recon D k).length = D.1 := by
  cases k with
  | zero => simp [recon]
  | succ k => simp [recon, reconStep]

theorem reconTerms_length (D : Dat) : (reconTerms D).length = D.1 := by
  simp [reconTerms, recon_length]

theorem nmA_reconTerms {D : Dat} {a : ℕ} (ha : a < D.1) {K : Tm ℕ}
    (hK : (recon D D.1).getD a none = some K) : nmA (reconTerms D) a = K := by
  have hl : a < (recon D D.1).length := by rw [recon_length]; exact ha
  rw [List.getD_eq_getElem _ _ hl] at hK
  simp [nmA, reconTerms, List.getD_eq_getElem?_getD, hl, hK]

theorem recon_mono {D : Dat} {k a : ℕ} (ha : a < D.1) {K : Tm ℕ}
    (h : (recon D k).getD a none = some K) : (recon D (k + 1)).getD a none = some K := by
  have hl : a < (recon D (k + 1)).length := by rw [recon_length]; exact ha
  rw [List.getD_eq_getElem _ _ hl]
  simp only [recon, reconStep, List.getElem_map, List.getElem_range, reconOne, h]

theorem recon_le {D : Dat} {k₁ k₂ a : ℕ} (hle : k₁ ≤ k₂) (ha : a < D.1) {K : Tm ℕ}
    (h : (recon D k₁).getD a none = some K) : (recon D k₂).getD a none = some K := by
  induction hle with
  | refl => exact h
  | step _ ih => exact recon_mono ha ih

theorem recon_seedsLt (D : Dat) (k : ℕ) :
    ∀ a < D.1, ∀ K, (recon D k).getD a none = some K → SeedsLt (seedList D).length K := by
  classical
  induction k with
  | zero =>
    intro a ha K hK
    have hl : a < (recon D 0).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp [recon] at hK
  | succ k ih =>
    intro a ha K hK
    have hl : a < (recon D (k + 1)).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp only [recon, reconStep, List.getElem_map, List.getElem_range] at hK
    unfold reconOne at hK
    cases hacc : (recon D k).getD a none with
    | some K0 =>
      rw [hacc] at hK
      cases hK
      exact ih a ha K hacc
    | none =>
      rw [hacc] at hK
      split_ifs at hK with h0 h1
      · cases hK; exact seedsLt_nil _
      · cases hK; exact seedsLt_one _
      · cases hs : ((List.range (seedList D).length).filter fun i => decide ((seedList D).getD i 0 = a)).head? with
        | some i =>
          rw [hs] at hK
          cases hK
          have hi := List.mem_filter.mp (List.mem_of_mem_head? hs)
          exact seedsLt_seed (List.mem_range.mp hi.1)
        | none =>
          rw [hs] at hK
          cases heq : ((List.range D.1).filter fun b =>
              decide (((recon D k).getD b none).isSome = true ∧ HasEq D b a)).head? with
          | some b =>
            rw [heq] at hK
            have hb := List.mem_filter.mp (List.mem_of_mem_head? heq)
            exact ih b (List.mem_range.mp hb.1) K hK
          | none =>
            rw [heq] at hK
            cases hmul : (D.2.filter fun f =>
                decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
                  ((recon D k).getD f.1.2.1 none).isSome = true)).head? with
            | some f =>
              rw [hmul] at hK
              cases hK
              have hf := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? hmul)).2
              cases hb : (recon D k).getD f.1.2.1 none with
              | none =>
                have := hf.2.2.2.2
                rw [hb] at this; simp at this
              | some Kb =>
                simpa [hb] using seedsLt_mulN (f.1.1 - 5) (ih f.1.2.1 hf.1.1 Kb hb)
            | none =>
              rw [hmul] at hK
              cases hsum : (D.2.filter fun f =>
                  decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
                    ((recon D k).getD f.1.2.1 none).isSome = true ∧
                    ((recon D k).getD f.1.2.2.1 none).isSome = true)).head? with
              | some f =>
                rw [hsum] at hK
                cases hK
                have hf := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? hsum)).2
                cases hb : (recon D k).getD f.1.2.1 none with
                | none =>
                  have := hf.2.2.2.2.1
                  rw [hb] at this; simp at this
                | some Kb =>
                  cases hc : (recon D k).getD f.1.2.2.1 none with
                  | none =>
                    have := hf.2.2.2.2.2
                    rw [hc] at this; simp at this
                  | some Kc =>
                    simpa [hb, hc] using seedsLt_nrm
                      (seedsLt_append (ih f.1.2.1 hf.1.1 Kb hb) (ih f.1.2.2.1 hf.1.2.1 Kc hc))
              | none =>
                rw [hsum] at hK
                cases hK

theorem reconTerms_seedsLt (D : Dat) (a : ℕ) : SeedsLt (seedList D).length (nmA (reconTerms D) a) := by
  by_cases ha : a < D.1
  · cases hK : (recon D D.1).getD a none with
    | none =>
      have hl : a < (recon D D.1).length := by rw [recon_length]; exact ha
      rw [List.getD_eq_getElem _ _ hl] at hK
      simp [nmA, reconTerms, List.getD_eq_getElem?_getD, hl, hK, seedsLt_nil]
    | some K =>
      rw [nmA_reconTerms ha hK]
      exact recon_seedsLt D D.1 a ha K hK
  · have hl : ¬ a < (reconTerms D).length := by rw [reconTerms_length]; exact ha
    simp [nmA, List.getD_eq_getElem?_getD, hl, seedsLt_nil]

section PrimRecon

theorem pr_opt_isSome {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Primrec f) : Primrec fun x => (f x).isSome :=
  (Primrec.option_casesOn hf (Primrec.const false) ((Primrec.const true).comp Primrec.fst).to₂).of_eq fun x => by
    cases f x <;> rfl

theorem pr_opt_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {d : α → β} (hf : Primrec f) (hd : Primrec d) :
    Primrec fun x => (f x).getD (d x) :=
  (Primrec.option_casesOn hf hd Primrec.snd.to₂).of_eq fun x => by
    cases f x <;> rfl

theorem pr_getOpt {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List (Option β)} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun x => (l x).getD (i x) none :=
  (pr_opt_getD (Primrec.list_getElem?.comp hl hi) (Primrec.const none)).of_eq fun x => by
    simp [List.getD_eq_getElem?_getD]

theorem pr_head? {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} (hl : Primrec l) : Primrec fun x => (l x).head? :=
  (Primrec.list_getElem?.comp hl (Primrec.const 0)).of_eq fun x => by
    cases l x <;> rfl

private abbrev ReconEnv := ((Dat × List ℕ) × List (Option (Tm ℕ))) × ℕ

open Classical in
private noncomputable def reconSum (p : ReconEnv) : Option (Tm ℕ) :=
  match (p.1.1.1.2.filter fun f => decide (In p.1.1.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = p.2 ∧
      (p.1.2.getD f.1.2.1 none).isSome = true ∧ (p.1.2.getD f.1.2.2.1 none).isSome = true)).head? with
  | some f => some (nrm (((p.1.2.getD f.1.2.1 none).getD []) ++ ((p.1.2.getD f.1.2.2.1 none).getD [])))
  | none => none

private theorem reconSum_primrec : Primrec reconSum := by
  classical
  have hD : Primrec fun p : ReconEnv => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec fun p : ReconEnv => p.1.2 := Primrec.snd.comp Primrec.fst
  have ha : Primrec fun p : ReconEnv => p.2 := Primrec.snd
  have Rsum : PrimrecRel fun (f : Cd × Bool) (p : ReconEnv) =>
      In p.1.1.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = p.2 ∧
        (p.1.2.getD f.1.2.1 none).isSome = true ∧ (p.1.2.getD f.1.2.2.1 none).isSome = true := by
    have cf : Primrec fun q : (Cd × Bool) × ReconEnv => q.1.1 := Primrec.fst.comp Primrec.fst
    have k0 := Primrec.fst.comp cf
    have k1 := Primrec.fst.comp (Primrec.snd.comp cf)
    have k2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp cf))
    have k3 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp cf))
    exact (pr_in (Primrec.fst.comp (hD.comp Primrec.snd)) cf).and
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true)).and
        ((pr_eq k0 (Primrec.const 1)).and
          ((pr_eq k3 (ha.comp Primrec.snd)).and
            ((Primrec.eq.comp (pr_opt_isSome (pr_getOpt (hacc.comp Primrec.snd) k1)) (Primrec.const true)).and
              (Primrec.eq.comp (pr_opt_isSome (pr_getOpt (hacc.comp Primrec.snd) k2)) (Primrec.const true))))))
  have hsumHead : Primrec fun p : ReconEnv =>
      (p.1.1.1.2.filter fun f => decide (In p.1.1.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = p.2 ∧
        (p.1.2.getD f.1.2.1 none).isSome = true ∧ (p.1.2.getD f.1.2.2.1 none).isSome = true)).head? :=
    pr_head? ((Rsum.listFilter.comp (Primrec.snd.comp hD) Primrec.id).of_eq fun p => by congr)
  refine (Primrec.option_casesOn hsumHead (Primrec.const none) ?_).of_eq fun p => by
    unfold reconSum; cases h : (p.1.1.1.2.filter _).head? <;> rfl
  have k1 : Primrec fun q : ReconEnv × (Cd × Bool) => q.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have k2 : Primrec fun q : ReconEnv × (Cd × Bool) => q.2.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have t1 := pr_opt_getD (pr_getOpt (hacc.comp Primrec.fst) k1) (Primrec.const [])
  have t2 := pr_opt_getD (pr_getOpt (hacc.comp Primrec.fst) k2) (Primrec.const [])
  exact (Primrec.option_some.comp (nrm_pr.comp (Primrec.list_append.comp t1 t2))).to₂

open Classical in
private noncomputable def reconMul (p : ReconEnv) : Option (Tm ℕ) :=
  match (p.1.1.1.2.filter fun f => decide (In p.1.1.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = p.2 ∧
      (p.1.2.getD f.1.2.1 none).isSome = true)).head? with
  | some f => some (mulN (f.1.1 - 5) ((p.1.2.getD f.1.2.1 none).getD []))
  | none => reconSum p

private theorem reconMul_primrec : Primrec reconMul := by
  classical
  have hD : Primrec fun p : ReconEnv => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec fun p : ReconEnv => p.1.2 := Primrec.snd.comp Primrec.fst
  have ha : Primrec fun p : ReconEnv => p.2 := Primrec.snd
  have Rmul : PrimrecRel fun (f : Cd × Bool) (p : ReconEnv) =>
      In p.1.1.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = p.2 ∧
        (p.1.2.getD f.1.2.1 none).isSome = true := by
    have cf : Primrec fun q : (Cd × Bool) × ReconEnv => q.1.1 := Primrec.fst.comp Primrec.fst
    have k0 := Primrec.fst.comp cf
    have k1 := Primrec.fst.comp (Primrec.snd.comp cf)
    have k2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp cf))
    exact (pr_in (Primrec.fst.comp (hD.comp Primrec.snd)) cf).and
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true)).and
        ((pr_le (Primrec.const 5) k0).and
          ((pr_eq k2 (ha.comp Primrec.snd)).and
            (Primrec.eq.comp (pr_opt_isSome (pr_getOpt (hacc.comp Primrec.snd) k1)) (Primrec.const true)))))
  have hmulHead : Primrec fun p : ReconEnv =>
      (p.1.1.1.2.filter fun f => decide (In p.1.1.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = p.2 ∧
        (p.1.2.getD f.1.2.1 none).isSome = true)).head? :=
    pr_head? ((Rmul.listFilter.comp (Primrec.snd.comp hD) Primrec.id).of_eq fun p => by congr)
  refine (Primrec.option_casesOn hmulHead reconSum_primrec ?_).of_eq fun p => by
    unfold reconMul; cases h : (p.1.1.1.2.filter _).head? <;> rfl
  have k0 : Primrec fun q : ReconEnv × (Cd × Bool) => q.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have k1 : Primrec fun q : ReconEnv × (Cd × Bool) => q.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have t1 := pr_opt_getD (pr_getOpt (hacc.comp Primrec.fst) k1) (Primrec.const [])
  exact (Primrec.option_some.comp (mulN_primrec.comp (Primrec.nat_sub.comp k0 (Primrec.const 5)) t1)).to₂

theorem reconOne_primrec :
    Primrec fun p : ReconEnv => reconOne p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  classical
  have hD : Primrec fun p : ReconEnv => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun p : ReconEnv => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec fun p : ReconEnv => p.1.2 := Primrec.snd.comp Primrec.fst
  have ha : Primrec fun p : ReconEnv => p.2 := Primrec.snd
  -- branch 4: eq
  have Req : PrimrecRel fun (b : ℕ) (p : ReconEnv) =>
      (p.1.2.getD b none).isSome = true ∧ HasEq p.1.1.1 b p.2 :=
    (Primrec.eq.comp (pr_opt_isSome (pr_getOpt (hacc.comp Primrec.snd) Primrec.fst)) (Primrec.const true)).and
      (pr_hasEq (hD.comp Primrec.snd) Primrec.fst (ha.comp Primrec.snd))
  have heqHead : Primrec fun p : ReconEnv =>
      ((List.range p.1.1.1.1).filter fun b => decide ((p.1.2.getD b none).isSome = true ∧ HasEq p.1.1.1 b p.2)).head? :=
    pr_head? ((Req.listFilter.comp (Primrec.list_range.comp (Primrec.fst.comp hD)) Primrec.id).of_eq fun p => by congr)
  have b4 := Primrec.option_casesOn heqHead reconMul_primrec (pr_getOpt (hacc.comp Primrec.fst) Primrec.snd).to₂
  -- branch 3: seed
  have Rsd : PrimrecRel fun (i : ℕ) (p : ReconEnv) => p.1.1.2.getD i 0 = p.2 :=
    pr_eq (pr_get (hs.comp Primrec.snd) Primrec.fst) (ha.comp Primrec.snd)
  have hsdHead : Primrec fun p : ReconEnv =>
      ((List.range p.1.1.2.length).filter fun i => decide (p.1.1.2.getD i 0 = p.2)).head? :=
    pr_head? ((Rsd.listFilter.comp (Primrec.list_range.comp (Primrec.list_length.comp hs)) Primrec.id).of_eq fun p => by congr)
  have mkSeed : Primrec fun q : ReconEnv × ℕ => some ([(some q.2, ([] : List ℕ))] : Tm ℕ) :=
    Primrec.option_some.comp (Primrec.list_cons.comp
      (Primrec.pair (Primrec.option_some.comp Primrec.snd) (Primrec.const [])) (Primrec.const []))
  have b3 := Primrec.option_casesOn hsdHead b4 mkSeed.to₂
  -- branch 2: one
  have b2 := pr_if (pr_hasOne hD ha (Primrec.const true)) (Primrec.const (some ([(none, [])] : Tm ℕ))) b3
  -- branch 1: zero
  have b1 := pr_if (pr_hasSum hD ha ha ha) (Primrec.const (some ([] : Tm ℕ))) b2
  -- branch 0: existing
  exact (Primrec.option_casesOn (pr_getOpt hacc ha) b1 (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun p => by
    unfold reconOne reconMul reconSum
    cases p.1.2.getD p.2 none with
    | some _ => rfl
    | none =>
      dsimp only
      split_ifs
      · rfl
      · rfl
      · cases ((List.range p.1.1.2.length).filter fun i => decide (p.1.1.2.getD i 0 = p.2)).head? with
        | some _ => rfl
        | none =>
          cases ((List.range p.1.1.1.1).filter fun b =>
              decide ((p.1.2.getD b none).isSome = true ∧ HasEq p.1.1.1 b p.2)).head? with
          | some _ => rfl
          | none => rfl

theorem reconStep_primrec :
    Primrec fun p : (Dat × List ℕ) × List (Option (Tm ℕ)) => reconStep p.1.1 p.1.2 p.2 := by
  classical
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    reconOne_primrec.to₂

theorem recon_primrec : Primrec₂ recon := by
  classical
  have init : Primrec fun D : Dat => List.replicate D.1 (none : Option (Tm ℕ)) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      ((Primrec.const (none : Option (Tm ℕ))).comp Primrec.fst).to₂).of_eq fun D => by
      simp [List.map_const']
  have step : Primrec₂ fun (D : Dat) (p : ℕ × List (Option (Tm ℕ))) =>
      reconStep D (seedList D) p.2 :=
    (reconStep_primrec.comp
      (Primrec.pair (Primrec.pair Primrec.fst (seedList_primrec.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.nat_rec init step).of_eq fun D k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [recon, ← ih]

theorem reconTerms_primrec : Primrec reconTerms := by
  classical
  exact (Primrec.list_map (recon_primrec.comp Primrec.id Primrec.fst)
    (pr_opt_getD (α := Dat × Option (Tm ℕ)) Primrec.snd (Primrec.const [])).to₂).of_eq fun D => rfl

theorem termsBuilt_primrec : PrimrecPred TermsBuilt := by
  classical
  refine pr_all_lt (P := fun (D : Dat) a => ((recon D D.1).getD a none).isSome = true) Primrec.fst ?_
  exact Primrec.eq.comp
    (pr_opt_isSome (pr_getOpt (recon_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const true)

end PrimRecon

/-! ### 4. Mover restriction, `SentN`, `MoversOk`, and `JClosed` -/

open Classical in
/-- Restrict a mover list on points to pairs of visible seeds `(i, j)` where some point
syntactically equal to `s[i]` is sent to some point syntactically equal to `s[j]`. -/
noncomputable def restrictMover (D : Dat) (s : List ℕ) (l : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ) :=
  (List.range s.length).flatMap fun i =>
    ((List.range s.length).filter fun j =>
      decide (∃ a < D.1, ∃ b < D.1,
        (a = s.getD i 0 ∨ HasEq D (s.getD i 0) a) ∧
        (b = s.getD j 0 ∨ HasEq D (s.getD j 0) b) ∧
        (a, b, true) ∈ l)).map fun j => (i, j)

theorem mem_restrictMover {D : Dat} {s : List ℕ} {l : List (ℕ × ℕ × Bool)} {p : ℕ × ℕ} :
    p ∈ restrictMover D s l ↔
      p.1 < s.length ∧ p.2 < s.length ∧
      ∃ a < D.1, ∃ b < D.1,
        (a = s.getD p.1 0 ∨ HasEq D (s.getD p.1 0) a) ∧
        (b = s.getD p.2 0 ∨ HasEq D (s.getD p.2 0) b) ∧
        (a, b, true) ∈ l := by
  classical
  obtain ⟨i, j⟩ := p
  simp only [restrictMover, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hmem⟩, rfl, rfl⟩
    exact ⟨hi', hj', hmem⟩
  · rintro ⟨hi, hj, hmem⟩
    exact ⟨i, hi, j, ⟨hj, hmem⟩, rfl, rfl⟩

open Classical in
/-- The extracted seed-mover `Data` of a `JDat`. -/
noncomputable def seedData (P : JDat) : Data :=
  ((seedList P.1).length, P.2.map (restrictMover P.1 (seedList P.1)))

/-- Executable `Nat`-indexed version of `Sent` over `box m m`. -/
def SentN (m : ℕ) (l : List (ℕ × ℕ)) (K K' : Tm ℕ) (b : Bool) : Prop :=
  ∃ κ ∈ box m m,
    (∀ t ∈ K, ∀ i, t.1 = some i → (i, κ.getD i 0) ∈ l) ∧
    (nrm (K.map (ren fun i => κ.getD i 0)) = nrm K' ↔ b = true)

open Classical in
/-- Every in-range mover constraint in `P` is decided by the restricted seed mover on `reconTerms P.1`. -/
def MoversOk (P : JDat) : Prop :=
  ∀ l ∈ P.2, ∀ q ∈ l, q.1 < P.1.1 → q.2.1 < P.1.1 →
    SentN (seedList P.1).length (restrictMover P.1 (seedList P.1) l)
      (nmA (reconTerms P.1) q.1) (nmA (reconTerms P.1) q.2.1) q.2.2

/-- **The intrinsic closedness test for patterns with order, sums, and movers.** -/
def JClosed (P : JDat) : Prop :=
  SeedsOrdered P.1 ∧ TermsBuilt P.1 ∧ IsCp P.1 (reconTerms P.1) ∧ Closed (seedData P) ∧ MoversOk P

section PrimJClosed

set_option maxHeartbeats 800000 in
theorem restrictMover_primrec :
    Primrec fun p : (Dat × List ℕ) × List (ℕ × ℕ × Bool) => restrictMover p.1.1 p.1.2 p.2 := by
  classical
  let A := ((Dat × List ℕ) × List (ℕ × ℕ × Bool)) × ℕ
  have hD : Primrec fun q : ℕ × A => q.2.1.1.1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hs : Primrec fun q : ℕ × A => q.2.1.1.2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hl : Primrec fun q : ℕ × A => q.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hi : Primrec fun q : ℕ × A => q.2.2 := Primrec.snd.comp Primrec.snd
  have hj : Primrec fun q : ℕ × A => q.1 := Primrec.fst
  have R : PrimrecRel fun (j : ℕ) (p : A) =>
      ∃ a < p.1.1.1.1, ∃ b < p.1.1.1.1,
        (a = p.1.1.2.getD p.2 0 ∨ HasEq p.1.1.1 (p.1.1.2.getD p.2 0) a) ∧
        (b = p.1.1.2.getD j 0 ∨ HasEq p.1.1.1 (p.1.1.2.getD j 0) b) ∧
        (a, b, true) ∈ p.1.2 := by
    refine pr_ex_lt (P := fun (q : ℕ × A) a => ∃ b < q.2.1.1.1.1,
        (a = q.2.1.1.2.getD q.2.2 0 ∨ HasEq q.2.1.1.1 (q.2.1.1.2.getD q.2.2 0) a) ∧
        (b = q.2.1.1.2.getD q.1 0 ∨ HasEq q.2.1.1.1 (q.2.1.1.2.getD q.1 0) b) ∧
        (a, b, true) ∈ q.2.1.2) (Primrec.fst.comp hD) ?_
    refine pr_ex_lt (P := fun (q : (ℕ × A) × ℕ) b =>
        (q.2 = q.1.2.1.1.2.getD q.1.2.2 0 ∨ HasEq q.1.2.1.1.1 (q.1.2.1.1.2.getD q.1.2.2 0) q.2) ∧
        (b = q.1.2.1.1.2.getD q.1.1 0 ∨ HasEq q.1.2.1.1.1 (q.1.2.1.1.2.getD q.1.1 0) b) ∧
        (q.2, b, true) ∈ q.1.2.1.2) (Primrec.fst.comp (hD.comp Primrec.fst)) ?_
    have D' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.1.2.1.1.1 := hD.comp (Primrec.fst.comp Primrec.fst)
    have s' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.1.2.1.1.2 := hs.comp (Primrec.fst.comp Primrec.fst)
    have l' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.1.2.1.2 := hl.comp (Primrec.fst.comp Primrec.fst)
    have i' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.1.2.2 := hi.comp (Primrec.fst.comp Primrec.fst)
    have j' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.1.1 := hj.comp (Primrec.fst.comp Primrec.fst)
    have a' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.1.2 := Primrec.snd.comp Primrec.fst
    have b' : Primrec fun w : ((ℕ × A) × ℕ) × ℕ => w.2 := Primrec.snd
    have si := pr_get s' i'
    have sj := pr_get s' j'
    exact ((pr_eq a' si).or (pr_hasEq D' si a')).and
      (((pr_eq b' sj).or (pr_hasEq D' sj b')).and
        (pr_mem (Primrec.pair a' (Primrec.pair b' (Primrec.const true))) l'))
  have inner : Primrec fun p : A =>
      ((List.range p.1.1.2.length).filter fun j =>
        decide (∃ a < p.1.1.1.1, ∃ b < p.1.1.1.1,
          (a = p.1.1.2.getD p.2 0 ∨ HasEq p.1.1.1 (p.1.1.2.getD p.2 0) a) ∧
          (b = p.1.1.2.getD j 0 ∨ HasEq p.1.1.1 (p.1.1.2.getD j 0) b) ∧
          (a, b, true) ∈ p.1.2)).map fun j => (p.2, j) :=
    Primrec.list_map
      ((R.listFilter.comp (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        Primrec.id).of_eq fun p => by congr)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.list_flatten.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))) inner.to₂)).of_eq fun p => by
    unfold restrictMover
    rw [List.flatMap_def]

theorem seedData_primrec : Primrec seedData := by
  classical
  have hs : Primrec fun P : JDat => seedList P.1 := seedList_primrec.comp Primrec.fst
  exact Primrec.pair (Primrec.list_length.comp hs)
    (Primrec.list_map Primrec.snd
      (restrictMover_primrec.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (hs.comp Primrec.fst)) Primrec.snd)).to₂)

theorem ren_list_primrec : Primrec₂ fun (κ : List ℕ) (K : Tm ℕ) => K.map (ren fun i => κ.getD i 0) := by
  have renOne : Primrec fun q : (List ℕ × Tm ℕ) × Nm ℕ => ren (fun i => q.1.1.getD i 0) q.2 := by
    have hκ : Primrec fun q : (List ℕ × Tm ℕ) × Nm ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
    have ho : Primrec fun q : (List ℕ × Tm ℕ) × Nm ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : (List ℕ × Tm ℕ) × Nm ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
    have hmap : Primrec fun q : (List ℕ × Tm ℕ) × Nm ℕ => q.2.1.map fun i => q.1.1.getD i 0 :=
      (Primrec.option_casesOn ho (Primrec.const none)
        (Primrec.option_some.comp (pr_get (hκ.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun q => by
        cases q.2.1 <;> rfl
    exact Primrec.pair hmap hl
  exact Primrec.list_map Primrec.snd renOne.to₂

private theorem sentN_edges_primrec :
    PrimrecPred fun q : (List (ℕ × ℕ) × Tm ℕ) × List ℕ =>
      ∀ t ∈ q.1.2, ∀ i, t.1 = some i → (i, q.2.getD i 0) ∈ q.1.1 := by
  have hmem : PrimrecPred fun w : (((List (ℕ × ℕ) × Tm ℕ) × List ℕ) × Nm ℕ) × ℕ =>
      (w.2, w.1.1.2.getD w.2 0) ∈ w.1.1.1.1 :=
    pr_mem (Primrec.pair Primrec.snd (pr_get (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  obtain ⟨f, hf, hfeq⟩ := hmem
  have hopt : Primrec fun z : ((List (ℕ × ℕ) × Tm ℕ) × List ℕ) × Nm ℕ =>
      Option.casesOn z.2.1 true (fun i => f (z, i)) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const true) hf.to₂
  have hinner : PrimrecPred fun z : ((List (ℕ × ℕ) × Tm ℕ) × List ℕ) × Nm ℕ =>
      match z.2.1 with | none => True | some i => (i, z.1.2.getD i 0) ∈ z.1.1.1 :=
    (Primrec.eq.comp hopt (Primrec.const true)).of_eq fun z => by
      cases hz : z.2.1 with
      | none => simp
      | some i => exact hfeq (z, i)
  refine (pr_all (P := fun (q : (List (ℕ × ℕ) × Tm ℕ) × List ℕ) (t : Nm ℕ) =>
      match t.1 with | none => True | some i => (i, q.2.getD i 0) ∈ q.1.1)
    (Primrec.snd.comp Primrec.fst) hinner).of_eq fun q => ?_
  constructor
  · intro H t ht i hi; simpa [hi] using H t ht
  · intro H t ht; cases hi : t.1 with
    | none => trivial
    | some i => exact H t ht i hi

private abbrev SentNEnv := (((ℕ × List (ℕ × ℕ)) × Tm ℕ) × Tm ℕ) × Bool

theorem sentN_primrec :
    PrimrecPred fun p : SentNEnv => SentN p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  have hm : Primrec fun p : SentNEnv => p.1.1.1.1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hl : Primrec fun p : SentNEnv => p.1.1.1.2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hK : Primrec fun p : SentNEnv => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hK' : Primrec fun p : SentNEnv => p.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun p : SentNEnv => p.2 := Primrec.snd
  refine pr_ex (P := fun (p : SentNEnv) κ =>
      (∀ t ∈ p.1.1.2, ∀ i, t.1 = some i → (i, κ.getD i 0) ∈ p.1.1.1.2) ∧
      (nrm (p.1.1.2.map (ren fun i => κ.getD i 0)) = nrm p.1.2 ↔ p.2 = true))
    (pr_box.comp hm hm) ?_
  have h1 : PrimrecPred fun q : SentNEnv × List ℕ =>
      ∀ t ∈ q.1.1.1.2, ∀ i, t.1 = some i → (i, q.2.getD i 0) ∈ q.1.1.1.1.2 :=
    sentN_edges_primrec.comp (Primrec.pair (Primrec.pair (hl.comp Primrec.fst) (hK.comp Primrec.fst)) Primrec.snd)
  have h2 : PrimrecPred fun q : SentNEnv × List ℕ =>
      nrm (q.1.1.1.2.map (ren fun i => q.2.getD i 0)) = nrm q.1.1.2 ↔ q.1.2 = true :=
    pr_iff
      (Primrec.eq.comp (nrm_pr.comp (ren_list_primrec.comp Primrec.snd (hK.comp Primrec.fst)))
        (nrm_pr.comp (hK'.comp Primrec.fst)))
      (Primrec.eq.comp (hb.comp Primrec.fst) (Primrec.const true))
  exact h1.and h2

theorem moversOk_primrec : PrimrecPred MoversOk := by
  classical
  refine pr_all (P := fun (P : JDat) (l : List (ℕ × ℕ × Bool)) => ∀ q ∈ l, q.1 < P.1.1 → q.2.1 < P.1.1 →
      SentN (seedList P.1).length (restrictMover P.1 (seedList P.1) l)
        (nmA (reconTerms P.1) q.1) (nmA (reconTerms P.1) q.2.1) q.2.2)
    Primrec.snd ?_
  refine pr_all (P := fun (x : JDat × List (ℕ × ℕ × Bool)) (q : ℕ × ℕ × Bool) => q.1 < x.1.1.1 → q.2.1 < x.1.1.1 →
      SentN (seedList x.1.1).length (restrictMover x.1.1 (seedList x.1.1) x.2)
        (nmA (reconTerms x.1.1) q.1) (nmA (reconTerms x.1.1) q.2.1) q.2.2)
    Primrec.snd ?_
  let Z := (JDat × List (ℕ × ℕ × Bool)) × (ℕ × ℕ × Bool)
  have hD : Primrec fun z : Z => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun z : Z => z.1.2 := Primrec.snd.comp Primrec.fst
  have hq1 : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hq2 : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hqb : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun z : Z => seedList z.1.1.1 := seedList_primrec.comp hD
  have hrt : Primrec fun z : Z => reconTerms z.1.1.1 := reconTerms_primrec.comp hD
  refine pr_imp (pr_lt hq1 (Primrec.fst.comp hD)) (pr_imp (pr_lt hq2 (Primrec.fst.comp hD)) ?_)
  exact sentN_primrec.comp
    (Primrec.pair
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (Primrec.list_length.comp hs)
            (restrictMover_primrec.comp (Primrec.pair (Primrec.pair hD hs) hl)))
          (nmA_primrec.comp hrt hq1))
        (nmA_primrec.comp hrt hq2))
      hqb)

/-- **Main computability theorem**: `JClosed` is a primitive recursive predicate on arbitrary `JDat`. -/
theorem jClosed_primrec : PrimrecPred JClosed := by
  classical
  have h1 : PrimrecPred fun P : JDat => SeedsOrdered P.1 := seedsOrdered_primrec.comp Primrec.fst
  have h2 : PrimrecPred fun P : JDat => TermsBuilt P.1 := termsBuilt_primrec.comp Primrec.fst
  have h3 : PrimrecPred fun P : JDat => IsCp P.1 (reconTerms P.1) :=
    isCp_primrec.comp Primrec.fst (reconTerms_primrec.comp Primrec.fst)
  have h4 : PrimrecPred fun P : JDat => Closed (seedData P) := closed_primrec.comp seedData_primrec
  exact h1.and (h2.and (h3.and (h4.and moversOk_primrec)))

end PrimJClosed

/-! ### 5. Semantics of `JClosed`: copy characterization, least copies, and occurrence -/

section Semantics
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

theorem zero_of_iadd_self {x : (plus r h).Iter J} (hx : iadd r h x x = x) : x = pt r h [] := by
  by_contra ne
  obtain ⟨L, eL⟩ := all_named r h x
  rw [← eL, iadd_pt] at hx
  obtain ⟨s, g, hx⟩ := sample_eq r h _ _ (supp L) hx
  rw [ev_append] at hx
  have z : ev s L = 0 := add_left_cancel (hx.trans (add_zero _).symm)
  rw [← eL] at ne
  refine ne (le_antisymm (not_lt.mp fun c => ?_) (zero_le r h _))
  rw [lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
  exact lt_irrefl _ c

theorem fact_lt_of_hasLt {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a b : ℕ} {s : Bool} (hf : HasLt D a b s) :
    ∃ (ha : a < D.1) (hb : b < D.1), (y ⟨a, ha⟩ < y ⟨b, hb⟩ ↔ s = true) := by
  obtain ⟨f, hmem, hi, h0, h1, h2, hs⟩ := hf
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  refine ⟨h1 ▸ hi.1, h2 ▸ hi.2.1, ?_⟩
  have heq : factx f.1 hi = .base (.lt ⟨a, h1 ▸ hi.1⟩ ⟨b, h2 ▸ hi.2.1⟩) := by
    unfold factx fact
    simp [h0, h1, h2]
  rw [heq, hs] at hc
  exact hc

theorem fact_sum_of_hasSum {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a b c : ℕ} (hf : HasSum D a b c) :
    ∃ (ha : a < D.1) (hb : b < D.1) (hc : c < D.1), iadd r h (y ⟨a, ha⟩) (y ⟨b, hb⟩) = y ⟨c, hc⟩ := by
  obtain ⟨f, hmem, hi, h0, h1, h2, h3, hs⟩ := hf
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  refine ⟨h1 ▸ hi.1, h2 ▸ hi.2.1, h3 ▸ hi.2.2, ?_⟩
  have heq : factx f.1 hi = .base (.sum ⟨a, h1 ▸ hi.1⟩ ⟨b, h2 ▸ hi.2.1⟩ ⟨c, h3 ▸ hi.2.2⟩) := by
    unfold factx fact
    simp [h0, h1, h2, h3]
  rw [heq, hs] at hc
  exact hc.mpr rfl

theorem fact_closed_of_hasClosed {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a : ℕ} {s : Bool} (hf : HasClosed D a s) :
    ∃ (ha : a < D.1), (MainMeasSum.Closed r h (y ⟨a, ha⟩) ↔ s = true) := by
  obtain ⟨f, hmem, hi, h0, h1, hs⟩ := hf
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  refine ⟨h1 ▸ hi.1, ?_⟩
  have heq : factx f.1 hi = .base (.closed ⟨a, h1 ▸ hi.1⟩) := by
    unfold factx fact
    simp [h0, h1]
  rw [heq, hs] at hc
  exact hc

theorem fact_one_of_hasOne {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a : ℕ} {s : Bool} (hf : HasOne D a s) :
    ∃ (ha : a < D.1), (y ⟨a, ha⟩ = pt r h [(none, [])] ↔ s = true) := by
  obtain ⟨f, hmem, hi, h0, h1, hs⟩ := hf
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  refine ⟨h1 ▸ hi.1, ?_⟩
  have heq : factx f.1 hi = .base (.one ⟨a, h1 ▸ hi.1⟩) := by
    unfold factx fact
    simp [h0, h1]
  rw [heq, hs] at hc
  exact hc

theorem fact_ind_of_hasInd {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a : ℕ} {s : Bool} (hf : HasInd D a s) :
    ∃ (ha : a < D.1), (Ind r h (y ⟨a, ha⟩) ↔ s = true) := by
  obtain ⟨f, hmem, hi, h0, h1, hs⟩ := hf
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  refine ⟨h1 ▸ hi.1, ?_⟩
  have heq : factx f.1 hi = .ind ⟨a, h1 ▸ hi.1⟩ := by
    unfold factx
    simp [h0, h1]
  rw [heq, hs] at hc
  exact hc

theorem fact_mul_of_mem {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {f : Cd × Bool} (hmem : f ∈ D.2) (hi : In D.1 f.1) (ht : f.2 = true) (h5 : 5 ≤ f.1.1) :
    imul r h (f.1.1 - 5) (y ⟨f.1.2.1, hi.1⟩) = y ⟨f.1.2.2.1, hi.2.1⟩ := by
  have hc := H (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hmem, hi, rfl⟩)
  have heq : factx f.1 hi = .mul (f.1.1 - 5) ⟨f.1.2.1, hi.1⟩ ⟨f.1.2.2.1, hi.2.1⟩ := by
    unfold factx
    have hlt : ¬ f.1.1 < 4 := by omega
    have hne : f.1.1 ≠ 4 := by omega
    simp [hlt, hne]
  rw [heq, ht] at hc
  exact hc.mpr rfl

theorem fact_eq_of_hasEq {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a b : ℕ} (hf : HasEq D a b) :
    ∃ (ha : a < D.1) (hb : b < D.1), y ⟨a, ha⟩ = y ⟨b, hb⟩ := by
  obtain ⟨ha, hb, h1⟩ := fact_lt_of_hasLt r h H hf.1
  obtain ⟨_, _, h2⟩ := fact_lt_of_hasLt r h H hf.2
  refine ⟨ha, hb, le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)⟩
  · exact Bool.false_ne_true (h2.mp c)
  · exact Bool.false_ne_true (h1.mp c)

theorem isVisSeed_seed {D : Dat} {y : Fin D.1 → (plus r h).Iter J} (H : Cop r h (patx D) y)
    {a : ℕ} (hv : IsVisSeed D a) : ∃ j : J, y ⟨a, hv.1⟩ = (plus r h).seed j := by
  obtain ⟨_, hc⟩ := fact_closed_of_hasClosed r h H hv.2.1
  obtain ⟨_, h1⟩ := fact_one_of_hasOne r h H hv.2.2.1
  obtain ⟨_, hi⟩ := fact_ind_of_hasInd r h H hv.2.2.2
  rcases (closed_iff r h _).mp (hc.mpr rfl) with e0 | e1 | ⟨j, ej⟩
  · exact absurd e0 (ind_ne r h (hi.mpr rfl))
  · exact absurd (h1.mp e1) Bool.false_ne_true
  · exact ⟨j, ej⟩

theorem pt_mulN_ren {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ) (j : ℕ) (L : Tm (Fin m)) :
    imul r h j (pt r h (L.map (ren ρ))) = pt r h ((mulN j L).map (ren ρ)) := by
  have al := alk_names r h hρ ![L, mulN j L] (.mul j 0 1) trivial
  exact al.mp (imul_name r h j L)

theorem pt_nrm_append_ren {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ) (L₁ L₂ : Tm (Fin m)) :
    iadd r h (pt r h (L₁.map (ren ρ))) (pt r h (L₂.map (ren ρ))) =
      pt r h ((nrm (L₁ ++ L₂)).map (ren ρ)) := by
  have al := alk_names r h hρ ![L₁, L₂, nrm (L₁ ++ L₂)] (.base (.sum 0 1 2)) trivial
  refine al.mp ?_
  change iadd r h (pt r h L₁) (pt r h L₂) = pt r h (nrm (L₁ ++ L₂))
  rw [iadd_pt, pt_eq_iff, nrm_idem]

theorem pt_liftTm_mulN {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ) (j : ℕ)
    {L : Tm ℕ} (hL : SeedsLt m L) :
    pt r h ((liftTm m (mulN j L)).map (ren ρ)) = imul r h j (pt r h ((liftTm m L).map (ren ρ))) := by
  have hval : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  have h1 : pt r h ((liftTm m (mulN j L)).map (ren Fin.val)) =
      pt r h ((mulN j (liftTm m L)).map (ren Fin.val)) := by
    calc pt r h ((liftTm m (mulN j L)).map (ren Fin.val))
        = pt r h (mulN j L) := by rw [liftTm_map_val (seedsLt_mulN j hL)]
      _ = imul r h j (pt r h L) := (imul_name r h j L).symm
      _ = imul r h j (pt r h ((liftTm m L).map (ren Fin.val))) := by rw [liftTm_map_val hL]
      _ = pt r h ((mulN j (liftTm m L)).map (ren Fin.val)) := pt_mulN_ren r h hval j (liftTm m L)
  rw [ren_eq r h hval] at h1
  rw [pt_mulN_ren r h hρ, ren_eq r h hρ]
  exact h1

theorem pt_liftTm_nrm_append {m : ℕ} {ρ : Fin m → J} (hρ : StrictMono ρ)
    {L₁ L₂ : Tm ℕ} (h₁ : SeedsLt m L₁) (h₂ : SeedsLt m L₂) :
    pt r h ((liftTm m (nrm (L₁ ++ L₂))).map (ren ρ)) =
      iadd r h (pt r h ((liftTm m L₁).map (ren ρ))) (pt r h ((liftTm m L₂).map (ren ρ))) := by
  have hval : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  have h1 : pt r h ((liftTm m (nrm (L₁ ++ L₂))).map (ren Fin.val)) =
      pt r h ((nrm (liftTm m L₁ ++ liftTm m L₂)).map (ren Fin.val)) := by
    rw [liftTm_map_val (seedsLt_nrm (seedsLt_append h₁ h₂)),
      ← pt_nrm_append_ren r h hval (liftTm m L₁) (liftTm m L₂), liftTm_map_val h₁, liftTm_map_val h₂,
      iadd_pt, pt_eq_iff, nrm_idem]
  rw [ren_eq r h hval] at h1
  rw [pt_nrm_append_ren r h hρ (liftTm m L₁) (liftTm m L₂), ren_eq r h hρ]
  exact h1

/-- Point evaluation of `reconTerms P.1` at seed placement `ρ`. -/
noncomputable def jPtr (P : JDat) (ρ : Fin (seedData P).1 → J) (a : Fin P.1.1) : (plus r h).Iter J :=
  pt r h ((liftTm (seedData P).1 (nmA (reconTerms P.1) a.val)).map (ren ρ))

theorem recon_sound {D : Dat} (_ : SeedsOrdered D) {y : Fin D.1 → (plus r h).Iter J}
    (H : Cop r h (patx D) y)
    {ρ : Fin (seedList D).length → J} (hρ : StrictMono ρ)
    (hsd : ∀ i : Fin (seedList D).length,
      ∃ ha : (seedList D).getD i.val 0 < D.1, y ⟨(seedList D).getD i.val 0, ha⟩ = (plus r h).seed (ρ i)) :
    ∀ k a (ha : a < D.1) K, (recon D k).getD a none = some K →
      y ⟨a, ha⟩ = pt r h ((liftTm (seedList D).length K).map (ren ρ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro a ha K hK
    have hl : a < (recon D 0).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp [recon] at hK
  | succ k ih =>
    intro a ha K hK
    have hl : a < (recon D (k + 1)).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp only [recon, reconStep, List.getElem_map, List.getElem_range] at hK
    unfold reconOne at hK
    cases hacc : (recon D k).getD a none with
    | some K0 =>
      rw [hacc] at hK
      cases hK
      exact ih a ha K hacc
    | none =>
      rw [hacc] at hK
      split_ifs at hK with h0 h1
      · cases hK
        obtain ⟨_, _, _, hadd⟩ := fact_sum_of_hasSum r h H h0
        exact zero_of_iadd_self r h hadd
      · cases hK
        obtain ⟨_, hone⟩ := fact_one_of_hasOne r h H h1
        simpa [liftTm, ren] using hone.mpr rfl
      · cases hs : ((List.range (seedList D).length).filter fun i => decide ((seedList D).getD i 0 = a)).head? with
        | some i =>
          rw [hs] at hK
          cases hK
          have hi := List.mem_filter.mp (List.mem_of_mem_head? hs)
          have hilt : i < (seedList D).length := List.mem_range.mp hi.1
          have heq : (seedList D).getD i 0 = a := of_decide_eq_true hi.2
          obtain ⟨ha', hys⟩ := hsd ⟨i, hilt⟩
          have : y ⟨a, ha⟩ = (plus r h).seed (ρ ⟨i, hilt⟩) := by
            convert hys using 2
            exact Fin.ext heq.symm
          rw [this, ← pt_seed]
          simp [liftTm, ren, hilt]
        | none =>
          rw [hs] at hK
          cases heq : ((List.range D.1).filter fun b =>
              decide (((recon D k).getD b none).isSome = true ∧ HasEq D b a)).head? with
          | some b =>
            rw [heq] at hK
            have hb := List.mem_filter.mp (List.mem_of_mem_head? heq)
            have hblt : b < D.1 := List.mem_range.mp hb.1
            have hbeq := (of_decide_eq_true hb.2).2
            obtain ⟨_, _, hyba⟩ := fact_eq_of_hasEq r h H hbeq
            rw [← hyba]
            exact ih b hblt K hK
          | none =>
            rw [heq] at hK
            cases hmul : (D.2.filter fun f =>
                decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
                  ((recon D k).getD f.1.2.1 none).isSome = true)).head? with
            | some f =>
              rw [hmul] at hK
              cases hK
              have hfmem := List.mem_filter.mp (List.mem_of_mem_head? hmul)
              have hf := of_decide_eq_true hfmem.2
              cases hb : (recon D k).getD f.1.2.1 none with
              | none =>
                have := hf.2.2.2.2
                rw [hb] at this; simp at this
              | some Kb =>
                have hmul_eq := fact_mul_of_mem r h H hfmem.1 hf.1 hf.2.1 hf.2.2.1
                have hyb := ih f.1.2.1 hf.1.1 Kb hb
                have hKb_lt := recon_seedsLt D k f.1.2.1 hf.1.1 Kb hb
                have hfa : y ⟨a, ha⟩ = imul r h (f.1.1 - 5) (y ⟨f.1.2.1, hf.1.1⟩) := by
                  convert hmul_eq.symm using 2
                  exact Fin.ext hf.2.2.2.1.symm
                rw [hfa, hyb]
                simpa [hb] using (pt_liftTm_mulN r h hρ (f.1.1 - 5) hKb_lt).symm
            | none =>
              rw [hmul] at hK
              cases hsum : (D.2.filter fun f =>
                  decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
                    ((recon D k).getD f.1.2.1 none).isSome = true ∧
                    ((recon D k).getD f.1.2.2.1 none).isSome = true)).head? with
              | some f =>
                rw [hsum] at hK
                cases hK
                have hfmem := List.mem_filter.mp (List.mem_of_mem_head? hsum)
                have hf := of_decide_eq_true hfmem.2
                cases hb : (recon D k).getD f.1.2.1 none with
                | none =>
                  have := hf.2.2.2.2.1
                  rw [hb] at this; simp at this
                | some Kb =>
                  cases hc : (recon D k).getD f.1.2.2.1 none with
                  | none =>
                    have := hf.2.2.2.2.2
                    rw [hc] at this; simp at this
                  | some Kc =>
                    have hsum_eq : HasSum D f.1.2.1 f.1.2.2.1 a :=
                      ⟨f, hfmem.1, hf.1, hf.2.2.1, rfl, rfl, hf.2.2.2.1, hf.2.1⟩
                    obtain ⟨_, _, _, hadd⟩ := fact_sum_of_hasSum r h H hsum_eq
                    have hyb := ih f.1.2.1 hf.1.1 Kb hb
                    have hyc := ih f.1.2.2.1 hf.1.2.1 Kc hc
                    have hKb_lt := recon_seedsLt D k f.1.2.1 hf.1.1 Kb hb
                    have hKc_lt := recon_seedsLt D k f.1.2.2.1 hf.1.2.1 Kc hc
                    rw [← hadd, hyb, hyc]
                    simpa [hb, hc] using (pt_liftTm_nrm_append r h hρ hKb_lt hKc_lt).symm
              | none =>
                rw [hsum] at hK
                cases hK

/-- **Copy characterization for `JClosed` patterns**: the copies of `toJPat P` are precisely the
renamings of `reconTerms P.1` by strict-monotone `Ext`-preserving placements of `seedData P`. -/
theorem jClosed_copy {P : JDat} (hP : JClosed P) (y : Fin P.1.1 → (plus r h).Iter J) :
    JCop r h (toJPat P) y ↔
      ∃ ρ : Fin (seedData P).1 → J, StrictMono ρ ∧ Ext (rel (seedData P)) ρ ∧ y = jPtr r h P ρ := by
  classical
  obtain ⟨hord, hbuilt, hcp, -, hmov⟩ := hP
  have hlen : (seedData P).1 = (seedList P.1).length := rfl
  constructor
  · rintro ⟨H, M⟩
    -- Extract the seed value for each canonical seed index i
    have hsd_ex : ∀ i : Fin (seedData P).1,
        ∃ (ha : (seedList P.1).getD i.val 0 < P.1.1) (j : J),
          y ⟨(seedList P.1).getD i.val 0, ha⟩ = (plus r h).seed j := by
      intro i
      have hi : i.val < (canonSeeds P.1).length := by simpa [seedData, seedList_length] using i.2
      have hmem : seedAt P.1 i.val ∈ canonSeeds P.1 := (hord.1 i.val hi).1
      have hvis : IsVisSeed P.1 (seedAt P.1 i.val) := (mem_canonSeeds.mp hmem).1
      obtain ⟨j, hj⟩ := isVisSeed_seed r h H hvis
      rw [seedList_getD P.1 hi]
      exact ⟨hvis.1, j, hj⟩
    choose ha_sd ρ hρ_eq using hsd_ex
    -- Show ρ is StrictMono using hord.2
    have hρ_step : ∀ (i j : Fin (seedData P).1), j.val = i.val + 1 → ρ i < ρ j := by
      intro i j hij
      have hi : i.val < (canonSeeds P.1).length - 1 := by
        have : j.val < (seedData P).1 := j.2
        have hL : (seedData P).1 = (canonSeeds P.1).length := seedList_length P.1
        omega
      have hlt := hord.2 i.val hi
      obtain ⟨h1, h2, hlt_y⟩ := fact_lt_of_hasLt r h H hlt
      have e1 : (seedList P.1).getD i.val 0 = seedAt P.1 i.val := seedList_getD P.1 (by omega)
      have e2 : (seedList P.1).getD j.val 0 = seedAt P.1 (i.val + 1) := by
        rw [hij]; exact seedList_getD P.1 (by omega)
      have hy1 : y ⟨seedAt P.1 i.val, h1⟩ = (plus r h).seed (ρ i) := by
        convert hρ_eq i using 2
        exact Fin.ext e1.symm
      have hy2 : y ⟨seedAt P.1 (i.val + 1), h2⟩ = (plus r h).seed (ρ j) := by
        convert hρ_eq j using 2
        exact Fin.ext e2.symm
      have hys : (plus r h).seed (ρ i) < (plus r h).seed (ρ j) := by
        rw [← hy1, ← hy2]; exact hlt_y.mpr rfl
      exact (plus r h).seed_strict.lt_iff_lt.mp hys
    have hρ : StrictMono ρ := by
      have hstep_d : ∀ d (i j : Fin (seedData P).1), j.val = i.val + d + 1 → ρ i < ρ j := by
        intro d
        induction d with
        | zero => intro i j hij; exact hρ_step i j hij
        | succ d ih =>
          intro i j hij
          let k : Fin (seedData P).1 := ⟨i.val + d + 1, by omega⟩
          exact lt_trans (ih i k rfl) (hρ_step k j (by omega))
      intro i j hij
      exact hstep_d (j.val - i.val - 1) i j (by omega)
    -- Show y = jPtr r h P ρ via recon_sound
    have ey : y = jPtr r h P ρ := by
      funext a
      have hsome := hbuilt a.val a.2
      cases hK : (recon P.1 P.1.1).getD a.val none with
      | none => rw [hK] at hsome; exact absurd hsome (by decide)
      | some K =>
        have hys := recon_sound r h hord H hρ (fun i => ⟨ha_sd i, hρ_eq i⟩) P.1.1 a.val a.2 K hK
        rw [hys, jPtr, nmA_reconTerms a.2 hK]
        rfl
    -- Show Ext (rel (seedData P)) ρ
    have hExt : Ext (rel (seedData P)) ρ := by
      rintro ⟨l', hl'⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨σ, hσ, K⟩ := M _ (List.mem_map_of_mem hl)
      refine ⟨σ, hσ, fun i j hij => ?_⟩
      obtain ⟨_, _, a, ha, b, hb, hea, heb, hmem⟩ := mem_restrictMover.mp hij
      have hya : y ⟨a, ha⟩ = (plus r h).seed (ρ i) := by
        rcases hea with rfl | heq
        · exact hρ_eq i
        · obtain ⟨_, _, hy⟩ := fact_eq_of_hasEq r h H heq
          exact hy.symm.trans (hρ_eq i)
      have hyb : y ⟨b, hb⟩ = (plus r h).seed (ρ j) := by
        rcases heb with rfl | heq
        · exact hρ_eq j
        · obtain ⟨_, _, hy⟩ := fact_eq_of_hasEq r h H heq
          exact hy.symm.trans (hρ_eq j)
      have hq := K (⟨a, ha⟩, ⟨b, hb⟩, true) (mem_toJPat_mov.mpr hmem)
      have heq := hq.mpr rfl
      dsimp only at heq
      rw [hya, hyb, (plus r h).ext_seed] at heq
      exact (plus r h).seed_strict.injective heq
    exact ⟨ρ, hρ, hExt, ey⟩
  · rintro ⟨ρ, hρ, hExt, rfl⟩
    have hval : StrictMono (Fin.val : Fin (seedData P).1 → ℕ) := fun _ _ l => l
    constructor
    · -- Facts hold via IsCp P.1 (reconTerms P.1) + alk_names
      have hcop_nat : Cop r h (patx P.1) (pts r h P.1.1 (reconTerms P.1)) :=
        (isCp_iff r h P.1 (reconTerms P.1)).mp hcp
      have hpts_eq : pts r h P.1.1 (reconTerms P.1) =
          fun a => pt r h ((liftTm (seedData P).1 (nmA (reconTerms P.1) a.val)).map (ren Fin.val)) := by
        funext a
        simp only [pts]
        change pt r h _ = pt r h ((liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val)).map (ren Fin.val))
        rw [liftTm_map_val (reconTerms_seedsLt P.1 a.val)]
      have al1 := alk_names r h hval (fun a : Fin P.1.1 => liftTm (seedData P).1 (nmA (reconTerms P.1) a.val))
      have al2 := alk_names r h hρ (fun a : Fin P.1.1 => liftTm (seedData P).1 (nmA (reconTerms P.1) a.val))
      rw [hpts_eq] at hcop_nat
      exact (al1.symm.trans al2).copy (in_all P.1) hcop_nat
    · -- Movers hold via MoversOk P + Ext (rel (seedData P)) ρ
      intro l' hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨σ, hσ, K⟩ := hExt ⟨restrictMover P.1 (seedList P.1) l, List.mem_map_of_mem hl⟩
      refine ⟨σ, hσ, fun q hq => ?_⟩
      have hmem : (q.1.val, q.2.1.val, q.2.2) ∈ l := mem_toJPat_mov.mp hq
      obtain ⟨κ, hκ_box, hκ_edges, hκ_eq⟩ := hmov l hl _ hmem q.1.2 q.2.1.2
      obtain ⟨hκ_len, hκ_lt⟩ := mem_box.mp hκ_box
      let κ' : Fin (seedData P).1 → Fin (seedData P).1 := fun i =>
        ⟨κ.getD i.val 0, by
          have hi : i.val < κ.length := by rw [hκ_len]; exact i.2
          rw [List.getD_eq_getElem _ _ hi]
          exact hκ_lt _ (List.getElem_mem hi)⟩
      have hK1_lt := reconTerms_seedsLt P.1 q.1.val
      have hK2_lt := reconTerms_seedsLt P.1 q.2.1.val
      have he_map : ((liftTm (seedData P).1 (nmA (reconTerms P.1) q.1.val)).map (ren ρ)).map (ren σ) =
          ((liftTm (seedData P).1 (nmA (reconTerms P.1) q.1.val)).map (ren κ')).map (ren ρ) := by
        rw [ren_comp, ren_comp]
        refine ren_congr fun t ht i hi => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        cases hu1 : u.1 with
        | none => simp [hu1] at hi
        | some idx =>
          have hidx : idx < (seedData P).1 := hK1_lt u hu idx hu1
          simp only [hu1, Option.bind_some, hidx, ↓reduceDIte, Option.some.injEq] at hi
          subst hi
          exact K ⟨idx, hidx⟩ (κ' ⟨idx, hidx⟩) (hκ_edges u hu idx hu1)
      have hκ_val : ((liftTm (seedData P).1 (nmA (reconTerms P.1) q.1.val)).map (ren κ')).map (ren Fin.val) =
          (nmA (reconTerms P.1) q.1.val).map (ren fun i => κ.getD i 0) := by
        rw [ren_comp]
        unfold liftTm
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        obtain ⟨_ | idx, exps⟩ := u
        · rfl
        · have hidx : idx < (seedData P).1 := hK1_lt _ hu idx rfl
          simp [ren, κ', hidx]
      dsimp only [jPtr]
      rw [ext_name, he_map, ren_eq r h hρ, ← ren_eq r h hval, hκ_val]
      change pt r h _ = pt r h ((liftTm (seedList P.1).length (nmA (reconTerms P.1) q.2.1.val)).map (ren Fin.val)) ↔ _
      rw [liftTm_map_val hK2_lt, pt_eq_iff]
      exact hκ_eq

/-- **Unique least copy for every `JClosed` pattern**: along every nonempty ordinal `α` carrying a
copy, `toJPat P` has a pointwise-least copy whose seeds sit at `pl (gapsOf (seedData P)) i`, so the
names of the least copy do not depend on `α`. -/
theorem jClosed_least {α : Ordinal.{w}} [Nonempty (Iio α)] {P : JDat} (hP : JClosed P)
    {y : Fin P.1.1 → (plus r h).Iter (Iio α)} (hy : JCop r h (toJPat P) y) :
    ∃ b : ∀ i : Fin (seedData P).1, pl (gapsOf (seedData P)) i.val < α,
      JCop r h (toJPat P) (jPtr r h P fun i => (⟨pl (gapsOf (seedData P)) i.val, b i⟩ : Iio α)) ∧
      ∀ z, JCop r h (toJPat P) z →
        ∀ a, jPtr r h P (fun i => (⟨pl (gapsOf (seedData P)) i.val, b i⟩ : Iio α)) a ≤ z a := by
  obtain ⟨ρ, h1, h2, -⟩ := (jClosed_copy r h hP y).mp hy
  have hg : Gaps (seedData P) (gapsOf (seedData P)) := gapsOf_spec hP.2.2.2.1
  obtain ⟨b, h3, h4, -⟩ := closed_least hg h1 h2
  refine ⟨b, (jClosed_copy r h hP _).mpr ⟨_, h3, h4, rfl⟩, fun z hz a => ?_⟩
  obtain ⟨τ, k1, k2, rfl⟩ := (jClosed_copy r h hP z).mp hz
  obtain ⟨_, _, _, le⟩ := closed_least hg k1 k2
  exact ren_mono r h le _

/-- **Occurrence along `α`**: a `JClosed` pattern occurs along `α` iff its extracted `seedData P` does. -/
theorem jClosed_along {α : Ordinal.{w}} [Nonempty (Iio α)] {P : JDat} (hP : JClosed P) :
    (∃ y : Fin P.1.1 → (plus r h).Iter (Iio α), JCop r h (toJPat P) y) ↔
      MainMeasMov.Along α (rel (seedData P)) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ρ, h1, h2, -⟩ := (jClosed_copy r h hP y).mp hy
    exact ⟨ρ, h1, h2⟩
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨_, (jClosed_copy r h hP _).mpr ⟨ρ, h1, h2, rfl⟩⟩

/-- **High ordinals**: every `JClosed` pattern occurs along every `α ≥ ω^ω`. -/
theorem jClosed_high {α : Ordinal.{w}} [Nonempty (Iio α)] (hα : ω ^ (ω : Ordinal.{w}) ≤ α)
    {P : JDat} (hP : JClosed P) :
    ∃ y : Fin P.1.1 → (plus r h).Iter (Iio α), JCop r h (toJPat P) y :=
  (jClosed_along r h hP).mpr (closed_high hα hP.2.2.2.1)

/-- **Occurrence along `α < ω^ω`**: for `α = sm Nat.cast A` (nonempty), occurrence of `JClosed P`
is equivalent to `OccA A (seedData P)` (which is `PrimrecPred`). -/
theorem jClosed_occA {A : List ℕ} [Nonempty (Iio (sm.{w} Nat.cast A))] {P : JDat} (hP : JClosed P) :
    (∃ y : Fin P.1.1 → (plus r h).Iter (Iio (sm.{w} Nat.cast A)), JCop r h (toJPat P) y) ↔
      OccA A (seedData P) :=
  (jClosed_along r h hP).trans (occA_iff hP.2.2.2.1).symm

theorem occA_seedData_primrec (A : List ℕ) : PrimrecPred fun P : JDat => OccA A (seedData P) :=
  (occA_primrec A).comp seedData_primrec

end Semantics

/-! ### 6. Completeness: every `gen r h D v N` is `JClosed`, and every copy lies in a `JClosed` pattern -/

theorem recon_nrm (D : Dat) (k : ℕ) :
    ∀ a < D.1, ∀ K, (recon D k).getD a none = some K → nrm K = K := by
  classical
  induction k with
  | zero =>
    intro a ha K hK
    have hl : a < (recon D 0).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp [recon] at hK
  | succ k ih =>
    intro a ha K hK
    have hl : a < (recon D (k + 1)).length := by rw [recon_length]; exact ha
    rw [List.getD_eq_getElem _ _ hl] at hK
    simp only [recon, reconStep, List.getElem_map, List.getElem_range] at hK
    unfold reconOne at hK
    cases hacc : (recon D k).getD a none with
    | some K0 =>
      rw [hacc] at hK; cases hK; exact ih a ha K hacc
    | none =>
      rw [hacc] at hK
      split_ifs at hK with h0 h1
      · cases hK; rfl
      · cases hK; rfl
      · cases hs : ((List.range (seedList D).length).filter fun i => decide ((seedList D).getD i 0 = a)).head? with
        | some i => rw [hs] at hK; cases hK; rfl
        | none =>
          rw [hs] at hK
          cases heq : ((List.range D.1).filter fun b =>
              decide (((recon D k).getD b none).isSome = true ∧ HasEq D b a)).head? with
          | some b =>
            rw [heq] at hK
            have hb := List.mem_filter.mp (List.mem_of_mem_head? heq)
            exact ih b (List.mem_range.mp hb.1) K hK
          | none =>
            rw [heq] at hK
            cases hmul : (D.2.filter fun f =>
                decide (In D.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = a ∧
                  ((recon D k).getD f.1.2.1 none).isSome = true)).head? with
            | some f =>
              rw [hmul] at hK; cases hK; exact nrm_mulN _ _
            | none =>
              rw [hmul] at hK
              cases hsum : (D.2.filter fun f =>
                  decide (In D.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = a ∧
                    ((recon D k).getD f.1.2.1 none).isSome = true ∧
                    ((recon D k).getD f.1.2.2.1 none).isSome = true)).head? with
              | some f =>
                rw [hsum] at hK; cases hK; exact nrm_idem _
              | none => rw [hsum] at hK; cases hK

/-- Fixed-point property of `recon`: `D.1` rounds suffice to reach a fixed point. -/
theorem recon_fixpoint (D : Dat) : recon D (D.1 + 1) = recon D D.1 := by
  classical
  let cnt (k : ℕ) : ℕ := ((List.range D.1).filter fun a => ((recon D k).getD a none).isSome).length
  have hsub : ∀ k, ∀ a, a ∈ (List.range D.1).filter (fun a => ((recon D k).getD a none).isSome) →
      a ∈ (List.range D.1).filter (fun a => ((recon D (k + 1)).getD a none).isSome) := by
    intro k a ha
    rw [List.mem_filter, List.mem_range] at ha ⊢
    refine ⟨ha.1, ?_⟩
    cases hK : (recon D k).getD a none with
    | none =>
      have := ha.2
      rw [hK] at this; simp at this
    | some K =>
      rw [recon_mono ha.1 hK]; rfl
  have hle_cnt : ∀ k, cnt k ≤ cnt (k + 1) := by
    intro k
    have hnd1 : ((List.range D.1).filter fun a => ((recon D k).getD a none).isSome).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range D.1).filter fun a => ((recon D (k + 1)).getD a none).isSome).Nodup :=
      List.nodup_range.filter _
    have hsubF : ((List.range D.1).filter fun a => ((recon D k).getD a none).isSome).toFinset ⊆
        ((List.range D.1).filter fun a => ((recon D (k + 1)).getD a none).isSome).toFinset :=
      fun x hx => List.mem_toFinset.mpr (hsub k x (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card hsubF
    rwa [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hcard
  have hbound : ∀ k, cnt k ≤ D.1 := by
    intro k
    exact (List.length_filter_le _ _).trans (by simp)
  have hstep_eq : ∀ k, cnt k = cnt (k + 1) → recon D (k + 1) = recon D k := by
    intro k heq
    refine List.ext_getElem (by rw [recon_length, recon_length]) fun a h1 h2 => ?_
    have ha : a < D.1 := by rwa [recon_length] at h2
    have hnd1 : ((List.range D.1).filter fun x => ((recon D k).getD x none).isSome).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range D.1).filter fun x => ((recon D (k + 1)).getD x none).isSome).Nodup :=
      List.nodup_range.filter _
    cases hK : (recon D k).getD a none with
    | some K =>
      have hm := recon_mono ha hK
      rw [List.getD_eq_getElem _ _ h1] at hm
      rw [List.getD_eq_getElem _ _ h2] at hK
      rw [hm, hK]
    | none =>
      have hnone : (recon D (k + 1)).getD a none = none := by
        by_contra hne
        have hmem2 : a ∈ (List.range D.1).filter (fun x => ((recon D (k + 1)).getD x none).isSome) := by
          rw [List.mem_filter, List.mem_range]
          refine ⟨ha, ?_⟩
          cases h2' : (recon D (k + 1)).getD a none with
          | none => exact absurd h2' hne
          | some _ => rfl
        have hnot1 : a ∉ (List.range D.1).filter (fun x => ((recon D k).getD x none).isSome) := by
          rw [List.mem_filter]
          intro ⟨_, h'⟩
          rw [hK] at h'
          exact Bool.false_ne_true h'
        have hlt : cnt k < cnt (k + 1) := by
          have hfin : (((List.range D.1).filter fun x => ((recon D k).getD x none).isSome).toFinset) ⊂
              (((List.range D.1).filter fun x => ((recon D (k + 1)).getD x none).isSome).toFinset) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun hEq => ?_⟩
            · exact List.mem_toFinset.mpr (hsub k x (List.mem_toFinset.mp hx))
            · have := List.mem_toFinset.mpr hmem2
              rw [← hEq, List.mem_toFinset] at this
              exact hnot1 this
          have hcard := Finset.card_lt_card hfin
          rwa [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hcard
        omega
      rw [List.getD_eq_getElem _ _ h1] at hnone
      rw [List.getD_eq_getElem _ _ h2] at hK
      rw [hnone, hK]
  have hfix : ∀ k, recon D (k + 1) = recon D k → ∀ m, recon D (k + m) = recon D k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      change reconStep D (seedList D) (recon D (k + m)) = recon D k
      rw [ih]
      exact hk
  -- If no k ≤ D.1 has cnt k = cnt (k + 1), then cnt (D.1 + 1) ≥ D.1 + 1, contradicting hbound
  by_contra hne
  have hstrict : ∀ k ≤ D.1, cnt k < cnt (k + 1) := by
    intro k hk
    have hne_k : cnt k ≠ cnt (k + 1) := by
      intro heq
      have hk_fix := hstep_eq k heq
      have e1 := hfix k hk_fix (D.1 - k)
      have e2 := hfix k hk_fix (D.1 + 1 - k)
      rw [Nat.add_sub_cancel' hk] at e1
      rw [Nat.add_sub_cancel' (by omega : k ≤ D.1 + 1)] at e2
      exact hne (e2.trans e1.symm)
    exact lt_of_le_of_ne (hle_cnt k) hne_k
  have hgrow : ∀ k ≤ D.1 + 1, k ≤ cnt k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have := hgrow (D.1 + 1) le_rfl
  have := hbound (D.1 + 1)
  omega

theorem recon_step_isSome {D : Dat} {a : ℕ} (ha : a < D.1)
    (h : (reconOne D (seedList D) (recon D D.1) a).isSome = true) :
    ((recon D D.1).getD a none).isSome = true := by
  have hfix := recon_fixpoint D
  have hl : a < (recon D (D.1 + 1)).length := by rw [recon_length]; exact ha
  have h1 : (recon D (D.1 + 1)).getD a none = reconOne D (seedList D) (recon D D.1) a := by
    rw [List.getD_eq_getElem _ _ hl]
    simp [recon, reconStep]
  rw [← hfix, h1]
  exact h

theorem gaps_congr {D D' : Data} (h1 : D.1 = D'.1)
    (h2 : List.Forall₂ (fun l l' => ∀ i < D.1, ∀ j < D.1, (i, j) ∈ l ↔ (i, j) ∈ l') D.2 D'.2)
    {e : List ℕ} : Gaps D e ↔ Gaps D' e := by
  have hfor : ∀ {l l' : List (ℕ × ℕ)}, (∀ i < D.1, ∀ j < D.1, (i, j) ∈ l ↔ (i, j) ∈ l') →
      (∀ i < D.1 - 1, ((i + 1, i + 1) ∈ l ∧ ∃ t < i, e.getD i 0 = e.getD t 0 + 1 ∧ ∃ b < i, b ≤ t ∧ (b, i) ∈ l) ↔
        ((i + 1, i + 1) ∈ l' ∧ ∃ t < i, e.getD i 0 = e.getD t 0 + 1 ∧ ∃ b < i, b ≤ t ∧ (b, i) ∈ l')) := by
    intro l l' heq i hi
    refine and_congr (heq (i + 1) (by omega) (i + 1) (by omega)) ?_
    refine exists_congr fun t => and_congr_right fun ht => and_congr_right fun _ => ?_
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ?_
    exact heq b (by omega) i (by omega)
  have hpair : ∀ {l l' : List (ℕ × ℕ)}, (∀ i < D.1, ∀ j < D.1, (i, j) ∈ l ↔ (i, j) ∈ l') →
      ((∀ p ∈ l, ∀ q ∈ l, p.1 < D.1 → p.2 < D.1 → q.1 < D.1 → q.2 < D.1 →
          p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (e.take p.2 ++ seg e p.1 q.1) (e.take q.2) = true)) ↔
       (∀ p ∈ l', ∀ q ∈ l', p.1 < D'.1 → p.2 < D'.1 → q.1 < D'.1 → q.2 < D'.1 →
          p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (e.take p.2 ++ seg e p.1 q.1) (e.take q.2) = true))) := by
    intro l l' heq
    rw [← h1]
    constructor
    · intro H p hp q hq p1 p2 q1 q2
      exact H p ((heq p.1 p1 p.2 p2).mpr hp) q ((heq q.1 q1 q.2 q2).mpr hq) p1 p2 q1 q2
    · intro H p hp q hq p1 p2 q1 q2
      exact H p ((heq p.1 p1 p.2 p2).mp hp) q ((heq q.1 q1 q.2 q2).mp hq) p1 p2 q1 q2
  have hmem_f2 : ∀ {R : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop} {xs ys}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, R x y) := by
    intro R xs ys h
    induction h with
    | nil => exact ⟨fun _ hx => absurd hx List.not_mem_nil, fun _ hy => absurd hy List.not_mem_nil⟩
    | cons hxy _ ih =>
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, hxy⟩
        · obtain ⟨y, hy, hr⟩ := ih.1 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨_, List.mem_cons_self, hxy⟩
        · obtain ⟨x, hx, hr⟩ := ih.2 y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩
  unfold Gaps MainMeasMov.All
  rw [← h1]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun i => imp_congr_right fun hi => or_congr_right ?_
    constructor
    · rintro ⟨l, hl, H⟩
      obtain ⟨l', hl', heq⟩ := (hmem_f2 h2).1 l hl
      exact ⟨l', hl', (hfor heq i hi).mp H⟩
    · rintro ⟨l', hl', H⟩
      obtain ⟨l, hl, heq⟩ := (hmem_f2 h2).2 l' hl'
      exact ⟨l, hl, (hfor heq i hi).mpr H⟩
  · constructor
    · intro H l' hl'
      obtain ⟨l, hl, heq⟩ := (hmem_f2 h2).2 l' hl'
      exact (hpair heq).mp (H l hl)
    · intro H l hl
      obtain ⟨l', hl', heq⟩ := (hmem_f2 h2).1 l hl
      exact (hpair heq).mpr (H l' hl')

section GenJClosed
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

private theorem nrm_map_ren_mono {I J : Type*} [LinearOrder I] [LinearOrder J]
    {f : I → J} (hf : StrictMono f) :
    ∀ L : Tm I, nrm (L.map (ren f)) = (nrm L).map (ren f)
  | [] => rfl
  | t :: L => by
    have hnlt_iff : ∀ x y : Nm I, nlt (ren f x) (ren f y) = nlt x y := by
      intro ⟨ox, lx⟩ ⟨oy, ly⟩
      have h1' : nlt (ren f (ox, lx)) (ren f (oy, ly)) = true ↔ nlt (ox, lx) (oy, ly) = true := by
        cases ox <;> cases oy <;> simp [ren, MainMeasCalc.nlt, hf.lt_iff_lt, hf.injective.eq_iff]
      exact Bool.eq_iff_iff.mpr h1'
    have hnf : nf (ren f t) = ren f (nf t) := by
      cases t; rfl
    have hput : ∀ (x : Nm I) (M : Tm I),
        MainMeasSum.put (nlt (I := J)) (ren f x) (M.map (ren f)) =
        (MainMeasSum.put (nlt (I := I)) x M).map (ren f) := by
      intro x M
      cases M with
      | nil => rfl
      | cons u M =>
        dsimp only [MainMeasSum.put]
        rw [hnlt_iff x u]
        split_ifs <;> rfl
    have ih := nrm_map_ren_mono hf L
    change MainMeasSum.put (nlt (I := J)) (nf (ren f t)) (nrm (L.map (ren f))) =
      (MainMeasSum.put (nlt (I := I)) (nf t) (nrm L)).map (ren f)
    rw [hnf, ih, hput]

/-- **Every `gen r h D v N` with `Closed D` and `Pw N (v ++ sds D.1)` passes `JClosed`.** -/
set_option maxHeartbeats 600000 in
theorem gen_jClosed (D : Data) (v : List (Tm (Fin D.1))) {N : ℕ}
    (hD : Closed D) (hN : Pw N (v ++ sds D.1)) :
    JClosed (encodeJPat (gen r h D v N)) := by
  classical
  let P : JDat := encodeJPat (gen r h D v N)
  let X : Fin (nms v).length → (plus r h).Iter (Fin D.1) := ptl r h (nms v)
  have hP1 : P.1.1 = (nms v).length := rfl
  have hpat : patx P.1 = ty r h N X := patx_code (ty r h N X)
  have hmem_fact : ∀ (f : Fx (nms v).length) (b : Bool),
      ((codex f, b) ∈ P.1.2) ↔ (f.In (· < N) ∧ (fholds r h X f ↔ b = true)) := by
    intro f b
    change (codex f, b) ∈ (ty r h N X).map (fun g => (codex g.1, g.2)) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨f', b'⟩, hg, heq⟩
      obtain ⟨hcod, rfl⟩ := Prod.mk.inj heq
      have hf' : f' = f := by
        obtain ⟨hi1, e1⟩ := factx_codex f
        obtain ⟨hi2, e2⟩ := factx_codex f'
        have : factx (codex f') hi2 = factx (codex f) hi1 := by
          congr 1
        rwa [e2, e1] at this
      subst hf'
      exact (mem_ty r h).mp hg
    · intro h'
      exact ⟨(f, b), (mem_ty r h).mpr h', rfl⟩
  -- Helper lemmas connecting syntactic Has* on P.1 with fholds on X
  have hLt_iff : ∀ a b s, HasLt P.1 a b s ↔ ∃ (ha : a < (nms v).length) (hb : b < (nms v).length),
      (X ⟨a, ha⟩ < X ⟨b, hb⟩ ↔ s = true) := by
    intro a b s
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_lt_of_hasLt r h hcop hf
    · rintro ⟨ha, hb, hs⟩
      let f : Fx (nms v).length := .base (.lt ⟨a, ha⟩ ⟨b, hb⟩)
      have hm := (hmem_fact f s).mpr ⟨trivial, hs⟩
      exact ⟨(codex f, s), hm, (factx_codex f).1, rfl, rfl, rfl, rfl⟩
  have hSum_iff : ∀ a b c, HasSum P.1 a b c ↔
      ∃ (ha : a < (nms v).length) (hb : b < (nms v).length) (hc : c < (nms v).length),
        iadd r h (X ⟨a, ha⟩) (X ⟨b, hb⟩) = X ⟨c, hc⟩ := by
    intro a b c
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_sum_of_hasSum r h hcop hf
    · rintro ⟨ha, hb, hc, hs⟩
      let f : Fx (nms v).length := .base (.sum ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
      have hm := (hmem_fact f true).mpr ⟨trivial, iff_of_true hs rfl⟩
      exact ⟨(codex f, true), hm, (factx_codex f).1, rfl, rfl, rfl, rfl, rfl⟩
  have hClosed_iff : ∀ a s, HasClosed P.1 a s ↔
      ∃ (ha : a < (nms v).length), (MainMeasSum.Closed r h (X ⟨a, ha⟩) ↔ s = true) := by
    intro a s
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_closed_of_hasClosed r h hcop hf
    · rintro ⟨ha, hs⟩
      let f : Fx (nms v).length := .base (.closed ⟨a, ha⟩)
      have hm := (hmem_fact f s).mpr ⟨trivial, hs⟩
      exact ⟨(codex f, s), hm, (factx_codex f).1, rfl, rfl, rfl⟩
  have hOne_iff : ∀ a s, HasOne P.1 a s ↔
      ∃ (ha : a < (nms v).length), (X ⟨a, ha⟩ = pt r h [(none, [])] ↔ s = true) := by
    intro a s
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_one_of_hasOne r h hcop hf
    · rintro ⟨ha, hs⟩
      let f : Fx (nms v).length := .base (.one ⟨a, ha⟩)
      have hm := (hmem_fact f s).mpr ⟨trivial, hs⟩
      exact ⟨(codex f, s), hm, (factx_codex f).1, rfl, rfl, rfl⟩
  have hInd_iff : ∀ a s, HasInd P.1 a s ↔
      ∃ (ha : a < (nms v).length), (Ind r h (X ⟨a, ha⟩) ↔ s = true) := by
    intro a s
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_ind_of_hasInd r h hcop hf
    · rintro ⟨ha, hs⟩
      let f : Fx (nms v).length := .ind ⟨a, ha⟩
      have hm := (hmem_fact f s).mpr ⟨trivial, hs⟩
      exact ⟨(codex f, s), hm, (factx_codex f).1, rfl, rfl, rfl⟩
  have hEq_iff : ∀ a b, HasEq P.1 a b ↔
      ∃ (ha : a < (nms v).length) (hb : b < (nms v).length), X ⟨a, ha⟩ = X ⟨b, hb⟩ := by
    intro a b
    constructor
    · intro hf
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      exact fact_eq_of_hasEq r h hcop hf
    · rintro ⟨ha, hb, heq⟩
      refine ⟨(hLt_iff a b false).mpr ⟨ha, hb, ?_⟩, (hLt_iff b a false).mpr ⟨hb, ha, ?_⟩⟩
      · rw [heq]; simp
      · rw [heq]; simp
  have hVis_iff : ∀ a, IsVisSeed P.1 a ↔
      ∃ (ha : a < (nms v).length) (i : Fin D.1), X ⟨a, ha⟩ = (plus r h).seed i := by
    intro a
    constructor
    · intro hv
      have hcop : Cop r h (patx P.1) X := by
        rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
      obtain ⟨i, hi⟩ := isVisSeed_seed r h hcop hv
      exact ⟨hv.1, i, hi⟩
    · rintro ⟨ha, i, hi⟩
      refine ⟨ha, (hClosed_iff a true).mpr ⟨ha, iff_of_true ?_ rfl⟩,
        (hOne_iff a false).mpr ⟨ha, ?_⟩, (hInd_iff a true).mpr ⟨ha, iff_of_true ?_ rfl⟩⟩
      · rw [hi, ← pt_seed]; exact closed_base r h _
      · rw [hi, ← pt_seed]
        simp only [Bool.false_eq_true, iff_false]
        intro e
        have := (pt_eq_iff r h _ _).mp e
        have : ([(some i, [])] : Tm (Fin D.1)) = [(none, [])] := this
        simp at this
      · rw [hi, ← pt_seed]; exact ind_pt r h _
  -- Canonical representative for each seed i : Fin D.1
  have hExSeed : ∀ i : Fin D.1, ∃ a, ∃ ha : a < (nms v).length, X ⟨a, ha⟩ = (plus r h).seed i := by
    intro i
    obtain ⟨a, ea⟩ := seed_nms v i
    exact ⟨a.val, a.2, by change pt r h (nms v)[a] = _; rw [ea, pt_seed]⟩
  let firstSeed (i : Fin D.1) : ℕ := Nat.find (hExSeed i)
  have hfs_spec (i : Fin D.1) : ∃ ha : firstSeed i < (nms v).length, X ⟨firstSeed i, ha⟩ = (plus r h).seed i :=
    Nat.find_spec (hExSeed i)
  have hfs_min (i : Fin D.1) {b : ℕ} (hb : b < firstSeed i) :
      ∀ (hbl : b < (nms v).length), X ⟨b, hbl⟩ ≠ (plus r h).seed i := fun hbl heq =>
    Nat.find_min (hExSeed i) hb ⟨hbl, heq⟩
  have hfs_canon : ∀ a, IsCanonSeed P.1 a ↔ ∃ i : Fin D.1, a = firstSeed i := by
    intro a
    constructor
    · rintro ⟨hv, hmin⟩
      obtain ⟨ha, i, hi⟩ := (hVis_iff a).mp hv
      refine ⟨i, le_antisymm ?_ (Nat.find_min' (hExSeed i) ⟨ha, hi⟩)⟩
      by_contra hgt
      have hlt : firstSeed i < a := Nat.lt_of_not_ge hgt
      obtain ⟨hf_lt, hf_eq⟩ := hfs_spec i
      exact hmin (firstSeed i) hlt ((hVis_iff _).mpr ⟨hf_lt, i, hf_eq⟩)
        ((hEq_iff _ _).mpr ⟨hf_lt, ha, hf_eq.trans hi.symm⟩)
    · rintro ⟨i, rfl⟩
      obtain ⟨hf_lt, hf_eq⟩ := hfs_spec i
      refine ⟨(hVis_iff _).mpr ⟨hf_lt, i, hf_eq⟩, fun b hb hvb heq => ?_⟩
      obtain ⟨hbl, _, hbeq⟩ := (hEq_iff b (firstSeed i)).mp heq
      exact hfs_min i hb hbl (hbeq.trans hf_eq)
  have hfs_inj : Function.Injective firstSeed := by
    intro i j hij
    obtain ⟨h1, e1⟩ := hfs_spec i
    obtain ⟨h2, e2⟩ := hfs_spec j
    have : (plus r h).seed i = (plus r h).seed j := by
      rw [← e1, ← e2]; congr 1; exact Fin.ext hij
    exact (plus r h).seed_strict.injective this
  have hcanon_len : (canonSeeds P.1).length = D.1 := by
    have hnd1 : (canonSeeds P.1).Nodup := List.nodup_range.filter _
    have hnd2 : ((List.finRange D.1).map firstSeed).Nodup :=
      (List.nodup_finRange D.1).map hfs_inj
    have heq_set : (canonSeeds P.1).toFinset = ((List.finRange D.1).map firstSeed).toFinset := by
      ext a
      simp only [List.mem_toFinset, mem_canonSeeds, hfs_canon, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
    have hcard := congrArg Finset.card heq_set
    rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2, List.length_map,
      List.length_finRange] at hcard
    exact hcard
  have hrank : ∀ i : Fin D.1, seedRank P.1 (firstSeed i) = i.val := by
    intro i
    have hnd : ((canonSeeds P.1).filter fun b => decide (HasLt P.1 b (firstSeed i) true)).Nodup :=
      (List.nodup_range.filter _).filter _
    have hnd2 : ((List.finRange D.1).filter (fun j : Fin D.1 => decide (j.val < i.val)) |>.map firstSeed).Nodup :=
      ((List.nodup_finRange D.1).filter _).map hfs_inj
    have heq_set : ((canonSeeds P.1).filter fun b => decide (HasLt P.1 b (firstSeed i) true)).toFinset =
        (((List.finRange D.1).filter fun j : Fin D.1 => decide (j.val < i.val)).map firstSeed).toFinset := by
      ext b
      simp only [List.mem_toFinset, List.mem_filter, mem_canonSeeds, hfs_canon, decide_eq_true_eq,
        List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        obtain ⟨h1, h2, hlt'⟩ := (hLt_iff (firstSeed j) (firstSeed i) true).mp hlt
        obtain ⟨_, e1⟩ := hfs_spec j
        obtain ⟨_, e2⟩ := hfs_spec i
        have hji : (plus r h).seed j < (plus r h).seed i := by rw [← e1, ← e2]; exact hlt'.mpr rfl
        exact ⟨j, Fin.lt_def.mp ((plus r h).seed_strict.lt_iff_lt.mp hji), rfl⟩
      · rintro ⟨j, hji, rfl⟩
        obtain ⟨h1, e1⟩ := hfs_spec j
        obtain ⟨h2, e2⟩ := hfs_spec i
        refine ⟨⟨j, rfl⟩, (hLt_iff _ _ true).mpr ⟨h1, h2, iff_of_true ?_ rfl⟩⟩
        rw [e1, e2]; exact (plus r h).seed_strict hji
    have hcard := congrArg Finset.card heq_set
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd2, List.length_map] at hcard
    have hflt : ((List.finRange D.1).filter fun j : Fin D.1 => decide (j.val < i.val)).length = i.val := by
      have hfin : ((List.finRange D.1).filter fun j : Fin D.1 => decide (j.val < i.val)).toFinset =
          Finset.univ.filter fun j : Fin D.1 => j.val < i.val := by
        ext j; simp
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange D.1).filter _), hfin]
      have : (Finset.univ.filter fun j : Fin D.1 => j.val < i.val) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl
      rw [this, Fin.card_Iio]
    rw [hflt] at hcard
    exact hcard
  have hseedAt : ∀ i : Fin D.1, seedAt P.1 i.val = firstSeed i := by
    intro i
    have hfilt : (canonSeeds P.1).filter (fun a => decide (seedRank P.1 a = i.val)) = [firstSeed i] := by
      have hnd : ((canonSeeds P.1).filter (fun a => decide (seedRank P.1 a = i.val))).Nodup :=
        (List.nodup_range.filter _).filter _
      have hmem : ∀ a, a ∈ (canonSeeds P.1).filter (fun a => decide (seedRank P.1 a = i.val)) ↔ a = firstSeed i := by
        intro a
        simp only [List.mem_filter, mem_canonSeeds, hfs_canon, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨j, rfl⟩, hr⟩
          rw [hrank j] at hr
          exact congrArg firstSeed (Fin.ext hr)
        · rintro rfl
          exact ⟨⟨i, rfl⟩, hrank i⟩
      cases hl : (canonSeeds P.1).filter (fun a => decide (seedRank P.1 a = i.val)) with
      | nil => exact absurd ((hmem (firstSeed i)).mpr rfl) (by rw [hl]; exact List.not_mem_nil)
      | cons x xs =>
        have hx : x = firstSeed i := (hmem x).mp (by rw [hl]; exact List.mem_cons_self)
        subst hx
        cases xs with
        | nil => rfl
        | cons y ys =>
          rw [hl] at hnd
          have hy : y = firstSeed i := (hmem y).mp (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          subst hy
          exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
    simp [seedAt, hfilt]
  -- 1. SeedsOrdered P.1
  have hOrd : SeedsOrdered P.1 := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i < D.1 := hcanon_len ▸ hi
      rw [hseedAt ⟨i, hi'⟩]
      exact ⟨mem_canonSeeds.mpr ((hfs_canon _).mpr ⟨⟨i, hi'⟩, rfl⟩), hrank ⟨i, hi'⟩⟩
    · have hi' : i + 1 < D.1 := by rw [hcanon_len] at hi; omega
      rw [hseedAt ⟨i, by omega⟩, hseedAt ⟨i + 1, hi'⟩]
      obtain ⟨h1, e1⟩ := hfs_spec ⟨i, by omega⟩
      obtain ⟨h2, e2⟩ := hfs_spec ⟨i + 1, hi'⟩
      refine (hLt_iff _ _ true).mpr ⟨h1, h2, iff_of_true ?_ rfl⟩
      rw [e1, e2]
      exact (plus r h).seed_strict (Nat.lt_succ_self i)
  have hsdList_len : (seedList P.1).length = D.1 := (seedList_length P.1).trans hcanon_len
  have hsdList_getD : ∀ i : Fin D.1, (seedList P.1).getD i.val 0 = firstSeed i := fun i => by
    rw [seedList_getD P.1 (hcanon_len.symm ▸ i.2), hseedAt i]
  -- 2. TermsBuilt P.1 (using recon_step_isSome + induction on clo)
  have hBuilt_zero : ∀ a : Fin (nms v).length, X a = pt r h [] → ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro a ha
    refine recon_step_isSome a.2 ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD a.val none with
    | some _ => rfl
    | none =>
      have h0 : HasSum P.1 a.val a.val a.val :=
        (hSum_iff a.val a.val a.val).mpr ⟨a.2, a.2, a.2, by rw [ha, iadd_pt]; rfl⟩
      simp [h0]
  have hBuilt_one : ∀ a : Fin (nms v).length, X a = pt r h [(none, [])] → ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro a ha
    refine recon_step_isSome a.2 ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD a.val none with
    | some _ => rfl
    | none =>
      have h1 : HasOne P.1 a.val true := (hOne_iff a.val true).mpr ⟨a.2, iff_of_true ha rfl⟩
      split_ifs <;> rfl
  have hBuilt_seed : ∀ i : Fin D.1, ((recon P.1 P.1.1).getD (firstSeed i) none).isSome = true := by
    intro i
    obtain ⟨hf_lt, -⟩ := hfs_spec i
    refine recon_step_isSome hf_lt ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD (firstSeed i) none with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · rfl
      · have hm : i.val ∈ (List.range (seedList P.1).length).filter fun k => decide ((seedList P.1).getD k 0 = firstSeed i) := by
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hsdList_len.symm ▸ i.2, hsdList_getD i⟩
        cases hhd : ((List.range (seedList P.1).length).filter fun k => decide ((seedList P.1).getD k 0 = firstSeed i)).head? with
        | some _ => rfl
        | none => exact absurd hm (by rw [List.head?_eq_none_iff.mp hhd]; exact List.not_mem_nil)
  have hBuilt_eq : ∀ a b : Fin (nms v).length, X b = X a →
      ((recon P.1 P.1.1).getD b.val none).isSome = true →
      ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro a b hba hb
    refine recon_step_isSome a.2 ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD a.val none with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · rfl
      · cases ((List.range (seedList P.1).length).filter fun k => decide ((seedList P.1).getD k 0 = a.val)).head? with
        | some _ => rfl
        | none =>
          have hm : b.val ∈ (List.range P.1.1).filter fun c =>
              decide (((recon P.1 P.1.1).getD c none).isSome = true ∧ HasEq P.1 c a.val) := by
            rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨b.2, hb, (hEq_iff b.val a.val).mpr ⟨b.2, a.2, hba⟩⟩
          cases hhd : ((List.range P.1.1).filter fun c =>
              decide (((recon P.1 P.1.1).getD c none).isSome = true ∧ HasEq P.1 c a.val)).head? with
          | none => exact absurd hm (by rw [List.head?_eq_none_iff.mp hhd]; exact List.not_mem_nil)
          | some c =>
            have hc := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? hhd)).2
            exact hc.1
  have hBuilt_mul : ∀ j < N, ∀ a b : Fin (nms v).length, imul r h j (X b) = X a →
      ((recon P.1 P.1.1).getD b.val none).isSome = true →
      ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro j hj a b hba hb
    refine recon_step_isSome a.2 ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD a.val none with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · rfl
      · cases ((List.range (seedList P.1).length).filter fun k => decide ((seedList P.1).getD k 0 = a.val)).head? with
        | some _ => rfl
        | none =>
          cases heq : ((List.range P.1.1).filter fun c =>
              decide (((recon P.1 P.1.1).getD c none).isSome = true ∧ HasEq P.1 c a.val)).head? with
          | some c => exact (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? heq)).2).1
          | none =>
            let f : Fx (nms v).length := .mul j b a
            have hfm : (codex f, true) ∈ P.1.2 := (hmem_fact f true).mpr ⟨hj, iff_of_true hba rfl⟩
            have hm : (codex f, true) ∈ P.1.2.filter fun g =>
                decide (In P.1.1 g.1 ∧ g.2 = true ∧ 5 ≤ g.1.1 ∧ g.1.2.2.1 = a.val ∧
                  ((recon P.1 P.1.1).getD g.1.2.1 none).isSome = true) := by
              rw [List.mem_filter, decide_eq_true_eq]
              refine ⟨hfm, (factx_codex f).1, rfl, ?_, rfl, hb⟩
              dsimp only [f, codex]; omega
            cases hhd : (P.1.2.filter fun g =>
                decide (In P.1.1 g.1 ∧ g.2 = true ∧ 5 ≤ g.1.1 ∧ g.1.2.2.1 = a.val ∧
                  ((recon P.1 P.1.1).getD g.1.2.1 none).isSome = true)).head? with
            | some _ => rfl
            | none => exact absurd hm (by rw [List.head?_eq_none_iff.mp hhd]; exact List.not_mem_nil)
  have hBuilt_sum : ∀ a b c : Fin (nms v).length, iadd r h (X b) (X c) = X a →
      ((recon P.1 P.1.1).getD b.val none).isSome = true →
      ((recon P.1 P.1.1).getD c.val none).isSome = true →
      ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro a b c hbc hb hc
    refine recon_step_isSome a.2 ?_
    unfold reconOne
    cases (recon P.1 P.1.1).getD a.val none with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · rfl
      · cases ((List.range (seedList P.1).length).filter fun k => decide ((seedList P.1).getD k 0 = a.val)).head? with
        | some _ => rfl
        | none =>
          cases heq : ((List.range P.1.1).filter fun d =>
              decide (((recon P.1 P.1.1).getD d none).isSome = true ∧ HasEq P.1 d a.val)).head? with
          | some d => exact (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? heq)).2).1
          | none =>
            cases (P.1.2.filter fun g =>
                decide (In P.1.1 g.1 ∧ g.2 = true ∧ 5 ≤ g.1.1 ∧ g.1.2.2.1 = a.val ∧
                  ((recon P.1 P.1.1).getD g.1.2.1 none).isSome = true)).head? with
            | some _ => rfl
            | none =>
              let f : Fx (nms v).length := .base (.sum b c a)
              have hfm : (codex f, true) ∈ P.1.2 := (hmem_fact f true).mpr ⟨trivial, iff_of_true hbc rfl⟩
              have hm : (codex f, true) ∈ P.1.2.filter fun g =>
                  decide (In P.1.1 g.1 ∧ g.2 = true ∧ g.1.1 = 1 ∧ g.1.2.2.2 = a.val ∧
                    ((recon P.1 P.1.1).getD g.1.2.1 none).isSome = true ∧
                    ((recon P.1 P.1.1).getD g.1.2.2.1 none).isSome = true) := by
                rw [List.mem_filter, decide_eq_true_eq]
                exact ⟨hfm, (factx_codex f).1, rfl, rfl, rfl, hb, hc⟩
              cases hhd : (P.1.2.filter fun g =>
                  decide (In P.1.1 g.1 ∧ g.2 = true ∧ g.1.1 = 1 ∧ g.1.2.2.2 = a.val ∧
                    ((recon P.1 P.1.1).getD g.1.2.1 none).isSome = true ∧
                    ((recon P.1 P.1.1).getD g.1.2.2.1 none).isSome = true)).head? with
              | some _ => rfl
              | none => exact absurd hm (by rw [List.head?_eq_none_iff.mp hhd]; exact List.not_mem_nil)
  have hTerms : ∀ L ∈ v ++ sds D.1, ∀ t ∈ nrm L, ∀ l l', t.2 = l ++ l' →
      ∀ a : Fin (nms v).length, X a = pt r h [(t.1, l)] → ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro L hL t ht l
    induction l using List.reverseRecOn with
    | nil =>
      intro l' _ a ea
      cases c : t.1 with
      | none => rw [c] at ea; exact hBuilt_one a ea
      | some i =>
        rw [c, pt_seed] at ea
        obtain ⟨hf_lt, hf_eq⟩ := hfs_spec i
        exact hBuilt_eq a ⟨firstSeed i, hf_lt⟩ (hf_eq.trans ea.symm) (hBuilt_seed i)
    | append_singleton l j ih =>
      intro l' e a ea
      have e2 : t.2 = l ++ ([j] ++ l') := by rw [e, List.append_assoc]
      obtain ⟨b, eb, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, l, _, e2, rfl⟩)) : [(t.1, l)] ∈ nms v)
      have hj : j < N := hN L hL t ht j (by rw [e]; simp)
      refine hBuilt_mul j hj a b ?_ (ih _ e2 b eb)
      dsimp only [X, nms] at ea ⊢
      rw [ea, eb, imul_pt]
  have hEnds : ∀ K : Tm (Fin D.1), ∀ L ∈ v ++ sds D.1, ∀ K', nrm L = K' ++ K →
      ∀ a : Fin (nms v).length, X a = pt r h K → ((recon P.1 P.1.1).getD a.val none).isSome = true := by
    intro K
    induction K with
    | nil => exact fun _ _ _ _ a ea => hBuilt_zero a ea
    | cons t K ih =>
      intro L hL K' e a ea
      have e2 : nrm L = (K' ++ [t]) ++ K := by rw [e, List.append_assoc]; rfl
      have ht : t ∈ nrm L := by rw [e]; simp
      obtain ⟨b, eb, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inr ⟨L, hL, t, ht, t.2, [], (List.append_nil _).symm, rfl⟩)) : [(t.1, t.2)] ∈ nms v)
      obtain ⟨c, ec, -⟩ := ptl_mem r h (mem_clo.mpr (.inr (.inl ⟨L, hL, _, e2⟩)) : K ∈ nms v)
      refine hBuilt_sum a b c ?_ (hTerms L hL t ht t.2 [] (List.append_nil _).symm b eb) (ih L hL _ e2 c ec)
      dsimp only [X, nms] at ea ⊢
      rw [eb, ec, iadd_pt, ea]; rfl
  have hBuilt : TermsBuilt P.1 := by
    intro a ha
    let af : Fin (nms v).length := ⟨a, ha⟩
    rcases mem_clo.mp (List.getElem_mem af.2) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t, ht, l, l', e, e'⟩
    · exact hEnds (nrm (nms v)[af]) _ m [] rfl af ((pt_eq_iff r h _ _).mpr (nrm_idem _).symm)
    · exact hEnds (nms v)[af] L hL K' e af rfl
    · exact hTerms L hL t ht l l' e af (congrArg (pt r h) e')
  -- 3. Soundness of reconTerms on X gives liftTm (reconTerms P.1 a) = nrm (nms v)[a]
  let ρ0 : Fin (seedList P.1).length → Fin D.1 := fun i => ⟨i.val, hsdList_len ▸ i.2⟩
  have hρ0 : StrictMono ρ0 := fun _ _ l => l
  have hcopX : Cop r h (patx P.1) X := by
    rw [hpat]; exact (cop_ty r h r h _).mpr fun _ _ => Iff.rfl
  have hX_recon : ∀ a : Fin (nms v).length,
      X a = pt r h ((liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val)).map (ren ρ0)) := by
    intro a
    have hs := hBuilt a.val a.2
    cases hK : (recon P.1 P.1.1).getD a.val none with
    | none => rw [hK] at hs; exact absurd hs (by decide)
    | some K =>
      have hsd : ∀ i : Fin (seedList P.1).length,
          ∃ ha : (seedList P.1).getD i.val 0 < P.1.1,
            X ⟨(seedList P.1).getD i.val 0, ha⟩ = (plus r h).seed (ρ0 i) := by
        intro i
        have hi : i.val < D.1 := hsdList_len ▸ i.2
        obtain ⟨hf_lt, hf_eq⟩ := hfs_spec ⟨i.val, hi⟩
        refine ⟨by rw [hsdList_getD ⟨i.val, hi⟩]; exact hf_lt, ?_⟩
        convert hf_eq using 2
        exact Fin.ext (hsdList_getD ⟨i.val, hi⟩)
      have := recon_sound r h hOrd hcopX hρ0 hsd P.1.1 a.val a.2 K hK
      rwa [nmA_reconTerms a.2 hK]
  -- 3. IsCp P.1 (reconTerms P.1)
  have hCp : IsCp P.1 (reconTerms P.1) := by
    rw [isCp_iff r h]
    have hval : StrictMono (Fin.val : Fin (seedList P.1).length → ℕ) := fun _ _ l => l
    have hpts_eq : pts r h P.1.1 (reconTerms P.1) =
        fun a => pt r h ((liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val)).map (ren Fin.val)) := by
      funext a; simp only [pts]; rw [liftTm_map_val (reconTerms_seedsLt P.1 a.val)]
    have al1 := alk_names r h hρ0 (fun a : Fin (nms v).length => liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val))
    have al2 := alk_names r h hval (fun a : Fin (nms v).length => liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val))
    have hXeq : X = fun a => pt r h ((liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val)).map (ren ρ0)) :=
      funext hX_recon
    rw [hpts_eq]
    rw [hXeq] at hcopX
    exact (al1.symm.trans al2).copy (in_all P.1) hcopX
  -- 4. Exact characterization of restrictMover on genM v l (using closed_high for `→`)
  have hrest_iff : ∀ l ∈ D.2, ∀ i < D.1, ∀ j < D.1,
      ((i, j) ∈ restrictMover P.1 (seedList P.1) ((genM v l).map fun q => (q.1.val, q.2.1.val, q.2.2)) ↔ (i, j) ∈ l) := by
    intro l hl i hi j hj
    rw [mem_restrictMover]
    simp only [hsdList_len, hi, hj, true_and, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, hea, heb, ⟨a', b', s⟩, hab, h1, h2, rfl⟩
      have ha' : a' = ⟨a, ha⟩ := Fin.ext h1
      have hb' : b' = ⟨b, hb⟩ := Fin.ext h2
      subst ha'; subst hb'
      obtain ⟨κ, hκ1, hκ2⟩ := mem_genM.mp hab
      have ea : X ⟨a, ha⟩ = (plus r h).seed ⟨i, hi⟩ := by
        obtain ⟨hf_lt, hf_eq⟩ := hfs_spec ⟨i, hi⟩
        rcases hea with rfl | heq
        · convert hf_eq using 2; exact Fin.ext (hsdList_getD ⟨i, hi⟩)
        · obtain ⟨_, _, hxy⟩ := (hEq_iff _ _).mp heq
          have : X ⟨(seedList P.1).getD i 0, _⟩ = (plus r h).seed ⟨i, hi⟩ := by
            convert hf_eq using 2; exact Fin.ext (hsdList_getD ⟨i, hi⟩)
          exact hxy.symm.trans this
      have eb : X ⟨b, hb⟩ = (plus r h).seed ⟨j, hj⟩ := by
        obtain ⟨hf_lt, hf_eq⟩ := hfs_spec ⟨j, hj⟩
        rcases heb with rfl | heq
        · convert hf_eq using 2; exact Fin.ext (hsdList_getD ⟨j, hj⟩)
        · obtain ⟨_, _, hxy⟩ := (hEq_iff _ _).mp heq
          have : X ⟨(seedList P.1).getD j 0, _⟩ = (plus r h).seed ⟨j, hj⟩ := by
            convert hf_eq using 2; exact Fin.ext (hsdList_getD ⟨j, hj⟩)
          exact hxy.symm.trans this
      have hna : nrm (nms v)[a] = [(some ⟨i, hi⟩, [])] :=
        (pt_eq_iff r h (nms v)[a] [(some ⟨i, hi⟩, [])]).mp (ea.trans (pt_seed r h _).symm)
      have hnb : nrm (nms v)[b] = [(some ⟨j, hj⟩, [])] :=
        (pt_eq_iff r h (nms v)[b] [(some ⟨j, hj⟩, [])]).mp (eb.trans (pt_seed r h _).symm)
      obtain ⟨u, hu, hu1⟩ := mem_of_mem_nrm (nms v)[a] (by rw [hna]; exact List.mem_cons_self)
      have hκ_edge : (i, (κ ⟨i, hi⟩).val) ∈ l := hκ1 u hu ⟨i, hi⟩ hu1.symm
      -- Use closed_high on D to get a StrictMono ρ : Fin D.1 → Iio (ω^ω) and σ extending l
      obtain ⟨ρ, hρ, hExt⟩ := closed_high (α := ω ^ (ω : Ordinal.{0})) le_rfl hD
      obtain ⟨σ, hσ, hKσ⟩ := hExt ⟨l, hl⟩
      have hren_eq : ((nms v)[a].map (ren ρ)).map (ren σ) = ((nms v)[a].map (ren κ)).map (ren ρ) := by
        rw [ren_comp, ren_comp]
        exact ren_congr fun t ht k hk => hKσ k (κ k) (hκ1 t ht k hk)
      have hpt_eq : pt r h (((nms v)[a].map (ren ρ)).map (ren σ)) = pt r h (((nms v)[a].map (ren κ)).map (ren ρ)) :=
        congrArg (pt r h) hren_eq
      have hLHS : pt r h (((nms v)[a].map (ren ρ)).map (ren σ)) = (plus r h).seed (ρ (κ ⟨i, hi⟩)) := by
        rw [← ext_name r h hσ]
        have he1 : pt r h ((nms v)[a].map (ren ρ)) = (plus r h).seed (ρ ⟨i, hi⟩) := by
          rw [← pt_seed]
          change pt r h ((nms v)[a].map (ren ρ)) = pt r h ([(some ⟨i, hi⟩, [])].map (ren ρ))
          rw [ren_eq r h hρ, pt_eq_iff, hna]; rfl
        rw [he1, (plus r h).ext_seed, hKσ ⟨i, hi⟩ (κ ⟨i, hi⟩) hκ_edge]
      have hRHS : pt r h (((nms v)[a].map (ren κ)).map (ren ρ)) = (plus r h).seed (ρ ⟨j, hj⟩) := by
        rw [← pt_seed]
        change pt r h (((nms v)[a].map (ren κ)).map (ren ρ)) = pt r h ([(some ⟨j, hj⟩, [])].map (ren ρ))
        rw [ren_eq r h hρ, pt_eq_iff]
        exact (hκ2.mpr rfl).trans hnb
      rw [hLHS, hRHS] at hpt_eq
      have hκ_ij : κ ⟨i, hi⟩ = ⟨j, hj⟩ := hρ.injective ((plus r h).seed_strict.injective hpt_eq)
      rwa [hκ_ij] at hκ_edge
    · intro hij
      obtain ⟨p, ep⟩ := seed_nms v ⟨i, hi⟩
      obtain ⟨q, eq⟩ := seed_nms v ⟨j, hj⟩
      obtain ⟨h1, e1⟩ := hfs_spec ⟨i, hi⟩
      obtain ⟨h2, e2⟩ := hfs_spec ⟨j, hj⟩
      refine ⟨p.val, p.2, q.val, q.2, ?_, ?_, (p, q, true), mem_genM.mpr ?_, rfl, rfl, rfl⟩
      · right
        refine (hEq_iff _ _).mpr ⟨by rw [hsdList_getD ⟨i, hi⟩]; exact h1, p.2, ?_⟩
        have hx1 : X ⟨(seedList P.1).getD i 0, by rw [hsdList_getD ⟨i, hi⟩]; exact h1⟩ = (plus r h).seed ⟨i, hi⟩ := by
          convert e1 using 2; exact Fin.ext (hsdList_getD ⟨i, hi⟩)
        have hxp : X p = (plus r h).seed ⟨i, hi⟩ := by change pt r h (nms v)[p] = _; rw [ep, pt_seed]
        exact hx1.trans hxp.symm
      · right
        refine (hEq_iff _ _).mpr ⟨by rw [hsdList_getD ⟨j, hj⟩]; exact h2, q.2, ?_⟩
        have hx2 : X ⟨(seedList P.1).getD j 0, by rw [hsdList_getD ⟨j, hj⟩]; exact h2⟩ = (plus r h).seed ⟨j, hj⟩ := by
          convert e2 using 2; exact Fin.ext (hsdList_getD ⟨j, hj⟩)
        have hxq : X q = (plus r h).seed ⟨j, hj⟩ := by change pt r h (nms v)[q] = _; rw [eq, pt_seed]
        exact hx2.trans hxq.symm
      · rw [ep, eq]
        refine ⟨fun _ => ⟨j, hj⟩, fun t ht k hk => ?_, iff_of_true rfl rfl⟩
        rw [List.mem_singleton.mp ht] at hk
        obtain rfl := Option.some.inj hk
        exact hij
  -- 5. Closed (seedData P)
  have hClosed_sd : Closed (seedData P) := by
    obtain ⟨e, he_box, hg⟩ := hD
    have hfor : List.Forall₂ (fun l l' => ∀ i < D.1, ∀ j < D.1, (i, j) ∈ l ↔ (i, j) ∈ l') D.2 (seedData P).2 := by
      dsimp only [seedData, P, encodeJPat, gen]
      rw [List.map_map, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun l hl i hi j hj => (hrest_iff l hl i hi j hj).symm
    have hsd1 : D.1 = (seedData P).1 := hsdList_len.symm
    refine ⟨e, hsd1 ▸ he_box, (gaps_congr hsd1 hfor).mp hg⟩
  -- 6. MoversOk P
  have hMovOk : MoversOk P := by
    intro l' hl' ⟨q1, q2, qs⟩ hq hq1 hq2
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl0
    obtain ⟨⟨a, b, s⟩, hab, hq_eq⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at hq_eq
    obtain ⟨rfl, rfl, rfl⟩ := hq_eq
    obtain ⟨κ, hκ1, hκ2⟩ := mem_genM.mp hab
    let κL : List ℕ := (List.finRange D.1).map fun i => (κ i).val
    have hκL_box : κL ∈ box (seedList P.1).length (seedList P.1).length := by
      rw [hsdList_len]
      refine mem_box.mpr ⟨by simp [κL], fun x hx => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact (κ i).2
    have hκL_getD : ∀ i : Fin D.1, κL.getD i.val 0 = (κ i).val := by
      intro i
      simp [κL, List.getD_eq_getElem?_getD, i.2]
    -- Show liftTm (reconTerms P.1 a) mapped by ρ0 equals nrm (nms v)[a] literally!
    have hrecon_eq_nrm : ∀ c : Fin (nms v).length,
        (liftTm (seedList P.1).length (nmA (reconTerms P.1) c.val)).map (ren ρ0) = nrm (nms v)[c] := by
      intro c
      have h1 := hX_recon c
      change pt r h (nms v)[c] = _ at h1
      have h2 := (pt_eq_iff r h _ _).mp h1
      -- Show nrm ((liftTm _ (nmA (reconTerms P.1) c.val)).map (ren ρ0)) = (liftTm _ ...).map (ren ρ0)
      have hbuilt_c := hBuilt c.val c.2
      cases hKc : (recon P.1 P.1.1).getD c.val none with
      | none => rw [List.getD_eq_getElem?_getD] at hKc; simp [hKc] at hbuilt_c
      | some Kc =>
        have hnrm_Kc : nrm Kc = Kc := recon_nrm P.1 P.1.1 c.val c.2 Kc hKc
        have hlt_Kc : SeedsLt (seedList P.1).length Kc := recon_seedsLt P.1 P.1.1 c.val c.2 Kc hKc
        rw [nmA_reconTerms c.2 hKc] at h2 ⊢
        -- Use strict monotonicity of Fin.val and ρ0 to transfer nrm_Kc!
        have hval : StrictMono (Fin.val : Fin (seedList P.1).length → ℕ) := fun _ _ l => l
        have hval_D : StrictMono (Fin.val : Fin D.1 → ℕ) := fun _ _ l => l
        have hcomp : ((liftTm (seedList P.1).length Kc).map (ren ρ0)).map (ren Fin.val) = Kc := by
          rw [ren_comp]
          have : (Fin.val ∘ ρ0 : Fin (seedList P.1).length → ℕ) = Fin.val := rfl
          rw [this, liftTm_map_val hlt_Kc]
        have hpt_nrm : pt r h (nrm ((liftTm (seedList P.1).length Kc).map (ren ρ0))) =
            pt r h ((liftTm (seedList P.1).length Kc).map (ren ρ0)) :=
          (pt_eq_iff r h _ _).mpr (nrm_idem _)
        have hren_inj : Function.Injective (List.map (ren (Fin.val : Fin D.1 → ℕ))) := by
          intro L₁ L₂ heq
          refine List.map_injective_iff.mpr ?_ heq
          intro ⟨o1, l1⟩ ⟨o2, l2⟩ h'
          simp only [ren, Prod.mk.injEq] at h'
          refine Prod.ext ?_ h'.2
          cases o1 <;> cases o2 <;> simp_all [Fin.ext_iff]
        have hnrm_eq : nrm ((liftTm (seedList P.1).length Kc).map (ren ρ0)) =
            (liftTm (seedList P.1).length Kc).map (ren ρ0) := by
          apply hren_inj
          rw [← nrm_map_ren_mono hval_D, hcomp, hnrm_Kc]
        rw [hnrm_eq] at h2
        exact h2.symm
    refine ⟨κL, hκL_box, ?_, ?_⟩
    · intro t ht i hi
      have hlt_a := reconTerms_seedsLt P.1 a.val
      have hi_lt : i < D.1 := hsdList_len ▸ hlt_a t ht i hi
      have ht_in : (some ⟨i, hi_lt⟩, t.2) ∈ (liftTm (seedList P.1).length (nmA (reconTerms P.1) a.val)).map (ren ρ0) := by
        rw [List.mem_map]
        refine ⟨(some ⟨i, hlt_a t ht i hi⟩, t.2), ?_, rfl⟩
        rw [liftTm, List.mem_map]
        exact ⟨t, ht, by simp [hi, hlt_a t ht i hi]⟩
      rw [hrecon_eq_nrm a] at ht_in
      obtain ⟨u, hu, hu1⟩ := mem_of_mem_nrm (nms v)[a] ht_in
      have hedge := hκ1 u hu ⟨i, hi_lt⟩ hu1.symm
      rw [hκL_getD ⟨i, hi_lt⟩]
      exact (hrest_iff l hl i hi_lt (κ ⟨i, hi_lt⟩).val (κ ⟨i, hi_lt⟩).2).mpr hedge
    · -- nrm ((nmA (reconTerms P.1) a).map (ren κL)) = nrm (nmA (reconTerms P.1) b) ↔ s = true
      have hval_D : StrictMono (Fin.val : Fin D.1 → ℕ) := fun _ _ l => l
      have hmap_nrm : ∀ L : Tm (Fin D.1), nrm (L.map (ren Fin.val)) = (nrm L).map (ren Fin.val) :=
        nrm_map_ren_mono hval_D
      have hren_inj : Function.Injective (List.map (ren (Fin.val : Fin D.1 → ℕ))) := by
        intro L₁ L₂ heq
        refine List.map_injective_iff.mpr ?_ heq
        intro ⟨o1, l1⟩ ⟨o2, l2⟩ h'
        simp only [ren, Prod.mk.injEq] at h'
        refine Prod.ext ?_ h'.2
        cases o1 <;> cases o2 <;> simp_all [Fin.ext_iff]
      have hL1 : (nmA (reconTerms P.1) a.val).map (ren fun i => κL.getD i 0) =
          ((nrm (nms v)[a]).map (ren κ)).map (ren Fin.val) := by
        rw [← hrecon_eq_nrm a, ren_comp, ren_comp]
        unfold liftTm
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        obtain ⟨_ | idx, exps⟩ := u
        · rfl
        · have hidx : idx < (seedList P.1).length := reconTerms_seedsLt P.1 a.val _ hu idx rfl
          have hidx' : idx < D.1 := hsdList_len ▸ hidx
          simp [ren, ρ0, hidx, hκL_getD ⟨idx, hidx'⟩]
      have hL2 : nmA (reconTerms P.1) b.val = (nrm (nms v)[b]).map (ren Fin.val) := by
        rw [← hrecon_eq_nrm b, ren_comp]
        have : (Fin.val ∘ ρ0 : Fin (seedList P.1).length → ℕ) = Fin.val := rfl
        rw [this, liftTm_map_val (reconTerms_seedsLt P.1 b.val)]
      rw [hL1, hL2, hmap_nrm, hmap_nrm, hren_inj.eq_iff, nrm_idem]
      -- Now we need: nrm ((nrm (nms v)[a]).map (ren κ)) = nrm (nms v)[b] ↔ s = true
      -- Since Closed D, closed_high gives ρ : Fin D.1 → Iio (ω^ω) and σ extending l on ρ!
      obtain ⟨ρ, hρ, hExt⟩ := closed_high (α := ω ^ (ω : Ordinal.{0})) le_rfl hD
      obtain ⟨σ, hσ, hKσ⟩ := hExt ⟨l, hl⟩
      have h1 : (((nms v)[a]).map (ren ρ)).map (ren σ) = (((nms v)[a]).map (ren κ)).map (ren ρ) := by
        rw [ren_comp, ren_comp]
        exact ren_congr fun t ht k hk => hKσ k (κ k) (hκ1 t ht k hk)
      have h2 : (((nrm (nms v)[a]).map (ren ρ)).map (ren σ)) = ((nrm (nms v)[a]).map (ren κ)).map (ren ρ) := by
        rw [ren_comp, ren_comp]
        exact ren_congr fun t ht k hk => hKσ k (κ k) (hκ1 t (hsub_nrm _ t ht) k hk)
      have hpt_same : pt r h (((nrm (nms v)[a]).map (ren κ)).map (ren ρ)) =
          pt r h (((nms v)[a].map (ren κ)).map (ren ρ)) := by
        rw [← h2, ← h1, ← ext_name r h hσ, ← ext_name r h hσ]
        congr 1
        rw [ren_eq r h hρ, pt_eq_iff, nrm_idem]
      rw [ren_eq r h hρ, pt_eq_iff] at hpt_same
      rw [hpt_same]
      exact hκ2
  exact ⟨hOrd, hBuilt, hCp, hClosed_sd, hMovOk⟩

/-- **Every copy of any pattern `P : JPat n` along any nonempty ordinal `α` lies inside a copy of a
`JClosed` pattern containing `P`.** -/
theorem jClosed_in {α : Ordinal.{w}} [Nonempty (Iio α)] {n : ℕ} (P : JPat n)
    (x : Fin n → (plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (Q : JDat) (e : Fin n → Fin Q.1.1) (y : Fin Q.1.1 → (plus r h).Iter (Iio α)),
      JClosed Q ∧ P.In (toJPat Q) e ∧ JCop r h (toJPat Q) y ∧ y ∘ e = x := by
  obtain ⟨D, v, N, e, y, hD, hN, hIn, hCop, hye⟩ := gen_in r h P x hx
  refine ⟨encodeJPat (gen r h D v N), e, y, gen_jClosed r h D v hD hN, ?_, ?_, hye⟩
  · rwa [toJPat_encodeJPat]
  · rwa [toJPat_encodeJPat]

end GenJClosed


/-! ### 7. Sharpness counterexample: `IsFull ∧ SeedsOrdered ∧ TermsBuilt ∧ IsCp ∧ Closed (seedData)` without `MoversOk` fails to give least copies -/

/-- Exact order rank of the 18 points `s_0, ..., s_8, s_0·ω, ..., s_8·ω`. -/
def ceRank (a : ℕ) : ℕ :=
  if a < 9 then 2 * a else 2 * (a - 9) + 1

/-- Facts for the 18-point sharpness counterexample. -/
def ceFacts : Dat :=
  (18,
    ((List.range 9).flatMap fun i =>
      [((2, i, 0, 0), true), ((3, i, 0, 0), false), ((4, i, 0, 0), true),
       ((4, i + 9, 0, 0), true), ((5, i, i + 9, 0), true)]) ++
    ((List.range 18).flatMap fun a =>
      (List.range 18).map fun b => ((0, a, b, 0), decide (ceRank a < ceRank b))))

/-- One mover implementing `MainMeasMov.one` on the 9 non-seed points `9..17` (`s_i · ω`). -/
def ceMov : List (ℕ × ℕ × Bool) :=
  [(9, 12, true), (12, 14, true), (13, 16, true), (14, 17, true)]

/-- The 18-point sharpness counterexample `JDat`. -/
def cePinned : JDat := (ceFacts, [ceMov])

theorem cePinned_not_jClosed_props :
    IsFull cePinned.1 ∧ SeedsOrdered cePinned.1 ∧ TermsBuilt cePinned.1 ∧
    IsCp cePinned.1 (reconTerms cePinned.1) ∧ Closed (seedData cePinned) := by
  -- First establish the exact syntactic facts of cePinned.1
  have hmem_lt : ∀ a < 18, ∀ b < 18, HasLt cePinned.1 a b (decide (ceRank a < ceRank b)) := by
    intro a ha b hb
    refine ⟨((0, a, b, 0), decide (ceRank a < ceRank b)), ?_, ⟨ha, hb, by change 0 < 18; omega⟩, rfl, rfl, rfl, rfl⟩
    refine List.mem_append_right _ ?_
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩
  have hlt_iff : ∀ a b s, HasLt cePinned.1 a b s ↔ a < 18 ∧ b < 18 ∧ decide (ceRank a < ceRank b) = s := by
    intro a b s
    constructor
    · rintro ⟨f, hmem, hi, h0, h1, h2, hs⟩
      rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨i, -, hi_mem⟩ := List.mem_flatMap.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
        rcases hi_mem with rfl | rfl | rfl | rfl | rfl <;> simp at h0
      · obtain ⟨a', ha', hb⟩ := List.mem_flatMap.mp hm
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        dsimp only at h1 h2 hs
        subst h1; subst h2; subst hs
        exact ⟨List.mem_range.mp ha', List.mem_range.mp hb', rfl⟩
    · rintro ⟨ha, hb, rfl⟩
      exact hmem_lt a ha b hb
  have heq_iff : ∀ a b, HasEq cePinned.1 a b ↔ a < 18 ∧ b < 18 ∧ a = b := by
    intro a b
    rw [HasEq, hlt_iff, hlt_iff]
    constructor
    · rintro ⟨⟨ha, hb, h1⟩, ⟨_, _, h2⟩⟩
      refine ⟨ha, hb, ?_⟩
      simp only [decide_eq_false_iff_not, not_lt] at h1 h2
      have hrank : ceRank a = ceRank b := le_antisymm h2 h1
      unfold ceRank at hrank
      split_ifs at hrank <;> omega
    · rintro ⟨ha, hb, rfl⟩
      exact ⟨⟨ha, hb, by simp⟩, ⟨ha, hb, by simp⟩⟩
  have hvis_iff : ∀ a, IsVisSeed cePinned.1 a ↔ a < 9 := by
    intro a
    constructor
    · rintro ⟨-, ⟨f, hmem, -, h0, h1, -⟩, -, -⟩
      rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨i, hi, hi_mem⟩ := List.mem_flatMap.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
        rcases hi_mem with rfl | rfl | rfl | rfl | rfl
        · dsimp only at h1; rw [← h1]; exact List.mem_range.mp hi
        all_goals simp at h0
      · obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hm
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        simp at h0
    · intro ha
      refine ⟨by change a < 18; omega, ?_, ?_, ?_⟩
      · refine ⟨((2, a, 0, 0), true), List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, by simp⟩),
          ⟨by change a < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
      · refine ⟨((3, a, 0, 0), false), List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, by simp⟩),
          ⟨by change a < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
      · refine ⟨((4, a, 0, 0), true), List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, by simp⟩),
          ⟨by change a < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
  have hcanon_iff : ∀ a, IsCanonSeed cePinned.1 a ↔ a < 9 := by
    intro a
    rw [IsCanonSeed, hvis_iff]
    constructor
    · exact fun h => h.1
    · intro ha
      refine ⟨ha, fun b hb _ heq => ?_⟩
      obtain ⟨_, _, rfl⟩ := (heq_iff b a).mp heq
      omega
  have hcanon_eq : canonSeeds cePinned.1 = List.range 9 := by
    classical
    unfold canonSeeds
    have : cePinned.1.1 = 18 := rfl
    rw [this]
    refine List.ext_getElem ?_ ?_
    · have h1 : ((List.range 18).filter fun a => decide (IsCanonSeed cePinned.1 a)) = List.range 9 := by
        have : ∀ a ∈ List.range 18, decide (IsCanonSeed cePinned.1 a) = decide (a < 9) := fun a _ =>
          Bool.eq_iff_iff.mpr (by simp [hcanon_iff])
        rw [List.filter_congr this]
        decide
      rw [h1]
    · intro i h1 h2
      have h1' : ((List.range 18).filter fun a => decide (IsCanonSeed cePinned.1 a)) = List.range 9 := by
        have : ∀ a ∈ List.range 18, decide (IsCanonSeed cePinned.1 a) = decide (a < 9) := fun a _ =>
          Bool.eq_iff_iff.mpr (by simp [hcanon_iff])
        rw [List.filter_congr this]
        decide
      simp [h1']
  have hrank_eq : ∀ i < 9, seedRank cePinned.1 i = i := by
    intro i hi
    classical
    unfold seedRank
    rw [hcanon_eq]
    have : ∀ b ∈ List.range 9, decide (HasLt cePinned.1 b i true) = decide (b < i) := by
      intro b hb
      have hbl : b < 9 := List.mem_range.mp hb
      refine Bool.eq_iff_iff.mpr ?_
      rw [decide_eq_true_iff, decide_eq_true_iff, hlt_iff]
      simp [ceRank, hbl, hi]
      omega
    rw [List.filter_congr this]
    have : ((List.range 9).filter fun b => decide (b < i)) = List.range i := by
      interval_cases i <;> decide
    rw [this, List.length_range]
  have hseedAt_eq : ∀ i < 9, seedAt cePinned.1 i = i := by
    intro i hi
    classical
    unfold seedAt
    rw [hcanon_eq]
    have : ∀ a ∈ List.range 9, decide (seedRank cePinned.1 a = i) = decide (a = i) := fun a ha =>
      Bool.eq_iff_iff.mpr (by simp [hrank_eq a (List.mem_range.mp ha)])
    rw [List.filter_congr this]
    have : ((List.range 9).filter fun a => decide (a = i)) = [i] := by
      interval_cases i <;> decide
    simp [this]
  have hseedList_eq : seedList cePinned.1 = List.range 9 := by
    classical
    unfold seedList
    rw [hcanon_eq, List.length_range]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [hseedAt_eq i (by simpa using h2)]
  -- 1. IsFull cePinned.1
  have hFull : IsFull cePinned.1 := by
    rw [isFull_iff]
    have hIndAll : ∀ a : Fin 18, (.ind a, true) ∈ patx cePinned.1 := by
      intro a
      by_cases ha : a.val < 9
      · refine mem_patx.mpr ⟨((4, a.val, 0, 0), true),
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨a.val, List.mem_range.mpr ha, by simp⟩),
          ⟨a.2, by change 0 < 18; omega, by change 0 < 18; omega⟩, ?_⟩
        rfl
      · have ha' : a.val - 9 < 9 := by omega
        refine mem_patx.mpr ⟨((4, (a.val - 9) + 9, 0, 0), true),
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨a.val - 9, List.mem_range.mpr ha', by simp⟩),
          ⟨by change (a.val - 9) + 9 < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, ?_⟩
        refine Prod.ext ?_ rfl
        have haeq : (a.val - 9) + 9 = a.val := by omega
        unfold factx
        simp [haeq]
    refine ⟨fun a => .ind a (hIndAll a), fun a b _ _ _ => ?_⟩
    refine ⟨decide (ceRank a.val < ceRank b.val), mem_patx.mpr ⟨((0, a.val, b.val, 0), decide (ceRank a.val < ceRank b.val)),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨a.val, List.mem_range.mpr a.2,
        List.mem_map.mpr ⟨b.val, List.mem_range.mpr b.2, rfl⟩⟩),
      ⟨a.2, b.2, by change 0 < 18; omega⟩, rfl⟩⟩
  -- 2. SeedsOrdered cePinned.1
  have hOrd : SeedsOrdered cePinned.1 := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hcanon_eq, List.length_range] at hi
      rw [hseedAt_eq i hi, hcanon_eq]
      exact ⟨List.mem_range.mpr hi, hrank_eq i hi⟩
    · rw [hcanon_eq, List.length_range] at hi
      rw [hseedAt_eq i (by omega), hseedAt_eq (i + 1) (by omega)]
      refine (hlt_iff i (i + 1) true).mpr ⟨by omega, by omega, ?_⟩
      simp [ceRank, show i < 9 by omega, show i + 1 < 9 by omega]
  -- 3. reconTerms cePinned.1 = exact expected terms for 0..17
  have hnoSum : ∀ a b c, ¬ HasSum cePinned.1 a b c := by
    rintro a b c ⟨f, hmem, -, h0, -⟩
    rcases List.mem_append.mp hmem with hm | hm
    · obtain ⟨i, -, hi_mem⟩ := List.mem_flatMap.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl <;> simp at h0
    · obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp at h0
  have hnoOne : ∀ a, ¬ HasOne cePinned.1 a true := by
    rintro a ⟨f, hmem, -, h0, -, hs⟩
    rcases List.mem_append.mp hmem with hm | hm
    · obtain ⟨i, -, hi_mem⟩ := List.mem_flatMap.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl <;> simp at h0 hs
    · obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp at h0
  have hrecon_sd : ∀ i < 9, (recon cePinned.1 1).getD i none = some [(some i, [])] := by
    intro i hi
    classical
    have hl : i < (recon cePinned.1 1).length := by rw [recon_length]; change i < 18; omega
    rw [List.getD_eq_getElem _ _ hl]
    simp only [recon, reconStep, List.getElem_map, List.getElem_range]
    unfold reconOne
    have h0 : (List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD i none = none := by
      simp [List.getD_eq_getElem?_getD, show i < cePinned.1.1 by change i < 18; omega]
    rw [h0, if_neg (hnoSum i i i), if_neg (hnoOne i), hseedList_eq]
    have hfilt : ((List.range (List.range 9).length).filter fun k => decide ((List.range 9).getD k 0 = i)) = [i] := by
      interval_cases i <;> decide
    simp only [hfilt, List.head?_cons]
  have hrecon_mul : ∀ i < 9, (recon cePinned.1 2).getD (i + 9) none = some [(some i, [0])] := by
    intro i hi
    classical
    have hl : i + 9 < (recon cePinned.1 2).length := by rw [recon_length]; change i + 9 < 18; omega
    rw [List.getD_eq_getElem _ _ hl]
    change (reconStep cePinned.1 (seedList cePinned.1) (recon cePinned.1 1))[i + 9]'(by simp [reconStep]; change i + 9 < 18; omega) = _
    simp only [reconStep, List.getElem_map, List.getElem_range]
    unfold reconOne
    -- At step 1, i + 9 is still none
    have h1_none : (recon cePinned.1 1).getD (i + 9) none = none := by
      have hl1 : i + 9 < (recon cePinned.1 1).length := by rw [recon_length]; change i + 9 < 18; omega
      rw [List.getD_eq_getElem _ _ hl1]
      change (reconStep cePinned.1 (seedList cePinned.1) (recon cePinned.1 0))[i + 9]'(by simp [reconStep]; change i + 9 < 18; omega) = _
      simp only [reconStep, List.getElem_map, List.getElem_range, recon]
      unfold reconOne
      have h0 : (List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD (i + 9) none = none := by
        simp [List.getD_eq_getElem?_getD, show i + 9 < cePinned.1.1 by change i + 9 < 18; omega]
      rw [h0, if_neg (hnoSum _ _ _), if_neg (hnoOne _), hseedList_eq]
      have hsd_none : ((List.range (List.range 9).length).filter fun k => decide ((List.range 9).getD k 0 = i + 9)).head? = none := by
        rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
        intro k hk
        simp only [List.length_range, List.mem_range] at hk
        simp [List.getD_eq_getElem?_getD, hk]
        omega
      rw [hsd_none]
      have heq_none : ((List.range cePinned.1.1).filter fun b =>
          decide (((List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD b none).isSome = true ∧ HasEq cePinned.1 b (i + 9))).head? = none := by
        rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
        intro b hb
        simp [List.getD_eq_getElem?_getD, List.mem_range.mp hb]
      rw [heq_none]
      have hmul_none : (cePinned.1.2.filter fun f =>
          decide (In cePinned.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = i + 9 ∧
            ((List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD f.1.2.1 none).isSome = true)).head? = none := by
        rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
        intro f _
        simp only [decide_eq_true_eq, not_and]
        intro hIn _ _ _
        simp [List.getD_eq_getElem?_getD, hIn.1]
      rw [hmul_none]
      have hsum_none : (cePinned.1.2.filter fun f =>
          decide (In cePinned.1.1 f.1 ∧ f.2 = true ∧ f.1.1 = 1 ∧ f.1.2.2.2 = i + 9 ∧
            ((List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD f.1.2.1 none).isSome = true ∧
            ((List.replicate cePinned.1.1 (none : Option (Tm ℕ))).getD f.1.2.2.1 none).isSome = true)).head? = none := by
        rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
        intro f _
        simp only [decide_eq_true_eq, not_and]
        intro hIn _ _ _
        simp [List.getD_eq_getElem?_getD, hIn.1]
      rw [hsum_none]
    rw [h1_none, if_neg (hnoSum _ _ _), if_neg (hnoOne _), hseedList_eq]
    have hsd_none : ((List.range (List.range 9).length).filter fun k => decide ((List.range 9).getD k 0 = i + 9)).head? = none := by
      rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
      intro k hk
      simp only [List.length_range, List.mem_range] at hk
      simp [List.getD_eq_getElem?_getD, hk]; omega
    rw [hsd_none]
    have heq_none : ((List.range cePinned.1.1).filter fun b =>
        decide (((recon cePinned.1 1).getD b none).isSome = true ∧ HasEq cePinned.1 b (i + 9))).head? = none := by
      rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
      intro b _
      simp only [decide_eq_true_eq, not_and]
      intro hsome heq
      obtain ⟨_, _, rfl⟩ := (heq_iff b (i + 9)).mp heq
      rw [h1_none] at hsome
      exact Bool.false_ne_true hsome
    rw [heq_none]
    -- Now the mul filter finds ((5, i, i + 9, 0), true)!
    have hmul_mem : ((5, i, i + 9, 0), true) ∈ cePinned.1.2.filter fun f =>
        decide (In cePinned.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = i + 9 ∧
          ((recon cePinned.1 1).getD f.1.2.1 none).isSome = true) := by
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩),
        ⟨by change i < 18; omega, by change i + 9 < 18; omega, by change 0 < 18; omega⟩,
        rfl, le_rfl, rfl, by rw [hrecon_sd i hi]; rfl⟩
    cases hhd : (cePinned.1.2.filter fun f =>
        decide (In cePinned.1.1 f.1 ∧ f.2 = true ∧ 5 ≤ f.1.1 ∧ f.1.2.2.1 = i + 9 ∧
          ((recon cePinned.1 1).getD f.1.2.1 none).isSome = true)).head? with
    | none => exact absurd hmul_mem (by rw [List.head?_eq_none_iff.mp hhd]; exact List.not_mem_nil)
    | some f =>
      have hfmem := List.mem_filter.mp (List.mem_of_mem_head? hhd)
      have hf := of_decide_eq_true hfmem.2
      rcases List.mem_append.mp hfmem.1 with hm | hm
      · obtain ⟨k, hk, hk_mem⟩ := List.mem_flatMap.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        rcases hk_mem with rfl | rfl | rfl | rfl | rfl
        any_goals (dsimp only at hf; omega)
        dsimp only at hf
        have hki : k = i := by omega
        subst hki
        dsimp only
        rw [hrecon_sd k (List.mem_range.mp hk)]
        simp [mulN, mj, nrm, MainMeasSum.put, nf, MainMeasCalc.norm, MainMeasCalc.put]
      · obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hm
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        dsimp only at hf; omega
  have hrecon_all : ∀ a < 18, (recon cePinned.1 cePinned.1.1).getD a none =
      some (if a < 9 then [(some a, [])] else [(some (a - 9), [0])]) := by
    intro a ha
    by_cases h9 : a < 9
    · simp only [h9, ↓reduceIte]
      exact recon_le (show 1 ≤ cePinned.1.1 by decide) ha (hrecon_sd a h9)
    · simp only [h9, ↓reduceIte]
      have h1 := recon_le (show 2 ≤ cePinned.1.1 by decide) (show a - 9 + 9 < cePinned.1.1 by change a - 9 + 9 < 18; omega) (hrecon_mul (a - 9) (by omega))
      rwa [show a - 9 + 9 = a by omega] at h1
  have hBuilt : TermsBuilt cePinned.1 := by
    intro a ha
    rw [hrecon_all a ha]; rfl
  -- 4. IsCp cePinned.1 (reconTerms cePinned.1)
  have hCp : IsCp cePinned.1 (reconTerms cePinned.1) := by
    have hnm : ∀ a < 18, nmA (reconTerms cePinned.1) a =
        if a < 9 then [(some a, [])] else [(some (a - 9), [0])] := fun a ha =>
      nmA_reconTerms ha (hrecon_all a ha)
    intro f hf hi
    rcases List.mem_append.mp hf with hm | hm
    · obtain ⟨i, hi9, hi_mem⟩ := List.mem_flatMap.mp hm
      have hi9' : i < 9 := List.mem_range.mp hi9
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl
      · simp [Tst, Test, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
      · simp [Tst, Test, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
      · simp [Tst, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
      · simp [Tst, hnm (i + 9) (by omega), show ¬ (i + 9 < 9) by omega, nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
      · simp [Tst, hnm i (by omega), hnm (i + 9) (by omega), hi9', show ¬ (i + 9 < 9) by omega,
          mulN, mj, nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
    · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hm
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      have ha' : a < 18 := List.mem_range.mp ha
      have hb'' : b < 18 := List.mem_range.mp hb'
      simp only [Tst, Test, show (0 : ℕ) < 4 by decide, ↓reduceIte, hnm a ha', hnm b hb'']
      have hcmp : cmp (if a < 9 then [(some a, [])] else [(some (a - 9), [0])])
          (if b < 9 then [(some b, [])] else [(some (b - 9), [0])]) = decide (ceRank a < ceRank b) := by
        interval_cases a <;> interval_cases b <;> decide
      rw [hcmp]
  -- 5. Closed (seedData cePinned)
  have hClosed_sd : Closed (seedData cePinned) := by
    have hrest_nil : restrictMover cePinned.1 (seedList cePinned.1) ceMov = [] := by
      classical
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      obtain ⟨hi, hj, a, ha, b, hb, hea, _, hmem⟩ := mem_restrictMover.mp hp
      rw [hseedList_eq, List.length_range] at hi
      have hsi : (seedList cePinned.1).getD p.1 0 = p.1 := by
        rw [hseedList_eq]; simp [List.getD_eq_getElem?_getD, hi]
      have ha9 : a < 9 := by
        rcases hea with rfl | heq
        · rwa [hsi]
        · obtain ⟨_, _, h1⟩ := (heq_iff _ _).mp heq
          rw [hsi] at h1; omega
      simp only [ceMov, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
    have hsd_eq : seedData cePinned = (9, [[]]) := by
      refine Prod.ext ?_ ?_
      · change (seedList cePinned.1).length = 9
        rw [hseedList_eq, List.length_range]
      · change [restrictMover cePinned.1 (seedList cePinned.1) ceMov] = [[]]
        rw [hrest_nil]
    rw [hsd_eq]
    refine ⟨List.replicate 8 0, mem_box.mpr ⟨by simp, fun x hx => by simp [List.mem_replicate.mp hx]⟩,
      ⟨by simp, fun i hi => .inl (by have hi8 : i < 8 := hi; interval_cases i <;> decide), fun l hl p hp => ?_⟩⟩
    obtain rfl := List.mem_singleton.mp hl
    exact absurd hp List.not_mem_nil
  exact ⟨hFull, hOrd, hBuilt, hCp, hClosed_sd⟩

section Sharpness
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Sharpness theorem**: along every infinite ordinal `α ≥ ω`, `toJPat cePinned` has a copy
yet NO pointwise-least copy, even though `cePinned` satisfies `IsFull`, `SeedsOrdered`,
`TermsBuilt`, `IsCp`, and `Closed (seedData cePinned)`. -/
theorem sharpness_counterexample {α : Ordinal.{w}} (hα : ω ≤ α) :
    (∃ y : Fin cePinned.1.1 → (plus r h).Iter (Iio α), JCop r h (toJPat cePinned) y) ∧
    ¬ ∃ y : Fin cePinned.1.1 → (plus r h).Iter (Iio α), JCop r h (toJPat cePinned) y ∧
      ∀ z, JCop r h (toJPat cePinned) z → ∀ a, y a ≤ z a := by
  obtain ⟨_, hOrd, hBuilt, hCp, _⟩ := cePinned_not_jClosed_props
  obtain ⟨⟨ρ0, hρ0, hExt0⟩, hNoLeast⟩ := MainMeasMov.one_mover hα
  -- Helper: characterize copies of toJPat cePinned via copies of MainMeasMov.one
  have hcopy_iff : ∀ y : Fin cePinned.1.1 → (plus r h).Iter (Iio α),
      JCop r h (toJPat cePinned) y ↔
      ∃ ρ : Fin 9 → Iio α, StrictMono ρ ∧ Ext MainMeasMov.one ρ ∧
        y = fun a => pt r h (if h9 : a.val < 9 then [(some (ρ ⟨a.val, h9⟩), [])]
                              else [(some (ρ ⟨a.val - 9, by have : a.val < 18 := a.2; omega⟩), [0])]) := by
    intro y
    constructor
    · rintro ⟨H, M⟩
      -- Extract ρ : Fin 9 → Iio α from the 9 visible seeds
      have hsd_ex : ∀ i : Fin 9, ∃ j : Iio α, y ⟨i.val, by change i.val < 18; omega⟩ = (plus r h).seed j := by
        intro i
        have hvis : IsVisSeed cePinned.1 i.val := by
          refine ⟨by change i.val < 18; omega, ?_, ?_, ?_⟩
          · exact ⟨((2, i.val, 0, 0), true), List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2, by simp⟩),
              ⟨by change i.val < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
          · exact ⟨((3, i.val, 0, 0), false), List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2, by simp⟩),
              ⟨by change i.val < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
          · exact ⟨((4, i.val, 0, 0), true), List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2, by simp⟩),
              ⟨by change i.val < 18; omega, by change 0 < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl⟩
        exact isVisSeed_seed r h H hvis
      choose ρ hρ_eq using hsd_ex
      have hρ : StrictMono ρ := by
        intro i j hij
        have hlt : HasLt cePinned.1 i.val j.val true := by
          refine ⟨((0, i.val, j.val, 0), true), List.mem_append_right _ ?_,
            ⟨by change i.val < 18; omega, by change j.val < 18; omega, by change 0 < 18; omega⟩, rfl, rfl, rfl, rfl⟩
          have heq : decide (ceRank i.val < ceRank j.val) = true := by
            simp [ceRank, i.2, j.2]; exact Fin.lt_def.mp hij
          exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr (by omega),
            List.mem_map.mpr ⟨j.val, List.mem_range.mpr (by omega), by rw [heq]⟩⟩
        obtain ⟨_, _, hlt_y⟩ := fact_lt_of_hasLt r h H hlt
        have hys : (plus r h).seed (ρ i) < (plus r h).seed (ρ j) := by
          rw [← hρ_eq i, ← hρ_eq j]; exact hlt_y.mpr rfl
        exact (plus r h).seed_strict.lt_iff_lt.mp hys
      have hmul_eq : ∀ i : Fin 9, y ⟨i.val + 9, by change i.val + 9 < 18; omega⟩ = pt r h [(some (ρ i), [0])] := by
        intro i
        have hfm : ((5, i.val, i.val + 9, 0), true) ∈ cePinned.1.2 :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2, by simp⟩)
        have hmi := fact_mul_of_mem r h H hfm ⟨by change i.val < 18; omega, by change i.val + 9 < 18; omega, by change 0 < 18; omega⟩ rfl le_rfl
        dsimp only at hmi
        rw [hρ_eq i, ← pt_seed, imul_name] at hmi
        simpa [mulN, mj, nrm, MainMeasSum.put, nf, MainMeasCalc.norm, MainMeasCalc.put] using hmi.symm
      have ey : y = fun a => pt r h (if h9 : a.val < 9 then [(some (ρ ⟨a.val, h9⟩), [])]
                                      else [(some (ρ ⟨a.val - 9, by have : a.val < 18 := a.2; omega⟩), [0])]) := by
        funext a
        by_cases h9 : a.val < 9
        · simp only [h9, ↓reduceDIte]
          rw [pt_seed]; exact hρ_eq ⟨a.val, h9⟩
        · simp only [h9, ↓reduceDIte]
          have := hmul_eq ⟨a.val - 9, by have : a.val < 18 := a.2; omega⟩
          convert this using 2; exact Fin.ext (by dsimp only; omega)
      have hExt : Ext MainMeasMov.one ρ := by
        intro _
        obtain ⟨σ, hσ, K⟩ := M _ (List.mem_map_of_mem (List.mem_singleton.mpr rfl))
        refine ⟨σ, hσ, fun i j hij => ?_⟩
        have hq_mem : (i.val + 9, j.val + 9, true) ∈ ceMov := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ceMov]
        have hq := (K (⟨i.val + 9, by change i.val + 9 < 18; omega⟩, ⟨j.val + 9, by change j.val + 9 < 18; omega⟩, true) (mem_toJPat_mov.mpr hq_mem)).mpr rfl
        dsimp only at hq
        rw [hmul_eq i, hmul_eq j, ext_name, pt_eq_iff] at hq
        simp only [List.map_singleton, ren, Option.map_some, nrm, MainMeasSum.put, List.foldr, nf, MainMeasCalc.norm,
          List.cons.injEq, Prod.mk.injEq, Option.some.injEq, and_true] at hq
        exact hq
      exact ⟨ρ, hρ, hExt, ey⟩
    · rintro ⟨ρ, hρ, hExt, rfl⟩
      have hval : StrictMono (Fin.val : Fin 9 → ℕ) := fun _ _ l => l
      let K : Fin 18 → Tm (Fin 9) := fun a =>
        if h9 : a.val < 9 then [(some ⟨a.val, h9⟩, [])] else [(some ⟨a.val - 9, by omega⟩, [0])]
      let v0 : List (Tm ℕ) := (List.range 18).map fun a =>
        if a < 9 then [(some a, [])] else [(some (a - 9), [0])]
      have hcp_v0 : IsCp cePinned.1 v0 := by
        have hnm : ∀ a < 18, nmA v0 a =
            if a < 9 then [(some a, [])] else [(some (a - 9), [0])] := by
          intro a ha
          simp only [nmA, v0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
            Option.map_some, Option.getD_some]
        intro f hf hi
        rcases List.mem_append.mp hf with hm | hm
        · obtain ⟨i, hi9, hi_mem⟩ := List.mem_flatMap.mp hm
          have hi9' : i < 9 := List.mem_range.mp hi9
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
          rcases hi_mem with rfl | rfl | rfl | rfl | rfl
          · simp [Tst, Test, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
          · simp [Tst, Test, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
          · simp [Tst, hnm i (by omega), hi9', nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
          · simp [Tst, hnm (i + 9) (by omega), show ¬ (i + 9 < 9) by omega, nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
          · simp [Tst, hnm i (by omega), hnm (i + 9) (by omega), hi9', show ¬ (i + 9 < 9) by omega,
              mulN, mj, nrm, MainMeasSum.put, nf, MainMeasCalc.norm]
        · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hm
          obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
          have ha' : a < 18 := List.mem_range.mp ha
          have hb'' : b < 18 := List.mem_range.mp hb'
          simp only [Tst, Test, show (0 : ℕ) < 4 by decide, ↓reduceIte, hnm a ha', hnm b hb'']
          have hcmp : cmp (if a < 9 then [(some a, [])] else [(some (a - 9), [0])])
              (if b < 9 then [(some b, [])] else [(some (b - 9), [0])]) = decide (ceRank a < ceRank b) := by
            interval_cases a <;> interval_cases b <;> decide
          rw [hcmp]
      have hcop_nat : Cop r h (patx cePinned.1) (pts r h cePinned.1.1 v0) :=
        (isCp_iff r h cePinned.1 v0).mp hcp_v0
      have hpts_eq : pts r h cePinned.1.1 v0 = fun a => pt r h ((K a).map (ren Fin.val)) := by
        funext a
        have ha : a.val < 18 := a.2
        simp only [pts, nmA, v0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
          Option.map_some, Option.getD_some, K]
        split_ifs <;> rfl
      have htarget_eq : (fun a : Fin cePinned.1.1 =>
          pt r h (if h9 : a.val < 9 then [(some (ρ ⟨a.val, h9⟩), [])]
                  else [(some (ρ ⟨a.val - 9, by have : a.val < 18 := a.2; omega⟩), [0])])) =
          fun a => pt r h ((K a).map (ren ρ)) := by
        funext a
        simp only [K]
        split_ifs <;> rfl
      constructor
      · rw [htarget_eq]
        rw [hpts_eq] at hcop_nat
        exact ((alk_names r h hval K).symm.trans (alk_names r h hρ K)).copy (in_all cePinned.1) hcop_nat
      · intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        obtain rfl := List.mem_singleton.mp hl
        obtain ⟨σ, hσ, hKσ⟩ := hExt ()
        refine ⟨σ, hσ, fun q hq => ?_⟩
        have hmem := mem_toJPat_mov.mp hq
        simp only [ceMov, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have e1 : q.1 = ⟨9, by decide⟩ := Fin.ext h1
          have e2 : q.2.1 = ⟨12, by decide⟩ := Fin.ext h2
          rw [e1, e2, h3]
          simp only [show ¬ (9 < 9) by decide, show ¬ (12 < 9) by decide, ↓reduceDIte, ext_name,
            List.map_singleton, ren, Option.map_some, iff_true]
          exact congrArg (fun x => pt r h [(some x, [0])]) (hKσ 0 3 (.inl ⟨rfl, rfl⟩))
        · have e1 : q.1 = ⟨12, by decide⟩ := Fin.ext h1
          have e2 : q.2.1 = ⟨14, by decide⟩ := Fin.ext h2
          rw [e1, e2, h3]
          simp only [show ¬ (12 < 9) by decide, show ¬ (14 < 9) by decide, ↓reduceDIte, ext_name,
            List.map_singleton, ren, Option.map_some, iff_true]
          exact congrArg (fun x => pt r h [(some x, [0])]) (hKσ 3 5 (.inr (.inl ⟨rfl, rfl⟩)))
        · have e1 : q.1 = ⟨13, by decide⟩ := Fin.ext h1
          have e2 : q.2.1 = ⟨16, by decide⟩ := Fin.ext h2
          rw [e1, e2, h3]
          simp only [show ¬ (13 < 9) by decide, show ¬ (16 < 9) by decide, ↓reduceDIte, ext_name,
            List.map_singleton, ren, Option.map_some, iff_true]
          exact congrArg (fun x => pt r h [(some x, [0])]) (hKσ 4 7 (.inr (.inr (.inl ⟨rfl, rfl⟩))))
        · have e1 : q.1 = ⟨14, by decide⟩ := Fin.ext h1
          have e2 : q.2.1 = ⟨17, by decide⟩ := Fin.ext h2
          rw [e1, e2, h3]
          simp only [show ¬ (14 < 9) by decide, show ¬ (17 < 9) by decide, ↓reduceDIte, ext_name,
            List.map_singleton, ren, Option.map_some, iff_true]
          exact congrArg (fun x => pt r h [(some x, [0])]) (hKσ 5 8 (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  refine ⟨⟨_, (hcopy_iff _).mpr ⟨ρ0, hρ0, hExt0, rfl⟩⟩, ?_⟩
  rintro ⟨y, hy, hleast⟩
  obtain ⟨ρ, hρ, hExt, rfl⟩ := (hcopy_iff y).mp hy
  refine hNoLeast ⟨ρ, ⟨hρ, hExt⟩, fun ρ' hρ' hExt' i => ?_⟩
  have hle := hleast _ ((hcopy_iff _).mpr ⟨ρ', hρ', hExt', rfl⟩) ⟨i.val, by change i.val < 18; omega⟩
  simp only [i.2, ↓reduceDIte, pt_seed] at hle
  exact (plus r h).seed_strict.le_iff_le.mp hle

end Sharpness

#print axioms jClosed_primrec
#print axioms jClosed_copy
#print axioms jClosed_least
#print axioms jClosed_along
#print axioms jClosed_high
#print axioms jClosed_occA
#print axioms gen_jClosed
#print axioms jClosed_in
#print axioms cePinned_not_jClosed_props
#print axioms sharpness_counterexample

end LogicUnity.CrossRepo.GeminiMeasBothClosedTest
