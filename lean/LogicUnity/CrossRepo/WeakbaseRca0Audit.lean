import LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter

namespace LogicUnity.CrossRepo.WeakbaseRca0Audit

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed (Valid)
open RawCallOrder (rawStep)
open UnitForestOrdinalFreeReversal
  (Desc NoteLess ForestLess Labelled tick label tick_primitive label_primitive
   pullState pull pullLabel seek pushIndex push
   no_chain_iff no_labelled_chain_iff)
open UnitForestPrimitiveRawEmitter
  (Requests Scheduled takeHead advance advance_primitive planned schedule
   rawAt rawLabel raw_oracle_reduction emitU emitU_primitive packet_primitive)
open UnitForestCompressedPrimitive (reifC reifC_primitive)
open UnitForestNumericCalls (edgeCode)

/-! ## 1. The complete `WEAKBASE` implication chain -/

/-- A valid literal raw execution path starting from a valid pattern. -/
def RawPath (p : ℕ → Pat) (l : ℕ → ℕ) : Prop :=
  Valid (p 0) ∧ ∀ n, rawStep (p n) (l n) = some (p (n + 1))

def NoInfiniteRawPath : Prop := ¬ ∃ p l, RawPath p l
def NoInfiniteNoteLess : Prop := ¬ ∃ a, Desc NoteLess a
def NoInfiniteLabelledUnitForest : Prop := ¬ ∃ a l, Labelled a l
def NoInfiniteUnitForest : Prop := ¬ ∃ a, Desc ForestLess a

theorem raw_path_of_noteLess {a : ℕ → ℕ} (h : Desc NoteLess a) :
    RawPath (rawAt a) (rawLabel a) :=
  raw_oracle_reduction h

theorem no_noteLess_of_no_raw_path (h : NoInfiniteRawPath) : NoInfiniteNoteLess := by
  rintro ⟨a, ha⟩
  exact h ⟨rawAt a, rawLabel a, raw_path_of_noteLess ha⟩

theorem no_labelled_iff_no_noteLess :
    NoInfiniteLabelledUnitForest ↔ NoInfiniteNoteLess :=
  no_labelled_chain_iff

theorem no_forest_iff_no_noteLess :
    NoInfiniteUnitForest ↔ NoInfiniteNoteLess :=
  no_chain_iff

theorem no_labelled_of_no_raw_path (h : NoInfiniteRawPath) :
    NoInfiniteLabelledUnitForest :=
  no_labelled_iff_no_noteLess.2 (no_noteLess_of_no_raw_path h)

theorem no_forest_of_no_raw_path (h : NoInfiniteRawPath) :
    NoInfiniteUnitForest :=
  no_forest_iff_no_noteLess.2 (no_noteLess_of_no_raw_path h)

/-- Combined `WEAKBASE` implication chain from A-R1201–1202 and A-R1184. -/
theorem weakbase_chain :
    (NoInfiniteRawPath → NoInfiniteNoteLess) ∧
    (NoInfiniteLabelledUnitForest ↔ NoInfiniteNoteLess) ∧
    (NoInfiniteUnitForest ↔ NoInfiniteNoteLess) :=
  ⟨no_noteLess_of_no_raw_path, no_labelled_iff_no_noteLess, no_forest_iff_no_noteLess⟩

/-! ## 2. Oracle-relative primitive recursiveness (`Δ₁⁰`-comprehension audit)

We certify that every sequence transformation (`pullState`, `pull`, `pullLabel`,
`seek`, `planned`, `schedule`, `rawAt`, `rawLabel`) factors through a purely
`Primrec` function of a finite oracle prefix `hist : List ℕ`, with an explicit
linear bound on the required prefix length. This is the exact Lean witness
that in `RCA₀` each output sequence exists by `Δ₁⁰`-comprehension from the
input sequence. -/

private theorem getD_map_range (a : ℕ → ℕ) {i M : ℕ} (hi : i < M) :
    ((List.range M).map a).getD i 0 = a i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-! ### 2a. Forward direction (`pullState`, `pull`, `pullLabel`) -/

def pullStateFin (hist : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (reifC (hist.getD 0 0), 0)
  | n + 1 =>
    let s := pullStateFin hist n
    tick (hist.getD (s.2 + 1) 0) s

def pullFin (hist : List ℕ) (n : ℕ) : ℕ := (pullStateFin hist n).1

def pullLabelFin (hist : List ℕ) (n : ℕ) : ℕ :=
  let s := pullStateFin hist n
  label (hist.getD (s.2 + 1) 0) s

theorem pullStateFin_primitive : Primrec₂ pullStateFin := by
  have base : Primrec (fun x : List ℕ × ℕ => (reifC (x.1.getD 0 0), (0 : ℕ))) :=
    Primrec.pair
      (reifC_primitive.comp ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)))
      (Primrec.const 0)
  have step : Primrec₂ (fun (x : List ℕ × ℕ) (p : ℕ × (ℕ × ℕ)) =>
      tick (x.1.getD (p.2.2 + 1) 0) p.2) := by
    have s := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ) (β := ℕ × (ℕ × ℕ)))
    have idx := Primrec.succ.comp (Primrec.snd.comp s)
    have val := (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) idx
    exact (tick_primitive.comp val s).to₂
  exact (Primrec.of_eq (Primrec.nat_rec' Primrec.snd base step)
    (g := fun x : List ℕ × ℕ => pullStateFin x.1 x.2)
    (fun ⟨hist, n⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only [pullStateFin] at ih ⊢; rw [ih])).to₂

theorem pullFin_primitive : Primrec₂ pullFin :=
  (Primrec.fst.comp (pullStateFin_primitive.comp Primrec.fst Primrec.snd)).to₂

theorem pullLabelFin_primitive : Primrec₂ pullLabelFin := by
  have s := pullStateFin_primitive.comp Primrec.fst Primrec.snd
  have idx := Primrec.succ.comp (Primrec.snd.comp s)
  have val := (Primrec.list_getD 0).comp Primrec.fst idx
  exact (label_primitive.comp val s).to₂

theorem pullState_snd_le (a : ℕ → ℕ) : ∀ n, (pullState a n).2 ≤ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := pullState_snd_le a n
    dsimp only [pullState, tick]
    split <;> omega

theorem pullStateFin_eq (a : ℕ → ℕ) : ∀ n M, n < M →
    pullStateFin ((List.range M).map a) n = pullState a n
  | 0, M, hM => by
    simp only [pullStateFin, pullState, getD_map_range a hM]
  | n + 1, M, hM => by
    have ih := pullStateFin_eq a n M (by omega)
    have hb : (pullState a n).2 + 1 < M := by
      have := pullState_snd_le a n; omega
    simp only [pullStateFin, pullState, ih, getD_map_range a hb]

theorem pullFin_eq (a : ℕ → ℕ) {n M : ℕ} (hM : n < M) :
    pullFin ((List.range M).map a) n = pull a n := by
  simp only [pullFin, pull, pullStateFin_eq a n M hM]

theorem pullLabelFin_eq (a : ℕ → ℕ) {n M : ℕ} (hM : n + 1 < M) :
    pullLabelFin ((List.range M).map a) n = pullLabel a n := by
  have hb : (pullState a n).2 + 1 < M := by
    have := pullState_snd_le a n; omega
  simp only [pullLabelFin, pullLabel, pullStateFin_eq a n M (by omega), getD_map_range a hb]

/-! ### 2b. Reverse direction (`seekFin`, `seekFin_eq`) -/

def seekFin (hist : List ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i =>
    if UnitForestCompressedPrimitive.lessC
        (UnitForestCompressedPrimitive.normC (hist.getD (i + 1) 0))
        (UnitForestCompressedPrimitive.normC (hist.getD i 0))
    then i + 1
    else seekFin hist fuel (i + 1)

theorem seekFin_bounded (hist : List ℕ) : ∀ fuel i,
    i ≤ seekFin hist fuel i ∧ seekFin hist fuel i ≤ i + fuel := by
  intro fuel
  induction fuel with
  | zero => intro i; simp [seekFin]
  | succ fuel ih =>
    intro i
    have base := ih (i + 1)
    unfold seekFin
    split <;> omega

theorem seekFin_eq (a : ℕ → ℕ) : ∀ fuel i M, i + fuel < M →
    seekFin ((List.range M).map a) fuel i = seek a fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i M _; rfl
  | succ fuel ih =>
    intro i M hM
    unfold seekFin seek
    rw [getD_map_range a (by omega : i + 1 < M), getD_map_range a (by omega : i < M)]
    split
    · rfl
    · exact ih (i + 1) M (by omega)

def seekStep (hist : List ℕ) (start : ℕ) (s : Option ℕ) (offset : ℕ) : Option ℕ :=
  match s with
  | some r => some r
  | none =>
    let j := start + offset
    if UnitForestCompressedPrimitive.lessC
        (UnitForestCompressedPrimitive.normC (hist.getD (j + 1) 0))
        (UnitForestCompressedPrimitive.normC (hist.getD j 0))
    then some (j + 1)
    else none

theorem seekFold_eq (hist : List ℕ) : ∀ (fuel start : ℕ),
    ((List.range fuel).foldl (seekStep hist start) none).getD (start + fuel) =
      seekFin hist fuel start := by
  intro fuel
  induction fuel with
  | zero => intro start; simp [seekFin]
  | succ fuel ih =>
    intro start
    have hrange : List.range (fuel + 1) = 0 :: (List.range fuel).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldl_cons, List.foldl_map]
    by_cases hc :
        UnitForestCompressedPrimitive.lessC
            (UnitForestCompressedPrimitive.normC (hist.getD (start + 1) 0))
            (UnitForestCompressedPrimitive.normC (hist.getD start 0)) = true
    · have h0 : seekStep hist start none 0 = some (start + 1) := by
        unfold seekStep; simp only [add_zero, hc, ↓reduceIte]
      have hstay : ∀ (l : List ℕ) (r : ℕ),
          l.foldl (fun s k => seekStep hist start s (k + 1)) (some r) = some r := by
        intro l r; induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.foldl_cons, seekStep]; exact ihx
      rw [h0, hstay]
      unfold seekFin; simp only [hc, ↓reduceIte, Option.getD_some]
    · have hcf :
          UnitForestCompressedPrimitive.lessC
              (UnitForestCompressedPrimitive.normC (hist.getD (start + 1) 0))
              (UnitForestCompressedPrimitive.normC (hist.getD start 0)) = false :=
        Bool.eq_false_iff.2 hc
      have h0 : seekStep hist start none 0 = none := by
        unfold seekStep; simp only [add_zero, hcf]; rfl
      have hshift : ∀ (l : List ℕ) (s : Option ℕ),
          l.foldl (fun s k => seekStep hist start s (k + 1)) s =
            l.foldl (seekStep hist (start + 1)) s := by
        intro l s; induction l generalizing s with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.foldl_cons, seekStep]
          have : start + (x + 1) = start + 1 + x := by omega
          rw [this]; exact ihx _
      rw [h0, hshift]
      have he : start + (fuel + 1) = start + 1 + fuel := by omega
      rw [he, ih (start + 1)]
      rw [seekFin]; simp only [hcf]; rfl

theorem seekFin_primitive : Primrec (fun x : List ℕ × ℕ × ℕ => seekFin x.1 x.2.1 x.2.2) := by
  have hstep : Primrec₂ (fun (x : List ℕ × ℕ × ℕ) (p : Option ℕ × ℕ) =>
      seekStep x.1 x.2.2 p.1 p.2) := by
    have hhist := Primrec.fst.comp (Primrec.fst (α := List ℕ × ℕ × ℕ) (β := Option ℕ × ℕ))
    have hstart := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst (α := List ℕ × ℕ × ℕ) (β := Option ℕ × ℕ)))
    have hopt := Primrec.fst.comp (Primrec.snd (α := List ℕ × ℕ × ℕ) (β := Option ℕ × ℕ))
    have hoff := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ × ℕ) (β := Option ℕ × ℕ))
    have hj := Primrec.nat_add.comp hstart hoff
    have hjp := Primrec.succ.comp hj
    have n1 := UnitForestCompressedPrimitive.normC_primitive.comp ((Primrec.list_getD 0).comp hhist hjp)
    have n0 := UnitForestCompressedPrimitive.normC_primitive.comp ((Primrec.list_getD 0).comp hhist hj)
    have cond := Primrec.eq.comp (UnitForestCompressedPrimitive.lessC_primitive.comp n1 n0) (Primrec.const true)
    have body := Primrec.ite cond (Primrec.option_some.comp hjp) (Primrec.const (none : Option ℕ))
    have matched := Primrec.option_casesOn hopt body (Primrec.option_some.comp Primrec.snd).to₂
    exact (Primrec.of_eq matched
      (g := fun q : (List ℕ × ℕ × ℕ) × (Option ℕ × ℕ) => seekStep q.1.1 q.1.2.2 q.2.1 q.2.2)
      (fun q => by cases q.2.1 <;> rfl)).to₂
  have hfold : Primrec (fun x : List ℕ × ℕ × ℕ =>
      (List.range x.2.1).foldl (seekStep x.1 x.2.2) none) :=
    Primrec.list_foldl (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const (none : Option ℕ)) hstep
  have hdef : Primrec (fun x : List ℕ × ℕ × ℕ => x.2.2 + x.2.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.of_eq ((Primrec.option_getD (α := ℕ)).comp hfold hdef)
    (fun ⟨h, f, i⟩ => seekFold_eq h f i)

/-! ### 2c. Raw emitter (`plannedFin`, `scheduleFin`, `rawAtFin`, `rawLabelFin`) -/

def plannedFin (hist : List ℕ) (i : ℕ) : Requests :=
  (pullFin hist i, pullFin hist (i + 1), pullLabelFin hist i)

def scheduleFin (hist : List ℕ) : ℕ → Scheduled
  | 0 => (0, emitU (pullFin hist 0),
          UnitForestPrimitiveRawEmitter.packet (pullFin hist 0) (pullFin hist 1) (pullLabelFin hist 0))
  | n + 1 =>
    let s := scheduleFin hist n
    advance (plannedFin hist (s.1 + 1)) s

def rawAtFin (hist : List ℕ) (n : ℕ) : Pat := (scheduleFin hist n).2.1
def rawLabelFin (hist : List ℕ) (n : ℕ) : ℕ := (takeHead (scheduleFin hist n)).1

theorem plannedFin_primitive : Primrec₂ plannedFin := by
  have p0 := pullFin_primitive.comp Primrec.fst Primrec.snd
  have p1 := pullFin_primitive.comp Primrec.fst (Primrec.succ.comp Primrec.snd)
  have pl := pullLabelFin_primitive.comp Primrec.fst Primrec.snd
  exact (Primrec.pair p0 (Primrec.pair p1 pl)).to₂

theorem scheduleFin_primitive : Primrec₂ scheduleFin := by
  have p0 := pullFin_primitive.comp (Primrec.fst (α := List ℕ) (β := ℕ)) (Primrec.const (0 : ℕ))
  have p1 := pullFin_primitive.comp (Primrec.fst (α := List ℕ) (β := ℕ)) (Primrec.const (1 : ℕ))
  have pl := pullLabelFin_primitive.comp (Primrec.fst (α := List ℕ) (β := ℕ)) (Primrec.const (0 : ℕ))
  have base : Primrec (fun x : List ℕ × ℕ =>
      ((0 : ℕ), emitU (pullFin x.1 0),
       UnitForestPrimitiveRawEmitter.packet (pullFin x.1 0) (pullFin x.1 1) (pullLabelFin x.1 0))) :=
    Primrec.pair (Primrec.const (0 : ℕ))
      (Primrec.pair (emitU_primitive.comp p0) (packet_primitive p0 p1 pl))
  have step : Primrec₂ (fun (x : List ℕ × ℕ) (p : ℕ × Scheduled) =>
      advance (plannedFin x.1 (p.2.1 + 1)) p.2) := by
    have s := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ) (β := ℕ × Scheduled))
    have idx := Primrec.succ.comp (Primrec.fst.comp s)
    have req := plannedFin_primitive.comp (Primrec.fst.comp Primrec.fst) idx
    exact (advance_primitive.comp req s).to₂
  exact (Primrec.of_eq (Primrec.nat_rec' Primrec.snd base step)
    (g := fun x : List ℕ × ℕ => scheduleFin x.1 x.2)
    (fun ⟨hist, n⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only [scheduleFin] at ih ⊢; rw [ih])).to₂

theorem rawAtFin_primitive : Primrec₂ rawAtFin :=
  (Primrec.fst.comp (Primrec.snd.comp (scheduleFin_primitive.comp Primrec.fst Primrec.snd))).to₂

theorem rawLabelFin_primitive : Primrec₂ rawLabelFin := by
  have s := scheduleFin_primitive.comp Primrec.fst Primrec.snd
  have l := Primrec.snd.comp (Primrec.snd.comp s)
  have fh := (Primrec.list_getElem? (α := ℕ × Pat)).comp l (Primrec.const 0)
  have d := Primrec.option_getD.comp fh (Primrec.pair (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp s)))
  exact (Primrec.fst.comp d).to₂

theorem schedule_fst_le (a : ℕ → ℕ) : ∀ n, (schedule a n).1 ≤ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := schedule_fst_le a n
    dsimp only [schedule, advance]
    split <;> omega

theorem plannedFin_eq (a : ℕ → ℕ) {i M : ℕ} (hM : i + 1 < M) :
    plannedFin ((List.range M).map a) i = planned a i := by
  simp only [plannedFin, planned,
    pullFin_eq a (by omega : i < M),
    pullFin_eq a hM,
    pullLabelFin_eq a hM]

theorem scheduleFin_eq (a : ℕ → ℕ) : ∀ n M, n + 2 < M →
    scheduleFin ((List.range M).map a) n = schedule a n
  | 0, M, hM => by
    simp only [scheduleFin, schedule,
      pullFin_eq a (by omega : 0 < M),
      pullFin_eq a (by omega : 1 < M),
      pullLabelFin_eq a (by omega : 1 < M)]
  | n + 1, M, hM => by
    have ih := scheduleFin_eq a n M (by omega)
    have hb : (schedule a n).1 + 2 < M := by
      have := schedule_fst_le a n; omega
    simp only [scheduleFin, schedule, ih, plannedFin_eq a hb]

theorem rawAtFin_eq (a : ℕ → ℕ) {n M : ℕ} (hM : n + 2 < M) :
    rawAtFin ((List.range M).map a) n = rawAt a n := by
  simp only [rawAtFin, rawAt, scheduleFin_eq a n M hM]

theorem rawLabelFin_eq (a : ℕ → ℕ) {n M : ℕ} (hM : n + 2 < M) :
    rawLabelFin ((List.range M).map a) n = rawLabel a n := by
  simp only [rawLabelFin, rawLabel, scheduleFin_eq a n M hM]

end LogicUnity.CrossRepo.WeakbaseRca0Audit

#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.no_noteLess_of_no_raw_path
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.no_labelled_of_no_raw_path
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.no_forest_of_no_raw_path
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.weakbase_chain
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.pullStateFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.pullFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.pullLabelFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.pullStateFin_eq
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.pullLabelFin_eq
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.seekFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.seekFin_eq
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.plannedFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.scheduleFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.rawAtFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.rawLabelFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.scheduleFin_eq
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.rawAtFin_eq
#print axioms LogicUnity.CrossRepo.WeakbaseRca0Audit.rawLabelFin_eq
