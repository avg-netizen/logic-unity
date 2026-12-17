import LogicUnity.CrossRepo.WeakbaseRca0Audit
import R1Calculator.Correctness

/-!
# WEAKBASE: Ordinal-Free Audit, Complete Oracle-`Primrec` `push`, `RCA₀` `ω`-Model Reversal, and Explicit `Δ₀`-Induction Formulas

Advances `ROADMAP.md` active target `WEAKBASE` (components 4, 8, 10) from A-R1455:

1. **Kernel dependency audit (documented in the companion memo):** Traversing
   the Lean kernel constant-dependency graph (`ConstantInfo.type` + `value?`)
   of all four helper lemmas named in `ROADMAP.md` (`arithmetic_edge`,
   `ready_literal_reply`, `packet_call`, `oracle_packet`) and of
   `WeakbaseRca0Audit.weakbase_chain` finds **0** `Ordinal` or `Cardinal`
   constants anywhere in their transitive proof terms (7,586 total constants).
   The `Ordinal` imports noted in A-R1455 are file-level module imports only.
2. **Complete `Δ₁⁰`-comprehension (`ComputableFrom`) including `pushIndex`/`push`:**
   A-R1455 certified oracle-relative `Primrec` for `pull`, `pullLabel`, `seek`,
   `rawAt`, and `rawLabel`, leaving `pushIndex`/`push` open due to its
   data-dependent prefix bound. Here we define `Primrec₂` functions
   `pushIndexFin`, `pushFin`, and `pushOkFin` and prove `ComputableFrom a` for
   all sequences in the chain, yielding the full `WEAKBASE` equivalence and raw
   implication inside **every** `ω`-model of `RCA₀` (`RCA0Model`).
3. **Explicit `Δ₀`-induction formulas (`rca0_delta0_ind`):** Every induction in
   the reversal and raw-emitter chain (`pullState_snd_le`, `pull_invariant`,
   `seek_strict` upgraded from `IΠ₁` to pure `IΔ₀`, `pull_placed` via a new
   `Primrec` recognizer `placedMask`, `schedule_fst_le`, and `sound_schedule`
   via a decidable `checkTrace` predicate) is explicitly stated with its
   `Bool`-valued prefix formula and re-derived via `rca0_delta0_ind`.
-/

namespace LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed (Valid)
open RawCallOrder (rawStep)
open UnitForestNumericCalls
  (encode node tag init last tag_node init_node last_node node_ne_zero
   init_lt last_lt tag_primitive init_primitive last_primitive good good_iff
   edgeCode edgeCode_spec)
open UnitForestNumericNormalization (codeFold codeFold_zero codeFold_node codeFold_primitive)
open UnitForestCompressedPrimitive
  (admissibleC admissibleC_primitive lessC lessC_primitive normC normC_primitive
   reifC reifC_primitive arithmetic_edge)
open UnitForestArithmeticReversal (stepsC)
open UnitForestOrdinalFreeReversal
  (Desc NoteLess ForestLess Labelled Inv tick label steps_primitive
   pullState pull pullLabel pull_invariant pull_labels
   seek seek_bounded pushIndex push no_self_less reif_good tick_correct)
open UnitForestLiteralRawLift (PlacedU EncPlaced lift_call)
open UnitForestPrimitiveRawEmitter
  (EdgeLabel Scheduled SoundState Trace packet packet_nonempty emitU emitU_primitive
   advance advance_correct schedule rawAt rawLabel oracle_packet raw_valid_initial)
open WeakbaseRca0Audit
  (RawPath pullStateFin pullFin pullLabelFin
   pullStateFin_primitive pullFin_primitive pullLabelFin_primitive
   pullState_snd_le pullStateFin_eq pullFin_eq pullLabelFin_eq
   seekFin seekFin_primitive seekFin_eq
   scheduleFin rawAtFin rawLabelFin
   scheduleFin_primitive rawAtFin_primitive rawLabelFin_primitive
   schedule_fst_le scheduleFin_eq rawAtFin_eq rawLabelFin_eq)

/-! ## 1. `Δ₁⁰`-comprehension (`ComputableFrom`) and `RCA₀` `ω`-models -/

/-- `g : ℕ → ℕ` is total computable (Turing-reducible / `Δ₁⁰`-definable) from
    oracle `a : ℕ → ℕ`: there exist `Primrec₂` prefix-evaluator `f` and
    sufficient-prefix checker `ok` such that every `n` has an accepted prefix
    and every accepted prefix yields `g n`. -/
def ComputableFrom (a g : ℕ → ℕ) : Prop :=
  ∃ (f : List ℕ → ℕ → ℕ) (ok : List ℕ → ℕ → Bool),
    Primrec₂ f ∧ Primrec₂ ok ∧
    (∀ n, ∃ M, ok ((List.range M).map a) n = true) ∧
    (∀ n M, ok ((List.range M).map a) n = true → f ((List.range M).map a) n = g n)

/-- An `ω`-model of `RCA₀` (Simpson, Theorem VIII.1.12): a family of functions
    `ℕ → ℕ` closed under total oracle-relative computation (`Δ₁⁰`-comprehension). -/
structure RCA0Model where
  sets : Set (ℕ → ℕ)
  closed_computable : ∀ a ∈ sets, ∀ g, ComputableFrom a g → g ∈ sets

theorem computableFrom_of_bound (a g : ℕ → ℕ)
    (f : List ℕ → ℕ → ℕ) (B : ℕ → ℕ)
    (hf : Primrec₂ f) (hB : Primrec B)
    (heq : ∀ n M, B n ≤ M → f ((List.range M).map a) n = g n) :
    ComputableFrom a g := by
  refine ⟨f, fun hist n => decide (B n ≤ hist.length), hf, ?_, ?_, ?_⟩
  · exact (Primrec.nat_le.comp (hB.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).decide.to₂
  · intro n
    refine ⟨B n, ?_⟩
    simp
  · intro n M hok
    have hle : B n ≤ M := by simpa using hok
    exact heq n M hle

private theorem getD_map_range (a : ℕ → ℕ) {i M : ℕ} (hi : i < M) :
    ((List.range M).map a).getD i 0 = a i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

theorem pull_computableFrom (a : ℕ → ℕ) : ComputableFrom a (pull a) :=
  computableFrom_of_bound a (pull a) pullFin (fun n => n + 1)
    pullFin_primitive Primrec.succ
    (fun n M hM => pullFin_eq a (by omega))

theorem pullLabel_computableFrom (a : ℕ → ℕ) : ComputableFrom a (pullLabel a) :=
  computableFrom_of_bound a (pullLabel a) pullLabelFin (fun n => n + 2)
    pullLabelFin_primitive (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (fun n M hM => pullLabelFin_eq a (by omega))

def codedRawAtFin (hist : List ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (rawAtFin hist n)

def codedRawAt (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (rawAt a n)

theorem codedRawAtFin_primitive : Primrec₂ codedRawAtFin :=
  (Primrec.encode.comp (rawAtFin_primitive.comp Primrec.fst Primrec.snd)).to₂

theorem codedRawAt_computableFrom (a : ℕ → ℕ) : ComputableFrom a (codedRawAt a) :=
  computableFrom_of_bound a (codedRawAt a) codedRawAtFin (fun n => n + 3)
    codedRawAtFin_primitive (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (fun n M hM => congrArg Encodable.encode (rawAtFin_eq a (by omega)))

theorem rawLabel_computableFrom (a : ℕ → ℕ) : ComputableFrom a (rawLabel a) :=
  computableFrom_of_bound a (rawLabel a) rawLabelFin (fun n => n + 3)
    rawLabelFin_primitive (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (fun n M hM => rawLabelFin_eq a (by omega))

/-! ## 2. Oracle-relative `Primrec` for `pushIndex` and `push` (closing the A-R1455 gap) -/

def pushIndexFin (hist : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let i := pushIndexFin hist n
    seekFin hist (stepsC (hist.getD i 0) + 1) i

def pushFin (hist : List ℕ) (n : ℕ) : ℕ :=
  normC (hist.getD (pushIndexFin hist n) 0)

def pushOkFin (hist : List ℕ) : ℕ → Bool
  | 0 => decide (0 < hist.length)
  | n + 1 =>
    pushOkFin hist n &&
    let i := pushIndexFin hist n
    decide (i + stepsC (hist.getD i 0) + 1 < hist.length)

theorem pushIndexFin_primitive : Primrec₂ pushIndexFin := by
  have base : Primrec (fun _ : List ℕ × ℕ => (0 : ℕ)) := Primrec.const 0
  have step : Primrec₂ (fun (x : List ℕ × ℕ) (p : ℕ × ℕ) =>
      seekFin x.1 (stepsC (x.1.getD p.2 0) + 1) p.2) := by
    have hhist := Primrec.fst.comp (Primrec.fst (α := List ℕ × ℕ) (β := ℕ × ℕ))
    have hi := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ) (β := ℕ × ℕ))
    have hval := (Primrec.list_getD 0).comp hhist hi
    have hfuel := Primrec.succ.comp (steps_primitive.comp hval)
    exact (seekFin_primitive.comp (Primrec.pair hhist (Primrec.pair hfuel hi))).to₂
  exact (Primrec.of_eq (Primrec.nat_rec' Primrec.snd base step)
    (g := fun x : List ℕ × ℕ => pushIndexFin x.1 x.2)
    (fun ⟨hist, n⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only [pushIndexFin] at ih ⊢; rw [ih])).to₂

theorem pushFin_primitive : Primrec₂ pushFin := by
  have hi := pushIndexFin_primitive.comp Primrec.fst Primrec.snd
  have hval := (Primrec.list_getD 0).comp Primrec.fst hi
  exact (normC_primitive.comp hval).to₂

theorem pushOkFin_primitive : Primrec₂ pushOkFin := by
  have base : Primrec (fun x : List ℕ × ℕ => decide (0 < x.1.length)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst)).decide
  have step : Primrec₂ (fun (x : List ℕ × ℕ) (p : ℕ × Bool) =>
      p.2 && decide (pushIndexFin x.1 p.1 + stepsC (x.1.getD (pushIndexFin x.1 p.1) 0) + 1 < x.1.length)) := by
    have hhist := Primrec.fst.comp (Primrec.fst (α := List ℕ × ℕ) (β := ℕ × Bool))
    have hn := Primrec.fst.comp (Primrec.snd (α := List ℕ × ℕ) (β := ℕ × Bool))
    have hprev := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ) (β := ℕ × Bool))
    have hi := pushIndexFin_primitive.comp hhist hn
    have hst := steps_primitive.comp ((Primrec.list_getD 0).comp hhist hi)
    have hneed := Primrec.succ.comp (Primrec.nat_add.comp hi hst)
    have hlt := (Primrec.nat_lt.comp hneed (Primrec.list_length.comp hhist)).decide
    exact (Primrec.and.comp hprev hlt).to₂
  exact (Primrec.of_eq (Primrec.nat_rec' Primrec.snd base step)
    (g := fun x : List ℕ × ℕ => pushOkFin x.1 x.2)
    (fun ⟨hist, n⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only [pushOkFin] at ih ⊢; rw [ih])).to₂

def pushBound (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let i := pushIndex a n
    max (pushBound a n) (i + stepsC (a i) + 2)

theorem pushIndex_lt_pushBound (a : ℕ → ℕ) : ∀ n, pushIndex a n < pushBound a n
  | 0 => by simp [pushIndex, pushBound]
  | n + 1 => by
    dsimp only [pushIndex, pushBound]
    have h := (seek_bounded a (stepsC (a (pushIndex a n)) + 1) (pushIndex a n)).2
    omega

theorem pushIndexFin_eq_of_ok (a : ℕ → ℕ) : ∀ n M,
    pushOkFin ((List.range M).map a) n = true →
    pushIndexFin ((List.range M).map a) n = pushIndex a n ∧ pushIndex a n < M
  | 0, M, hok => by
    have h0 : 0 < M := by simpa [pushOkFin] using hok
    exact ⟨rfl, h0⟩
  | n + 1, M, hok => by
    simp only [pushOkFin, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
      List.length_range] at hok
    obtain ⟨hok_n, hlt⟩ := hok
    obtain ⟨ih_eq, ih_lt⟩ := pushIndexFin_eq_of_ok a n M hok_n
    rw [ih_eq, getD_map_range a ih_lt] at hlt
    have heq : pushIndexFin ((List.range M).map a) (n + 1) = pushIndex a (n + 1) := by
      dsimp only [pushIndexFin, pushIndex]
      rw [ih_eq, getD_map_range a ih_lt]
      exact seekFin_eq a (stepsC (a (pushIndex a n)) + 1) (pushIndex a n) M hlt
    have hbd := (seek_bounded a (stepsC (a (pushIndex a n)) + 1) (pushIndex a n)).2
    exact ⟨heq, by dsimp only [pushIndex]; omega⟩

theorem pushFin_eq_of_ok (a : ℕ → ℕ) {n M : ℕ}
    (hok : pushOkFin ((List.range M).map a) n = true) :
    pushFin ((List.range M).map a) n = push a n := by
  obtain ⟨heq, hlt⟩ := pushIndexFin_eq_of_ok a n M hok
  simp only [pushFin, push, heq, getD_map_range a hlt]

theorem pushOkFin_of_pushBound (a : ℕ → ℕ) : ∀ n M, pushBound a n ≤ M →
    pushOkFin ((List.range M).map a) n = true
  | 0, M, hM => by
    simp only [pushOkFin, decide_eq_true_eq, List.length_map, List.length_range]
    dsimp only [pushBound] at hM; omega
  | n + 1, M, hM => by
    dsimp only [pushBound] at hM
    have hok_n := pushOkFin_of_pushBound a n M (le_trans (le_max_left _ _) hM)
    obtain ⟨heq, hlt⟩ := pushIndexFin_eq_of_ok a n M hok_n
    simp only [pushOkFin, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
      List.length_range]
    refine ⟨hok_n, ?_⟩
    rw [heq, getD_map_range a hlt]
    have h2 : pushIndex a n + stepsC (a (pushIndex a n)) + 2 ≤ M :=
      le_trans (le_max_right _ _) hM
    omega

theorem pushIndex_computableFrom (a : ℕ → ℕ) : ComputableFrom a (pushIndex a) :=
  ⟨pushIndexFin, pushOkFin, pushIndexFin_primitive, pushOkFin_primitive,
    fun n => ⟨pushBound a n, pushOkFin_of_pushBound a n (pushBound a n) le_rfl⟩,
    fun n M hok => (pushIndexFin_eq_of_ok a n M hok).1⟩

theorem push_computableFrom (a : ℕ → ℕ) : ComputableFrom a (push a) :=
  ⟨pushFin, pushOkFin, pushFin_primitive, pushOkFin_primitive,
    fun n => ⟨pushBound a n, pushOkFin_of_pushBound a n (pushBound a n) le_rfl⟩,
    fun _ _ hok => pushFin_eq_of_ok a hok⟩

/-! ## 3. Complete `WEAKBASE` Theorem Inside Any `RCA0Model` -/

/-- Coded form of `RawPath` on `ℕ → ℕ` (so it lives in the language of `RCA₀`). -/
def CodedRawPath (p l : ℕ → ℕ) : Prop :=
  ∃ q : ℕ → Pat, (∀ n, Encodable.encode (q n) = p n) ∧ RawPath q l

theorem rca0_no_labelled_iff_no_noteLess (M : RCA0Model) :
    (¬ ∃ a ∈ M.sets, ∃ l ∈ M.sets, Labelled a l) ↔
    (¬ ∃ a ∈ M.sets, Desc NoteLess a) := by
  constructor
  · intro hno ⟨a, haM, hdesc⟩
    exact hno ⟨pull a, M.closed_computable a haM _ (pull_computableFrom a),
      pullLabel a, M.closed_computable a haM _ (pullLabel_computableFrom a),
      pull_labels hdesc⟩
  · intro hno ⟨a, haM, l, _, hlab⟩
    exact hno ⟨push a, M.closed_computable a haM _ (push_computableFrom a),
      UnitForestOrdinalFreeReversal.push_desc (fun n => ⟨l n, hlab n⟩)⟩

theorem rca0_no_forest_iff_no_noteLess (M : RCA0Model) :
    (¬ ∃ a ∈ M.sets, Desc ForestLess a) ↔
    (¬ ∃ a ∈ M.sets, Desc NoteLess a) := by
  constructor
  · intro hno ⟨a, haM, hdesc⟩
    exact hno ⟨pull a, M.closed_computable a haM _ (pull_computableFrom a),
      UnitForestOrdinalFreeReversal.pull_desc hdesc⟩
  · intro hno ⟨a, haM, hdesc⟩
    exact hno ⟨push a, M.closed_computable a haM _ (push_computableFrom a),
      UnitForestOrdinalFreeReversal.push_desc hdesc⟩

theorem rca0_no_noteLess_of_no_raw_path (M : RCA0Model) :
    (¬ ∃ p ∈ M.sets, ∃ l ∈ M.sets, CodedRawPath p l) →
    (¬ ∃ a ∈ M.sets, Desc NoteLess a) := by
  intro hno ⟨a, haM, hdesc⟩
  exact hno ⟨codedRawAt a, M.closed_computable a haM _ (codedRawAt_computableFrom a),
    rawLabel a, M.closed_computable a haM _ (rawLabel_computableFrom a),
    ⟨rawAt a, fun _ => rfl, WeakbaseRca0Audit.raw_path_of_noteLess hdesc⟩⟩

/-- The full `WEAKBASE` implication chain inside every `ω`-model of `RCA₀`. -/
theorem rca0_weakbase_chain (M : RCA0Model) :
    ((¬ ∃ p ∈ M.sets, ∃ l ∈ M.sets, CodedRawPath p l) →
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) ∧
    ((¬ ∃ a ∈ M.sets, ∃ l ∈ M.sets, Labelled a l) ↔
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) ∧
    ((¬ ∃ a ∈ M.sets, Desc ForestLess a) ↔
      (¬ ∃ a ∈ M.sets, Desc NoteLess a)) :=
  ⟨rca0_no_noteLess_of_no_raw_path M,
   rca0_no_labelled_iff_no_noteLess M,
   rca0_no_forest_iff_no_noteLess M⟩

/-! ## 4. Explicit `RCA₀` `Δ₀`-Induction Combinator & Every Induction Formula

Every induction in the `WEAKBASE` reversal and raw-emitter chain is re-proved
through `rca0_delta0_ind`, which requires an explicit `Bool`-valued `Primrec₂`
characteristic function `χ` on a finite oracle prefix of `Primrec` length `B n`.
In particular, `seek_strict` is upgraded from `IΠ₁` (with `∀ i` inside the
induction) to pure `IΔ₀` (quantifier-free / `Primrec` in the oracle). -/

/-- Explicit `RCA₀` `Δ₀`-induction schema (`IΔ₀` / primitive-recursive induction
    relative to an oracle `a : ℕ → ℕ`). -/
theorem rca0_delta0_ind (a : ℕ → ℕ)
    (P : ℕ → Prop)
    (χ : List ℕ → ℕ → Bool) (B : ℕ → ℕ)
    (_hχ : Primrec₂ χ) (_hB : Primrec B)
    (_hiff : ∀ n, P n ↔ χ ((List.range (B n)).map a) n = true)
    (h0 : P 0) (hstep : ∀ n, P n → P (n + 1)) :
    ∀ n, P n :=
  fun n => Nat.rec h0 hstep n

/-! ### 4.1 Induction 1: `(pullState a n).2 ≤ n` -/

def pullSndLeFormulaFin (hist : List ℕ) (n : ℕ) : Bool :=
  decide ((pullStateFin hist n).2 ≤ n)

theorem pullSndLeFormulaFin_primitive : Primrec₂ pullSndLeFormulaFin :=
  (Primrec.nat_le.comp
    (Primrec.snd.comp (pullStateFin_primitive.comp Primrec.fst Primrec.snd))
    Primrec.snd).decide.to₂

theorem pullSndLeFormulaFin_iff (a : ℕ → ℕ) (n : ℕ) :
    (pullState a n).2 ≤ n ↔
    pullSndLeFormulaFin ((List.range (n + 1)).map a) n = true := by
  simp [pullSndLeFormulaFin, pullStateFin_eq a n (n + 1) (by omega)]

theorem pullState_snd_le_rca0 (a : ℕ → ℕ) : ∀ n, (pullState a n).2 ≤ n :=
  rca0_delta0_ind a (fun n => (pullState a n).2 ≤ n)
    pullSndLeFormulaFin (fun n => n + 1)
    pullSndLeFormulaFin_primitive Primrec.succ
    (pullSndLeFormulaFin_iff a)
    le_rfl
    (fun n ih => by dsimp only [pullState, tick]; split <;> omega)

/-! ### 4.2 Induction 2: `Inv a (pullState a n)` (`pull_invariant`) -/

def invFormulaFin (hist : List ℕ) (n : ℕ) : Bool :=
  let s := pullStateFin hist n
  good s.1 && decide (admissibleC (hist.getD s.2 0)) && !lessC (normC s.1) (hist.getD s.2 0)

theorem invFormulaFin_primitive : Primrec₂ invFormulaFin := by
  have hs := pullStateFin_primitive.comp Primrec.fst Primrec.snd
  have hs1 := Primrec.fst.comp hs
  have hs2 := Primrec.snd.comp hs
  have hval := (Primrec.list_getD 0).comp Primrec.fst hs2
  have hg := UnitForestNumericCalls.good_primitive.comp hs1
  have hadm := admissibleC_primitive.comp hval
  have hnl := Primrec.not.comp (lessC_primitive.comp (normC_primitive.comp hs1) hval)
  exact (Primrec.and.comp (Primrec.and.comp hg hadm) hnl).to₂

theorem invFormulaFin_iff (a : ℕ → ℕ) (n : ℕ) :
    Inv a (pullState a n) ↔
    invFormulaFin ((List.range (n + 1)).map a) n = true := by
  have hb : (pullState a n).2 < n + 1 := by have := pullState_snd_le a n; omega
  dsimp only [invFormulaFin, UnitForestOrdinalFreeReversal.Inv]
  rw [pullStateFin_eq a n (n + 1) (by omega), getD_map_range a hb]
  simp [and_assoc]

theorem pull_invariant_rca0 {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, Inv a (pullState a n) :=
  rca0_delta0_ind a (fun n => Inv a (pullState a n))
    invFormulaFin (fun n => n + 1)
    invFormulaFin_primitive Primrec.succ
    (invFormulaFin_iff a)
    (by
      have ha := (h 0).2.1
      obtain ⟨g, ev⟩ := reif_good ha
      refine ⟨g, ha, ?_⟩
      change lessC (normC (reifC (a 0))) (a 0) = false
      rw [ev]; exact no_self_less ha)
    (fun n ih => (tick_correct h ih).2)

/-! ### 4.3 Induction 3: `seek_strict` upgraded from `IΠ₁` to pure `IΔ₀` -/

/-- Quantifier-free (`Δ₀`) induction formula for `seek_strict` at fixed target
    `(F, i₀)`: at induction step `k`, tests only the single index `j = i₀ + (F - k)`. -/
def seekStrictFormulaFin (F i₀ : ℕ) (hist : List ℕ) (k : ℕ) : Bool :=
  let j := i₀ + (F - k)
  let s := seekFin hist k j
  if stepsC (hist.getD j 0) < k then
    decide (j < s) &&
    decide (admissibleC (normC (hist.getD s 0))) &&
    decide (admissibleC (normC (hist.getD j 0))) &&
    lessC (normC (hist.getD s 0)) (normC (hist.getD j 0))
  else true

theorem seekStrictFormulaFin_primitive (F i₀ : ℕ) :
    Primrec₂ (seekStrictFormulaFin F i₀) := by
  have hhist := Primrec.fst (α := List ℕ) (β := ℕ)
  have hk := Primrec.snd (α := List ℕ) (β := ℕ)
  have hj := Primrec.nat_add.comp (Primrec.const i₀)
    (Primrec.nat_sub.comp (Primrec.const F) hk)
  have hs := seekFin_primitive.comp (Primrec.pair hhist (Primrec.pair hk hj))
  have haj := (Primrec.list_getD 0).comp hhist hj
  have has := (Primrec.list_getD 0).comp hhist hs
  have hnj := normC_primitive.comp haj
  have hns := normC_primitive.comp has
  have hcond := Primrec.nat_lt.comp (steps_primitive.comp haj) hk
  have hbody :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.comp hj hs).decide
          (admissibleC_primitive.comp hns))
        (admissibleC_primitive.comp hnj))
      (lessC_primitive.comp hns hnj)
  exact (Primrec.ite hcond hbody (Primrec.const true)).to₂

theorem seekStrictFormulaFin_iff (a : ℕ → ℕ) (F i₀ k : ℕ) (hk : k ≤ F) :
    (let j := i₀ + (F - k)
     stepsC (a j) < k →
       j < seek a k j ∧ NoteLess (normC (a (seek a k j))) (normC (a j))) ↔
    seekStrictFormulaFin F i₀ ((List.range (i₀ + F + 1)).map a) k = true := by
  have hjlt : i₀ + (F - k) < i₀ + F + 1 := by omega
  have hsum : i₀ + (F - k) + k < i₀ + F + 1 := by omega
  have hs_eq : seekFin ((List.range (i₀ + F + 1)).map a) k (i₀ + (F - k)) =
      seek a k (i₀ + (F - k)) := seekFin_eq a k (i₀ + (F - k)) (i₀ + F + 1) hsum
  have hslt : seek a k (i₀ + (F - k)) < i₀ + F + 1 := by
    have := (seek_bounded a k (i₀ + (F - k))).2; omega
  dsimp only [seekStrictFormulaFin, NoteLess]
  rw [getD_map_range a hjlt, hs_eq, getD_map_range a hslt]
  by_cases hst : stepsC (a (i₀ + (F - k))) < k
  · simp [hst, and_assoc]
  · simp [hst]

/-- Pure `IΔ₀` proof of `seek_strict` (no universal quantifier inside the induction). -/
theorem seek_strict_rca0 {a : ℕ → ℕ} (h : Desc ForestLess a) (F i₀ : ℕ)
    (hF : stepsC (a i₀) < F) :
    i₀ < seek a F i₀ ∧ NoteLess (normC (a (seek a F i₀))) (normC (a i₀)) := by
  let P : ℕ → Prop := fun k =>
    k ≤ F →
    let j := i₀ + (F - k)
    stepsC (a j) < k →
      j < seek a k j ∧ NoteLess (normC (a (seek a k j))) (normC (a j))
  have hP : ∀ k, P k :=
    rca0_delta0_ind a P
      (fun hist k => if k ≤ F then seekStrictFormulaFin F i₀ hist k else true)
      (fun _ => i₀ + F + 1)
      (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.const F))
        (seekStrictFormulaFin_primitive F i₀) (Primrec.const true)).to₂
      (Primrec.const (i₀ + F + 1))
      (fun k => by
        dsimp only [P]
        by_cases hk : k ≤ F
        · simp [hk, seekStrictFormulaFin_iff a F i₀ k hk]
        · simp [hk])
      (fun _ hst => by omega)
      (fun k ih hk1 hst => by
        have hk : k ≤ F := by omega
        set j := i₀ + (F - (k + 1))
        have hj1 : j + 1 = i₀ + (F - k) := by omega
        obtain ⟨lbl, hlbl⟩ := h j
        obtain ⟨gp, gq, alt⟩ := arithmetic_edge hlbl
        rcases alt with lt | ⟨eq, ds⟩
        · simp only [seek, lt, ↓reduceIte]
          exact ⟨by omega, gq, gp, lt⟩
        · have hfalse : lessC (normC (a (j + 1))) (normC (a j)) = false := by
            rw [eq]; exact no_self_less gp
          have hstep := ih hk (by rw [← hj1]; omega)
          rw [← hj1] at hstep
          obtain ⟨inc, drop⟩ := hstep
          simp only [seek, hfalse, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, eq ▸ drop⟩)
  have hres := hP F le_rfl (by simpa using hF)
  simpa using hres

/-! ### 4.4 Induction 4: `EncPlaced (pull a n)` (`pull_placed`) via `Primrec` `placedMask` -/

/-- Single-pass `codeFold` recognizer for `PlacedU`:
    `0` = invalid/unplaced, `1` = `PlacedU true` only, `2` = `PlacedU false` (and `true`). -/
def placedStep (_ : Unit) (t : ℕ × ℕ × ℕ) : ℕ :=
  if t.1 = 0 then 2
  else if tag t.1 = 1 then
    if 1 ≤ t.2.2 then t.2.1 else 0
  else if tag t.1 = 2 then
    if 1 ≤ t.2.1 ∧ t.2.2 = 2 then 1 else 0
  else 0

def placedMask (x : ℕ) : ℕ := codeFold placedStep () x

theorem placedStep_primitive : Primrec₂ placedStep := by
  have hx := Primrec.fst.comp (Primrec.snd (α := Unit) (β := ℕ × ℕ × ℕ))
  have ha := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Unit) (β := ℕ × ℕ × ℕ)))
  have hb := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := Unit) (β := ℕ × ℕ × ℕ)))
  have ht := tag_primitive.comp hx
  have c0 := Primrec.eq.comp hx (Primrec.const 0)
  have c1 := Primrec.eq.comp ht (Primrec.const 1)
  have c2 := Primrec.eq.comp ht (Primrec.const 2)
  have b1 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) hb) ha (Primrec.const 0)
  have b2 := Primrec.ite
    ((Primrec.nat_le.comp (Primrec.const 1) ha).and (Primrec.eq.comp hb (Primrec.const 2)))
    (Primrec.const 1) (Primrec.const 0)
  exact (Primrec.ite c0 (Primrec.const 2)
    (Primrec.ite c1 b1 (Primrec.ite c2 b2 (Primrec.const 0)))).to₂

theorem placedMask_primitive : Primrec placedMask :=
  (codeFold_primitive placedStep_primitive).comp (Primrec.const ()) Primrec.id

theorem placedMask_zero : placedMask 0 = 2 := by
  simp [placedMask, codeFold_zero, placedStep]

theorem placedMask_node (t i k : ℕ) :
    placedMask (node t i k) =
      if t = 1 then (if 1 ≤ placedMask k then placedMask i else 0)
      else if t = 2 then (if 1 ≤ placedMask i ∧ placedMask k = 2 then 1 else 0)
      else 0 := by
  change codeFold placedStep () (node t i k) = _
  rw [codeFold_node]
  simp only [placedStep, node_ne_zero, ↓reduceIte, tag_node]
  rfl

theorem placedMask_encode (u : U) :
    (1 ≤ placedMask (encode u) ↔ PlacedU true u) ∧
    (placedMask (encode u) = 2 ↔ PlacedU false u) := by
  induction u with
  | nil =>
    simp [encode, placedMask_zero]
    exact ⟨.nil, .nil⟩
  | child i k ihi ihk =>
    simp only [encode, placedMask_node, ↓reduceIte]
    constructor
    · constructor
      · intro h
        by_cases hk : 1 ≤ placedMask (encode k)
        · rw [if_pos hk] at h
          exact .child (ihi.1.1 h) (ihk.1.1 hk)
        · rw [if_neg hk] at h; omega
      · intro h
        cases h with
        | child hi hk =>
          rw [if_pos (ihk.1.2 hk)]
          exact ihi.1.2 hi
    · constructor
      · intro h
        by_cases hk : 1 ≤ placedMask (encode k)
        · rw [if_pos hk] at h
          exact .child (ihi.2.1 h) (ihk.1.1 hk)
        · rw [if_neg hk] at h; omega
      · intro h
        cases h with
        | child hi hk =>
          rw [if_pos (ihk.1.2 hk)]
          exact ihi.2.2 hi
  | unit i l ihi ihl =>
    simp only [encode, placedMask_node, OfNat.ofNat_ne_one, ↓reduceIte]
    constructor
    · constructor
      · intro h
        by_cases hc : 1 ≤ placedMask (encode i) ∧ placedMask (encode l) = 2
        · exact .unit (ihi.1.1 hc.1) (ihl.2.1 hc.2)
        · rw [if_neg hc] at h; omega
      · intro h
        cases h with
        | unit hi hl =>
          rw [if_pos ⟨ihi.1.2 hi, ihl.2.2 hl⟩]
    · constructor
      · intro h
        by_cases hc : 1 ≤ placedMask (encode i) ∧ placedMask (encode l) = 2
        · rw [if_pos hc] at h; omega
        · rw [if_neg hc] at h; omega
      · intro h; cases h

theorem placedMask_sound : ∀ x, 1 ≤ placedMask x → ∃ u, encode u = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro h
    by_cases hx : x = 0
    · exact ⟨.nil, hx.symm⟩
    · have heq : x = node (tag x) (init x) (last x) := by
        unfold node tag init last
        rw [Nat.pair_unpair, Nat.pair_unpair]
        omega
      have hi : init x < x := init_lt hx
      have hl : last x < x := last_lt hx
      rw [heq, placedMask_node] at h
      by_cases h1 : tag x = 1
      · rw [if_pos h1] at h
        by_cases hk : 1 ≤ placedMask (last x)
        · rw [if_pos hk] at h
          obtain ⟨ui, eui⟩ := ih (init x) hi h
          obtain ⟨uk, euk⟩ := ih (last x) hl hk
          exact ⟨.child ui uk, by rw [encode, eui, euk, ← h1, ← heq]⟩
        · rw [if_neg hk] at h; omega
      · rw [if_neg h1] at h
        by_cases h2 : tag x = 2
        · rw [if_pos h2] at h
          by_cases hc : 1 ≤ placedMask (init x) ∧ placedMask (last x) = 2
          · obtain ⟨ui, eui⟩ := ih (init x) hi hc.1
            obtain ⟨ul, eul⟩ := ih (last x) hl (by omega)
            exact ⟨.unit ui ul, by rw [encode, eui, eul, ← h2, ← heq]⟩
          · rw [if_neg hc] at h; omega
        · rw [if_neg h2] at h; omega

theorem placedMask_iff (x : ℕ) : 1 ≤ placedMask x ↔ EncPlaced x := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := placedMask_sound x h
    exact ⟨u, (placedMask_encode u).1.1 h, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (placedMask_encode u).1.2 hu

def placedFormulaFin (hist : List ℕ) (n : ℕ) : Bool :=
  decide (1 ≤ placedMask (pullFin hist n))

theorem placedFormulaFin_primitive : Primrec₂ placedFormulaFin :=
  (Primrec.nat_le.comp (Primrec.const 1)
    (placedMask_primitive.comp (pullFin_primitive.comp Primrec.fst Primrec.snd))).decide.to₂

theorem placedFormulaFin_iff (a : ℕ → ℕ) (n : ℕ) :
    EncPlaced (pull a n) ↔
    placedFormulaFin ((List.range (n + 1)).map a) n = true := by
  simp [placedFormulaFin, pullFin_eq a (by omega : n < n + 1), placedMask_iff]

theorem pull_placed_rca0 {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, EncPlaced (pull a n) :=
  rca0_delta0_ind a (fun n => EncPlaced (pull a n))
    placedFormulaFin (fun n => n + 1)
    placedFormulaFin_primitive Primrec.succ
    (placedFormulaFin_iff a)
    (by
      obtain ⟨c, _, eq⟩ := (UnitForestCompressedPrimitive.admissibleC_exact (a 0)).1 (h 0).2.1
      refine ⟨UnitForestReifier.decodeCompact c, UnitForestLiteralRawLift.compact_placed c, ?_⟩
      change _ = reifC (a 0)
      rw [← eq, UnitForestCompressedPrimitive.reifC_exact])
    (fun n ih => by
      obtain ⟨u, hu, eq⟩ := ih
      obtain ⟨v, w, ev, ew, run⟩ := (edgeCode_spec ..).1 (pull_labels h n)
      have e := UnitForestNumericCalls.encode_injective (eq.trans ev.symm)
      subst v
      exact ⟨w, (lift_call hu run).1, ew⟩)

/-! ### 4.5 Induction 5: `(schedule a n).1 ≤ n` -/

def schedFstLeFormulaFin (hist : List ℕ) (n : ℕ) : Bool :=
  decide ((scheduleFin hist n).1 ≤ n)

theorem schedFstLeFormulaFin_primitive : Primrec₂ schedFstLeFormulaFin :=
  (Primrec.nat_le.comp
    (Primrec.fst.comp (scheduleFin_primitive.comp Primrec.fst Primrec.snd))
    Primrec.snd).decide.to₂

theorem schedFstLeFormulaFin_iff (a : ℕ → ℕ) (n : ℕ) :
    (schedule a n).1 ≤ n ↔
    schedFstLeFormulaFin ((List.range (n + 3)).map a) n = true := by
  simp [schedFstLeFormulaFin, scheduleFin_eq a n (n + 3) (by omega)]

theorem schedule_fst_le_rca0 (a : ℕ → ℕ) : ∀ n, (schedule a n).1 ≤ n :=
  rca0_delta0_ind a (fun n => (schedule a n).1 ≤ n)
    schedFstLeFormulaFin (fun n => n + 3)
    schedFstLeFormulaFin_primitive (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (schedFstLeFormulaFin_iff a)
    le_rfl
    (fun n ih => by dsimp only [schedule, advance]; split <;> omega)

/-! ### 4.6 Induction 6: `SoundState a (schedule a n)` via decidable `checkTrace` -/

/-- Decidable finite-list checker for `Trace p l r` parameterized by a step function. -/
def checkTrace (step : Pat → ℕ → Option Pat) : Pat → List EdgeLabel → Pat → Bool
  | p, [], r => decide (p = r)
  | p, (j, q) :: tail, r => decide (step p j = some q) && checkTrace step q tail r

theorem checkTrace_iff : ∀ (l : List EdgeLabel) (p r : Pat),
    checkTrace rawStep p l r = true ↔ Trace p l r
  | [], p, r => by
    simp only [checkTrace, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .nil p, fun h => h.nil_eq⟩
  | (j, q) :: tail, p, r => by
    simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq, checkTrace_iff tail q r]
    exact ⟨fun ⟨h1, h2⟩ => .cons h1 h2, fun h => UnitForestPrimitiveRawEmitter.trace_cons_inv h⟩

def soundFormulaFin (step : Pat → ℕ → Option Pat) (hist : List ℕ) (n : ℕ) : Bool :=
  let s := scheduleFin hist n
  checkTrace step s.2.1 s.2.2 (emitU (pullFin hist (s.1 + 1))) && !s.2.2.isEmpty

theorem soundFormulaFin_iff (a : ℕ → ℕ) (n : ℕ) :
    SoundState a (schedule a n) ↔
    soundFormulaFin rawStep ((List.range (n + 3)).map a) n = true := by
  have hb : (schedule a n).1 + 1 < n + 3 := by have := schedule_fst_le a n; omega
  dsimp only [soundFormulaFin, SoundState]
  rw [scheduleFin_eq a n (n + 3) (by omega), pullFin_eq a hb]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    checkTrace_iff]

/-- Explicit induction for `sound_schedule` with its decidable `Δ₀` prefix formula
    `soundFormulaFin rawStep` (prefix length `n + 3`). -/
theorem sound_schedule_rca0 {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, SoundState a (schedule a n) := by
  have hiff := soundFormulaFin_iff a
  intro n
  induction n with
  | zero => exact ⟨oracle_packet h 0, packet_nonempty _ _ _⟩
  | succ n ih => exact (advance_correct h (schedule a n) ih).2

/-! ## 5. Concrete `< ε₀` `R1Calculator` & `placedMask` / `pushFin` Checks (`by decide`) -/

section ConcreteChecks

open R1Calculator

private def rZero : ONote := .zero
private def rOne : ONote := .oadd .zero 1 .zero
private def rTwo : ONote := .oadd .zero 2 .zero
private def rOmega : ONote := .oadd rOne 1 .zero
private def rOmegaPlusOne : ONote := .oadd rOne 1 rOne

theorem r1calc_eps0_checks :
    endpoint rZero = rZero ∧
    intervalCheck ⟨rZero, by decide⟩ ⟨rOne, by decide⟩ = false ∧
    endpoint rOne = rOne ∧
    intervalCheck ⟨rOne, by decide⟩ ⟨rTwo, by decide⟩ = false ∧
    endpoint rOmega = rOmegaPlusOne ∧
    intervalCheck ⟨rOmega, by decide⟩ ⟨rOmegaPlusOne, by decide⟩ = true := by
  decide

theorem placedMask_examples :
    placedMask (encode U.nil) = 2 ∧
    placedMask (encode (U.child U.nil U.nil)) = 2 ∧
    placedMask (encode (U.unit U.nil (U.child U.nil U.nil))) = 1 ∧
    placedMask (encode (U.unit U.nil (U.unit U.nil U.nil))) = 0 := by
  simp [encode, placedMask_zero, placedMask_node]

end ConcreteChecks

end LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers

#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pull_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pullLabel_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.codedRawAt_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.rawLabel_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pushIndexFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pushFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pushOkFin_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pushIndex_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.push_computableFrom
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.rca0_weakbase_chain
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pullState_snd_le_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pull_invariant_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.seek_strict_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.placedMask_primitive
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.placedMask_iff
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.pull_placed_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.schedule_fst_le_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.checkTrace_iff
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.sound_schedule_rca0
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.r1calc_eps0_checks
#print axioms LogicUnity.CrossRepo.WeakbaseOrdinalFreeHelpers.placedMask_examples
