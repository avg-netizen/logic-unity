import LogicUnity.CrossRepo.RoadCrossRootLeafAsk

/-!
# CROSS-ROOT: a halting comparison on the closure, and its decision on ranked tapes

The depth is searched through the powers of two, with a proof that the search ends in place of a
bound.

* `Ends P`: some depth is enough. `ends_iff`: for the search as run. `OrdL.ends`, `OrdZ.ends`,
  `ends_ranked` (every valid ranked tape), `ends_bad` (every invalid tape).
* `readF P h`: the answer. **`readF_iff`**: it is a term exactly on the class `OrdL`.
* **`decOrdL`**: `OrdL P` is decided for every `P` with `Ends P`, so for every ranked tape.
  `decAll`: for all tapes, if every valid tape is ranked (general I-1, open).
* `cmpF`, **`cmpF_spec`**, **`cmpF_class`**; `cmpL`, **`cmpL_spec`**: a total comparison of two
  tapes of the class.

Not covered: a bound for the depth computed from the tape; tapes without a rank.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {P Q : Pat} {x y : O}

theorem Ends.pow (h : Ends P) : ∃ i, (askF (2^i) P).isSome = true := by
  obtain ⟨N,h⟩ := h.up
  exact ⟨N,h _ Nat.lt_two_pow_self.le⟩

theorem ends_iff : Ends P ↔ ∃ i, (askF (2^i) P).isSome = true :=
  ⟨Ends.pow,fun ⟨_,h⟩ => ⟨_,h⟩⟩

theorem ends_ranked (v : Valid P) (r : Ranked P) : Ends P := askF_halts v r

theorem ends_bad (v : ¬ Valid P) : Ends P := ⟨1,by rw [ends_invalid v]; rfl⟩

theorem OrdL.ends (h : OrdL P) : Ends P := askF_halts h.valid h.ranked

theorem OrdZ.ends (h : OrdZ P) : Ends P := h.toL.ends

/-- The answer of the search. -/
def readF (P : Pat) (h : Ends P) : Option Ot :=
  (askF (2^Nat.find h.pow) P).get (Nat.find_spec h.pow)

theorem readF_eq (h : Ends P) : askF (2^Nat.find h.pow) P = some (readF P h) :=
  (Option.some_get _).symm

/-- The answer is the answer at any depth that is enough. -/
theorem readF_at (h : Ends P) {k : ℕ} {r : Option Ot} (e : askF k P = some r) : readF P h = r :=
  askF_unique (readF_eq h) e

theorem readF_sound (h : Ends P) {t : Ot} (e : readF P h = some t) : Ranks P t :=
  askF_sound _ ((readF_eq h).trans (congrArg some e))

/-- **The search says yes exactly on the class.** -/
theorem readF_iff (h : Ends P) : (readF P h).isSome = true ↔ OrdL P := by
  have q := readF_eq h
  cases e : readF P h with
  | none =>
    rw [e] at q
    exact ⟨fun h => by (cases h),fun l => absurd q (askF_ordL l _)⟩
  | some t =>
    rw [e] at q
    exact ⟨fun _ => askF_in _ q,fun _ => rfl⟩

/-- **The class is decided wherever the search ends.** -/
def decOrdL (h : Ends P) : Decidable (OrdL P) := decidable_of_iff _ (readF_iff h)

/-- On valid ranked tapes. -/
def decRanked (v : Valid P) (r : Ranked P) : Decidable (OrdL P) := decOrdL (ends_ranked v r)

/-- On all tapes, if every valid tape is ranked. -/
@[reducible] def decAll (all : ∀ P, Valid P → Ranked P) : DecidablePred OrdL := fun P =>
  if v : OmegaLinedSeeds.patternSyntax P = true then
    decRanked (valid_iff_syntax.mpr v) (all P (valid_iff_syntax.mpr v))
  else isFalse fun h => v (valid_iff_syntax.mp h.valid)

/-! ## Comparison -/

def cmpF (P Q : Pat) (h : Ends P) (k : Ends Q) : Option Ordering :=
  (readF P h).bind fun s => (readF Q k).map fun t => s.cmp t

/-- **Correct whenever it answers.** -/
theorem cmpF_spec (h : Ends P) (k : Ends Q) {o : Ordering} (e : cmpF P Q h k = some o)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : o.Compares x y := by
  obtain ⟨a,ha,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp e
  have p := readF_sound h ha
  have q := readF_sound k hb
  rw [hasRankRaw_unique r p.rank,hasRankRaw_unique s q.rank]
  exact Ot.cmp_spec p.nf q.nf

/-- **It answers exactly on pairs of the class.** -/
theorem cmpF_class (h : Ends P) (k : Ends Q) :
    (cmpF P Q h k).isSome = true ↔ OrdL P ∧ OrdL Q := by
  rw [← readF_iff h,← readF_iff k,cmpF]
  cases readF P h <;> cases readF Q k <;> simp

/-- The comparison of two tapes of the class. -/
def cmpL (P Q : Pat) (p : OrdL P) (q : OrdL Q) : Ordering :=
  (cmpF P Q p.ends q.ends).get ((cmpF_class _ _).mpr ⟨p,q⟩)

/-- **Total and exact on the class.** -/
theorem cmpL_spec (p : OrdL P) (q : OrdL Q) :
    ∃ a b, HasRankRaw P a ∧ HasRankRaw Q b ∧ (cmpL P Q p q).Compares a b := by
  obtain ⟨a,r⟩ := p.ranked
  obtain ⟨b,s⟩ := q.ranked
  exact ⟨a,b,r,s,cmpF_spec p.ends q.ends (Option.some_get _).symm r s⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decAll
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpL_spec
