import LogicUnity.CrossRepo.RoadCrossRootOpsClass

/-!
# CROSS-ROOT: comparison, canonical tapes and arithmetic without a condition

For tapes of `OrdP` (with a proof `p : OrdP P`, not used in the run):
* `cmpP` and **`cmpP_spec`**: the order of the ranks.
* `canonP`: **`canonP_in`, `canonP_rank`, `canonP_iff`, `canonP_idem`**; `canonP_old`: on `OrdZ` it is `canonZ`.
* `readR P v r`: for a valid ranked tape, the canonical tape or the answer no; `readR_iff`.
* `sumP`, `mulP`, `powrP`: **`sumP_spec`, `mulP_spec`, `powrP_spec`**: in the class, with rank x+y, x·y, x^y, for all pairs.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
variable {P Q R : Pat} {x y : O} {t : Te Ix}

/-! ## Comparison -/

/-- **The comparison of two tapes of the class.** -/
def cmpP (P Q : Pat) (p : OrdP P) (q : OrdP Q) : Ordering := Te.cmp (termP P p) (termP Q q)

theorem cmpP_spec (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (cmpP P Q p q).Compares x y := by
  have a := termP_spec p
  have b := termP_spec q
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact Te.cmp_spec a.nf b.nf

/-! ## The canonical tape -/

/-- **The canonical tape of a tape of the class.** -/
def canonP (P : Pat) (p : OrdP P) : Pat := tapeZ (termP P p)

theorem canonP_in (p : OrdP P) : OrdP (canonP P p) := tapeZ_inP (termP_all p)

theorem canonP_rank (p : OrdP P) : HasRankRaw P x ↔ HasRankRaw (canonP P p) x := by
  have a := (termP_spec p).rank
  have b := (tapeZ_rank (termP P p)).2
  exact ⟨fun h => hasRankRaw_unique a h ▸ b,fun h => hasRankRaw_unique b h ▸ a⟩

/-- **Equal ranks exactly for equal values.** -/
theorem canonP_iff (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    x = y ↔ canonP P p = canonP Q q := by
  constructor
  · rintro rfl
    have b := termP_spec q
    rw [canonP,canonP,(termP_spec p).unique ⟨p.valid,b.nf,by rw [hasRankRaw_unique b.rank hy]; exact hx⟩]
  · intro e
    have h := (canonP_rank p).mp hx
    rw [e] at h
    exact hasRankRaw_unique h ((canonP_rank q).mp hy)

/-- The tape of a normal term is its own canonical tape. -/
theorem canonP_tape (n : Nz t) (p : OrdP (tapeZ t)) : canonP (tapeZ t) p = tapeZ t := by
  rw [canonP,(termP_spec p).unique ⟨p.valid,n,(tapeZ_rank t).2⟩]

/-- **The value is its own value.** -/
theorem canonP_idem (p : OrdP P) (q : OrdP (canonP P p)) : canonP (canonP P p) q = canonP P p :=
  canonP_tape (termP_spec p).nf q

/-- On the smaller class it is the canonical tape from before. -/
theorem canonP_old (p : OrdZ P) : canonP P p.toP = canonZ P p := by
  have a := termZ_spec p
  rw [canonP,canonZ,(termP_spec p.toP).unique ⟨p.valid,a.1,a.2.2⟩]

/-- For a valid ranked tape: the canonical tape, or no. The two proofs are not used in the run. -/
def readR (P : Pat) (v : Valid P) (r : Ranked P) : Option Pat :=
  match decOrdP v r with
  | .isTrue p => some (canonP P p)
  | .isFalse _ => none

theorem readR_iff (v : Valid P) (r : Ranked P) : (readR P v r).isSome = true ↔ OrdP P := by
  unfold readR
  split
  next p _ => exact iff_of_true rfl p
  next p _ => exact iff_of_false (by simp) p

theorem readR_eq (v : Valid P) (r : Ranked P) (p : OrdP P) : readR P v r = some (canonP P p) := by
  unfold readR
  split
  next => rfl
  next h _ => exact absurd p h

/-! ## Arithmetic -/

def sumP (P : Pat) (p : OrdP P) (Q : Pat) (q : OrdP Q) : Pat := tapeZ (Te.add (termP P p) (termP Q q))
def mulP (P : Pat) (p : OrdP P) (Q : Pat) (q : OrdP Q) : Pat := tapeZ (Te.mulT (termP P p) (termP Q q))
def powrP (P : Pat) (p : OrdP P) (Q : Pat) (q : OrdP Q) : Pat := tapeZ (Te.opowT (termP P p) (termP Q q))

/-- **The sum stays in the class.** -/
theorem sumP_spec (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdP (sumP P p Q q) ∧ HasRankRaw (sumP P p Q q) (x+y) := by
  have a := termP_spec p
  have b := termP_spec q
  have t := (tapeZ_rank (Te.add (termP P p) (termP Q q))).2
  rw [vl,(Te.add_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeZ_inP (all_add (termP_all p) (termP_all q)),t⟩

/-- **The product stays in the class.** -/
theorem mulP_spec (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdP (mulP P p Q q) ∧ HasRankRaw (mulP P p Q q) (x*y) := by
  have a := termP_spec p
  have b := termP_spec q
  have t := (tapeZ_rank (Te.mulT (termP P p) (termP Q q))).2
  rw [vl,(Te.mulT_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeZ_inP (all_mulT (termP_all p) (termP_all q)),t⟩

/-- **The power stays in the class.** -/
theorem powrP_spec (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdP (powrP P p Q q) ∧ HasRankRaw (powrP P p Q q) (x^y) := by
  have a := termP_spec p
  have b := termP_spec q
  have t := (tapeZ_rank (Te.opowT (termP P p) (termP Q q))).2
  rw [vl,(Te.opowT_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeZ_inP (all_opowT (termP_all p) (termP_all q)),t⟩

/-- The three values are their own canonical tapes. -/
theorem opsP_canon (p : OrdP P) (q : OrdP Q) :
    (∀ h, canonP (sumP P p Q q) h = sumP P p Q q) ∧ (∀ h, canonP (mulP P p Q q) h = mulP P p Q q) ∧
      (∀ h, canonP (powrP P p Q q) h = powrP P p Q q) := by
  have a := (termP_spec p).nf
  have b := (termP_spec q).nf
  exact ⟨canonP_tape (Te.add_spec a b).1,canonP_tape (Te.mulT_spec a b).1,canonP_tape (Te.opowT_spec a b).1⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonP_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.powrP_spec
