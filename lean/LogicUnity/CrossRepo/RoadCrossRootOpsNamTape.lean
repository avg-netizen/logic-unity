import LogicUnity.CrossRepo.RoadCrossRootOpsLaw

/-!
# CROSS-ROOT: the arithmetic on tapes of `OrdK`

The operations on canonical names, applied to any tapes of `OrdK`. Each always answers; the result is the canonical tape of its rank and lies in `OrdK`.
* `tapeC a`: the tape of a name. `ofTape_tapeC`, `tapeC_inj`, **`tapeC_canon`**: these are exactly the canonical tapes (`canonK_tapeC`).
* **`sumK_spec`**, **`timesK_spec`**, **`omegaK_spec`**, **`subK_spec`**, **`predK_spec`**, **`kindK_spec`**: in `OrdK`, with the exact rank.
* Laws as equalities of tapes: `sumK_assoc`, `sumK_cancel`, `sumK_subK`, `subK_sumK`, `sumK_congr`, `predK_sumK`.
* `canonK_inflate`, `canonK_pointer`: the literal sums and ω-pointers, with stable left part (body) and parts in `OrdK`, have the canonical tapes of these operations.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open Order (IsSuccLimit)
open CNam
variable {P Q R D : Pat} {x y z : O} {a b : CNam} {n : ℕ}

/-! ## Names and tapes -/

/-- The tape of a canonical name. -/
def tapeC (a : CNam) : Pat := tapeN a.1
theorem tapeC_in (a : CNam) : OrdK (tapeC a) := (tapeN_spec a.ord_spec).1
theorem tapeC_rank (a : CNam) : HasRankRaw (tapeC a) a.ord := (tapeN_spec a.ord_spec).2
theorem tapeC_iff : HasRankRaw (tapeC a) x ↔ a.ord = x := ⟨hasRankRaw_unique (tapeC_rank a),fun h => h ▸ tapeC_rank a⟩

theorem ofTape_tapeC (a : CNam) (p : OrdK (tapeC a)) : ofTape (tapeC a) p = a := ord_inj (ord_ofTape p (tapeC_rank a))
theorem tapeC_inj : tapeC a = tapeC b ↔ a = b :=
  ⟨fun h => ord_inj (tapeC_iff.mp (h ▸ tapeC_rank b)),fun h => h ▸ rfl⟩

/-- The canonical tape is the tape of the canonical name. -/
theorem canonK_eq (p : OrdK P) : canonK P p = tapeC (ofTape P p) := rfl
/-- The tapes of canonical names are canonical. -/
theorem canonK_tapeC (a : CNam) (p : OrdK (tapeC a)) : canonK (tapeC a) p = tapeC a := by rw [canonK_eq,ofTape_tapeC]
/-- **The canonical tapes are exactly the tapes of canonical names.** -/
theorem tapeC_canon : (∃ a, P = tapeC a) ↔ ∃ p : OrdK P, canonK P p = P :=
  ⟨fun ⟨a,e⟩ => by subst e; exact ⟨tapeC_in a,canonK_tapeC a _⟩,fun ⟨p,e⟩ => ⟨ofTape P p,e.symm⟩⟩

/-! ## Operations -/

/-- **Sum, finite multiple, ·ω, left subtraction, predecessor and kind** of the ranks of tapes of `OrdK`. The proofs are not used in the run. -/
def sumK (P Q : Pat) (p : OrdK P) (q : OrdK Q) : Pat := tapeC (ofTape P p+ofTape Q q)
def timesK (n : ℕ) (P : Pat) (p : OrdK P) : Pat := tapeC (n • ofTape P p)
def omegaK (P : Pat) (p : OrdK P) : Pat := tapeC (ofTape P p).mulW
def subK (P Q : Pat) (p : OrdK P) (q : OrdK Q) : Pat := tapeC (ofTape P p-ofTape Q q)
def predK (P : Pat) (p : OrdK P) : Pat := tapeC (ofTape P p).predC
def kindK (P : Pat) (p : OrdK P) : Kind3 := (ofTape P p).kindC

theorem sumK_spec (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : OrdK (sumK P Q p q) ∧ HasRankRaw (sumK P Q p q) (x+y) :=
  ⟨tapeC_in _,tapeC_iff.mpr (by rw [ord_add,ord_ofTape p r,ord_ofTape q s])⟩
theorem timesK_spec (n : ℕ) (p : OrdK P) (r : HasRankRaw P x) : OrdK (timesK n P p) ∧ HasRankRaw (timesK n P p) (x*n) :=
  ⟨tapeC_in _,tapeC_iff.mpr (by rw [ord_nsmul,ord_ofTape p r])⟩
theorem omegaK_spec (p : OrdK P) (r : HasRankRaw P x) : OrdK (omegaK P p) ∧ HasRankRaw (omegaK P p) (x*ω) :=
  ⟨tapeC_in _,tapeC_iff.mpr (by rw [ord_mulW,ord_ofTape p r])⟩
/-- Ordinal subtraction: for `y ≤ x` the rank `z` is the one with `y + z = x`, otherwise 0. -/
theorem subK_spec (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : OrdK (subK P Q p q) ∧ HasRankRaw (subK P Q p q) (x-y) :=
  ⟨tapeC_in _,tapeC_iff.mpr (by rw [ord_sub,ord_ofTape p r,ord_ofTape q s])⟩
theorem predK_spec (p : OrdK P) (r : HasRankRaw P (x+1)) : OrdK (predK P p) ∧ HasRankRaw (predK P p) x :=
  ⟨tapeC_in _,tapeC_iff.mpr (ord_predC (ord_ofTape p r))⟩
/-- **Zero, successor and limit are decided on all tapes of `OrdK`.** -/
theorem kindK_spec (p : OrdK P) (r : HasRankRaw P x) (k : Kind3) : kindK P p = k ↔ k.Is x := by
  rw [kindK,kindC_spec,ord_ofTape p r]
/-- A tape of rank zero or of limit rank gets its canonical tape. -/
theorem predK_of (p : OrdK P) (h : kindK P p ≠ .succ) : predK P p = canonK P p := by rw [predK,predC_of h]; rfl

/-- The results are canonical. -/
theorem sumK_canon (p : OrdK P) (q : OrdK Q) (h : OrdK (sumK P Q p q)) : canonK _ h = sumK P Q p q := canonK_tapeC _ _
theorem timesK_canon (p : OrdK P) (h : OrdK (timesK n P p)) : canonK _ h = timesK n P p := canonK_tapeC _ _
theorem omegaK_canon (p : OrdK P) (h : OrdK (omegaK P p)) : canonK _ h = omegaK P p := canonK_tapeC _ _
theorem subK_canon (p : OrdK P) (q : OrdK Q) (h : OrdK (subK P Q p q)) : canonK _ h = subK P Q p q := canonK_tapeC _ _
theorem predK_canon (p : OrdK P) (h : OrdK (predK P p)) : canonK _ h = predK P p := canonK_tapeC _ _

/-! ## Laws on tapes -/

theorem canonK_iff_name (p : OrdK P) (q : OrdK Q) : canonK P p = canonK Q q ↔ ofTape P p = ofTape Q q := by
  rw [canonK_eq,canonK_eq,tapeC_inj]

/-- The sum depends on the ranks only. -/
theorem sumK_congr {P' Q' : Pat} (p : OrdK P) (q : OrdK Q) (p' : OrdK P') (q' : OrdK Q') (e : canonK P p = canonK P' p')
    (e' : canonK Q q = canonK Q' q') : sumK P Q p q = sumK P' Q' p' q' := by
  unfold sumK
  rw [(canonK_iff_name p p').mp e,(canonK_iff_name q q').mp e']

/-- **Associativity**, as an equality of tapes. -/
theorem sumK_assoc (p : OrdK P) (q : OrdK Q) (r : OrdK R) (h : OrdK (sumK P Q p q)) (k : OrdK (sumK Q R q r)) :
    sumK (sumK P Q p q) R h r = sumK P (sumK Q R q r) p k := by
  unfold sumK at h k ⊢
  rw [ofTape_tapeC,ofTape_tapeC,add_assoc]

/-- **Left cancellation.** -/
theorem sumK_cancel (p : OrdK P) (q : OrdK Q) (r : OrdK R) : sumK P Q p q = sumK P R p r ↔ canonK Q q = canonK R r := by
  rw [sumK,sumK,tapeC_inj,add_left_cancel',canonK_iff_name]

/-- **Q + (P − Q) = P**, for `y ≤ x`. -/
theorem sumK_subK (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : y ≤ x) (h : OrdK (subK P Q p q)) :
    sumK Q (subK P Q p q) q h = canonK P p := by
  unfold subK at h ⊢
  rw [sumK,ofTape_tapeC,add_sub_of_le (by rw [le_ord,ord_ofTape p r,ord_ofTape q s]; exact l)]; rfl

theorem subK_sumK (p : OrdK P) (q : OrdK Q) (h : OrdK (sumK P Q p q)) : subK (sumK P Q p q) P h p = canonK Q q := by
  unfold sumK at h ⊢
  rw [subK,ofTape_tapeC,add_sub_left]; rfl

theorem predK_sumK (p : OrdK P) (h : OrdK (sumK P stem p stemK_in)) : predK (sumK P stem p stemK_in) h = canonK P p := by
  unfold sumK at h ⊢
  rw [predK,ofTape_tapeC,show ofTape stem stemK_in = 1 from rfl,CNam.pred_succ]; rfl

/-! ## The literal operations of the class -/

/-- **The literal isolated sum has the canonical tape of the sum.** -/
theorem canonK_inflate (p : OrdK P) (q : OrdK (base++D)) (s : Stable P) (d : Isolated D) (h : OrdK (inflate P D)) :
    canonK _ h = sumK P (base++D) p q := by
  obtain ⟨x,r⟩ := p.rank
  obtain ⟨y,t⟩ := q.rank
  rw [canonK_eq,sumK,tapeC_inj,ord_iff,ord_add,ord_ofTape p r,ord_ofTape q t]
  exact ord_ofTape h (add_isolated p.valid s q.valid d r t)

/-- **The literal ω-pointer has the canonical tape of ·ω.** -/
theorem canonK_pointer (p : OrdK (base++D)) (s : Stable (base++D)) (d : Isolated D) (l : 0 < D.length) (h : OrdK (omegaPointer D)) :
    canonK _ h = omegaK (base++D) p := by
  obtain ⟨x,r⟩ := p.rank
  rw [canonK_eq,omegaK,tapeC_inj,ord_iff,ord_mulW,ord_ofTape p r]
  exact ord_ofTape h (omega_pointer_rank l p.valid s d r)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sumK_assoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.kindK_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonK_pointer
