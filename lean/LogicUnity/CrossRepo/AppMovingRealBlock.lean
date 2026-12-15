import LogicUnity.CrossRepo.AppMovingRealizedEscape

/-! Realized keys carry a period law.

The last row of a valid pattern ends `(…, i, i+1)` with step `ℓ`, so its
word sends the pin of the entry `ℓ` places before the end to the cap top.
Hence every realized cap top lies in the image of the cap word, at a
chart pin `g` that is at least the stage pivot (the entry has index at
least 2). By `period_at_image` the cap row `2^k - d` of the table `A_k`
then hits the top first at column `2^g`, and a row grows by at least one
per column before it hits, so `2^pivot ≤ 2^g ≤ d`. In particular no
realized key lies in the region `Fixed` on which transport is the
identity, and every realized key has row period at least `2^pivot`
(`BigKey`). -/
namespace LogicUnity.CrossRepo.AppMovingRealBlock

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawMacroLeaves RawBLPWellFormed RawCallOrder RawOrderedCopy AppRibbonCopy AppMixedSuffix
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift AppMovingObserver
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingSameCapLow AppMovingRealized
open AppHigherMovingShoulder
open AppFirstMovingCap (depth pivot)
open Proofs.III25 (FirstHit grows_before_hit)

variable {H : Leveled}

/-- The carrying entry of a valid last row: the entry `ℓ` places before
the last one is a pattern index `≥ 2`, and its successor under the row's
action is the last entry `P.length + 1`. -/
theorem carry_entry {P : Pat} (v : Valid P) {r : Row × ℕ} (hr : P.getLast? = some r) :
    ∃ (j : ℕ) (hj : j+r.2<r.1.length), 2≤r.1[j]'(by omega) ∧
      r.1[j+r.2]'hj=P.length+1 := by
  have len := v.base_len
  have rP : r=P[P.length-1]'(by omega) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hr
    exact (Option.some.inj hr).symm
  have row : RowAt (P.length-1+1) r := rP ▸ v.rows (P.length-1) (by omega)
  have own := row.own
  have nxt := row.next
  have fits := row.step_fits
  have nt := row.nontrivial
  have inc := row.increasing
  have ix : P.length-1+1=P.length := by omega
  rw [ix] at own nxt
  refine ⟨r.1.length-1-r.2,by omega,?_,?_⟩
  · by_cases one : r.1.length-1-r.2=1
    · -- only the three-entry rows `(a, i, i+1)/1` carry from index 1
      have three : r.1.length=3 := by
        rcases row.step with o|e|b
        · omega
        · omega
        · rcases b.2.2 with h|h <;> omega
      have e2 : r.1[r.1.length-1-r.2]'(by omega)=fromEnd r.1 2 := by
        unfold fromEnd
        rw [List.getD_eq_getElem _ _ (by omega)]
        congr 1
        omega
      rw [e2,own]
      exact len
    · have j2 : 2≤r.1.length-1-r.2 := by omega
      have a01 := (List.pairwise_iff_getElem.mp inc) 0 1 (by omega) (by omega) (by omega)
      have a1j := (List.pairwise_iff_getElem.mp inc) 1 (r.1.length-1-r.2) (by omega)
        (by omega) (by omega)
      omega
  · have e1 : r.1[r.1.length-1-r.2+r.2]'(by omega)=fromEnd r.1 1 := by
      unfold fromEnd
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1
      omega
    rw [e1,nxt]

/-- The stage pivot is the realized pin 2. -/
theorem realized_pin_two {S : State H} {P : Pat} (R : Realized S P) :
    R.chart.pins 2=pivot H S.stage := by
  rw [R.low 2 (by decide)]
  change kappa _ _ (sourceIndex (S.stage+1) 2)=kappa _ _ (S.stage+2)
  unfold sourceIndex
  congr 1

/-- **Carry law.** A realized cap top is the image of a chart pin `g ≥ pivot`
under the cap word. -/
theorem realized_carry {S : State H} {P : Pat} (R : Realized S P) :
    ∃ g, pivot H S.stage≤g ∧ (canonicalAlgebra H).act S.localCap.word g=S.localCap.top := by
  have lst := R.chart.last
  rw [R.aligned] at lst
  obtain ⟨row,hr,⟨_,acts⟩⟩ := R.chart.rows.last lst
  obtain ⟨j,hj,two,top⟩ := carry_entry R.chart.valid hr
  have a := acts j (by simpa using hj)
  simp only [List.getElem_map] at a
  refine ⟨R.chart.pins (row.1[j]'(by omega)),?_,?_⟩
  · rw [←realized_pin_two R]
    exact R.chart.mono.monotone two
  · rw [a,top,←R.chart.top,R.aligned]

/-- **Period law.** The realized cap row first hits the top at a column
`2^g` with `g ≥ pivot`. -/
theorem realized_period {S : State H} {P : Pat} (R : Realized S P) :
    ∃ g, pivot H S.stage≤g ∧
      FirstHit (2^S.localCap.top) (evalL S.localCap.top (read S.localCap.word)) (2^g) := by
  obtain ⟨g,pg,img⟩ := realized_carry R
  refine ⟨g,pg,?_⟩
  have h := period_at_image H (read S.localCap.word) g
  rw [←canonical_read_action,img] at h
  exact h

/-- A row that first hits the top at column `p` has reverse depth at least `p`. -/
theorem period_le_depth (C : Capped (canonicalAlgebra H)) {p : ℕ}
    (hit : FirstHit (2^C.top) (evalL C.top (read C.word)) p) : p≤depth C := by
  have pos := depth_pos C
  have r := evalL_range C.top (read C.word)
  have g := grows_before_hit r.1 (by unfold depth at pos; omega) hit.1 hit.2.1 hit.2.2.2
  rw [hit.2.2.1] at g
  unfold depth
  omega

/-- **Realized depths are large:** `2^pivot ≤ 2^g ≤ d`. -/
theorem realized_depth_ge {S : State H} {P : Pat} (R : Realized S P) :
    2^(pivot H S.stage)≤depth S.localCap := by
  obtain ⟨g,pg,hit⟩ := realized_period R
  exact (Nat.pow_le_pow_right (by decide) pg).trans (period_le_depth _ hit)

/-- Keys whose row (`2^k - d` in `A_k`) has period at least `2^pivot`. -/
def BigKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  Admissible H r x ∧ ∃ g, pivot H x.1≤g ∧ FirstHit (2^x.2.1) (2^x.2.1-x.2.2) (2^g)

theorem realKey_bigKey {r : ℕ} {x : ℕ × ℕ × ℕ} (h : RealKey H r x) : BigKey H r x := by
  obtain ⟨S,u,⟨P,⟨R⟩⟩,rfl⟩ := h
  refine ⟨key_admissible u,?_⟩
  obtain ⟨g,pg,hit⟩ := realized_period R
  refine ⟨g,pg,?_⟩
  have e : 2^S.localCap.top-depth S.localCap=evalL S.localCap.top (read S.localCap.word) := by
    have r := evalL_range S.localCap.top (read S.localCap.word)
    unfold depth
    omega
  change FirstHit (2^S.localCap.top) (2^S.localCap.top-depth S.localCap) (2^g)
  rw [e]
  exact hit

/-- No realized key lies in the fixed region. -/
theorem realKey_not_fixed {r : ℕ} {x : ℕ × ℕ × ℕ} (h : RealKey H r x) : ¬ Fixed H x := by
  obtain ⟨S,_,⟨P,⟨R⟩⟩,rfl⟩ := h
  have pt := realized_pivot_lt R
  have dg := realized_depth_ge R
  rintro (f|f)
  · exact absurd pt (not_lt.mpr f.le)
  · change depth S.localCap<2^(pivot H S.stage) at f
    omega

/-- Realized keys are big valuation keys. -/
theorem realKey_big_val {r : ℕ} {x : ℕ × ℕ × ℕ} (h : RealKey H r x) :
    BigKey H r x ∧ ValKey H r x :=
  ⟨realKey_bigKey h,realKey_valKey h⟩

#print axioms carry_entry
#print axioms realized_carry
#print axioms realized_period
#print axioms period_le_depth
#print axioms realized_depth_ge
#print axioms realKey_bigKey
#print axioms realKey_not_fixed
#print axioms realKey_big_val

end LogicUnity.CrossRepo.AppMovingRealBlock
