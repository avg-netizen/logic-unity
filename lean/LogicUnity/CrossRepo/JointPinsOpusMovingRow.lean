import LogicUnity.CrossRepo.JointPinsOpusLowerCut

/-!
# JOINTPINS (`E` side): under a normal measure a pin moves below `S_E`

Under a normal measure, the homogeneous charts of `JointPinsLos.chart_set` carry the shift row
`E 1 (a, b) (b, c)`, which moves its interior pin `b ↦ a`.  The demand "a shift row of width one"
is unparameterized, so it has a realization with top `< S_E`.  Hence:

* `exists_moving_row_below_stageOne`: there is a row with roof `< S_E` that moves an interior pin;
* `not_cutLowerData_of_normalMeasure`: `CutLowerData B` fails for every `B` above that roof, in
  particular `¬ CutLowerData S_E`.

So the old package cannot be applied at `S_E` (nor anywhere above the first moving roof).  The
field that fails is `eqBelowTop`, which the closure engine never uses; `LowerCut`
(`JointPinsOpusLowerCut`) drops it.
-/

namespace LogicUnity.CrossRepo.JointPinsOpusMovingRow

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection (HomogFor)

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The one-row demand on three points `v 0 < v 1 < v 2`: `E 1 (v 0, v 1) (v 1, v 2)`. -/
def shiftRow : RowReq 3 :=
  ⟨⟨1, by omega⟩, ((fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 3)),
    (fun i : Fin 2 => (⟨i.1 + 1, by omega⟩ : Fin 3)))⟩

def shiftDemand : PosDemand 3 := {shiftRow}

theorem row_of_realizes_shift {w : Fin 3 → Ω} (hw : JointPinsCoreLocation.Realizes shiftDemand w) :
    E 1 (fun i => if i = 0 then w 0 else w 1) (fun i => if i = 0 then w 1 else w 2) := by
  have h := hw.2 shiftRow (Finset.mem_singleton_self _)
  refine h.congr (fun i hi => ?_) (fun i hi => ?_)
  · change i ≤ 1 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [padIdx, shiftRow]
    · simp [padIdx, shiftRow]
  · change i ≤ 1 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [padIdx, shiftRow]
    · simp [padIdx, shiftRow]

/-- **Under a normal measure the shift demand is realizable.** -/
theorem shiftDemand_realizable (M : NormalMeasure Ω) :
    ∃ w : Fin 3 → Ω, JointPinsCoreLocation.Realizes shiftDemand w := by
  classical
  obtain ⟨G, GU, charts⟩ := chart_set M
  obtain ⟨x₀, hx₀⟩ := M.U.nonempty_of_mem GU
  obtain ⟨a, ha, -⟩ := M.above GU x₀
  obtain ⟨b, hb, hab⟩ := M.above GU a
  obtain ⟨c, hc, hbc⟩ := M.above GU b
  let X : ℕ → Ω := fun i => if i = 0 then a else if i = 1 then b else c
  have inc : ∀ i j, i < j → j ≤ 2 → X i < X j := by
    intro i j ij j2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    · simpa [X] using hab
    · simpa [X] using hab.trans hbc
    · simpa [X] using hbc
  have inG : ∀ i ≤ 2, X i ∈ G := by
    intro i hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · simpa [X] using ha
    · simpa [X] using hb
    · simpa [X] using hc
  have H : HomogFor (types (Ω := Ω)) 2 X := charts 2 X inc inG
  have row : E 1 (X ∘ fun i => i) (X ∘ fun i => i + 1) :=
    chart H (n := 1) (I := fun i => i) (J := fun i => i + 1)
      (fun i j ij _ => ij) (fun i j ij _ => by omega) (fun i _ => by omega) le_rfl
  refine ⟨fun i => X i.1, fun i j ij => inc i.1 j.1 ij (by omega), fun r hr => ?_⟩
  rw [Finset.mem_singleton.mp hr]
  refine row.congr (fun i hi => ?_) (fun i hi => ?_)
  · simp [padIdx, shiftRow, show i < 2 by omega]
  · simp [padIdx, shiftRow, show i < 2 by omega]

/-- **A moving row below `S_E`.**  Under a normal measure there is a width-one row whose roof
is below `S_E` and whose interior pin moves. -/
theorem exists_moving_row_below_stageOne (M : NormalMeasure Ω) :
    ∃ x y : ℕ → Ω, E 1 x y ∧ x 0 < y 0 ∧
      y 1 < (iterCore (normalMeasure_omegaRegular M) 1).1 := by
  set hreg := normalMeasure_omegaRegular M
  obtain ⟨t, ht⟩ := exists_leastTop (shiftDemand_realizable M)
  obtain ⟨w, hw, hwt⟩ := ht.1
  have htlt : t < (iterCore hreg 1).1 := by
    have : t ∈ Set.Iio (iterCore hreg 1).1 := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨2, shiftDemand⟩, t, ht, le_rfl⟩
    exact this
  refine ⟨_, _, row_of_realizes_shift hw, ?_, ?_⟩
  · simpa using hw.1 (show (0 : Fin 3) < 1 by decide)
  · show (if (1 : ℕ) = 0 then w 1 else w 2) < _
    rw [if_neg (by omega), show w 2 = t from hwt]
    exact htlt

/-- **The old cut package fails at `S_E`** (and above the roof of any moving row). -/
theorem not_cutLowerData_of_normalMeasure (M : NormalMeasure Ω) :
    ∃ t < (iterCore (normalMeasure_omegaRegular M) 1).1,
      ∀ B : Ω, t < B → ¬ CutLowerData B := by
  obtain ⟨x, y, hE, hmove, hroof⟩ := exists_moving_row_below_stageOne M
  refine ⟨y 1, hroof, fun B hB hcut => ?_⟩
  exact hmove.ne (hcut.eqBelowTop 1 x y hE hB 0 (by omega))

theorem not_cutLowerData_stageOne (M : NormalMeasure Ω) :
    ¬ CutLowerData (iterCore (normalMeasure_omegaRegular M) 1).1 := by
  obtain ⟨t, ht, h⟩ := not_cutLowerData_of_normalMeasure M
  exact h _ ht

end LogicUnity.CrossRepo.JointPinsOpusMovingRow

open LogicUnity.CrossRepo.JointPinsOpusMovingRow in
#print axioms shiftDemand_realizable
open LogicUnity.CrossRepo.JointPinsOpusMovingRow in
#print axioms exists_moving_row_below_stageOne
open LogicUnity.CrossRepo.JointPinsOpusMovingRow in
#print axioms not_cutLowerData_stageOne
