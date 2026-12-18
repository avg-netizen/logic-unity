import LogicUnity.CrossRepo.DotConeCompactRankGain
import LogicUnity.CrossRepo.BOCalibrationEndpoint

namespace LogicUnity.CrossRepo.DotConeCompactRank
open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA
private abbrev O := Ordinal.{0}

def fundamentalTree (m : ℕ) := compactTree (2^(m+1))

noncomputable def Bheight : O := ⨆ m,height (fundamentalTree m)

theorem fundamentalGain_exact (m : ℕ) :
    BOCalibrationEndpoint.fundamentalGain m = mass (height (fundamentalTree m)) := by
  unfold BOCalibrationEndpoint.fundamentalGain fundamentalTree
  have h : 0 < 2^(m+1) := by positivity
  obtain ⟨k,e⟩ : ∃ k : ℕ, 2^(m+1)=k+1 := ⟨2^(m+1)-1,by omega⟩
  rw [e,gain_exact]

theorem exact_bo : HasRankRaw Named.bo (mass Bheight) := by
  have e := BOCalibrationEndpoint.bo_rank_exact_fundamental_gains
  simpa only [fundamentalGain_exact,←normal_iSup _ mass_normal,Bheight] using e

theorem calibration_height_iff (Oref : O) :
    HasRankRaw Named.bo Oref ↔ mass Bheight = Oref :=
  ⟨hasRankRaw_unique exact_bo,fun e=>e ▸ exact_bo⟩

theorem calibration_fixedpoint_iff (Oref : O) (h : mass Oref = Oref) :
    HasRankRaw Named.bo Oref ↔ Bheight=Oref := by
  rw [calibration_height_iff]
  constructor
  · intro e
    exact mass_normal.strictMono.injective (e.trans h.symm)
  · intro e
    exact (congrArg mass e).trans h

theorem gain_lt_iff (n m : ℕ) :
    BOCutSeries.gain (n+1) < BOCutSeries.gain (m+1) ↔
      height (compactTree (n+1)) < height (compactTree (m+1)) := by
  rw [gain_exact,gain_exact]
  exact mass_normal.strictMono.lt_iff_lt

#print axioms exact_bo
#print axioms calibration_height_iff
#print axioms calibration_fixedpoint_iff
#print axioms gain_lt_iff
end LogicUnity.CrossRepo.DotConeCompactRank
