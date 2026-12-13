import LogicUnity.Lanes.AstraA8.ExcessInit
import LogicUnity.Lanes.AstraA8.WideMany

namespace LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawRelativeClosure
open LogicUnity.Lanes.AstraA

/-- The unbounded moved-name family of A-R806 is not a family of
descendants of Qi's p_init: all its members with at least three
moved names have an excess-width caller absent from strict descendants. -/
theorem fan_separate {k : ℕ} (lo : 3≤k) :
    ¬ Under Named.init (history k++[fan k]) := by
  intro u
  have n : (history k++[fan k]).length=3*k+2 := by
    simp only [history,List.length_append,List.length_singleton,spread_len];omega
  have ne : history k++[fan k]≠Named.init := by
    intro e
    have size := congrArg List.length e
    change (history k++[fan k]).length=7 at size
    omega
  have h := init_large_rows_balanced u ne (by simp : fan k∈history k++[fan k])
    (by rw [fan_len];omega)
  rw [fan_len] at h
  change 2*k+2≤2*k+1 at h
  omega

#print axioms fan_separate
end LogicUnity.Lanes.AstraA8.Wide.Excess

