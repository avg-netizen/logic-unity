import LogicUnity.Lanes.AstraA7.ParamBO

/-! Statement pin for the rank of Qi's p_BO (integrator's check, 2026-12-13).
Written outside the lane's namespace. It fixes the literal rows of the
pattern, taken from the TeX source of Qi's paper as transcribed in
`tracks/A-reflection-algebra/code/blp.py` (`P_BO`), unfolds `Ranked`, and
prints the axioms of the pinned statement. -/

open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- Qi's p_BO, row by row. -/
def pBO : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
   ([2,5,6,7],1),([0,1,2,5,7,8],3)]

theorem named_bo_literal : LogicUnity.Lanes.AstraA.Named.bo=pBO := by decide

theorem ranked_unfold (P : Pat) :
    LogicUnity.CrossRepo.RawMacroLeaves.Ranked P ↔
      ∃ α,HasRankRaw P α := Iff.rfl

/-- Some ordinal satisfies Qi's literal rank relation at p_BO. -/
theorem pBO_has_rank : ∃ α,HasRankRaw pBO α :=
  named_bo_literal ▸
    LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked

#print axioms pBO_has_rank
#check @HasRankRaw
