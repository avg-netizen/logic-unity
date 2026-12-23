section
open UnitForestOrdinalFreeReversal WeakbaseOrdinalFreeHelpers SubtleOmega

/-- With a normal measure there is no descending sequence of notations at all. So in `weakbase_chain`
the conclusion of the first clause and both sides of the other two are true. The content of the clauses
is the computable construction. -/
theorem weakbase_right_side {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (M : NormalMeasure Ω) :
    ¬ ∃ a, Desc NoteLess a :=
  UnitForestLiteralRawLift.general_rank_implies_no_descending_notation (ranked_of_normalMeasure M)

end

