theorem clash_three : Clash (rootF 3) ((rawStep (rootF 3) 0).getD []) ((rawStep (rootF 3) 1).getD []) ((M ((rawStep (rootF 3) 0).getD [])).getD []) ((M ((rawStep (rootF 3) 1).getD [])).getD [])
    ((rawStep (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 7) 0).getD []) ((rawStep (((M ((rawStep (rootF 3) 1).getD [])).getD []).take 7) 0).getD [])
    (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 6++[sR 7])
    ((RawCallOrder.walk rawStep (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 8) [0,0,0]).getD []) 0 1 7 [0,0,0] where
  goA := by decide +kernel
  goB := by decide +kernel
  caseA := by decide +kernel
  caseB := by decide +kernel
  doneA := by decide +kernel
  doneB := by decide +kernel
  size := by decide +kernel
  stepA := by decide +kernel
  stepB := by decide +kernel
  inA := by decide +kernel
  inB := by decide +kernel
  last := by decide +kernel
  more := by decide +kernel
  top := ⟨sR 8,by decide +kernel⟩
theorem clash_four : Clash (rootF 4) ((rawStep (rootF 4) 0).getD []) ((rawStep (rootF 4) 1).getD []) ((M ((rawStep (rootF 4) 0).getD [])).getD []) ((M ((rawStep (rootF 4) 1).getD [])).getD [])
    ((rawStep (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 6) 0).getD []) ((rawStep (((M ((rawStep (rootF 4) 1).getD [])).getD []).take 6) 0).getD [])
    (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 5++[sR 6])
    ((RawCallOrder.walk rawStep (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 7) [0,0,0]).getD []) 0 1 6 [0,0,0] where
  goA := by decide +kernel
  goB := by decide +kernel
  caseA := by decide +kernel
  caseB := by decide +kernel
  doneA := by decide +kernel
  doneB := by decide +kernel
  size := by decide +kernel
  stepA := by decide +kernel
  stepB := by decide +kernel
  inA := by decide +kernel
  inB := by decide +kernel
  last := by decide +kernel
  more := by decide +kernel
  top := ⟨sR 7,by decide +kernel⟩
theorem rootF_valid : Valid (rootF 3) ∧ Valid (rootF 4) := ⟨valid_iff_syntax.mpr (by decide +kernel),valid_iff_syntax.mpr (by decide +kernel)⟩
/-- **Two roots with five rows where the comparison is not the order of ranks**: without the question whether they have a rank, for `Fit` contains that they have one. -/
theorem five_not_fit : ¬ Fit (rootF 3) ∧ ¬ Fit (rootF 4) := ⟨clash_three.not_fit rootF_valid.1,clash_four.not_fit rootF_valid.2⟩
