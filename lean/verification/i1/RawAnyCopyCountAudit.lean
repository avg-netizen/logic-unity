import LogicUnity.CrossRepo.RawAnyCopyCount

open LogicUnity.CrossRepo.RawAnyCopyCount

example : optionStep [0,0,3,4] 0=some [0,0,3] := by decide
example : optionStep [0,0,3,4] 2=some [0,0,3,0,3,0,3] := by decide
example : optionStep [0,0] 0=some [0] := by decide
example : optionStep [0,0] 2=none := by decide

example : Cofinal (fun n=>n%2=1) := by
  intro b
  exact ⟨2*b+1,by omega,by omega⟩

#print axioms exact_strict_child
#print axioms any_count_iff
#print axioms cofinal_counts_iff
#print axioms I1_cofinal_and_M
