import LogicUnity.CrossRepo.RawPointerWords

open LogicUnity.CrossRepo.RawPointerWords

example : step [0,0,3,4] 0=some [0,0,3,0,3] := by decide
example : step [0,0,3,4] 1=some [0,0,3,0,3,0,3,0,3] := by decide
example : step [0,3,3] 0=some [0,3,0,5] := by decide
example : step [0,0] 0=some [0] := by decide
example : step [0,0] 1=none := by decide

#print axioms encode_valid_iff
#print axioms encode_decode
#print axioms word_move
#print axioms rank_iff_word
#print axioms I1_word_and_M
