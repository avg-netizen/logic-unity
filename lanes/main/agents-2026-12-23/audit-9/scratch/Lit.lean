import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam LogicUnity.TrackA LogicUnity.TrackA.Raw
def sh (P : Pat) : String := String.join (P.map fun r => "(" ++ ",".intercalate (r.1.map toString) ++ ")/" ++ toString r.2)
def ow := oneW
def l : List ONote := [oneW 1, oneW (oneW 1), oneW (oneW (.ofNat 2)), oneW (oneW (.ofNat 3)), .oadd (oneW 1) 1 (oneW 1), oneW (oneW (oneW 1)), .ofNat 2, 1]
#eval l.map fun o => (shift (oneW o))
#eval l.forM fun o => IO.println (sh (tapeP o))
#check @fs_www
#print axioms CNam.fs_www
#print axioms CNam.run_mathlib
#print axioms CNam.run_log
#print axioms CNam.run_power
