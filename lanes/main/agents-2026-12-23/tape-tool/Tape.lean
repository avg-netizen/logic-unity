import LogicUnity.CrossRepo.RoadCrossRootToolMain

/-! Starts the compiled front end `RoadCrossRootToolMain`. `valid: yes` and `valid: no`, like every other answer, come from `Tool.answer`
(`answer_means`). Usage: see `README.md`. -/
def main (args : List String) : IO Unit := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.main args
