import LogicUnity.CrossRepo.RealizeQiComparison
open LogicUnity.CrossRepo RealizeQiSource RealizeQiComparison
#eval (List.range 5).map fun n => (n, (List.range 5).map fun i => residue n (orbitWord i))
