import LogicUnity.CrossRepo.RealizeQiComparison
import LogicUnity.CrossRepo.RoadCrossRootMainTrackFamilies
open LogicUnity.CrossRepo RealizeQiSource RealizeQiComparison
-- κ₄ is the critical point of j·u₃; it is at least n iff its residue in the n-th table is 2^n (`zero_iff`)
#eval (List.range 13).map fun n => (n, residue n (orbitWord 4), 2^n)
#eval (List.range 8).map fun n => (n, residue n (orbitWord 3), 2^n)
