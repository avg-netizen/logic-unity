import MainMeasMovProg
open LogicUnity.CrossRepo.MainMeasMov
#eval minCopies (3, [])
#eval minCopies (3, [[(0,1),(1,2)]])
#eval minCopies (3, [[(0,1),(2,2)]])
#eval decide (Occurs (3, [[(0,1),(2,2)]]))
#eval (List.range 4).map fun r => decide (OccursPow r (3, [[(0,1),(2,2)]]))
-- tower 2: seeds 0..3
#eval (List.range 5).map fun r => decide (OccursPow r (4, [[(0,1),(2,2)],[(0,2),(3,3)]]))
#eval (List.range 5).map fun r => decide (OccursPow r (5, [[(0,1),(2,2)],[(0,2),(3,3)],[(0,3),(4,4)]]))
#eval (List.range 5).map fun r => decide (OccursPow r (5, [[(0,1),(2,2),(3,4)]]))
#print axioms minCopies_primrec
#print axioms minCopies_iff
