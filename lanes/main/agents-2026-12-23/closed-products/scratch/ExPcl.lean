import MainMeasPclProg
open LogicUnity.CrossRepo.MainMeasPcl LogicUnity.CrossRepo.MainMeasPrd LogicUnity.CrossRepo.MainMeasCalc
abbrev T := Tx ℕ
-- κ^(ω^ω)·ω + 1, κ the first seed
def e1 : T := [[(some 0, [1]), (none, [])], []]
-- κ^ω + ω^ω
def e2 : T := [[(some 0, [0])], [(none, [0])]]
-- seeds 5 and 9: the copy with the first seeds has the same pattern
def e3 : T := [[(some 9, [0]), (some 5, [])]]
#eval hs (hull [e1])
#eval hs (hull [e2])
#eval hs (hull [e3])
#eval let D := pat [e1]; (D.1, D.2.length, decide (CP D), nc D, (List.range D.1).map (nm D))
#eval let D := pat [e3]; (D.1, D.2.length, decide (CP D), nc D, (List.range D.1).map (nm D))
#eval ([[[[]]], [[[(none, [])]]]] : List (List T)).map fun v => ((pat v).1, nc (pat v))
-- the facts of {0, 2} and of {0, 1, κ^ω} are not a pattern
#eval decide (CP (typN ([[], [[], []]] : List T)))
#eval decide (CP (typN ([[], [[]], [[(some 0, [0])]]] : List T)))
