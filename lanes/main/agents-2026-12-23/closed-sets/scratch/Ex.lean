import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub
open LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasCalc
-- ω+2; ε·ω^ω·ω + 1 for the first seed; two seeds
def v1 : List (Tm ℕ) := [[(none,[0]),(none,[]),(none,[])]]
def v2 : List (Tm ℕ) := [[(some 0,[1,0]),(none,[])]]
def v3 : List (Tm ℕ) := [[(some 1,[]),(some 0,[2])], [(none,[0,0])]]
#eval hs v1
#eval hs v2
#eval hs v3
-- the closure conditions of the pattern on facts, without the search for a copy
def facts (k : Bool) (D : Dat) : Bool := decide (Canon D) && decide (∀ b < D.1, ∀ a < b, Tr D (0, a, b, a)) && decide (Sh k D.1 (Tr D))
#eval [facts true (typN (hs v1)), facts false (typN (hs v1)), facts true (typN (hs v2)), facts true (typN (hs v3))]
-- {0,1,2,ω,ω+2}: closed for Carlson, not for the parts; {0,1,ω,ω+2}: for neither
def v4 : List (Tm ℕ) := srt [[], [(none,[])], e2, ew, ew2]
def v5 : List (Tm ℕ) := srt [[], [(none,[])], ew, ew2]
#eval [facts true (typN v4), facts false (typN v4), facts true (typN v5), facts false (typN v5)]
