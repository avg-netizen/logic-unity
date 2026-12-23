import LogicUnity.CrossRepo.RoadCrossRootOpsCountNf
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
#print axioms nfT_iff
#print axioms image_dec
#check @nfT_iff
#check @image_dec
def w (a : At) : Tm := .at a .z
def one : Tm := .pw .z .z
def e0 : At := .ix .z
def om : Tm := .pw one .z
def P1 : At := .mv 0 .sd .sd .z      -- first point above the seed
def P2 : At := .mv 1 .sd .sd .z      -- first point of the next stage
def tests : List (String × Tm × Bool) := [
 ("0",.z,true),("1",one,true),("w^e0 as power",.pw (w e0) .z,false),("e0",w e0,true),("eps_e0",w (.ix (w e0)),true),
 ("eps_C as index",w (.ix (w .sd)),false),("eps_(C+1)",w (.ix (.at .sd one)),true),("eps_P as index",w (.ix (w P1)),false),
 ("1+w",.pw .z om,false),("w+1",.pw one one,true),("e0+C",.at e0 (w .sd),false),("C+e0",.at .sd (w e0),true),("C+w^(C+1)",.at .sd (.pw (.at .sd one) .z),false),("w^(C+1)+C",.pw (.at .sd one) (w .sd),true),
 ("P1",w P1,true),("P1 with position e0 < C",w (.mv 0 e0 .sd .z),false),("coefficient e0",w (.mv 0 .sd e0 .z),true),
 ("point, q a point of the next stage",w (.mv 0 .sd P2 .z),false),("the same, c = 1",w (.mv 0 .sd P2 one),true),
 ("c a point of the next stage",w (.mv 0 .sd .sd (w P2)),false),("the same plus 1",w (.mv 0 .sd .sd (.at P2 one)),true),
 ("position at the point",w (.mv 0 P2 P2 .z),true),("q = own point",w (.mv 0 .sd P1 .z),true),("c = own point",w (.mv 0 .sd .sd (w P1)),true),
 ("q a point with larger position",w (.mv 0 .sd (.mv 0 P1 .sd .z) .z),false)]
#eval tests.filterMap fun (s,t,b) => if nfT t == b then none else some s
#eval tests.map fun (s,t,_) => (s,nfT t,attT t)
example : (Tm.at (.ix .z) .z).Nf := by decide +kernel
