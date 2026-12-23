import WqoSyn
import TreeEx
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def tX : Tr := .row .cls sd ins1 (.one ins1)
def tB : Tr := .row .cls tX ins1 (.one ins1)
def t1 : Tr := .row .cls tB ins1 (.one ins1)
def t2 : Tr := .row .cls tB (.ins 0 tX sd) (.one (.ins 0 tX sd))
def cmpT (s t : Tr) := s.desc.bind fun D => t.desc.map fun E => cmpG D E
#eval cmpT t1 t2
#eval (t1.le t2, t2.le t1, tX.le tB, tX.le t2, tB.le t2, mixT.le nestT, mixT.le letT, letT.le nestT, upT.le bigT, mixT.le bigT, t1.le t1)
def all := [sd,tX,tB,t1,t2,mixT,nestT,letT,upT,bigT]
#eval all.map fun s => all.map fun t => (s.le t, (cmpT s t))
#eval (all.flatMap fun s => all.map fun t => (s.le t == false || cmpT s t != some .gt)).all id
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
