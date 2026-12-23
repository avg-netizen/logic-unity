import WqoSyn
import TreeEx
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
example : Sp.eps.le .eps = true := rfl
example : Sp.eps.le .eps = true := by decide +kernel
example : Mixed.test .seed .seed = true := by decide +kernel
example : oLe .zero .zero = true := by decide +kernel
example : sd.le sd = true := by decide +kernel
example : mixT.le letT = true := by decide +kernel
