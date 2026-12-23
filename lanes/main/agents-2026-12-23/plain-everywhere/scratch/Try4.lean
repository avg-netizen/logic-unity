import PureHole
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath.Above.Product
def keyOf (s:Sp) := s.key
#check @KLt
#print KLt
example : (Tr.big .cls sd par1 ins1 inW).desc.isSome = true := by decide +kernel
example : sd.desc = some (pureD .seed) := by decide +kernel
example : ins1.key = some (some (1,.seed,.seed)) := by decide +kernel
example : (Tr.big .cls sd par1 ins1 inW).desc = par2.desc := by decide +kernel
example : par1.desc ≠ par2.desc := by decide +kernel
example : inW.inc (pureD .seed) (some (1,.seed,.seed)) = none := by decide +kernel
#check @Block.rank
#check @jump_epsilon
#check @good_unique
#check @next_at
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
