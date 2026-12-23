import LogicUnity.CrossRepo.RoadCrossRootOpsNamTape
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath BOPath.Above BOPath.Above.Product
/-! Are the canonical tapes of `OpsUnique` (`canonK`) and of `OpsCanon` (`canonZ`, by `tapeZ`) the same? -/
def t2 := tapeC (CNam.mulW (CNam.mulW 1))
def z2 := tapeZ (.pw (.pw .z (.pw .z .z)) .z)
#eval (t2 == z2, t2, z2)
def tC := canonK _ (OrdZ.base factor_tree).toK
def zC := canonZ _ (OrdZ.base factor_tree)
#eval (tC == zC, tC, zC)
