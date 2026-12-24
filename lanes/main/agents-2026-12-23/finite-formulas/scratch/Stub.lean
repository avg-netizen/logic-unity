import LogicUnity.CrossRepo.RoadWeakBaseLinTree
import LogicUnity.CrossRepo.RoadWeakBaseFosList
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
/-! Temporary stand-ins for functions that the other agent provides. Not for the library. -/
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
axiom dmov : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mov (v 0) (v 1) (v 2) (v 3) : 𝔐.N)
axiom drai : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (rai (v 0) : 𝔐.N)
axiom dmp1 : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (mp1 (v 0) : 𝔐.N)
axiom dmp2 : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (mp2 (v 0) : 𝔐.N)
axiom dmpk : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (mpk (v 0) : 𝔐.N)
axiom dmpw : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (mpw (v 0) : 𝔐.N)
axiom dcan : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (can (v 0) : 𝔐.N)
axiom dsh : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (sh (v 0) : 𝔐.N)
axiom dsLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => sLt (v 0 : 𝔐.N) (v 1)
end LogicUnity.CrossRepo.WeakBase.Uni
