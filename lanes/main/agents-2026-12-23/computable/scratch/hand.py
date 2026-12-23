s=open('hand1.lean').read()
hdr="""import LogicUnity.CrossRepo.RoadCrossRootMainCompMore
/-!
# Programs with functions on `Fin d` or changing tape functions, in a form that `rc` can follow

`Mixed.move` has its children as a function on `Fin d`; here they are a list. `Mixed.rows` and the reader `descend` change the tape function on the way; here the state is the number of times it was raised.
-/
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

"""
open('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootMainCompHand.lean','w').write(hdr+s+"end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n")
