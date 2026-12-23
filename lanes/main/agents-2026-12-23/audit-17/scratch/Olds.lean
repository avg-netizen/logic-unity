import LogicUnity.CrossRepo.RoadCrossRootWqoZlow
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMain
/-! Audit 17: the classes in `nest_covL` are inhabited; the tapes of `noV_needed`. -/
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
theorem three_in : OrdP duoP ∧ OrdP sqP ∧ OrdP wwP := ⟨mx_in 0 2,pw_in,pw_in⟩
theorem both_ways : (∃ (p : OrdP duoP) (q : OrdP sqP), covOne _ _ p q = true) ∧ ∃ (p : OrdP sqP) (q : OrdP wwP), covOne _ _ p q = false :=
  ⟨⟨three_in.1,three_in.2.1,nest_covL.1.2.1 _ _⟩,three_in.2.1,three_in.2.2,nest_covL.2.2.1 _ _⟩
def sk : Shape.Kd → String
  | .B => "B" | .R => "R" | .N t => s!"N{t}" | .K t => s!"K{t}" | .F t => s!"F{t}" | .S t z => s!"S{t},{z}" | .V => "V"
def shw (P : LogicUnity.TrackA.Raw.Pat) : String := " ".intercalate ((List.range P.length).map fun i => sk (Shape.kdAt P (i+1)))
#eval shw topU
#eval shw topV
#print axioms both_ways
