import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.RoadPatMatHunWo
/-! The case N = 2: what our Lean says together. Nothing here is new; the parts are `type_std_le`, `HeightChainUpper.answer`,
`HeightWilkenTrace.A_eq_C`, `C_eq_O`. -/
open LogicUnity.CrossRepo Proofs.N61

theorem two : Ordinal.type (PatMat.StdLt 2) ≤ canonicalAnswer 2 ∧
    canonicalAnswer 2 = Alexander313.Carlson.coreBound ∧
    canonicalAnswer 2 = Wilken2021.oneInf Wilken2021.stdΩ ∧ canonicalAnswer 2 = DotBuchholzReference.O :=
  ⟨PatMat.type_std_le 2, HeightWilkenTrace.A_eq_C, HeightWilkenTrace.A_eq_C.trans HeightWilkenTrace.C_eq_W,
    HeightWilkenTrace.A_eq_C.trans HeightWilkenTrace.C_eq_O⟩
#print axioms two
#check @PatMat.type_all_le
#check @PatMat.lt_wf
