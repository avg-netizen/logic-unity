import LogicUnity.CrossRepo.RoadCoreTwoPlain
open LogicUnity.CoreTwo
def D0 := Data.chain 3
def go (D : Data) (i : Instr) : Data := if D.Can i then D.put i else D
-- a point below 0; then {0,1} below 2 over nothing, by down₂ from 1 <₂ 2 : a copy of {1} below 1 with mark
def D1 := go D0 ⟨0, 0, [0], [], [], [1], 0⟩
def D2 := go D1 ⟨1, 1, [1], [0, -1/2], [], [], 2⟩
def D3 := go D2 ⟨2, 2, [1/2], [0], [], [0, 1, 2], 1⟩
#eval (D1.pts, D1.g1, D1.g2)
#eval (D2.pts, D2.g1, D2.g2)
#eval (D3.pts, D3.g1, D3.g2)
