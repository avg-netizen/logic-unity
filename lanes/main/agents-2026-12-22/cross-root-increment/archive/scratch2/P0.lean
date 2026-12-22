import LogicUnity.CrossRepo.RoadCrossRootIncWord
open Ordinal
def omN : NONote := ⟨ONote.oadd 1 1 0, ONote.NF.oadd (by infer_instance) 1 ONote.NFBelow.zero⟩
theorem omN_repr : omN.repr = ω := by
  show ONote.repr (ONote.oadd 1 1 0) = ω
  simp [ONote.repr]
#print axioms omN_repr
