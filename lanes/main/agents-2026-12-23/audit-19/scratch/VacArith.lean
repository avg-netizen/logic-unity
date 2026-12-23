import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof

/-! Audit 19: `SeqOne` as its comment says it. In the module the bound y < x stands inside "exactly one". -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.Audit19
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
set_option autoImplicit false

theorem seqOneStrict : ∀ x < H, ∀ n, (∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x := fun x l n => by
  obtain ⟨y, ⟨e, b⟩, -⟩ := seqOne x l n
  obtain ⟨u, rfl⟩ := name_ord l
  have h (z) (hz : Entry u.ord n z) : z = y := (entry_iff.mp hz).trans (entry_iff.mp e).symm
  exact ⟨⟨y, e, h⟩, fun z hz p => h z hz ▸ b p⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.Audit19
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.Audit19.seqOneStrict
