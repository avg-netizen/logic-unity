import LogicUnity.CrossRepo.RoadCrossRootPlainRunNamesProof

/-! The strict form of `NatSumKnown`: exactly one natural sum among all ordinals, and it is below H. It follows from the plain statements alone. -/
namespace Audit21
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain

theorem natSum_strict (h : CountResults) : ∀ x < H, ∀ y < H, (∃! z, NatSum x y z) ∧ ∀ z, NatSum x y z → z < H := by
  intro x hx y hy
  have P := h.1.1.1
  have uniq : ∀ z z', NatSum x y z → NatSum x y z' → z = z' := by
    rintro z z' ⟨l, m, n, a, b, c, p⟩ ⟨l', m', n', a', b', c', p'⟩
    have e1 := (P x hx).unique a a'
    have e2 := (P y hy).unique b b'
    subst e1 e2
    have e : n = n' := (p.trans p'.symm).eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) c.1 c'.1
    rw [← c.2.2, ← c'.2.2, e]
  obtain ⟨z, ⟨hz, lz⟩, -⟩ := h.1.2.1.1 x hx y hy
  exact ⟨⟨z, hz, fun w hw => uniq w z hw hz⟩, fun w hw => uniq w z hw hz ▸ lz⟩

theorem natSum_true : ∀ x < H, ∀ y < H, (∃! z, NatSum x y z) ∧ ∀ z, NatSum x y z → z < H := natSum_strict countResults
end Audit21
#print axioms Audit21.natSum_true
