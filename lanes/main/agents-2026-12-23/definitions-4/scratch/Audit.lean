import LogicUnity.CrossRepo.RoadCrossRootPlainRootProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
open scoped Ordinal
open Ordinal
#print axioms rootResults
#print axioms ifMeasure
#print axioms ifRanked
#print axioms seqOneStrict
/-- The examples: `CalmRight` applies to a tape that is not stable, and there every number below 4 has an address. -/
example : Right (rootFive 3).dropLast ∧ ∀ y : Ordinal.{0}, (∃ xs, Denotes (rootFive 3).dropLast xs y) ↔ y < 4 := by
  obtain ⟨v,_,r,c,_⟩ := examples
  exact ⟨calmRight _ _ v r c,(coverage _ _ v r).2⟩
/-- `rootHarm` has an address for every natural number, so `NotNeeded` is not empty there. -/
example (n : ℕ) : ∃ xs, Denotes rootHarm xs (n : Ordinal.{0}) := ((coverage _ _ notNeeded.1.1 notNeeded.1.2.1).2 _).mpr (natCast_lt_omega0 n)
/-- `FiveRows` gives a wrong answer only together with a rank; what is known without a hypothesis is `SixFails`. -/
example : 6 ∈ FailRows := ⟨rootSix,sixFails.1,⟨_,sixFails.2.1⟩,rfl,sixFails.2.2.1⟩
