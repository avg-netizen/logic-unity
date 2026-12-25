import LinkFacts

/-! The rank of the raw tape D, without assumption. -/
namespace LogicUnity.CrossRepo.IblpLink

open RoadIblpRaw RoadIblpRuleE RoadIblpCover RoadIblpCall RoadIblpRank RoadIblpLimit
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder CheckedRawCallOrder RawMacroLeaves

/-- **The raw tape D has a rank.** -/
theorem rawD_has_rank : Ranked rawD := rawD_ranked facts_D

/-- **Every tape reached from D by calls has a rank.** -/
theorem below_D_has_rank {P : Pat} (h : Relation.ReflTransGen (StepR rawStep) P rawD) : Ranked P :=
  below_D_ranked facts_D h

/-- **Every good raw tape covered from D has a rank.** -/
theorem covered_has_rank {P : Pat} (g : Good' P) (c : Covered RoadIblpD.D (dg P)) : Ranked P :=
  covered_ranked facts_D g c

end LogicUnity.CrossRepo.IblpLink
open LogicUnity.CrossRepo.IblpLink
#check @rawD_has_rank
#check @below_D_has_rank
#check @covered_has_rank
#print axioms IBLP.WF030.sound030
#print axioms op_T
#print axioms facts_D
#print axioms rawD_has_rank
#print axioms below_D_has_rank
#print axioms covered_has_rank
