import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Period
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {L H:O}

theorem finite_period_p3_inside (r:ℕ) (geom:∀ j≤r,ForkPeriod R n L H (finitePeriod L j) (j+1))
    {s x y z t:O} (sL:s < L) (T:P3Glued R n q p D E x y z t) (tt:t≤finitePeriod L r+s):
    ∃ x' y' z' t',t'< L∧P3Glued R n q p D E x' y' z' t' := by
  induction r generalizing x y z t s with
  | zero=>exact p3Glue_base_all (geom 0 le_rfl).period.base sL T tt
  | succ r ih=>
    have B:=geom r (by omega)
    rcases lt_or_ge x (finitePeriod L r*ω) with low|high
    · obtain ⟨x',y',z',t',tl,U⟩:=B.period.p3_inside_period
        (fun a ha rel=>finite_period_no_p3 (fun j hj=>geom j (by omega)) ha rel) T low
      exact ih (fun j hj=>geom j (by omega)) B.period.base.pos U (by simpa using tl.le)
    · exact B.next_anchor.p3_inside B.period.base (by omega) sL T high tt

theorem finite_next_p3_inside (r:ℕ) (geom:∀ j≤r,ForkPeriod R n L H (finitePeriod L j) (j+1))
    {s x y z t:O} (sL:s < L) (T:P3Glued R n q p D E x y z t) (tt:t≤finitePeriod L (r+1)+s):
    ∃ x' y' z' t',t'< L∧P3Glued R n q p D E x' y' z' t' := by
  have B:=geom r le_rfl
  rcases lt_or_ge x (finitePeriod L r*ω) with low|high
  · obtain ⟨x',y',z',t',tl,U⟩:=B.period.p3_inside_period (fun a ha rel=>finite_period_no_p3 geom ha rel) T low
    exact finite_period_p3_inside r geom B.period.base.pos U (by simpa using tl.le)
  · exact B.next_anchor.p3_inside B.period.base (by omega) sL T high tt

#print axioms finite_period_p3_inside
#print axioms finite_next_p3_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
