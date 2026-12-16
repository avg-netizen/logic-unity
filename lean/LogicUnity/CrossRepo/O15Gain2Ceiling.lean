import LogicUnity.CrossRepo.O15Gain2Block

/-! The original alphabet saturates. Even the supremum of all finite
iterations at all prices lies strictly below the block. -/
namespace LogicUnity.CrossRepo.O15Gain2
open Ordinal O6Gain2 O10Gain2 O13Gain2 O14Gain2
open scoped Ordinal

theorem saturates {x : O} (h : x < Ω) (t : O) :
    psi t x = psi (min t (band Ω)) x := by
  have d := psiSpec (min t (band Ω)) h
  have e := psiSpec t h
  refine le_antisymm (least d.1 ?_) (least e.1 (e.2.2.down (min_le_left ..)))
  rw [Reflect]; refine ⟨d.2.2.e,?_⟩
  intro z l c y k
  obtain ⟨i,b,r⟩ := boundedHull d.2.2.e d.2.1 c
  obtain ⟨w,j,m,u⟩ := d.2.2.sub (lt_min l (r.trans (bandNormal.strictMono (b.trans d.2.1)))) c k
  exact ⟨w,j,m,u⟩

theorem noPrice (t : O) : psi t 0 < BOCutSeries.gain 2 := by
  have d := psiSpec (band Ω) (omega_pos 1)
  rw [saturates (omega_pos 1) t]
  exact (least d.1 (d.2.2.down (min_le_right ..))).trans_lt gainStrict

theorem higherBands {i : O} (h : Ω ≤ i) : psi (band i) 0 = psi (band Ω) 0 := by
  rw [saturates (omega_pos 1) (band i),min_eq_right (bandNormal.monotone h)]

#print axioms saturates
#print axioms noPrice
#print axioms higherBands
end LogicUnity.CrossRepo.O15Gain2
