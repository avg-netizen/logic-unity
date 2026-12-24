import LogicUnity.CrossRepo.RoadWeakBaseRebSen
/-! Axioms, the two central definitions, and two uses of the theorem. -/
namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res Rea RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- One world, β and m at a time; and β = 0 gives a list as without named maps. -/
example (R : RebB 𝔐) {D L : Set 𝔐.N} (w : WO D L) (m : 𝔐.N) : RebAt D L 0 m := R D L w 0 pw_nil m
/-- A tuple with a type in Θ has a minimal tuple below it. -/
example (R : RebB 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B m s : 𝔐.N} (hB : B ∈ Pw D L) {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) (hs : Pts D L m s) (h : TypInB D L B Θ s) : ∃ ρ, MinB D L B m Θ ρ ∧ Abv L m ρ s := by
  obtain ⟨T, -, h2, h3⟩ := R D L w B hB m Θ hΘ
  obtain ⟨a, ha, ρ, k1, k2⟩ := h3 s hs h
  exact ⟨ρ, (h2 ρ).mpr ⟨a, ha, k1⟩, k2⟩
#print axioms typB_ex
#print axioms typB_uniq
#print axioms typB_inv
#print axioms propB_iff
#print axioms typInB_inv
#print axioms typB_ren
#print axioms tauB_ex
#print axioms num_ex
#print axioms cano_fn
#print axioms cano_low
#print axioms goodE
#print axioms reb_up
#print axioms lea_of_reb
#print axioms woq_of_reb
#print axioms reb_iff
#print axioms Syn.tru_reb
#print axioms Syn.reb_prv
#print RebAt
#print RebB
end LogicUnity.CrossRepo.WeakBase.Reb
