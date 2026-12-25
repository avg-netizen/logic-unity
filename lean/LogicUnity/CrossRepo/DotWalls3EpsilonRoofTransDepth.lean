import LogicUnity.CrossRepo.DotWalls3EpsilonRoofOrdinalReflect
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal

/-- A transfinite derivative of the epsilon indices. At a limit
it is the intersection of all earlier derivatives, and at a
successor it requires cofinality of the preceding derivative. -/
def TransDepth (d i:O):Prop :=
  ω^i=i ∧ ∀ e (ed:e < d),∀ b < i,∃ j,b < j∧j < i∧TransDepth e j
termination_by d
decreasing_by exact ed

theorem transDepth_eps {d i:O} (H:TransDepth d i):ω^i=i:=by
  rw [TransDepth] at H;exact H.1

theorem transDepth_cofinal {d e i:O} (H:TransDepth d i) (ed:e < d) {b:O} (bi:b < i):
    ∃ j,b < j∧j < i∧TransDepth e j:=by
  rw [TransDepth] at H;exact H.2 e ed b bi

theorem transDepth_mono {d e i:O} (H:TransDepth d i) (ed:e≤d):TransDepth e i:=by
  rw [TransDepth]
  exact ⟨transDepth_eps H,fun f fe b bi=>transDepth_cofinal H (fe.trans_le ed) bi⟩

theorem transDepth_zero {i:O} (e:ω^i=i):TransDepth 0 i:=by
  rw [TransDepth]
  exact ⟨e,fun _ h=>False.elim (not_lt_zero h)⟩

theorem transDepth_gap {d i:O} (H:TransDepth d i) (N:¬TransDepth (d+1) i):
    ∃ b < i,∀ j,b < j→j < i→¬TransDepth d j:=by
  by_contra! no
  apply N
  rw [TransDepth]
  refine ⟨transDepth_eps H,fun e ed b bi=>?_⟩
  rcases (Order.lt_add_one_iff.1 ed).lt_or_eq with lt|rfl
  · exact transDepth_cofinal H lt bi
  · exact no b bi

theorem transDepth_below {d i:O} (e:ω^i=i) (N:¬TransDepth d i):
    ∃ m < d,TransDepth m i∧¬TransDepth (m+1) i:=by
  classical
  let A:Set O:={a|a≤d∧¬TransDepth a i}
  have ne:A.Nonempty:=⟨d,le_rfl,N⟩
  let a:=sInf A
  have ha:a∈A:=csInf_mem ne
  have prev:∀ t < a,TransDepth t i:=by
    intro t ta
    by_contra! n
    exact notMem_of_lt_csInf' ta (show t∈A from ⟨ta.le.trans ha.1,n⟩)
  have ap:0 < a:=by
    by_contra! no
    have z:a=0:=le_antisymm no zero_le
    exact ha.2 (z.symm ▸ transDepth_zero e)
  by_cases suc:∃ m,a=m+1
  · obtain ⟨m,ea⟩:=suc
    have ma:m < a:=ea ▸ lt_add_one m
    exact ⟨m,ma.trans_le ha.1,prev m ma,ea ▸ ha.2⟩
  exfalso
  apply ha.2
  rw [TransDepth]
  refine ⟨e,fun t ta b bi=>?_⟩
  have ts:t+1 < a:=lt_of_le_of_ne (Order.add_one_le_of_lt ta) (fun h=>suc ⟨t,h.symm⟩)
  exact transDepth_cofinal (prev (t+1) ts) (lt_add_one _) bi

#print axioms transDepth_below
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
