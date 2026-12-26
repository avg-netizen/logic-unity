-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkDepth; 52 of 72 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase

/-! # DotWalls3EpsilonRoofMarkDepth

7 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`MarkDepth`, `markDepth_mark`, `markDepth_cofinal`, `markDepth_mono`, `markDepth_zero`, `markDepth_gap`,
`markDepth_below`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open scoped Ordinal

/-- A transfinite derivative of the epsilon indices. At a limit
it is the intersection of all earlier derivatives, and at a
successor it requires cofinality of the preceding derivative. -/
def MarkDepth (M:O→Prop) (d i:O):Prop :=
  M i ∧ ∀ e (ed:e < d),∀ b < i,∃ j,b < j∧j < i∧MarkDepth M e j
termination_by d
decreasing_by exact ed

variable {M:O→Prop}

theorem markDepth_mark {d i:O} (H:MarkDepth M d i):M i:=by
  rw [MarkDepth] at H;exact H.1

theorem markDepth_cofinal {d e i:O} (H:MarkDepth M d i) (ed:e < d) {b:O} (bi:b < i):
    ∃ j,b < j∧j < i∧MarkDepth M e j:=by
  rw [MarkDepth] at H;exact H.2 e ed b bi

theorem markDepth_mono {d e i:O} (H:MarkDepth M d i) (ed:e≤d):MarkDepth M e i:=by
  rw [MarkDepth]
  exact ⟨markDepth_mark H,fun f fe b bi=>markDepth_cofinal H (fe.trans_le ed) bi⟩

theorem markDepth_zero {i:O} (e:M i):MarkDepth M 0 i:=by
  rw [MarkDepth]
  exact ⟨e,fun _ h=>False.elim (not_lt_zero h)⟩

theorem markDepth_gap {d i:O} (H:MarkDepth M d i) (N:¬MarkDepth M (d+1) i):
    ∃ b < i,∀ j,b < j→j < i→¬MarkDepth M d j:=by
  by_contra! no
  apply N
  rw [MarkDepth]
  refine ⟨markDepth_mark H,fun e ed b bi=>?_⟩
  rcases (Order.lt_add_one_iff.1 ed).lt_or_eq with lt|rfl
  · exact markDepth_cofinal H lt bi
  · exact no b bi

theorem markDepth_below {d i:O} (e:M i) (N:¬MarkDepth M d i):
    ∃ m < d,MarkDepth M m i∧¬MarkDepth M (m+1) i:=by
  classical
  let A:Set O:={a|a≤d∧¬MarkDepth M a i}
  have ne:A.Nonempty:=⟨d,le_rfl,N⟩
  let a:=sInf A
  have ha:a∈A:=csInf_mem ne
  have prev:∀ t < a,MarkDepth M t i:=by
    intro t ta
    by_contra! n
    exact notMem_of_lt_csInf' ta (show t∈A from ⟨ta.le.trans ha.1,n⟩)
  have ap:0 < a:=by
    by_contra! no
    have z:a=0:=le_antisymm no zero_le
    exact ha.2 (z.symm ▸ markDepth_zero e)
  by_cases suc:∃ m,a=m+1
  · obtain ⟨m,ea⟩:=suc
    have ma:m < a:=ea ▸ lt_add_one m
    exact ⟨m,ma.trans_le ha.1,prev m ma,ea ▸ ha.2⟩
  exfalso
  apply ha.2
  rw [MarkDepth]
  refine ⟨e,fun t ta b bi=>?_⟩
  have ts:t+1 < a:=lt_of_le_of_ne (Order.add_one_le_of_lt ta) (fun h=>suc ⟨t,h.symm⟩)
  exact markDepth_cofinal (prev (t+1) ts) (lt_add_one _) bi

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
