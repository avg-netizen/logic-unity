-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairExact; 37 of 57 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPairInitial
import LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs
import LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach
import LogicUnity.CrossRepo.DotRelativeFirstPairWindow

/-! # DotRelativeFirstPairExact

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairExact:
`firstPair_at_firstEps`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairExact

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel2_le_rel1)

open DotRelativeFirstPair

open DotRelativeFirstPairKappaInputs DotRelativeFirstPairInitial

open DotRelativeFirstPairBoundary DotRelativeFirstPairWindow

open DotRelativeFirstPairSuppliers DotRelativeFirstPairSharedReach

open DotRelativeFirstPairUp

open RelativeMinShift DotWilkenHeight

open RelativeKappaWallRecurrence

/-- Exact relative first pair from the short-component result of A=C link 3.
The finite copying, cofinality, root/index, and embedding supplies are
inferred from the established relative recurrence below this cut. -/
theorem firstPair_at_firstEps {ρ d : O} (F : FirstEpsOver ρ d)
    (short : ShortBefore ρ d) :
    ProperPair ρ (d*ω) (d*(ω+1)) ∧
      ∀ a b, ProperPair ρ a b → d*ω≤a ∧ d*(ω+1)≤b := by
  let S := d*ω
  let T := d*(ω+1)
  have p := F.base.pos
  have d0 := p.trans F.gt
  have D := base_div_cut F
  have K := fixed_kappa_at_firstEps F
  have M : RnKappaIndex.Min1 (rel1 ρ) d := K.2 ▸ relKappa_min1 K.1
  have diagS := no_pair_through_omegaGrid p d0 D M short
  have twoS : d+d<S := by
    rw [←Ordinal.mul_two]
    exact ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2
      (Ordinal.lt_omega0.2 ⟨2,by simp⟩)
  have two := firstRow_double p d0 D M (fun x y xy h r=>diagS x y (h.trans twoS).le ⟨xy,r⟩)
    (long_local_supply_at_firstEps F)
  have locals := internal_copies_of_walls p d0 (addCut F) (hard_wall_supply_at_firstEps F)
  have L : Order.IsSuccLimit S := Ordinal.isSuccLimit_mul_right d0 Ordinal.isSuccLimit_omega0
  have wits := witness_supply_at_firstEps F
  obtain ⟨pair,minT⟩ := firstPair_from_below p d0 D M short wits two L locals
  have dS : rel1 ρ d S := by
    simpa using firstRow_rail_of_two p d0 D
      (fun x y xy h r=>diagS x y h.le ⟨xy,r⟩) two 1 (by decide)
  have same := same_component_reach p d0 D (fun x y xy yy r=>diagS x y yy ⟨xy,r⟩)
  refine ⟨pair,fun a b r=>⟨?_,minT a b r⟩⟩
  by_contra! ab
  have Sb : S≤b := pair.1.le.trans (minT a b r)
  have ax := relative_first_between ab.le Sb (rel2_le_rel1 r.2)
  have da : d≤a := le_of_not_gt
    (fun lt=>no_rel1_across_min1 M lt (DotAnswerCoreWall.rel1_le dS) ax)
  have db := relative_first_trans p (relative_first_between da ab.le dS) (rel2_le_rel1 r.2)
  exact diagS a S le_rfl ⟨ab,second_interpolates_first p ab.le (same b Sb db) r.2⟩

end LogicUnity.CrossRepo.DotRelativeFirstPairExact
