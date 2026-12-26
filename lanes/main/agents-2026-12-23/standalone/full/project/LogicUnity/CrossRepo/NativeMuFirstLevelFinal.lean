-- Origin: logic-unity, module LogicUnity.CrossRepo.NativeMuFirstLevelFinal; 38 of 117 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotRelativeFirstPairResolved
import LogicUnity.CrossRepo.NativeMuFirstLevelDischarge

/-! # NativeMuFirstLevelFinal

5 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.NativeMuFirstLevel:
`nativeChainIndex_one_isLeast_mu`.
-/

namespace LogicUnity.CrossRepo.NativeMuFirstLevel

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 rel2_le_rel1)

open LogicUnity.CrossRepo.DotRelativeFirstPair

open LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs LogicUnity.CrossRepo.DotRelativeFirstPairInitial

open LogicUnity.CrossRepo.DotRelativeFirstPairBoundary LogicUnity.CrossRepo.DotRelativeFirstPairWindow

open LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach

open LogicUnity.CrossRepo.DotRelativeFirstPairUp

open LogicUnity.CrossRepo.RelativeMinShift LogicUnity.CrossRepo.DotWilkenHeight

open LogicUnity.CrossRepo.RelativeKappaWallRecurrence

open LogicUnity.CrossRepo.RnKappaRecursion LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)

open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)

open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps)

open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps)

open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)

/-- The row-one rail at the least epsilon number above the base: `d ≤₁ d·ω`.  The steps are those
of `DotRelativeFirstPairExact.firstPair_at_firstEps`. -/
theorem rail_firstEps {ρ d : O} (F : FirstEpsOver ρ d) (short : ShortBefore ρ d) :
    rel1 ρ d (d*ω) := by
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
  simpa using firstRow_rail_of_two p d0 D
    (fun x y xy h r=>diagS x y h.le ⟨xy,r⟩) two 1 (by decide)

theorem firstEpsOver_nextEps {α : O} (ep : (ω : O) ^ α = α) : FirstEpsOver α (nextEps α) := by
  have hρ := addIndec_of_eps ep
  have H := nextEps_spec α
  obtain ⟨g,eqPow⟩ :=
    ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  exact ⟨hρ,⟨g,eqPow.symm⟩,H.1,H.2.1,fun y yd hy=>le_of_not_gt (fun ry=>H.2.2 y ry yd hy)⟩

/-- **The first relative row-two pair at every epsilon base**: the hypothesis of
`NativeMuFirstLevelDischarge` holds. -/
theorem firstRelativePair_eps {α : O} (ep : (ω : O) ^ α = α) : FirstRelativePair α :=
  firstRelativePair_of_dot (addIndec_of_eps ep).pos
    (rail_firstEps (firstEpsOver_nextEps ep) (shortBefore_nextEps (addIndec_of_eps ep)))
    (DotRelativeFirstPairResolved.firstPair_nextEps (addIndec_of_eps ep) (nextEps_spec α))

theorem pairUpTo_all (β : O) : PairUpTo β := fun _ _ e => firstRelativePair_eps e

/-- **The component of the first 3-chain is the least epsilon index whose μ reaches the next
epsilon number.** -/
theorem nativeChainIndex_one_isLeast_mu {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α} (nativeChainIndex 1) :=
  nativeChainIndex_one_isLeast' hR (pairUpTo_all _)

end LogicUnity.CrossRepo.NativeMuFirstLevel
