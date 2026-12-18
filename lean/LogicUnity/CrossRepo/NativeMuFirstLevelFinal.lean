import LogicUnity.CrossRepo.NativeMuFirstLevelDischarge
import LogicUnity.CrossRepo.DotRelativeFirstPairResolved
import LogicUnity.CrossRepo.DotRelativeFirstPairNativeHost

/-! The first level of the A = C campaign, unconditional.

`NativeMuFirstLevelDischarge` proves its results from one hypothesis, the first relative row-two
pair (`PairUpTo`).  Dot's `DotRelativeFirstPairResolved.firstPair_nextEps` proves that pair for
every additively indecomposable base.  The one extra fact needed, the row-one rail
`d ≤₁ d·ω` at the least epsilon number `d` above the base, is internal to Dot's proof; it is
re-derived here (`rail_firstEps`) by the same steps.

Results, for pure `R₂` with `α₁ = nativeChainIndex 1` (the index of the `≤₁`-component holding the
least row-two chain of length 3) and `α⁺ = nextEps α`:
* `pairUpTo_all`: the hypothesis holds at every epsilon base;
* `nativeChainIndex_one_isLeast_mu`: `α₁` is the least epsilon index `α < A` with `α⁺ ≤ μ_α`;
* `kappa_nativeChainIndex_one_fixed`: `κ(α₁) = α₁`;
* `nativeChainIndex_one_data`: `μ(α₁) = α₁⁺` and the wall is `α₁⁺ + α₁⁺·(ω+1)`;
* `chainValue_three`: `chainValue 3 = α₁⁺·(ω+1)`;
* `chainValue_three_lt_thetaSup`: `chainValue 3 < thetaSup stdΩ 3 0 ↔ α₁⁺ < thetaSup stdΩ 3 0`. -/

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

/-- **`κ` fixes the index of the component of the first 3-chain.** -/
theorem kappa_nativeChainIndex_one_fixed {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R (nativeChainIndex 1) = nativeChainIndex 1 :=
  kappa_nativeChainIndex_one' hR (pairUpTo_all _)

/-- **The data of that component**: `μ = α₁⁺`, the terminal block starts at `α₁⁺`, and the wall
is `α₁⁺ + α₁⁺·(ω+1)`. -/
theorem nativeChainIndex_one_data {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α := nativeChainIndex 1
    let L := nextEps α
    kappaVal R α = α ∧ muVal R α = L ∧
      lowerChart R α (nuVal R α (muVal R α)) (lhVal α) = L * (ω + 1) ∧
      nuVal R α (muVal R α) = L ∧ lhVal α = L + L * (ω + 1) :=
  nativeChainIndex_one_mu' hR (pairUpTo_all _)

/-- **The wall of the least 3-chain.** -/
theorem chainValue_three {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1) :=
  chainValue_three_eq' hR (pairUpTo_all _)

/-- The open case of the HEIGHT lane, reduced to one comparison. -/
theorem chainValue_three_lt_thetaSup {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 < Wilken2021.thetaSup Wilken2021.stdΩ 3 0 ↔
      nextEps (nativeChainIndex 1) < Wilken2021.thetaSup Wilken2021.stdΩ 3 0 :=
  chainValue_three_lt_thetaSup_iff hR (pairUpTo_all _)

end LogicUnity.CrossRepo.NativeMuFirstLevel

#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.firstRelativePair_eps
#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu
#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.kappa_nativeChainIndex_one_fixed
#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.nativeChainIndex_one_data
#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.chainValue_three
#print axioms LogicUnity.CrossRepo.NativeMuFirstLevel.chainValue_three_lt_thetaSup
