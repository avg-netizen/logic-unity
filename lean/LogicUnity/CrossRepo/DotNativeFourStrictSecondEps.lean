import LogicUnity.CrossRepo.DotSecondEpsilonLinkedPairBarrier
import LogicUnity.CrossRepo.DotNativeFourChainTie

namespace LogicUnity.CrossRepo.DotNativeFourStrictSecondEps
open Ordinal OriginalProblems.Patterns
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube DotWilkenHeight
open RelativeBelowEpsilonCaps HeightStopsTerminalCaps NativeMuFirstLevel
open DotRelativeSecondEpsilonNative DotNativeFourChainTie DotSecondEpsilonLinkedPairBarrier

/-- The second epsilon is not merely a weak threshold for the first
native four-point component. Its μ strictly crosses it. -/
theorem native_four_chain_mu_gt_second_next {R : Rows} (hR : presents (·≤2) false R) :
    nextEps (nextEps (nativeChainIndex 2)) < muVal R (nativeChainIndex 2) := by
  let α := nativeChainIndex 2
  let d := nextEps α
  let e := nextEps d
  have H := nextEps_spec α
  have J := nextEps_spec d
  have ep := (native_chain_first_terminal_host hR 1).1.2.1
  have ai := addIndec_of_eps ep
  refine (native_four_chain_mu_ge_second_next hR).lt_of_ne ?_
  intro eq
  have Q := terminal_triple_at_second_epsilon_iff hR (nativeChainIndex_lt_A 2) ep H J eq.symm
  obtain ⟨t,T,R⟩ := Q.1 (actual_first_native_four_chain_hosts hR)
  exact secondEps_never_hosts_triple ai H J T R

#print axioms native_four_chain_mu_gt_second_next
end LogicUnity.CrossRepo.DotNativeFourStrictSecondEps
