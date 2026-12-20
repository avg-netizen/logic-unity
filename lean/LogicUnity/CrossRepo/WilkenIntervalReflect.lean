import LogicUnity.CrossRepo.WilkenIntervalTail

/-!
# Reflecting a positive tail above every prescribed cutoff
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open DotWilkenBridgeOmegaTerminal (terminal_wall_omega_bounds)
open RnSerialCalibration (rows2_rows1)

/-- If the wall of a extends strictly past a prescribed positive
tail, every lower cutoff c admits an earlier epsilon b above c.
Either b has a different μ or its wall admits that whole tail. -/
theorem reflect_overrun {R : Rows} (hR : presents (· ≤ 2) false R)
    {a c z : O} (aΓ : a < Γ₀) (ep : IsEps a) (μa : muVal R a = ω)
    (ca : c < a) (zp : 0 < z) (za : z < a)
    (excess : a * (ω + 1) + lhVal z < lhVal a) :
    ∃ b, c < b ∧ b < a ∧ IsEps b ∧
      (muVal R b = ω → b * (ω + 1) + lhVal z ≤ lhVal b) := by
  have aa := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have B := all_eps_below_gamma0_bridge hR aΓ ep
  have ka : kappaVal R a = a := B.1.trans B.2.1
  have zA := za.trans aa
  have cA := ca.trans aa
  obtain ⟨P,HP,RP⟩ := seed_for_wall hR cA
  obtain ⟨T,HT,RT⟩ := seed_for_wall hR zA
  have pc := (lhVal_lt_kappaVal_of_lt hR ca aa).trans_eq ka
  have pt := (lhVal_lt_kappaVal_of_lt hR za aa).trans_eq ka
  obtain ⟨u,hu,Y⟩ := pair_below hR aa ep ka μa
    (fun q h => ⟨(HP q h).1, (HP q h).2.trans_lt pc⟩) HT pt excess
  let S := {w | PairSeed R P T w}
  have D : IsLeast S (sInf S) := isLeast_csInf ⟨u,Y⟩
  obtain ⟨b,ba,E,U,ξ,I,N⟩ := least_pair hR aΓ ka ((D.2 Y).trans_lt hu) D
  have bA := ba.trans aa
  obtain ⟨v,f,g,H,R₂,F,X,G,Z⟩ := D.1
  have K := (laws hR).between (kappaVal_spec hR bA).2.1.1 U.1 U.2
  have L (p) (h : p ∈ T) : v < g p ∧ g p ≤ lhVal b :=
    ⟨(G p h).1, (kappaVal_spec hR bA).2.1.2 ((laws hR).trans K (G p h).2)⟩
  obtain ⟨p,pT⟩ := RT.nonempty
    (zp.trans_le ((le_kappaVal hR zA).trans (kappaVal_le_lhVal hR zA)))
  have V := (L p pT).1.trans_le (L p pT).2
  refine ⟨b,RP.below hR cA X F V,ba,E,?_⟩
  intro μb
  have B' := all_eps_below_gamma0_bridge hR (ba.trans aΓ) E
  have kb : kappaVal R b = b := B'.1.trans B'.2.1
  have W := omega_target hR bA E kb μb U I N H R₂
  let t := lhVal b - b * (ω + 1)
  have ht : lhVal b = b * (ω + 1) + t :=
    (Ordinal.add_sub_cancel_of_le (W ▸ V.le)).symm
  have tb : t < b := by
    have A' := (terminal_wall_omega_bounds hR bA E μb).2
    rw [kb, ht, show (ω : O) + 2 = (ω + 1) + 1 by rw [add_assoc, one_add_one_eq_two],
      mul_add_one b (ω + 1)] at A'
    exact (add_lt_add_iff_left _).1 A'
  rw [ht]
  exact (add_le_add_iff_left _).2 (RT.tail hR bA E kb W ht tb L Z)

#print axioms reflect_overrun

end
end LogicUnity.CrossRepo.WilkenInterval
