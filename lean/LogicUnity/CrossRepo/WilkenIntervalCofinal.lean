import LogicUnity.CrossRepo.WilkenIntervalTriple

/-!
# Cofinal heights at every admitted limit index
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

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex)
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_critical_triple
  marked_critical_roof_of_self_exceeding)
open DotWilkenBridgeFirstPhaseCut (crest)
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a t ξ : O}
include hR

/-- No bound by Γ₀ is needed to translate within a κ-cell. -/
theorem Shift.kcell (E : IsEps a) (L : a < A) (q : O) {y : O} (l : y ≤ kappaVal R a) :
    Shift R (kappaVal R a * q) y := by
  obtain ⟨p,i⟩ := admissible_epsilon E
  have J := smallInterval_recurrence hR p L i q
  intro u w g h b
  exact ⟨(J u w g h (b.trans l)).1.2,(J u w g h (b.trans l)).2.2⟩

theorem Realized.nu (V : Realized R t) (g : t < a)
    (E : IsEps a) (L : a < A) (l : IsSuccLimit ξ) (m : ξ ≤ muVal R a) :
    Repeated R (nuVal R a ξ) t := by
  obtain ⟨p,i⟩ := admissible_epsilon E
  obtain ⟨Q,T,B,q⟩ := V
  have k := lhVal_lt_kappaVal_of_lt hR g L
  refine ⟨_,T.loose,?_⟩
  intro u h
  rw [nuVal_isLimit_eq_iSup hR p L i l m,Ordinal.lt_iSup_iff] at h
  obtain ⟨⟨δ,d⟩,U⟩ := h
  have J : δ < muVal R a := d.trans_le m
  have Z := l.add_one_lt d
  have F := (nuVal_lt_nuVal_iff hR p L i (Z.le.trans m) m).2 Z
  rw [nuVal_succ_eq_lh2_add_kappa hR p L i J] at F
  have N := nuVal_le_lh2_le_lhVal hR p L i J.le
  obtain ⟨s,r⟩ := N.2.2
  have P := B q (Shift.kcell hR E L s k.le)
  rw [add_zero,← r] at P
  exact ⟨_,((add_lt_add_iff_left _).2 k).trans F,_,U.le.trans N.1,P⟩

theorem cut_at_limit (E : IsEps a) (L : a < A) (K : kappaVal R a = a)
    (H : ∀ t < a, Realized R t) (l : IsSuccLimit ξ) (m : ξ ≤ muVal R a) :
    cut R (nuVal R a ξ) = a := by
  have W := kappaVal_spec hR L
  obtain ⟨p,i⟩ := admissible_epsilon E
  have J := (nuVal_mem_nuSet hR p L i m).1
  have Z := (laws hR).between W.2.1.1 J.1 J.2
  change kappaVal R a ≤ nuVal R a ξ ∧ nuVal R a ξ ≤ lhVal a at J
  rw [K] at J Z
  have P := p.pos.trans_le J.1
  apply le_antisymm
  · by_contra! g
    obtain ⟨Q,T,B⟩ := (repeated_iff P).2 g
    obtain ⟨v,s,q⟩ := T.ex.reflect hR Z p.pos (B 0 P)
    exact s.not_ge (T.size q)
  · exact le_of_forall_lt fun t h =>
      (repeated_iff P).1 ((H _ h).nu hR h E L l m)

theorem marked_crest (E : IsEps a) (L : a < A) (M : a < muVal R a) :
    triple R (nuVal R a (a*ω)) (crest R a) := by
  have W := mu_self_exceeds_to_mul_omega hR L E M
  obtain ⟨p,q,r,s,t,_⟩ := native_marked_critical_triple hR L E W
    (marked_critical_roof_of_self_exceeding hR L E M)
  exact ⟨⟨_,⟨p,r⟩,q,t⟩,s⟩

theorem self_implies_gamma (E : IsEps a) (L : a < A) (K : kappaVal R a = a)
    (H : ∀ t < a, Realized R t) (M : a < muVal R a) : a ∈ Set.range Ordinal.gamma := by
  have A := triple_cut hR (marked_crest hR E L M)
  rw [cut_at_limit hR E L K H
    (isSuccLimit_mul_right (admissible_epsilon E).1.pos isSuccLimit_omega0)
    (mu_self_exceeds_to_mul_omega hR L E M)] at A
  exact A

variable {z b : O}

theorem Realized.inside_fixed (V : Realized R z) (L : a < A) (K : kappaVal R a = a) (ep : IsEps a)
    (g : z < a) (q : O) :
    ∃ P, Tall R z P ∧ Portable R P ∧ P (a*q) (a*q + lhVal z) ∧ lhVal z < a := by
  obtain ⟨P,T,B,p⟩ := V
  have l := lhVal_lt_kappaVal_of_lt hR g L
  have J := B p (Shift.kcell hR ep L q l.le)
  rw [K, add_zero] at J
  exact ⟨P,T,B,J,l.trans_eq K⟩

theorem tight_fixed {P : Shape} (L : a < A) (K : kappaVal R a = a) (ep : IsEps a)
    (T : Tall R a P) (D : Portable R P) (p : P 0 b) (l : b ≤ lhVal a) :
    Realized R a ∧ lhVal a = b := by
  refine ⟨realize T D p l,(l.eq_or_lt.resolve_right ?_).symm⟩
  intro g
  have r := (kappaVal_spec hR L).2.1.1
  rw [K] at r
  obtain ⟨y,h,q⟩ := T.ex.reflect hR r (admissible_epsilon ep).1.pos ⟨_,g,p⟩
  exact h.not_ge (T.size q)

#print axioms tight_fixed
#print axioms Realized.inside_fixed
#print axioms Realized.nu
#print axioms cut_at_limit
#print axioms marked_crest
#print axioms self_implies_gamma

end
end LogicUnity.CrossRepo.WilkenInterval
