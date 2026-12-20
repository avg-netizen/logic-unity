import LogicUnity.CrossRepo.WilkenIntervalTerminal

/-!
# Excluding excessive native powers at transfinite levels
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
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open WilkenBridgeTransfiniteLastExpNativeWalls (power_slot_tail_of_opow_dvd
  terminal_wall_lastExp_lower_of_mu terminal_lh2_exact_of_mu)
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma)
open HeightThetaGammaZero (veblenShift)


variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ δ β t : O}

theorem endSlot_zero (a γ : O) : endSlot a γ 0 = start a γ := by
  rw [endSlot,slot,mul_zero,add_zero,logend_zero,lhVal_zero,add_zero]

include hR

theorem Terminal.space (D : Terminal R a γ) (l : β < δ) (d : δ ≤ γ) :
    endSlot a γ β < slot a γ δ := by
  have V := (logend_le_self β).trans_lt ((l.trans_le d).trans (D.index_lt hR))
  have B := (lhVal_lt_kappaVal_of_lt hR V D.answer).trans_eq (D.k hR)
  rw [endSlot,slot,slot,add_assoc]
  apply (add_lt_add_iff_left _).2
  have W := (add_lt_add_iff_left (a*β)).2 B
  rw [← mul_add_one] at W
  exact W.trans_le ((isNormal_mul_right D.ap).monotone (Order.add_one_le_of_lt l))

/-- A single finite branch pattern at each slot. At a limit slot
the Cantor exponent is taken from an earlier realized ordinal. -/
theorem Terminal.branch (D : Terminal R a γ) (d : δ ≤ γ) :
    ∃ F, Branch R δ F ∧ Portable R F ∧ F (start a γ) (endSlot a γ δ) := by
  induction δ using Ordinal.lt_wf.induction with
  | h δ ih =>
    rcases (zero_le : 0 ≤ δ).eq_or_lt with e|g
    · rw [← e,endSlot_zero]
      exact ⟨_,empty_branch R,portable_flat R,le_rfl⟩
    let s := (lastSplit δ).1
    have E : δ = s + (ω : O)^logend δ := by
      rw [opow_logend g.ne']
      exact (lastSplit_spec g.ne').1
    have l : s < δ := (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq E.symm
    obtain ⟨F,H,A,f⟩ := ih s l (l.le.trans d)
    have z := (logend_le_self δ).trans_lt (d.trans_lt (D.index_lt hR))
    obtain ⟨Q,T,B,q,_⟩ := (D.earlier _ z).inside_fixed hR D.answer (D.k hR) D.eps z ((ω : O)^γ + δ)
    rw [mul_add] at q
    obtain ⟨_,r,w⟩ := D.at_slot hR g d
    have G := H.grow hR T
    rw [← E] at G
    exact ⟨_,G,portable_grow hR H T A B,⟨_,⟨⟨_,f,D.space hR l d⟩,r⟩,q,w⟩,
      (laws hR).trans (rowOne_of_rowTwo hR r) w⟩

theorem Terminal.test (D : Terminal R a γ) (l : δ < γ) (g : t < a) :
    veblen δ t < a := by
  obtain ⟨F,H,_,p⟩ := D.branch hR le_rfl
  have L := isSuccLimit_opow_left isSuccLimit_omega0 D.pos.ne'
  have V := (D.earlier t g).nu hR g D.eps D.answer L D.power.ge
  rw [D.native hR] at V
  obtain ⟨Q,T,A⟩ := H.closed hR p δ l _ V
  have C := mul_pos D.ap (opow_pos γ omega0_pos)
  obtain ⟨u,k,q⟩ := T.ex.reflect hR (D.rows hR).1 D.ap (A 0 C)
  exact (T.size q).trans_lt k

/- A binary value proper in both coordinates cannot itself be
a common fixed point of all lower levels. -/
omit hR in
theorem ordinary_of_proper (l : t < veblen γ t) (i : γ < veblen γ t) :
    veblen γ t ∉ Set.range Ordinal.gamma := by
  rintro ⟨j,E⟩
  have V : veblen γ (veblen γ t) = veblen γ t := by
    rw [← E] at i ⊢
    exact congrArg (veblen γ) (veblen_gamma_zero j).symm |>.trans
      ((veblen_veblen_of_lt i 0).trans (veblen_gamma_zero j))
  exact ((veblen_right_strictMono γ) l).ne V.symm

theorem terminal_sector (g : 0 < γ) (l : t < veblen γ t)
    (i : γ < veblen γ t) (s : veblen γ t ≤ nativeChainIndex 1)
    (H : ∀ z < veblen γ t, Realized R z) : Terminal R (veblen γ t) γ := by
  have ep : IsEps (veblen γ t) := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt g t)
  have h := s.trans_lt (nativeChainIndex_lt_A 1)
  have o := ordinary_of_proper l i
  refine ⟨s,o,ep,g,le_antisymm ?_ (native_mu_ge_veblen_below_A hR γ g t h),H⟩
  obtain ⟨η,p,M⟩ := muVal_exists_opow hR h ep
  rw [M]
  refine opow_le_opow_right omega0_pos (le_of_not_gt ?_)
  intro U
  have D : Terminal R (veblen γ t) η := ⟨s,o,ep,p,M,H⟩
  exact lt_irrefl _ (D.test hR U l)

theorem terminal_at (g : 0 < γ) (l : t < veblen γ t) (s : veblen γ t < Γ₀)
    (H : ∀ z < veblen γ t, Realized R z) : Terminal R (veblen γ t) γ := by
  have V : veblen γ 0 ≤ veblen γ t := veblen_le_veblen_iff_right.2 zero_le
  have J := (isNormal_veblen_zero.strictMono.id_le γ).trans V
  exact terminal_sector hR g l ((lt_veblen_zero_of_lt_gamma0 (J.trans_lt s)).trans_le V)
    (s.le.trans (HeightStopsSuccessorWalls.gamma0_le_nativeChainIndex_one hR)) H

#print axioms terminal_sector
#print axioms Terminal.branch
#print axioms Terminal.test
#print axioms terminal_at

end
end LogicUnity.CrossRepo.WilkenInterval
