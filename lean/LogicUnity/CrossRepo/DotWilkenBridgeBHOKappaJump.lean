import LogicUnity.CrossRepo.DotWilkenBridgeBHOTerminalWall
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus

namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W98RecursiveEmptyScopeKappa
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgePrincipalGridBound
open DotWilkenBridgePaperEnumeration (all_earlier_arith_caps_lt_epsilon_below_BHO)
open RnKappaRecursion RnCarlsonRecurrence NativeMuFirstLevel RelativeBelowEpsilonCaps
open HeightStopsExactKappaAlpha1Plus HeightStopsTernaryVeblen
noncomputable section

abbrev a : O := towerID 1
abbrev c : O := nextEps a
private theorem ae : IsEps a := by
  change IsEps (towerID 1)
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1
private theorem ce : IsEps c := nextEps_isEps a
private theorem ac : a < c := lt_nextEps a
private theorem aI : a < infOp 1 := eps_first_sector_bho_inf le_rfl
private theorem amu : muBase 1 a=c := HeightRichWilkenMuTowerExact.muBase_one_towerID_one
private theorem cI : c < infOp 1 := by
  have E := (evalMuBounds (.inl rfl : IsE1 (1:O)) ae (one_lt_of_eps ae) aI).2
  rw [amu] at E
  exact (infOp_eq_of_mem_Ico (.inl rfl) (.inr ae) (one_lt_of_eps ae).le aI).symm ▸ E

private theorem zero_base (b : O) : tsBase 0 b=tsBase 1 b := by simp [tsBase]

private theorem ts1a : tsBase 1 a=[a] := by
  have Z := upsilonSeg_eq_zero_iff.2 (aI.trans_eq upsilon_one.symm)
  simpa [tsExt,Z,upsilon_zero,zero_base] using first_sector_epsilon_own_index ae le_rfl

theorem BHO_nextEps_tsBase : tsBase 1 c=[a,c] := by
  let one : IsE1 (1:O) := .inl rfl
  have c1 := (one_lt_of_eps ae).trans ac
  have M := lemma_3_21_mult one (epsP₁₉ ce) (epsMult₁₉ ce) c1 cI
  have F := tsBase_prefix_of_mu one ae (one_lt_of_eps ae) c ac (epsP₁₉ ce) (epsMult₁₉ ce) cI amu.ge
  have result : ∀ s : List O, MultPath 1 s c → tsBase 1 c=[a,c] := by
    intro s H
    cases H with
    | first _ E _ =>
      obtain ⟨v,_,V,_⟩ := F
      rw [ts1a,E] at V
      exact (ac.ne (by simpa using congrArg (fun s : List O => s.headD 0) V.symm)).elim
    | step P ep xc cover E _ =>
      have cap_parent {b : O} (e : IsEps b) (bc : b<c) (cap : c≤muBase 1 b) : b=a := by
        rcases lt_trichotomy b a with lt|eq|gt
        · exact (((all_earlier_arith_caps_lt_epsilon_below_BHO e ae lt le_rfl).1.trans ac).not_ge cap).elim
        · exact eq
        · exact (bc.not_ge (nextEps_le_of_lt_eps gt e)).elim
      have D := cap_parent ep xc cover
      have V := P.tsBase_eq
      rw [D,ts1a] at V
      rw [E,←V]; rfl
  exact result _ M

private theorem tsac : tsBase a c=[c] := by
  apply tsBase_step_single (.inl rfl) ae (one_lt_of_eps ae) (epsP₁₉ ce) (epsMult₁₉ ce) ac cI
  simp only [ts1a,BHO_nextEps_tsBase,List.singleton_append]

theorem BHO_nextEps_square_ts : tsExt (c*c)=[c] := by
  have c1 := one_lt_of_eps ce
  have c0 := zero_lt_one.trans c1
  have cc : c<c*c := by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left c1 c0)
  have ci : c*c < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 cI cI
  have Z := upsilonSeg_eq_zero_iff.2 (ci.trans_eq upsilon_one.symm)
  simp [tsExt,Z,upsilon_zero,zero_base]
  have J : log ω c=c := (congrArg (log ω) ce).symm.trans (log_opow one_lt_omega0 c)
  have dq : c ∣ log ω c := by rw [J]
  have W := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) (epsP₁₉ ce) c1
    (principal_of_eps ce) c0.ne' dq (by rw [show (ω:O)^c=c from ce]; exact ci)
  rw [ce,BHO_nextEps_tsBase] at W
  rw [W, tsJoin_neg (y:=c) (r:=[a]) rfl]
  · rw [tsInsertRev.eq_3,tsCandidate,if_neg (lt_irrefl c)]
    simp only [List.headD_cons,amu,if_neg cc.not_ge,tsInsertRev.eq_2]
    rw [tsCandidate,if_pos ac,←tsBase_mult (.inr ae) (epsMult₁₉ ce) ac]
    · exact tsac
    · exact (infOp_eq_of_mem_Ico (.inl rfl) (.inr ae) (one_lt_of_eps ae).le aI) ▸ cI
  · have w : (ω:O)<c := by
      rw [←opow_one ω,←ce]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 c1
    intro H
    exact w.not_ge (by simpa only [DotWilkenBridgeArithmetic.muBase_one_nextEps aI] using H.2.2)

theorem BHO_nextEps_wilken_kappa : fixedOps.kappa [] c=c*c := by
  rw [first_sector_fixed_kappa_eval (epsP₁₉ ce) cI]
  change eval [c]=c*c
  rw [←BHO_nextEps_square_ts]
  exact Wilken2021W25Evaluator.repaired_thm336.2.2.1 (c*c)
    (eval_mul_principal (epsP₁₉ ce) (epsP₁₉ ce))

/-- Delay of the native first host is an actual disagreement of the
global κ functions at the next epsilon, not just a failure to match μ. -/
theorem BHO_nextEps_kappa_agreement_iff_host {R : Rows}
    (hR : presents (·≤2) false R) (H : a≤nativeChainIndex 1) :
    kappaVal R c=fixedOps.kappa [] c ↔ nativeChainIndex 1=a := by
  rw [BHO_nextEps_wilken_kappa]
  constructor
  · intro E
    by_contra ne
    have L := lt_of_le_of_ne H (Ne.symm ne)
    have S := (nativeChainIndex_one_isLeast_mu hR).1.2.1
    have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR (nextEps_le_of_lt_eps L S) ce
    have cc : c<c*c := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_eps ce)
        (zero_lt_one.trans (one_lt_of_eps ce))
    exact cc.ne (K.symm.trans E)
  · intro E
    have K := (exact_kappa_and_stops_alpha1Plus hR).2.1
    simpa only [E] using K

/-- An earlier native host causes disagreement at its next epsilon,
where Wilken κ is still the identity. A later native host causes
disagreement at BHO's next epsilon. Thus equality through this
single additional epsilon is equivalent to exact host identification. -/
theorem kappa_agreement_through_BHO_nextEps_iff_host {R : Rows}
    (hR : presents (·≤2) false R) :
    (∀ b≤c, IsEps b → kappaVal R b=fixedOps.kappa [] b) ↔ nativeChainIndex 1=a := by
  let h := nativeChainIndex 1
  constructor
  · intro Agree
    by_cases order : a≤h
    · exact (BHO_nextEps_kappa_agreement_iff_host hR order).1 (Agree c le_rfl ce)
    · have ha : h<a := lt_of_not_ge order
      let d := nextEps h
      have da : d≤a := nextEps_le_of_lt_eps ha ae
      have de : IsEps d := nextEps_isEps h
      have W := first_sector_epsilon_grid_identity de da
      have N : kappaVal R d=d*d := (exact_kappa_and_stops_alpha1Plus hR).2.1
      have D := Agree d (da.trans ac.le) de
      rw [N,W] at D
      have dd : d<d*d := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_eps de)
          (zero_lt_one.trans (one_lt_of_eps de))
      exact (dd.ne D.symm).elim
  · intro E b bc ep
    rcases bc.eq_or_lt with rfl|L
    · exact (BHO_nextEps_kappa_agreement_iff_host hR E.ge).2 E
    · have B : b≤a := by
        by_contra! ab
        exact L.not_ge (nextEps_le_of_lt_eps ab ep)
      have H : b≤nativeChainIndex 1 := by simpa only [E] using B
      exact (kappa_fixed_of_eps_le_nativeChainIndex_one hR H ep).trans
        (first_sector_epsilon_grid_identity ep B).symm

/-- When the first hosts differ, the next epsilon after the earlier
host is the first epsilon of disagreement of the global κ maps. -/
theorem first_epsilon_kappa_disagreement_of_host_ne {R : Rows}
    (hR : presents (·≤2) false R) (N : nativeChainIndex 1≠a) :
    IsLeast {b : O | b≤c ∧ IsEps b ∧ kappaVal R b≠fixedOps.kappa [] b}
      (min (nextEps (nativeChainIndex 1)) c) := by
  let h := nativeChainIndex 1
  let d := nextEps h
  rcases lt_or_gt_of_ne N with ha | ah
  · have D : d≤a := nextEps_le_of_lt_eps ha ae
    have de : IsEps d := nextEps_isEps h
    have C : d≤c := D.trans ac.le
    rw [min_eq_left C]
    have W := first_sector_epsilon_grid_identity de D
    have K : kappaVal R d=d*d := (exact_kappa_and_stops_alpha1Plus hR).2.1
    have G : d<d*d := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_eps de)
        (zero_lt_one.trans (one_lt_of_eps de))
    refine ⟨⟨C,de,fun E => G.ne (W.symm.trans (E.symm.trans K))⟩,?_⟩
    rintro b ⟨_,B,Nb⟩
    by_contra! L
    have B' : b≤h := by
      by_contra! hb
      exact L.not_ge (nextEps_le_of_lt_eps hb B)
    exact Nb ((kappa_fixed_of_eps_le_nativeChainIndex_one hR B' B).trans
      (first_sector_epsilon_grid_identity B (B'.trans ha.le)).symm)
  · have he : IsEps h := (nativeChainIndex_one_isLeast_mu hR).1.2.1
    have C : c≤h := nextEps_le_of_lt_eps ah he
    have Cd : c≤d := C.trans (lt_nextEps h).le
    rw [min_eq_right Cd]
    have F := BHO_nextEps_kappa_agreement_iff_host hR ah.le
    refine ⟨⟨le_rfl,ce,fun E => N (F.1 E)⟩,?_⟩
    rintro b ⟨_,B,Nb⟩
    by_contra! L
    have B' : b≤a := by
      by_contra! ab
      exact L.not_ge (nextEps_le_of_lt_eps ab B)
    exact Nb ((kappa_fixed_of_eps_le_nativeChainIndex_one hR (B'.trans ah.le) B).trans
      (first_sector_epsilon_grid_identity B B').symm)

#print axioms first_epsilon_kappa_disagreement_of_host_ne
#print axioms kappa_agreement_through_BHO_nextEps_iff_host
#print axioms BHO_nextEps_kappa_agreement_iff_host
#print axioms BHO_nextEps_square_ts
#print axioms BHO_nextEps_wilken_kappa
end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
