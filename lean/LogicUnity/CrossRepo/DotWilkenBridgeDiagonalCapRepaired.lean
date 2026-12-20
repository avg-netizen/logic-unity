import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapExact
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchLocal

namespace LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRepaired
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open HeightThetaSvo hiding O
open DotWilkenBridgeSecondTowerTheta (Ω)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapExact
open DotWilkenBridgeMixedBranchArgument (mixed_diagonal_lt_svo)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgeRankedCapRaw
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSuccZero_eq_V secOmegaSucc_exact_theta
  secOmegaSuccZero_wilken_mu poly_two_zero)
open Wilken2021W22Witness
open AnswerCoreFirstChainThreshold
open private omega_dvd_Omega from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 4400000

theorem repaired_diagonal_lambda :
    let a := secOmegaSuccZero
    lambdaOp stdΩ (baseΩ a) a=a*diagonalExp a := by
  let a := secOmegaSuccZero
  let d : O := Ω^(2:O)*(ω+1)
  have E := arithmetic_diagonal_eps
  have A := arithmetic_diagonal_below_native_host.trans_eq HeightChainUpper.host
  have AI := eps_first_sector_bho_inf A.le
  have X : d=Ω*(Ω*ω+Ω) := by
    simp only [d,show (2:O)=1+1 from one_add_one_eq_two.symm,opow_add,opow_one,mul_add,mul_assoc,mul_one]
  have Dp : d=poly [ω+1,0] 0 := by rw [poly_two_zero,mul_zero,add_zero]
  have HC : ∀ c∈([ω+1,0] : List O),c<Ω := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact stdLadder.add_one_lt omega0_lt_Ω₁
    · exact Ω₁_pos
  have Dom : d<thetaSup stdΩ 2 1 := by
    rw [Dp]
    have U := (poly_lt_opow_omega HC Ω₁_pos).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact U.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Θ : thetaLim stdΩ 0 d=a := by
    have T := secOmegaSucc_exact_theta (η:=0) (by rw [←secOmegaSuccZero_eq_V]; exact (one_lt_of_eps E).pos)
      (by rw [←secOmegaSuccZero_eq_V]; exact mixed_diagonal_lt_svo)
    rw [thetaLim_eq stdLadder (by decide) Dom]
    simpa only [d,mul_zero,add_zero,←secOmegaSuccZero_eq_V] using T
  have DLim : d < thetaLimSup stdΩ 1 := Dom.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have Div : Ω∣d := X.symm ▸ dvd_mul_right Ω _
  have AD : argD stdΩ a=d := by
    rw [←Θ]
    simpa only [add_zero] using (theta0_argD stdLadder (s:=0) (d:=d)
      (by simpa only [add_zero] using DLim) Div Ω₁_pos)
  have AE : argE stdΩ a=0 := by
    rw [←Θ,argE,arg0_thetaLim stdLadder DLim,Ordinal.mod_eq_zero_of_dvd Div]
  have Z : zetaDeg stdΩ a=0 := by simp [zetaDeg,AE,logend]
  have N : argD stdΩ a≠0 := AD.trans_ne (X.trans_ne (mul_pos Ω₁_pos
    (Ω₁_pos.trans_le le_add_self)).ne')
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have MU : muOp stdΩ (baseΩ a) a=diagonalNext a := by
    simpa only [muBase,baseΩ_one] using secOmegaSuccZero_wilken_mu.trans (diagonal_next_eq E).symm
  have v : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  have W : (ω:O)∣diagonalExp a := dvd_add (dvd_mul_of_dvd_left v _) v
  have C : chi (baseΩ a) (diagonalExp a)=1 := by
    rw [diagonalExp,cutExp,chi_add (baseLadder (.inr E)) _ (one_lt_of_eps E).pos.ne']
    have J := (chi_Omega0 (Ω:=baseΩ a))
    rw [baseΩ_zero] at J
    exact J
  change lambdaOp stdΩ (baseΩ a) a=a*diagonalExp a
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,Z,add_zero,MU,
    rhoOp_eq (k:=1) W (by rw [diagonalNext,mu_log_pow,Nat.cast_one]),C,Nat.sub_self,Nat.cast_zero,add_zero,baseΩ_zero]

theorem relative_diagonal_principal_tracking_total {a : O}
    (E : IsEps a) (AH : a≤towerID 1) (s : State primaryBlock)
    (S : s.stack=.push .unit a) (X : s.x=a*a) :
    (localCountableFix s).total=a*a+a := by
  have base : s.stack.base=a := by rw [S]; rfl
  have ap := (one_lt_of_eps E).pos
  have P0 : (ω:O)^(a+a)=a*a := by rw [opow_add,show (ω:O)^a=a from E]
  have P : IsAddPrincipal s.x := by
    rw [X,←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a<a*a := by
    conv_lhs => rw [←mul_one a]
    exact (isNormal_mul_right ap).strictMono (one_lt_of_eps E)
  have PN : a*a<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (lt_nextEps a)
  have N : ¬IsEps s.x := fun F=>PN.not_ge (nextEps_le_of_lt_eps upper (X ▸ F))
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have T : t.dst.x=a := by
    change log ω (s.x/s.stack.base)=a
    rw [X,base,Ordinal.mul_div_cancel _ ap.ne']
    exact (congrArg (log (ω:O)) (show (ω:O)^a=a from E).symm).trans (log_opow one_lt_omega0 a)
  have G := repaired_singleton_base E AH t.dst S T
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E AH P (X.symm ▸ upper) (X.symm ▸ PN)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [G,Pair.total,add_zero] at D
  rw [Pair.total,k,D,X]

theorem repaired_diagonal_local_total {a : O}
    (E : IsEps a) (AH : a≤towerID 1) (s : State primaryBlock)
    (S : s.stack=.push .unit a) (X : s.x=a*diagonalExp a) :
    (localCountableFix s).total=a*(diagonalExp a+1) := by
  let p := a*(a*ω)
  let q := a*a
  have ap := (one_lt_of_eps E).pos
  have P : (ω:O)^(a+(a+1))=p := by rw [opow_add,opow_add_one,show (ω:O)^a=a from E]
  have XP : s.x=(ω:O)^(a+(a+1))+q := by rw [P,X,diagonalExp,cutExp,mul_add]
  have QL : q<p := by
    have L : a<a*ω := by simpa only [mul_one] using
      (isNormal_mul_right ap).strictMono one_lt_omega0
    exact (isNormal_mul_right ap).strictMono L
  have U : s.x<(ω:O)^(a+(a+1)+1) := by
    rw [XP,opow_add_one,P]
    have T : (2:O)<ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have L : p+p≤p*ω := by rw [←Ordinal.mul_two]; exact mul_le_mul_right T.le p
    exact ((add_lt_add_iff_left _).2 QL).trans_le L
  have Total := local_sum_of_head_power s (mul_pos ap ap) XP U
    (fun t T X=>congrArg Pair.total (base_grid_pair E AH t (T.trans S) (X.trans P)))
    (fun t T Y=>relative_diagonal_principal_tracking_total E AH t (T.trans S) Y)
  have QP : IsPrincipal (·+·) q := by
    rw [←show (ω:O)^(a+a)=q by rw [opow_add,show (ω:O)^a=a from E]]
    exact isPrincipal_add_omega0_opow _
  have B : a+1<q := by
    have L : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have T : (2:O)<ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    exact L.trans ((isNormal_mul_right ap).strictMono (T.trans_le (omega0_le_of_opow_self E)))
  rw [Total,Pair.total]
  change p+(a+1)+(q+a)=a*(diagonalExp a+1)
  rw [add_assoc p,←add_assoc (a+1),(QP.add_eq_right B),diagonalExp,cutExp,mul_add_one,mul_add]
  simp only [p,q,add_assoc]

theorem first_diagonal_full_repaired_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := secOmegaSuccZero
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ lhVal a=(trackingPair [] a).total := by
  let a := secOmegaSuccZero
  have E := arithmetic_diagonal_eps
  have AH := arithmetic_diagonal_below_native_host
  have B : a<towerID 1 := AH.trans_eq HeightChainUpper.host
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have I := eps_first_sector_bho_inf B.le
  let T := singletonScope a E I
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have L := repaired_diagonal_local_total E B.le s rfl repaired_diagonal_lambda
  obtain ⟨MU,N,V⟩ := first_diagonal_exact_mu_and_wall hR
  have Lo : 1<muBase 1 a := by
    rw [←MU,N,diagonalNext]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one (diagonalExp a)).bot_lt.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E B
  have P := repaired_principal_nu_next_epsilon E B.le (muBase_principal 1 a) Lo le_rfl U.le T
    (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Nu (j : O) (J : j≤muVal R a) :=
    native_repaired_nu_entire_common_domain hR AA E B.le K j J (J.trans_eq MU)
  refine ⟨K.trans (first_sector_epsilon_grid_identity E B.le).symm,MU,Nu,?_⟩
  have NX := N.symm.trans MU
  rw [global_epsilon_wall_formula E I Lo,first_sector_epsilon_grid_identity E B.le,P,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,V,diagonalCrest,Nu _ N.ge,NX,P]
  try rfl

#print axioms repaired_diagonal_lambda
#print axioms relative_diagonal_principal_tracking_total
#print axioms repaired_diagonal_local_total
#print axioms first_diagonal_full_repaired_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRepaired
