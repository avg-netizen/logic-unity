import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchMu
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchLocal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open DotWilkenBridgeWidthBeforeNextEps DotWilkenBridgeRestartResidualArithmetic DotWilkenBridgeNextEpsilonCone
open Wilken2021W84CorrectedGlobalKappaDepth (rootState)
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenHeight
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open DotWilkenBridgeTransfiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeRankedCapRaw
open private erased_tail_evaluates_globally empty_tracking_zero_total from
  LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open private sub_opow_log_lt_local from LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
noncomputable section
set_option maxHeartbeats 5300000

theorem local_sum_of_head_power (s : State primaryBlock) {e q L R : O}
    (Q : 0<q) (X : s.x=(ω:O)^e+q) (U : s.x<(ω:O)^(e+1))
    (Left : ∀ t : State primaryBlock,t.stack=s.stack → t.x=(ω:O)^e → (localCountableFix t).total=L)
    (Right : ∀ t : State primaryBlock,t.stack=s.stack → t.x=q → (localCountableFix t).total=R) :
    (localCountableFix s).total=L+R := by
  have Low : (ω:O)^e<s.x := (lt_add_of_pos_right _ Q).trans_eq X.symm
  have Nz := ((opow_pos e omega0_pos).trans Low).ne'
  have LG := (log_eq_iff one_lt_omega0 Nz e).2 ⟨Low.le,U⟩
  have NP : ¬IsAddPrincipal s.x := by
    intro P
    rcases isPrincipal_add_iff_zero_or_omega0_opow.1 P.1 with Z|⟨k,K⟩
    · exact Nz Z
    · have H : log ω s.x=k := by rw [←K,log_opow one_lt_omega0]
      exact Low.ne (congrArg ((ω:O)^·) (LG.symm.trans H) |>.trans K)
  let C := chosenCut s Nz NP
  have G := intrinsic_additive_cut s Nz NP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
  rw [LG] at G
  have D : C.d=q := G.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have V := Left (s.cut C.g C.gle) rfl G.1
  have W := Right (s.cut C.d C.dle) rfl D
  rw [localCountableFix,fixed_sum _ s Nz NP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
  rw [Pair.total,add_assoc,←Pair.total,V,W]

theorem logend_add_tail {x y : O} (Y : 0<y) : logend (x+y)=logend y := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change (ω:O)^logend (x+y)=(ω:O)^logend y
  rw [opow_logend (Y.trans_le le_add_self).ne',opow_logend Y.ne']
  exact tEnd_add x Y.ne'

theorem repaired_singleton_principal_grid_total {a β : O} (E : IsEps a) (H : a≤towerID 1)
    (B : β<a) (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(ω:O)^β) :
    (localCountableFix s).total=a*(ω:O)^β+(trackingPair [] β).total := by
  rcases eq_zero_or_pos β with rfl|BP
  · rw [opow_zero,mul_one] at X ⊢
    rw [repaired_singleton_base E H s S X,empty_tracking_zero_total]
  let p := a*(ω:O)^β
  have base : s.stack.base=a := by rw [S]; rfl
  have ap := (one_lt_of_eps E).pos
  have P0 : (ω:O)^(a+β)=p := by rw [opow_add,E]
  have P : IsAddPrincipal s.x := by
    rw [show s.x=p from X,←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a<p := by
    exact (show (ω:O)^a=a from E).symm.trans_lt
      (((isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right a BP)).trans_eq P0)
  have PN : p<nextEps a :=
    (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
      (((isNormal_opow one_lt_omega0).strictMono B).trans_eq E |>.trans (lt_nextEps a))
  have N : ¬IsEps s.x := fun F=>PN.not_ge
    (nextEps_le_of_lt_eps upper (show IsEps p from (show s.x=p from X) ▸ F))
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have T : t.dst.x=β := by
    change log ω (s.x/s.stack.base)=β
    rw [X,base,Ordinal.mul_div_cancel _ ap.ne',log_opow one_lt_omega0]
  have G := erased_tail_evaluates_globally E H t.dst S (T.trans_lt B)
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E H P (X.symm ▸ upper) (X.symm ▸ PN)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [G,T] at D
  rw [Pair.total,k,D,X]

theorem repaired_singleton_grid_and_small_tail {a : O} (E : IsEps a) (AH : a≤towerID 1)
    (Prior : ∀ β<a,(trackingPair [] β).total<a) :
    ∀ δ<a,∀ r<a,0<δ → ∀ (s : State primaryBlock),s.stack=.push .unit a → s.x=a*δ+r →
      (localCountableFix s).total=a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro DA r RA DP s S X
    have ap := (one_lt_of_eps E).pos
    let β := log ω δ
    let p := (ω:O)^β
    let q := δ-p
    have bL : β<a := (log_le_self ω δ).trans_lt DA
    have pL : p≤δ := opow_log_le_self ω DP.ne'
    have pq : p+q=δ := Ordinal.add_sub_cancel_of_le pL
    have qL : q<δ := sub_opow_log_lt_local DP
    have P : (ω:O)^(a+β)=a*p := by rw [opow_add,E]
    have PE : IsPrincipal (·+·) (a*p) := by rw [←P]; exact isPrincipal_add_omega0_opow _
    have PNext : (ω:O)^(a+β+1)=a*(p*ω) := by rw [opow_add_one,P,mul_assoc]
    have PLim : IsSuccLimit (p*ω) := by
      rw [←opow_add_one]
      exact RnCarlsonRecurrence.isSuccLimit_omega0_opow (lt_add_one β).bot_lt
    have Top : δ<p*ω := by
      rw [←opow_add_one]
      exact (log_eq_iff one_lt_omega0 DP.ne' β).1 rfl |>.2
    rcases eq_zero_or_pos q with Z|QP
    · have δp : δ=p := pq.symm.trans (by rw [Z,add_zero])
      have Lg : logend δ=β := by
        apply (isNormal_opow one_lt_omega0).strictMono.injective
        have Pr : IsPrincipal (·+·) δ := δp.symm ▸ isPrincipal_add_omega0_opow β
        exact (opow_logend_of_principal Pr DP.ne').trans δp
      rcases eq_zero_or_pos r with rfl|RP
      · rw [δp,add_zero] at X
        rw [Lg,δp,empty_tracking_zero_total,add_zero]
        exact repaired_singleton_principal_grid_total E AH bL s S X
      · have Q : s.x=(ω:O)^(a+β)+r := by rwa [P,←δp]
        have U : s.x<(ω:O)^(a+β+1) := by
          rw [PNext,X,δp]
          have J1 : p+1<p*ω := PLim.add_one_lt
            (by simpa only [mul_one] using (isNormal_mul_right (opow_pos β omega0_pos)).strictMono one_lt_omega0)
          exact (((add_lt_add_iff_left _).2 RA).trans_eq (mul_add_one _ _).symm).trans
            ((isNormal_mul_right ap).strictMono J1)
        rw [Lg,δp]
        exact local_sum_of_head_power s RP Q U
          (fun t T X=>repaired_singleton_principal_grid_total E AH bL t (T.trans S) (X.trans P))
          (fun t T X=>congrArg Pair.total (erased_tail_evaluates_globally E AH t (T.trans S) (X.trans_lt RA)) |>.trans
            (congrArg (fun w : O=>(trackingPair [] w).total) X))
    · let z := a*q+r
      have ZP : 0<z := (mul_pos ap QP).trans_le le_self_add
      have XX : s.x=(ω:O)^(a+β)+z := by rw [P,←add_assoc,←mul_add,pq,X]
      have qTop := qL.trans Top
      have qTop1 := PLim.add_one_lt qTop
      have ZTop : z<a*(p*ω) := (((add_lt_add_iff_left _).2 RA).trans_eq (mul_add_one _ _).symm).trans
        ((isNormal_mul_right ap).strictMono qTop1)
      have GTop : a*p<a*(p*ω) := (isNormal_mul_right ap).strictMono
        (by simpa only [mul_one] using (isNormal_mul_right (opow_pos β omega0_pos)).strictMono one_lt_omega0)
      have XTop : s.x<(ω:O)^(a+β+1) := by
        rw [XX,P]
        exact (isPrincipal_add_omega0_opow (a+β+1)) (PNext.symm ▸ GTop) (PNext.symm ▸ ZTop)
      have Head := local_sum_of_head_power s ZP XX XTop
        (fun t T X=>repaired_singleton_principal_grid_total E AH bL t (T.trans S) (X.trans P))
        (fun t T X=>IH q qL (qL.trans DA) r RA QP t (T.trans S) X)
      have Abs : (trackingPair [] β).total+a*q=a*q := by
        rcases exists_add_of_le (one_le_iff_pos.2 QP) with ⟨u,U⟩
        rw [U,mul_add,mul_one,←add_assoc,(principal_of_eps E).add_eq_right (Prior β bL)]
      have Lg : logend δ=logend q := (congrArg logend pq.symm).trans (logend_add_tail QP)
      rw [Head,Lg,←pq,mul_add]
      simp only [add_assoc,←add_assoc ((trackingPair [] β).total),Abs]
      rfl

theorem repaired_mixed_cap_with_residual_total {a δ r : O}
    (E : IsEps a) (AH : a≤towerID 1) (W : ω≤δ) (D : δ<a) (RA : r<a)
    (Prior : ∀ β<a,(trackingPair [] β).total<a)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=cutGrid a δ+r) :
    (localCountableFix s).total=cutGrid a δ+(trackingPair [] (logend δ)).total+
      (trackingPair [] r).total := by
  let p := a*(a*ω)
  let q := a*δ+r
  have ap := (one_lt_of_eps E).pos
  have PE : (ω:O)^(a+(a+1))=p := by rw [opow_add,opow_add_one,E]
  have XX : s.x=(ω:O)^(a+(a+1))+q := by rw [PE,←add_assoc,X,cutGrid,cutExp,mul_add]
  have DP := omega0_pos.trans_le W
  have QP : 0<q := (mul_pos ap DP).trans_le le_self_add
  have qL : q<a*a := (((add_lt_add_iff_left _).2 RA).trans_eq (mul_add_one _ _).symm).trans
    ((isNormal_mul_right ap).strictMono ((NativeMuFirstLevel.eps_limit E ap).add_one_lt D))
  have aW := (isNormal_mul_right ap).strictMono
    (show (1:O)<ω from one_lt_omega0)
  rw [mul_one] at aW
  have qP : q<p := qL.trans ((isNormal_mul_right ap).strictMono aW)
  have PN : (ω:O)^(a+(a+1)+1)=p*ω := by rw [opow_add_one,PE]
  have XP : s.x<(ω:O)^(a+(a+1)+1) := by
    rw [XX,PE,PN]
    have TW : (2:O)<ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have L : p+p≤p*ω := by rw [←Ordinal.mul_two]; exact mul_le_mul_right TW.le p
    exact ((add_lt_add_iff_left _).2 qP).trans_le L
  have Total := local_sum_of_head_power s QP XX XP
    (fun t T X=>congrArg Pair.total (base_grid_pair E AH t (T.trans S) (X.trans PE)))
    (fun t T X=>repaired_singleton_grid_and_small_tail E AH Prior δ D r RA DP t (T.trans S) X)
  have Abs : a+1+a*δ=a*δ := by
    have B : a+1<a*ω := by
      have V : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
      exact V.trans ((isNormal_mul_right ap).strictMono (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
    have P : IsPrincipal (·+·) (a*ω) := by
      rw [←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,E]]
      exact isPrincipal_add_omega0_opow _
    obtain ⟨z,Z⟩ := exists_add_of_le W
    rw [Z,mul_add,←add_assoc,P.add_eq_right B]
  rw [Total,Pair.total]
  change p+(a+1)+(a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total)=_
  rw [cutGrid,cutExp,mul_add]
  simp only [p,add_assoc,←add_assoc (a+1),Abs]

#print axioms local_sum_of_head_power
#print axioms repaired_singleton_principal_grid_total
#print axioms repaired_singleton_grid_and_small_tail
#print axioms repaired_mixed_cap_with_residual_total
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchLocal
