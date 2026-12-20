import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakSolved
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open DotWilkenBridgeSecondTowerTheta (Ω point point_eps arg arg_poly point_exact_theta point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeSecondStrictSolved
open DotWilkenBridgeFirstRestartUpper
open Wilken2021W22Witness
open private omega_lt_epsilon coeff_lt_Omega from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_lt_sup arg_closed iota_d_shift iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeSecondStrictArithmetic DotWilkenBridgeFiniteStrictNative
open DotWilkenBridgeNextCycleArithmetic
open DotWilkenHeight
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open DotWilkenBridgeStrictRoomCore NativeMuFirstLevel
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore
noncomputable section
set_option maxHeartbeats 2600000

theorem limit_branch_eps : IsEps limitBranchPoint := by
  have Z : G limitBranchPoint=limitBranchPoint := by
    simpa only [branch,Nat.cast_zero,veblenWith_zero] using limit_branch_fixed_by_finite 0
  change (ω:O)^limitBranchPoint=limitBranchPoint
  exact (congrArg ((ω:O)^·) Z.symm).trans ((G_eps limitBranchPoint).trans Z)

theorem limit_branch_below_BHO : limitBranchPoint<towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact limit_branch_point_below_svo.trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

variable {m : ℕ}
theorem finite_position_lt_Omega {i : O} (I : i<limitBranchPoint) : i<Ω :=
  I.trans (limit_branch_point_below_svo.trans svo_lt_Ω₁)

def collapse (m : ℕ) (i : O) : O := theta stdΩ 2 0 (branchArg m+i)

theorem collapse_range_and_residue {i : O} (I : i<limitBranchPoint) :
    collapse m i ∈ Set.range (branch m) ∧ i<collapse m i := by
  have H := theta_poly_in_range_above_residue (branch_coeff_lt m) (finite_position_lt_Omega I)
    ⟨ω,by simp,omega0_ne_zero⟩
  obtain ⟨⟨j,J⟩,L⟩ := H
  exact ⟨⟨j,(branch_V m j).trans (J.trans (by rw [collapse,branch_arg_poly m]))⟩,by simpa only [collapse,branch_arg_poly m] using L⟩

theorem collapse_bounds {i : O} (I : i<limitBranchPoint) :
    branch m i≤collapse m i ∧ collapse m i≤branch m (i+1) := by
  have OI := finite_position_lt_Omega I
  have IP := (NativeMuFirstLevel.eps_limit limit_branch_eps
    (one_lt_of_eps limit_branch_eps).pos).add_one_lt I
  have OJ := finite_position_lt_Omega IP
  have Next : branch m (i+1)<Ω := by
    rw [branch_V m]
    exact (V_le_theta_poly (branch_coeff_lt m) OJ).trans_lt
      (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl (branch_coeff_lt m) OJ))
  change branch m i≤theta stdΩ 2 0 (branchArg m+i) ∧ theta stdΩ 2 0 (branchArg m+i)≤branch m (i+1)
  rw [branch_arg_poly m,branch_V m i,branch_V m (i+1)]
  exact ⟨V_le_theta_poly (branch_coeff_lt m) OI,
    theta_poly_le_V_succ (branch_coeff_lt m) OI (branch_V m (i+1) ▸ Next)⟩

theorem collapse_eq_either {i : O} (I : i<limitBranchPoint) :
    collapse m i=branch m i ∨ collapse m i=branch m (i+1) := by
  obtain ⟨⟨k,K⟩,_⟩ := collapse_range_and_residue (m:=m) I
  obtain ⟨L,U⟩ := collapse_bounds (m:=m) I
  have IK := (branch_normal m).strictMono.le_iff_le.1 (L.trans_eq K.symm)
  have KI := (branch_normal m).strictMono.le_iff_le.1 (K.le.trans U)
  rcases IK.lt_or_eq with LT|EQ
  · exact Or.inr (K.symm.trans (congrArg (branch m) (KI.antisymm (add_one_le_of_lt LT))))
  · exact Or.inl (K.symm.trans (congrArg (branch m) EQ.symm))

theorem finite_theta_candidate {i : O} (Bound : branch m i<limitBranchPoint)
    (IB : i<branch m i) (Prior : ∀ j < i,theta stdΩ 2 0 (branchArg m+j)<branch m i) :
    theta stdΩ 2 0 (branchArg m+i)=branch m i := by
    have IΩ := IB.trans (Bound.trans (limit_branch_point_below_svo.trans svo_lt_Ω₁))
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,(m:O)]
    have polyA : branchArg m+i=poly l₀ i := branch_arg_poly m i
    have low : (branch m i) ≤ theta stdΩ 2 0 (branchArg m+i) := by
      rw [(branch_V m i),branch_arg_poly m]
      exact V_le_theta_poly (branch_coeff_lt m) IΩ
    have Ac : branchArg m+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega (branch_coeff_lt m) IΩ
    have Bc := Bound.trans (limit_branch_point_below_svo.trans svo_lt_Ω₁)
    have b1 := (admissible_epsilon ((branch_eps m) i)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon ((branch_eps m) i)
    have coeffB : ∀ c∈l₀,c < (branch m i) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact bω
      · exact (natCast_lt_omega0 m).trans bω
    have closedPow : ∀ r < (branch m i), (ω:O)^r < (branch m i) := fun r hr=>
      ((wn.strictMono hr).trans_eq ((branch_eps m) i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (branchArg m+i) (branch m i) u → PolyLt (branch m i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps ((branch_eps m) i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let f := max l'.length l₀.length
      let p := List.replicate (f-l'.length) 0++l'
      let q := List.replicate (f-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (branch m i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact (branch_coeff_lt m) c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (branch m i)=V (ω ^ ·) q i := by rw [(branch_V m i)]; exact congrFun (V_pad wn wp (f-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (branch m i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps ((branch_eps m) i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have F : poly l' y'=branchArg m+y' := by rw [←pp,Eq,poly_pad,branch_arg_poly m]
        rw [F]
        exact Prior y' J
    have H : ∀ z, C stdΩ 2 0 (branchArg m+i) (branch m i) z → z<Ω → z < (branch m i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low





theorem shifted_collapse_requires_previous {i : O} (Bound : branch m i<limitBranchPoint)
    (P : i<branch m i) (Shift : collapse m i≠branch m i) :
    ∃ k : O, i=k+1 ∧ collapse m k=branch m i := by
  have I := P.trans Bound
  have C (Prior : ∀ j < i,collapse m j<branch m i) : False := Shift (finite_theta_candidate Bound P Prior)
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨k,rfl⟩|L
  · exact (C (fun j J=>(not_lt_zero (Z ▸ J)).elim)).elim
  · have K : k<limitBranchPoint := (Order.lt_succ k).trans I
    have T := collapse_eq_either (m:=m) K
    refine ⟨k,Order.succ_eq_add_one k, T.resolve_left ?_⟩
    intro Eq
    apply C
    intro j J
    have JK := Order.lt_succ_iff.1 J
    rcases JK.lt_or_eq with LT|Q
    · apply (collapse_bounds (m:=m) (J.trans I)).2.trans_lt
      rw [Order.succ_eq_add_one]
      exact (branch_normal m).strictMono ((add_one_le_of_lt LT).trans_lt (lt_add_one k))
    · rw [Q]
      exact Eq.trans_lt ((branch_normal m).strictMono (Order.lt_succ k))
  · exact (C fun j J=>(collapse_bounds (m:=m) (J.trans I)).2.trans_lt
      ((branch_normal m).strictMono (L.add_one_lt J))).elim

theorem finite_arg_data_of_collapse {i a : O} (I : i<limitBranchPoint)
    (T : collapse m i=a) :
    thetaLim stdΩ 0 (branchArg m+i)=a ∧ argD stdΩ a=branchArg m ∧ argE stdΩ a=i := by
  have IΩ := finite_position_lt_Omega I
  have X : branchArg m+i < thetaSup stdΩ 2 1 := by
    rw [branch_arg_poly m]
    have V := (poly_lt_opow_omega (branch_coeff_lt m) IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (branchArg m+i)=a := by
    rw [thetaLim_eq stdLadder (by decide) X]
    exact T
  have Div : Ω∣branchArg m := dvd_mul_right _ _
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem finite_logend_add_one (j : O) : logend (j+1)=0 := by
  rw [←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree]
  apply le_antisymm _ zero_le
  apply le_of_not_gt
  intro P
  obtain ⟨D,_⟩ := (RnWilken2006Veblen.le_logend_iff (j+1) 1).1 (one_le_iff_pos.2 P)
  rw [opow_one] at D
  obtain ⟨k,K⟩ := D
  have KP : 0<k := pos_of_ne_zero fun Z=>by
    rw [Z,mul_zero] at K
    exact (lt_add_one j).not_ge (K ▸ zero_le)
  have L : IsSuccLimit (j+1) := K.symm ▸ isSuccLimit_mul_left isSuccLimit_omega0 KP
  exact (lt_irrefl _ (L.add_one_lt (lt_add_one j)))
  
theorem finite_branch_zeta_and_arg {i : O} (Bound : branch m i<limitBranchPoint)
    (P : i<branch m i) : argD stdΩ (branch m i)=branchArg m ∧ zetaDeg stdΩ (branch m i)=logend i := by
  have I := P.trans Bound
  by_cases Eq : collapse m i=branch m i
  · obtain ⟨_,A,B⟩ := finite_arg_data_of_collapse I Eq
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    by_cases Z : i=0
    · subst i
      simp [logend]
    have N : ¬IsSupPt stdΩ (branchArg m) i := by
      intro S
      have V (j : O) (J : j < i) : collapse m j ≤ i :=
        (finite_arg_data_of_collapse (J.trans I) (rfl : collapse m j=collapse m j)).1.symm.trans_le (S j J)
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with H|⟨j,rfl⟩|L
      · exact Z H
      · obtain ⟨k,K⟩ := (collapse_range_and_residue (m:=m) ((Order.lt_succ j).trans I)).1
        have E : IsEps (collapse m j) := K ▸ (branch_eps m) k
        have C := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
          (collapse_range_and_residue (m:=m) ((Order.lt_succ j).trans I)).2
        exact C.not_ge (by simpa only [Order.succ_eq_add_one] using V j (Order.lt_succ j))
      · apply P.not_ge
        rw [(branch_normal m).apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun j=>(collapse_bounds (m:=m) (j.2.trans I)).1.trans (V j.1 j.2)
    exact if_neg N
  · obtain ⟨j,rfl,J⟩ := shifted_collapse_requires_previous Bound P Eq
    have jI := (lt_add_one j).trans I
    obtain ⟨_,A,B⟩ := finite_arg_data_of_collapse jI J
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    have Zero : logend (j+1)=0 := finite_logend_add_one j
    rw [Zero]
    by_cases F : branch m j=j
    · apply if_pos
      intro k K
      exact (finite_arg_data_of_collapse (K.trans jI) (rfl : collapse m k=collapse m k)).1.trans_le
        (((collapse_bounds (m:=m) (K.trans jI)).2.trans ((branch_normal m).monotone (add_one_le_of_lt K))).trans_eq F)
    · have p := (branch_normal m).strictMono.le_apply.lt_of_ne (Ne.symm F)
      obtain ⟨k,E,_⟩ := shifted_collapse_requires_previous (((branch_normal m).strictMono (lt_add_one j)).trans Bound) p
        (J.trans_ne ((branch_normal m).strictMono (lt_add_one j)).ne')
      rw [E,finite_logend_add_one k]
      simp

theorem arbitrary_finite_branch_mu {i : O} (B : branch m i<limitBranchPoint) (P : i<branch m i) :
    muBase 1 (branch m i)=(ω:O)^((branch m i)*ω+(m:O)) :=
  repaired_mu_at_any_finite_coefficient (branch_eps m i) (B.trans
    (limit_branch_below_BHO.trans (towerID_lt_W 1))) (finite_branch_zeta_and_arg B P).1

#print axioms finite_theta_candidate
#print axioms finite_branch_zeta_and_arg
#print axioms arbitrary_finite_branch_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
