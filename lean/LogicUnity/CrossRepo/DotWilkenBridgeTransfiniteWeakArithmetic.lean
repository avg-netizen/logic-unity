import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakArithmetic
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
noncomputable section
set_option maxHeartbeats 2600000

theorem ordinary_branch_V (i : O) : G i=V (ω^·) [ω,0] i := by
  simp [G,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]

theorem ordinary_arg_poly (i : O) : d+i=poly [ω,0] i := by
  simp [d,poly_cons,poly_allzero,opow_one,mul_assoc]

theorem ordinary_coeff_lt : ∀ c∈([ω,0] : List O),c<Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact omega0_lt_Ω₁
  · exact Ω₁_pos

theorem ordinary_position_lt_Omega {i : O} (I : i<secondCoefficientPoint) : i<Ω :=
  I.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁)

def collapse (i : O) : O := theta stdΩ 2 0 (d+i)

theorem collapse_range_and_residue {i : O} (I : i<secondCoefficientPoint) :
    collapse i ∈ Set.range G ∧ i<collapse i := by
  have H := theta_poly_in_range_above_residue ordinary_coeff_lt (ordinary_position_lt_Omega I)
    ⟨ω,by simp,omega0_ne_zero⟩
  obtain ⟨⟨j,J⟩,L⟩ := H
  exact ⟨⟨j,(ordinary_branch_V j).trans (J.trans (by rw [collapse,ordinary_arg_poly]))⟩,by simpa only [collapse,ordinary_arg_poly] using L⟩

theorem collapse_bounds {i : O} (I : i<secondCoefficientPoint) :
    G i≤collapse i ∧ collapse i≤G (i+1) := by
  have OI := ordinary_position_lt_Omega I
  have IP := (NativeMuFirstLevel.eps_limit second_coefficient_eps
    (one_lt_of_eps second_coefficient_eps).pos).add_one_lt I
  have OJ := ordinary_position_lt_Omega IP
  have Next : G (i+1)<Ω := by
    rw [ordinary_branch_V]
    exact (V_le_theta_poly ordinary_coeff_lt OJ).trans_lt
      (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl ordinary_coeff_lt OJ))
  change G i≤theta stdΩ 2 0 (d+i) ∧ theta stdΩ 2 0 (d+i)≤G (i+1)
  rw [ordinary_arg_poly,ordinary_branch_V i,ordinary_branch_V (i+1)]
  exact ⟨V_le_theta_poly ordinary_coeff_lt OI,
    theta_poly_le_V_succ ordinary_coeff_lt OI (ordinary_branch_V (i+1) ▸ Next)⟩

theorem collapse_eq_either {i : O} (I : i<secondCoefficientPoint) :
    collapse i=G i ∨ collapse i=G (i+1) := by
  obtain ⟨⟨k,K⟩,_⟩ := collapse_range_and_residue I
  obtain ⟨L,U⟩ := collapse_bounds I
  have IK := G_normal.strictMono.le_iff_le.1 (L.trans_eq K.symm)
  have KI := G_normal.strictMono.le_iff_le.1 (K.le.trans U)
  rcases IK.lt_or_eq with LT|EQ
  · exact Or.inr (K.symm.trans (congrArg G (KI.antisymm (add_one_le_of_lt LT))))
  · exact Or.inl (K.symm.trans (congrArg G EQ.symm))

theorem ordinary_theta_candidate {i : O} (Bound : G i<secondCoefficientPoint)
    (IB : i<G i) (Prior : ∀ j < i,theta stdΩ 2 0 (d+j)<G i) :
    theta stdΩ 2 0 (d+i)=G i := by
    have IΩ := IB.trans (Bound.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁))
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,0]
    have polyA : d+i=poly l₀ i := ordinary_arg_poly i
    have low : (G i) ≤ theta stdΩ 2 0 (d+i) := by
      rw [(ordinary_branch_V i),ordinary_arg_poly]
      exact V_le_theta_poly ordinary_coeff_lt IΩ
    have Ac : d+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega ordinary_coeff_lt IΩ
    have Bc := Bound.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁)
    have b1 := (admissible_epsilon (G_eps i)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon (G_eps i)
    have coeffB : ∀ c∈l₀,c < (G i) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact bω
      · exact bp
    have closedPow : ∀ r < (G i), (ω:O)^r < (G i) := fun r hr=>
      ((wn.strictMono hr).trans_eq (G_eps i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (d+i) (G i) u → PolyLt (G i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps (G_eps i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let m := max l'.length l₀.length
      let p := List.replicate (m-l'.length) 0++l'
      let q := List.replicate (m-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (G i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact ordinary_coeff_lt c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (G i)=V (ω ^ ·) q i := by rw [(ordinary_branch_V i)]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (G i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps (G_eps i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have F : poly l' y'=d+y' := by rw [←pp,Eq,poly_pad,ordinary_arg_poly]
        rw [F]
        exact Prior y' J
    have H : ∀ z, C stdΩ 2 0 (d+i) (G i) z → z<Ω → z < (G i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low





theorem shifted_collapse_requires_previous {i : O} (Bound : G i<secondCoefficientPoint)
    (P : i<G i) (Shift : collapse i≠G i) :
    ∃ k : O, i=k+1 ∧ collapse k=G i := by
  have I := P.trans Bound
  have C (Prior : ∀ j < i,collapse j<G i) : False := Shift (ordinary_theta_candidate Bound P Prior)
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨k,rfl⟩|L
  · exact (C (fun j J=>(not_lt_zero (Z ▸ J)).elim)).elim
  · have K : k<secondCoefficientPoint := (Order.lt_succ k).trans I
    have T := collapse_eq_either K
    refine ⟨k,Order.succ_eq_add_one k, T.resolve_left ?_⟩
    intro Eq
    apply C
    intro j J
    have JK := Order.lt_succ_iff.1 J
    rcases JK.lt_or_eq with LT|Q
    · apply (collapse_bounds (J.trans I)).2.trans_lt
      rw [Order.succ_eq_add_one]
      exact G_normal.strictMono ((add_one_le_of_lt LT).trans_lt (lt_add_one k))
    · rw [Q]
      exact Eq.trans_lt (G_normal.strictMono (Order.lt_succ k))
  · exact (C fun j J=>(collapse_bounds (J.trans I)).2.trans_lt
      (G_normal.strictMono (L.add_one_lt J))).elim

theorem ordinary_arg_data_of_collapse {i a : O} (I : i<secondCoefficientPoint)
    (T : collapse i=a) :
    thetaLim stdΩ 0 (d+i)=a ∧ argD stdΩ a=d ∧ argE stdΩ a=i := by
  have IΩ := ordinary_position_lt_Omega I
  have X : d+i < thetaSup stdΩ 2 1 := by
    rw [ordinary_arg_poly]
    have V := (poly_lt_opow_omega ordinary_coeff_lt IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (d+i)=a := by
    rw [thetaLim_eq stdLadder (by decide) X]
    exact T
  have Div : Ω∣d := dvd_mul_right _ _
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem logend_add_one (j : O) : logend (j+1)=0 := by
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
  
theorem ordinary_branch_zeta_and_arg {i : O} (Bound : G i<secondCoefficientPoint)
    (P : i<G i) : argD stdΩ (G i)=d ∧ zetaDeg stdΩ (G i)=logend i := by
  have I := P.trans Bound
  by_cases Eq : collapse i=G i
  · obtain ⟨_,A,B⟩ := ordinary_arg_data_of_collapse I Eq
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    by_cases Z : i=0
    · subst i
      simp [logend]
    have N : ¬IsSupPt stdΩ d i := by
      intro S
      have V (j : O) (J : j < i) : collapse j ≤ i :=
        (ordinary_arg_data_of_collapse (J.trans I) (rfl : collapse j=collapse j)).1.symm.trans_le (S j J)
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with H|⟨j,rfl⟩|L
      · exact Z H
      · obtain ⟨k,K⟩ := (collapse_range_and_residue ((Order.lt_succ j).trans I)).1
        have E : IsEps (collapse j) := K ▸ G_eps k
        have C := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
          (collapse_range_and_residue ((Order.lt_succ j).trans I)).2
        exact C.not_ge (by simpa only [Order.succ_eq_add_one] using V j (Order.lt_succ j))
      · apply P.not_ge
        rw [G_normal.apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun j=>(collapse_bounds (j.2.trans I)).1.trans (V j.1 j.2)
    exact if_neg N
  · obtain ⟨j,rfl,J⟩ := shifted_collapse_requires_previous Bound P Eq
    have jI := (lt_add_one j).trans I
    obtain ⟨_,A,B⟩ := ordinary_arg_data_of_collapse jI J
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    have Zero : logend (j+1)=0 := logend_add_one j
    rw [Zero]
    by_cases F : G j=j
    · apply if_pos
      intro k K
      exact (ordinary_arg_data_of_collapse (K.trans jI) (rfl : collapse k=collapse k)).1.trans_le
        (((collapse_bounds (K.trans jI)).2.trans (G_normal.monotone (add_one_le_of_lt K))).trans_eq F)
    · have p := G_normal.strictMono.le_apply.lt_of_ne (Ne.symm F)
      obtain ⟨k,E,_⟩ := shifted_collapse_requires_previous ((G_normal.strictMono (lt_add_one j)).trans Bound) p
        (J.trans_ne (G_normal.strictMono (lt_add_one j)).ne')
      rw [E,logend_add_one k]
      simp

theorem ordinary_branch_mu {i : O} (B : G i<secondCoefficientPoint) (P : i<G i) :
    muBase 1 (G i)=(G i)^ω := by
  have D := (ordinary_branch_zeta_and_arg B P).1
  have H := repaired_mu_at_small_coefficient (G_eps i) (B.trans (second_coefficient_lt_BHO.trans
    (towerID_lt_W 1))) (k:=0) (by decide) (D.trans (by rw [d,Nat.cast_zero,add_zero]))
  rwa [Nat.cast_zero,add_zero,opow_mul,G_eps i] at H

#print axioms ordinary_branch_zeta_and_arg
#print axioms ordinary_branch_mu

#print axioms ordinary_theta_candidate
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakArithmetic
