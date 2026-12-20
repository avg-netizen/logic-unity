import LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalConsequences
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakSolved
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchArgument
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
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSuccZero_eq_V secOmegaSucc_lt_svo)
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 2600000


theorem mixed_diagonal_lt_svo : secOmegaSuccZero<smallVeblenOrdinal :=
  secOmegaSuccZero_eq_V.trans_lt (secOmegaSucc_lt_svo (omega0_pos.trans omega_lt_svo))

def phaseB (d i : O) : O := veblenWith G d i
def phaseArg (d : O) : O := Ω*(Ω*ω+d)
def phaseCollapse (d i : O) : O := theta stdΩ 2 0 (phaseArg d+i)

theorem phaseB_eps (d i : O) : IsEps (phaseB d i) := WilkenBridgeGeneralRoomClimbing.veblen_G_eps d i
theorem phaseB_normal (d : O) : IsNormal (phaseB d) := isNormal_veblenWith G_normal d
theorem phaseB_V (d i : O) : phaseB d i=V (ω ^ ·) [ω,d] i := by
  simp [phaseB,G,V,FiniteArityVeblen.sec_zero_len]
theorem phaseArg_poly (d i : O) : phaseArg d+i=poly [ω,d] i := by
  simp [phaseArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc,add_assoc]

theorem phase_coeff_lt {d : O} (D : d<secOmegaSuccZero) : ∀ c∈([ω,d]:List O),c<Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl)
  · exact omega0_lt_Ω₁
  · exact D.trans (mixed_diagonal_lt_svo.trans svo_lt_Ω₁)

theorem mixed_position_lt_Omega {i : O} (I : i<secOmegaSuccZero) : i<Ω :=
  I.trans (mixed_diagonal_lt_svo.trans svo_lt_Ω₁)

variable {m : O} (DH : m<secOmegaSuccZero)
include DH

theorem phase_collapse_range_and_residue {i : O} (I : i<secOmegaSuccZero) :
    phaseCollapse m i ∈ Set.range (phaseB m) ∧ i<phaseCollapse m i := by
  have H := theta_poly_in_range_above_residue (phase_coeff_lt DH) (mixed_position_lt_Omega I)
    ⟨ω,by simp,omega0_ne_zero⟩
  obtain ⟨⟨j,J⟩,L⟩ := H
  exact ⟨⟨j,(phaseB_V m j).trans (J.trans (by rw [phaseCollapse,phaseArg_poly m]))⟩,by simpa only [phaseCollapse,phaseArg_poly m] using L⟩

theorem phase_collapse_bounds {i : O} (I : i<secOmegaSuccZero) :
    phaseB m i≤phaseCollapse m i ∧ phaseCollapse m i≤phaseB m (i+1) := by
  have OI := mixed_position_lt_Omega I
  have IP := (NativeMuFirstLevel.eps_limit arithmetic_diagonal_eps
    (one_lt_of_eps arithmetic_diagonal_eps).pos).add_one_lt I
  have OJ := mixed_position_lt_Omega IP
  have Next : phaseB m (i+1)<Ω := by
    rw [phaseB_V m]
    exact (V_le_theta_poly (phase_coeff_lt DH) OJ).trans_lt
      (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl (phase_coeff_lt DH) OJ))
  change phaseB m i≤theta stdΩ 2 0 (phaseArg m+i) ∧ theta stdΩ 2 0 (phaseArg m+i)≤phaseB m (i+1)
  rw [phaseArg_poly m,phaseB_V m i,phaseB_V m (i+1)]
  exact ⟨V_le_theta_poly (phase_coeff_lt DH) OI,
    theta_poly_le_V_succ (phase_coeff_lt DH) OI (phaseB_V m (i+1) ▸ Next)⟩

theorem phase_collapse_eq_either {i : O} (I : i<secOmegaSuccZero) :
    phaseCollapse m i=phaseB m i ∨ phaseCollapse m i=phaseB m (i+1) := by
  obtain ⟨⟨k,K⟩,_⟩ := phase_collapse_range_and_residue DH I
  obtain ⟨L,U⟩ := phase_collapse_bounds DH I
  have IK := (phaseB_normal m).strictMono.le_iff_le.1 (L.trans_eq K.symm)
  have KI := (phaseB_normal m).strictMono.le_iff_le.1 (K.le.trans U)
  rcases IK.lt_or_eq with LT|EQ
  · exact Or.inr (K.symm.trans (congrArg (phaseB m) (KI.antisymm (add_one_le_of_lt LT))))
  · exact Or.inl (K.symm.trans (congrArg (phaseB m) EQ.symm))

theorem phase_theta_candidate {i : O} (Bound : phaseB m i<secOmegaSuccZero)
    (IB : i<phaseB m i) (Prior : ∀ j < i,theta stdΩ 2 0 (phaseArg m+j)<phaseB m i) :
    theta stdΩ 2 0 (phaseArg m+i)=phaseB m i := by
    have IΩ := IB.trans (Bound.trans (mixed_diagonal_lt_svo.trans svo_lt_Ω₁))
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,m]
    have polyA : phaseArg m+i=poly l₀ i := phaseArg_poly m i
    have low : (phaseB m i) ≤ theta stdΩ 2 0 (phaseArg m+i) := by
      rw [(phaseB_V m i),phaseArg_poly m]
      exact V_le_theta_poly (phase_coeff_lt DH) IΩ
    have Ac : phaseArg m+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega (phase_coeff_lt DH) IΩ
    have Bc := Bound.trans (mixed_diagonal_lt_svo.trans svo_lt_Ω₁)
    have b1 := (admissible_epsilon ((phaseB_eps m) i)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon ((phaseB_eps m) i)
    have coeffB : ∀ c∈l₀,c < (phaseB m i) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with H|H
      · rw [H]; exact bω
      · rw [H]; exact (arithmetic_before_diagonal_is_proper m DH).trans_le ((phaseB_normal m).monotone zero_le)
    have closedPow : ∀ r < (phaseB m i), (ω:O)^r < (phaseB m i) := fun r hr=>
      ((wn.strictMono hr).trans_eq ((phaseB_eps m) i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (phaseArg m+i) (phaseB m i) u → PolyLt (phaseB m i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps ((phaseB_eps m) i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let f := max l'.length l₀.length
      let p := List.replicate (f-l'.length) 0++l'
      let q := List.replicate (f-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (phaseB m i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact (phase_coeff_lt DH) c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (phaseB m i)=V (ω ^ ·) q i := by rw [(phaseB_V m i)]; exact congrFun (V_pad wn wp (f-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (phaseB m i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps ((phaseB_eps m) i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have F : poly l' y'=phaseArg m+y' := by rw [←pp,Eq,poly_pad,phaseArg_poly m]
        rw [F]
        exact Prior y' J
    have H : ∀ z, C stdΩ 2 0 (phaseArg m+i) (phaseB m i) z → z<Ω → z < (phaseB m i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low





theorem phase_shifted_collapse_requires_previous {i : O} (Bound : phaseB m i<secOmegaSuccZero)
    (P : i<phaseB m i) (Shift : phaseCollapse m i≠phaseB m i) :
    ∃ k : O, i=k+1 ∧ phaseCollapse m k=phaseB m i := by
  have I := P.trans Bound
  have C (Prior : ∀ j < i,phaseCollapse m j<phaseB m i) : False := Shift (phase_theta_candidate DH Bound P Prior)
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨k,rfl⟩|L
  · exact (C (fun j J=>(not_lt_zero (Z ▸ J)).elim)).elim
  · have K : k<secOmegaSuccZero := (Order.lt_succ k).trans I
    have T := phase_collapse_eq_either DH K
    refine ⟨k,Order.succ_eq_add_one k, T.resolve_left ?_⟩
    intro Eq
    apply C
    intro j J
    have JK := Order.lt_succ_iff.1 J
    rcases JK.lt_or_eq with LT|Q
    · apply (phase_collapse_bounds DH (J.trans I)).2.trans_lt
      rw [Order.succ_eq_add_one]
      exact (phaseB_normal m).strictMono ((add_one_le_of_lt LT).trans_lt (lt_add_one k))
    · rw [Q]
      exact Eq.trans_lt ((phaseB_normal m).strictMono (Order.lt_succ k))
  · exact (C fun j J=>(phase_collapse_bounds DH (J.trans I)).2.trans_lt
      ((phaseB_normal m).strictMono (L.add_one_lt J))).elim

theorem phase_arg_data_of_collapse {i a : O} (I : i<secOmegaSuccZero)
    (T : phaseCollapse m i=a) :
    thetaLim stdΩ 0 (phaseArg m+i)=a ∧ argD stdΩ a=phaseArg m ∧ argE stdΩ a=i := by
  have IΩ := mixed_position_lt_Omega I
  have X : phaseArg m+i < thetaSup stdΩ 2 1 := by
    rw [phaseArg_poly m]
    have V := (poly_lt_opow_omega (phase_coeff_lt DH) IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (phaseArg m+i)=a := by
    rw [thetaLim_eq stdLadder (by decide) X]
    exact T
  have Div : Ω∣phaseArg m := dvd_mul_right _ _
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem phase_zeta_and_arg {i : O} (Bound : phaseB m i<secOmegaSuccZero)
    (P : i<phaseB m i) : argD stdΩ (phaseB m i)=phaseArg m ∧ zetaDeg stdΩ (phaseB m i)=logend i := by
  have I := P.trans Bound
  by_cases Eq : phaseCollapse m i=phaseB m i
  · obtain ⟨_,A,B⟩ := phase_arg_data_of_collapse DH I Eq
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    by_cases Z : i=0
    · subst i
      simp [logend]
    have N : ¬IsSupPt stdΩ (phaseArg m) i := by
      intro S
      have V (j : O) (J : j < i) : phaseCollapse m j ≤ i :=
        (phase_arg_data_of_collapse DH (J.trans I) (rfl : phaseCollapse m j=phaseCollapse m j)).1.symm.trans_le (S j J)
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with H|⟨j,rfl⟩|L
      · exact Z H
      · obtain ⟨k,K⟩ := (phase_collapse_range_and_residue DH ((Order.lt_succ j).trans I)).1
        have E : IsEps (phaseCollapse m j) := K ▸ (phaseB_eps m) k
        have C := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
          (phase_collapse_range_and_residue DH ((Order.lt_succ j).trans I)).2
        exact C.not_ge (by simpa only [Order.succ_eq_add_one] using V j (Order.lt_succ j))
      · apply P.not_ge
        rw [(phaseB_normal m).apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun j=>(phase_collapse_bounds DH (j.2.trans I)).1.trans (V j.1 j.2)
    exact if_neg N
  · obtain ⟨j,rfl,J⟩ := phase_shifted_collapse_requires_previous DH Bound P Eq
    have jI := (lt_add_one j).trans I
    obtain ⟨_,A,B⟩ := phase_arg_data_of_collapse DH jI J
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    have Zero : logend (j+1)=0 := finite_logend_add_one j
    rw [Zero]
    by_cases F : phaseB m j=j
    · apply if_pos
      intro k K
      exact (phase_arg_data_of_collapse DH (K.trans jI) (rfl : phaseCollapse m k=phaseCollapse m k)).1.trans_le
        (((phase_collapse_bounds DH (K.trans jI)).2.trans ((phaseB_normal m).monotone (add_one_le_of_lt K))).trans_eq F)
    · have p := (phaseB_normal m).strictMono.le_apply.lt_of_ne (Ne.symm F)
      obtain ⟨k,E,_⟩ := phase_shifted_collapse_requires_previous DH (((phaseB_normal m).strictMono (lt_add_one j)).trans Bound) p
        (J.trans_ne ((phaseB_normal m).strictMono (lt_add_one j)).ne')
      rw [E,finite_logend_add_one k]
      simp


#print axioms phase_theta_candidate
#print axioms phase_shifted_collapse_requires_previous
#print axioms phase_arg_data_of_collapse
#print axioms phase_zeta_and_arg
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchArgument
