import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootFull
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictArithmetic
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
open DotWilkenHeight
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open DotWilkenBridgeStrictRoomCore NativeMuFirstLevel
noncomputable section
set_option maxHeartbeats 2600000

abbrev strictBranch (i : O) : O := deriv G i

theorem strict_branch_eps (i : O) : IsEps (strictBranch i) :=
  (show G (strictBranch i)=strictBranch i from deriv_fp G_normal i) ▸ G_eps _

theorem strict_branch_fixed_at_end : strictBranch secondCoefficientPoint=secondCoefficientPoint :=
  deriv_fp (isNormal_deriv G) 0

theorem index_lt_strict_branch_below_end {i : O} (C : strictBranch i < secondCoefficientPoint) :
    i < strictBranch i := by
  have D := isNormal_deriv G
  refine D.strictMono.le_apply.lt_of_ne fun H=>?_
  obtain ⟨k,K⟩ := (mem_range_deriv D).2 H.symm
  have W := ((isNormal_deriv (deriv G)).monotone (zero_le (a:=k))).trans_eq K
  exact C.not_ge (W.trans_eq H)

theorem strict_branch_V (i : O) : strictBranch i=V (ω^·) [ω,1] i := by
  rw [show V (ω^·) [ω,1] i=veblenWith G 1 i by simp [G,V,FiniteArityVeblen.sec_zero_len],
    veblenWith_one G_normal]

theorem transfinite_strict_arg_poly (i : O) :
    arg+i=poly [ω,1] i := by rw [arg_poly]; simp [poly_cons,poly_allzero,add_assoc]

theorem transfinite_strict_exact_theta :
    ∀ i : O, strictBranch i < secondCoefficientPoint →
      theta stdΩ 2 0 (arg+i)=strictBranch i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i IH =>
    intro Bound
    have IB := index_lt_strict_branch_below_end Bound
    have IΩ := IB.trans (Bound.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁))
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,1]
    have polyA : arg+i=poly l₀ i := transfinite_strict_arg_poly i
    have low : (strictBranch i) ≤ theta stdΩ 2 0 (arg+i) := by
      rw [(strict_branch_V i),transfinite_strict_arg_poly]
      exact V_le_theta_poly coeff_lt_Omega IΩ
    have Ac : arg+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff_lt_Omega IΩ
    have Bc := Bound.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁)
    have b1 := (admissible_epsilon (strict_branch_eps i)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon (strict_branch_eps i)
    have coeffB : ∀ c∈l₀,c < (strictBranch i) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact bω
      · exact b1
    have closedPow : ∀ r < (strictBranch i), (ω:O)^r < (strictBranch i) := fun r hr=>
      ((wn.strictMono hr).trans_eq (strict_branch_eps i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (arg+i) (strictBranch i) u → PolyLt (strictBranch i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps (strict_branch_eps i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let m := max l'.length l₀.length
      let p := List.replicate (m-l'.length) 0++l'
      let q := List.replicate (m-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (strictBranch i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact coeff_lt_Omega c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (strictBranch i)=V (ω ^ ·) q i := by rw [(strict_branch_V i)]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (strictBranch i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps (strict_branch_eps i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have Z : strictBranch y' < secondCoefficientPoint :=
          ((isNormal_deriv G).strictMono J).trans Bound
        have F : poly l' y'=arg+y' := by rw [←pp,Eq,poly_pad,transfinite_strict_arg_poly]
        rw [F,IH y' J Z]
        exact (isNormal_deriv G).strictMono J
    have H : ∀ z, C stdΩ 2 0 (arg+i) (strictBranch i) z → z<Ω → z < (strictBranch i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low




theorem transfinite_strict_arg_data {i : O} (C : strictBranch i < secondCoefficientPoint) :
    thetaLim stdΩ 0 (arg+i)=strictBranch i ∧
      argD stdΩ (strictBranch i)=arg ∧ argE stdΩ (strictBranch i)=i := by
  have IΩ := (index_lt_strict_branch_below_end C).trans
    (C.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁))
  have X : arg+i < thetaSup stdΩ 2 1 := by
    rw [transfinite_strict_arg_poly]
    have V := (poly_lt_opow_omega coeff_lt_Omega IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (arg+i)=strictBranch i := by
    rw [thetaLim_eq stdLadder (by decide) X,transfinite_strict_exact_theta i C]
  have Div : Ω∣arg := by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem transfinite_strict_zeta {i : O} (C : strictBranch i < secondCoefficientPoint) :
    zetaDeg stdΩ (strictBranch i)=logend i := by
  obtain ⟨_,D,A⟩ := transfinite_strict_arg_data C
  unfold zetaDeg
  rw [D,A]
  by_cases Z : i=0
  · have H : IsSupPt stdΩ arg 0 := fun _ U=>(not_lt_zero U).elim
    rw [Z,if_pos H]
    simp [logend]
  have NS : ¬IsSupPt stdΩ arg i := by
    intro S
    have V (j : O) (J : j < i) : strictBranch j ≤ i :=
      (transfinite_strict_arg_data (((isNormal_deriv G).strictMono J).trans C)).1.symm.trans_le (S j J)
    rcases Ordinal.zero_or_succ_or_isSuccLimit i with h|⟨j,rfl⟩|H
    · exact Z h
    · have L := ((isNormal_deriv G).strictMono (Order.lt_succ j)).trans C
      have J := NativeMuFirstLevel.eps_limit (strict_branch_eps j) (one_lt_of_eps (strict_branch_eps j)).pos
      have U := J.add_one_lt (index_lt_strict_branch_below_end L)
      rw [←Order.succ_eq_add_one] at U
      exact U.not_ge (V j (Order.lt_succ j))
    · apply (index_lt_strict_branch_below_end C).not_ge
      change deriv G i ≤ i
      rw [(isNormal_deriv G).apply_of_isSuccLimit H]
      exact Ordinal.iSup_le fun j=>V j.1 j.2
  exact if_neg NS

theorem transfinite_strict_repaired_mu {i : O} (C : strictBranch i < secondCoefficientPoint) :
    muBase 1 (strictBranch i)=restartIndex (strictBranch i) := by
  have W := C.trans (second_coefficient_lt_BHO.trans (towerID_lt_W 1))
  have D := (transfinite_strict_arg_data C).2.1
  simpa only [restartIndex,Nat.cast_one] using
    repaired_mu_at_small_coefficient (strict_branch_eps i) W (k:=1) (by decide)
      (D.trans (by rw [arg_step,d,Nat.cast_one,mul_add_one]))

#print axioms transfinite_strict_exact_theta
#print axioms transfinite_strict_zeta
#print axioms transfinite_strict_repaired_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictArithmetic
