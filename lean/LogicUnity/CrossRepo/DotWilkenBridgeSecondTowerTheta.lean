import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen
import LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo svoStep svo_eq_iSup)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
noncomputable section
set_option maxHeartbeats 1100000

abbrev Ω : O := stdΩ 1
def point : O := deriv (Sec 1 RnTernaryVeblen.F ω) 0
def arg : O := Ω^((2:O))*ω+Ω

theorem point_V : point=V (ω ^ ·) [ω,1] 0 := by
  rw [show V (ω ^ ·) [ω,1] 0=veblenWith (Sec 1 RnTernaryVeblen.F ω) 1 0 by
    simp [V,FiniteArityVeblen.sec_zero_len],veblenWith_one]
  · rfl
  · exact (FiniteArityVeblen.sec_props 1 RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos ω).1

private theorem coeff_lt_Omega : ∀ c∈([ω,1] : List O), c<Ω := by
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact omega0_lt_Ω₁
  · exact one_lt_Ω₁

theorem arg_poly : arg=poly [ω,1] 0 := by
  unfold arg
  simp [poly_cons,poly_allzero,opow_one,mul_one,add_zero]
  rw [show (2:O)=1+1 by norm_num,opow_add,opow_one]

theorem point_eps : (ω:O)^point=point := by
  rw [point_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) omega0_pos _ 0

private theorem omega_lt_epsilon {x : O} (E : (ω:O)^x=x) : (ω:O)<x := by
  calc
    (ω:O)=(ω:O)^(1:O) := (opow_one _).symm
    _ < (ω:O)^x := (isNormal_opow one_lt_omega0).strictMono (admissible_epsilon E).1
    _ = x := E

theorem point_lt_smallVeblen : point<smallVeblenOrdinal := by
  have E : (ω:O)^svoStep 0=svoStep 0 :=
    base_fixes (isNormal_opow one_lt_omega0) (by simp) (show (0:O)<1 from one_pos) [] 0
  have W : (ω:O)<smallVeblenOrdinal := (omega_lt_epsilon E).trans_le (by
    rw [svo_eq_iSup]
    exact Ordinal.le_iSup svoStep 0)
  rw [point_V]
  apply V_lt_svo
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact W
    · exact one_lt_omega0.trans W
  · exact zero_le.trans_lt W

theorem point_lt_BHO : point<DotWilkenHeight.towerID 1 := by
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact point_lt_smallVeblen.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem point_exact_theta : theta stdΩ 2 0 arg=point := by
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,1]
  have polyA : arg=poly l₀ 0 := arg_poly
  have low : point≤theta stdΩ 2 0 arg := by
    rw [point_V,arg_poly]
    exact V_le_theta_poly coeff_lt_Omega Ω₁_pos
  have Ac : arg<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff_lt_Omega Ω₁_pos
  have Bc := point_lt_smallVeblen.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon point_eps).1
  have bp := b1.pos
  have bω := omega_lt_epsilon point_eps
  have coeffB : ∀ c∈l₀,c<point := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact b1
  have closedPow : ∀ r<point, (ω:O)^r<point := fun r hr=>
    ((wn.strictMono hr).trans_eq point_eps)
  have hull : ∀ {u : O}, C stdΩ 2 0 arg point u → PolyLt point u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps point_eps) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c<point := by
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
    have qp : poly q 0=poly l₀ 0 := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q 0 := by rw [pp,qp,←polyA]; exact ξA
    have Lex : LexLt p q := by
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) Ω₁_pos).1 cmp with H|⟨_,J⟩
      · exact H
      · exact (not_lt_bot J).elim
    have T : point=V (ω ^ ·) q 0 := by rw [point_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm 0
    have Vt : V (ω ^ ·) p (y'+1)<point := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
        (T ▸ ((principal_of_eps point_eps) yy b1))
    have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 arg point z → z<Ω → z<point := by
    intro z Z zΩ
    have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB bp⟩).antisymm
    low

#print axioms point_lt_BHO
#print axioms point_exact_theta
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
