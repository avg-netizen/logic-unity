import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartCore
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartArithmetic
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open DotWilkenBridgeSecondTowerTheta (Ω point point_eps arg arg_poly point_exact_theta point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeSecondStrictArithmetic
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeNativeSecondTower (G_eps)
open DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeFirstRestartUpper
open DotWilkenHeight Wilken2021W22Witness
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_closed iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
noncomputable section
set_option maxHeartbeats 2500000

theorem repaired_mu_at_any_finite_coefficient {a : O} (E : IsEps a) (W : a<oneInf stdΩ)
    {k : Nat} (D : argD stdΩ a=Ω*(Ω*ω+(k:O))) :
    muBase 1 a=(ω:O)^(a*ω+(k:O)) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have L0 : baseΩ a 0<oneInf stdΩ := by rwa [baseΩ_zero]
  obtain ⟨n,P⟩ := iota_omega_shift E
  have I := iotaT_eq L M L0 P
  have dv : (ω:O)∣Ω*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
      (L.pos 1).ne' omega0_lt_Ω₁.le) _
  have mod : (Ω*ω+(k:O))%ω=(k:O) := by
    obtain ⟨q,Q⟩ := dv
    rw [Q,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt (natCast_lt_omega0 k)]
  have LP : limPart (Ω*ω+(k:O))=Ω*ω := by
    have T := limPart_add_mod (Ω*ω+(k:O))
    rw [mod] at T
    have cancel (x y : O) : ∀ k : Nat,x+(k:O)=y+(k:O) → x=y := by
      intro m
      induction m with
      | zero => intro C; simpa only [Nat.cast_zero,add_zero] using C
      | succ m IH =>
        intro Q
        rw [Nat.cast_succ,←add_assoc,←add_assoc,←Order.succ_eq_add_one,←Order.succ_eq_add_one] at Q
        exact IH (Order.succ_injective Q)
    exact cancel _ _ k T
  have Eq : argD stdΩ a/Ω=Ω*ω+(k:O) := by
    rw [D,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  rw [muBase,baseΩ_one,muOp,Eq,LP,I,chi_mark_mul_omega E,Nat.cast_zero,add_zero,mod]

def branch (k : ℕ) (i : O) : O := veblenWith G (k:O) i

theorem branch_normal (k : ℕ) : IsNormal (branch k) := isNormal_veblenWith G_normal _

theorem branch_V (k : ℕ) (i : O) : branch k i=V (ω^·) [ω,(k:O)] i := by
  simp [branch,G,V,FiniteArityVeblen.sec_zero_len]

theorem branch_eps (k : ℕ) (i : O) : Wilken2021.IsEps (branch k i) := by
  cases k with
  | zero =>
    change (ω:O)^(veblenWith G (0:O) i)=veblenWith G (0:O) i
    rw [veblenWith_zero]
    exact G_eps i
  | succ k =>
    let a := branch (k+1) i
    have N : ((k+1:ℕ):O)≠0 := by simp
    have F := ((mem_range_veblenWith G_normal N).1 (show a∈Set.range (veblenWith G ((k+1:ℕ):O))
      from ⟨i,rfl⟩)) 0 (by simp)
    rw [veblenWith_zero] at F
    change G a=a at F
    change (ω:O)^a=a
    exact (congrArg ((ω:O)^·) F.symm).trans ((G_eps a).trans F)

theorem finite_branch_index_lt {k : ℕ} {i : O} (B : branch k i<branch (k+1) 0) :
    i<branch k i := by
  refine (branch_normal k).strictMono.le_apply.lt_of_ne fun A=>?_
  have M : i∈Set.range (branch (k+1)) := by
    apply (mem_range_veblenWith G_normal (by simp)).2
    intro h H
    have L : h≤(k:O) := Order.lt_add_one_iff.1 (by simpa only [Nat.cast_succ] using H)
    rcases L.lt_or_eq with L|rfl
    · have N : (k:O)≠0 := (zero_le.trans_lt L).ne'
      have Z := (mem_range_veblenWith G_normal N).1 (show i∈Set.range (branch k) from ⟨i,A.symm⟩)
      exact Z h L
    · exact A.symm
  obtain ⟨j,J⟩ := M
  exact B.not_ge (((branch_normal (k+1)).monotone zero_le).trans_eq (J.trans A))

theorem branch_first_lt_svo (k : ℕ) : branch k 0<smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [branch_V]
  apply V_lt_svo
  · intro c C
    simp only [List.mem_cons,List.not_mem_nil,or_false] at C
    rcases C with rfl|rfl
    · exact W
    · exact (natCast_lt_omega0 k).trans W
  · exact omega0_pos.trans W

def branchArg (k : ℕ) : O := Ω*(Ω*ω+(k:O))

theorem branch_arg_poly (k : ℕ) (i : O) : branchArg k+i=poly [ω,(k:O)] i := by
  simp [branchArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc,add_assoc]

theorem branch_coeff_lt (k : ℕ) : ∀ c∈([ω,(k:O)] : List O),c<Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact omega0_lt_Ω₁
  · exact (natCast_lt_omega0 k).trans omega0_lt_Ω₁

theorem finite_branch_exact_theta (k : ℕ) :
    ∀ i : O, branch k i < branch (k+1) 0 →
      theta stdΩ 2 0 (branchArg k+i)=branch k i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i IH =>
    intro Bound
    have IB := finite_branch_index_lt Bound
    have IΩ := IB.trans (Bound.trans ((branch_first_lt_svo (k+1)).trans svo_lt_Ω₁))
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,(k:O)]
    have polyA : branchArg k+i=poly l₀ i := branch_arg_poly k i
    have low : (branch k i) ≤ theta stdΩ 2 0 (branchArg k+i) := by
      rw [(branch_V k i),branch_arg_poly k]
      exact V_le_theta_poly (branch_coeff_lt k) IΩ
    have Ac : branchArg k+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega (branch_coeff_lt k) IΩ
    have Bc := Bound.trans ((branch_first_lt_svo (k+1)).trans svo_lt_Ω₁)
    have b1 := (admissible_epsilon (branch_eps k i)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon (branch_eps k i)
    have coeffB : ∀ c∈l₀,c < (branch k i) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact bω
      · exact (natCast_lt_omega0 k).trans bω
    have closedPow : ∀ r < (branch k i), (ω:O)^r < (branch k i) := fun r hr=>
      ((wn.strictMono hr).trans_eq (branch_eps k i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (branchArg k+i) (branch k i) u → PolyLt (branch k i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps (branch_eps k i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let m := max l'.length l₀.length
      let p := List.replicate (m-l'.length) 0++l'
      let q := List.replicate (m-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (branch k i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact (branch_coeff_lt k) c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (branch k i)=V (ω ^ ·) q i := by rw [(branch_V k i)]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (branch k i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps (branch_eps k i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have Z : branch k y' < branch (k+1) 0 :=
          ((branch_normal k).strictMono J).trans Bound
        have F : poly l' y'=branchArg k+y' := by rw [←pp,Eq,poly_pad,branch_arg_poly k]
        rw [F,IH y' J Z]
        exact (branch_normal k).strictMono J
    have H : ∀ z, C stdΩ 2 0 (branchArg k+i) (branch k i) z → z<Ω → z < (branch k i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low




theorem finite_branch_arg_data {k : ℕ} {i : O} (C : branch k i < branch (k+1) 0) :
    thetaLim stdΩ 0 (branchArg k+i)=branch k i ∧
      argD stdΩ (branch k i)=branchArg k ∧ argE stdΩ (branch k i)=i := by
  have IΩ := (finite_branch_index_lt C).trans
    (C.trans ((branch_first_lt_svo (k+1)).trans svo_lt_Ω₁))
  have X : branchArg k+i < thetaSup stdΩ 2 1 := by
    rw [branch_arg_poly k]
    have V := (poly_lt_opow_omega (branch_coeff_lt k) IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (branchArg k+i)=branch k i := by
    rw [thetaLim_eq stdLadder (by decide) X,finite_branch_exact_theta k i C]
  have Div : Ω∣branchArg k := by exact dvd_mul_right _ _
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem finite_branch_repaired_mu {k : ℕ} {i : O} (C : branch k i<branch (k+1) 0) :
    muBase 1 (branch k i)=(ω:O)^((branch k i)*ω+(k:O)) := by
  have W := C.trans ((branch_first_lt_svo (k+1)).trans svo_lt_oneInf)
  exact repaired_mu_at_any_finite_coefficient (branch_eps k i) W (finite_branch_arg_data C).2.1

#print axioms repaired_mu_at_any_finite_coefficient
#print axioms finite_branch_exact_theta
#print axioms finite_branch_repaired_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartArithmetic
