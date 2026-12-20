import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.WilkenLocationDiagonal

/-!
# The argument and final degree along a polynomial block

This generalizes the shifted-collapse argument of
`DotWilkenBridgeFiniteBranchWallsArithmetic`. The first coordinate need
not be ω and the coefficient list need not have length two.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
noncomputable section
set_option maxHeartbeats 4400000

/-- Data for a single polynomial block, independent of the residue. -/
structure Block where
  coeffs : List O
  arg : O
  f : O → O
  bound : ∀ c∈coeffs,c<Ω
  nonzero : ∃ c∈coeffs,c≠0
  dvd : Ω∣arg
  eq_poly : ∀ i,arg+i=poly coeffs i
  eq_V : ∀ i,f i=V (ω^·) coeffs i
  normal : IsNormal f
  eps : ∀ i,IsEps (f i)

namespace Block
variable {m : Block}

def collapse (m : Block) (i : O) : O := theta stdΩ 2 0 (m.arg+i)

theorem collapse_range_and_residue {i : O} (I : i<Ω) :
    m.collapse i ∈ Set.range m.f ∧ i<m.collapse i := by
  obtain ⟨⟨j,J⟩,L⟩ := theta_poly_in_range_above_residue m.bound I m.nonzero
  exact ⟨⟨j,(m.eq_V j).trans (J.trans (by rw [collapse,m.eq_poly]))⟩,
    by simpa only [collapse,m.eq_poly] using L⟩

theorem collapse_bounds {i : O} (I : i<Ω) :
    m.f i≤m.collapse i ∧ m.collapse i≤m.f (i+1) := by
  have OJ := stdLadder.add_one_lt I
  have Next : m.f (i+1)<Ω := by
    rw [m.eq_V]
    exact (V_le_theta_poly m.bound OJ).trans_lt
      (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl m.bound OJ))
  unfold collapse
  rw [m.eq_poly,m.eq_V i,m.eq_V (i+1)]
  exact ⟨V_le_theta_poly m.bound I,
    theta_poly_le_V_succ m.bound I (m.eq_V (i+1) ▸ Next)⟩

theorem collapse_eq_either {i : O} (I : i<Ω) :
    m.collapse i=m.f i ∨ m.collapse i=m.f (i+1) := by
  obtain ⟨⟨k,K⟩,_⟩ := collapse_range_and_residue (m:=m) I
  obtain ⟨L,U⟩ := collapse_bounds (m:=m) I
  have IK := (m.normal).strictMono.le_iff_le.1 (L.trans_eq K.symm)
  have KI := (m.normal).strictMono.le_iff_le.1 (K.le.trans U)
  rcases IK.lt_or_eq with LT|EQ
  · exact Or.inr (K.symm.trans (congrArg (m.f) (KI.antisymm (add_one_le_of_lt LT))))
  · exact Or.inl (K.symm.trans (congrArg (m.f) EQ.symm))

theorem theta_candidate {i : O} (Bound : m.f i<Ω)
    (coeffB : ∀ c∈m.coeffs,c<m.f i) (IB : i<m.f i) (Prior : ∀ j < i,theta stdΩ 2 0 (m.arg+j)<m.f i) :
    theta stdΩ 2 0 (m.arg+i)=m.f i := by
    have IΩ := IB.trans (Bound)
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O) < (ω:O)^(0:O) := by simp
    let l₀ : List O := m.coeffs
    have polyA : m.arg+i=poly l₀ i := m.eq_poly i
    have low : (m.f i) ≤ theta stdΩ 2 0 (m.arg+i) := by
      rw [(m.eq_V i),m.eq_poly]
      exact V_le_theta_poly (m.bound) IΩ
    have Ac : m.arg+i<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega (m.bound) IΩ
    have Bc := Bound
    have b1 := (admissible_epsilon ((m.eps) i)).1
    have bp := b1.pos
    have closedPow : ∀ r < (m.f i), (ω:O)^r < (m.f i) := fun r hr=>
      ((wn.strictMono hr).trans_eq ((m.eps) i))
    have hull : ∀ {u : O}, C stdΩ 2 0 (m.arg+i) (m.f i) u → PolyLt (m.f i) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps ((m.eps) i)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let f := max l'.length l₀.length
      let p := List.replicate (f-l'.length) 0++l'
      let q := List.replicate (f-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c < (m.f i) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact (m.bound) c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q i=poly l₀ i := by
        exact poly_pad _ _ _
      have cmp : poly p y' < poly q i := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) IΩ).1 cmp with Lex|⟨Eq,J⟩
      · have T : (m.f i)=V (ω ^ ·) q i := by rw [(m.eq_V i)]; exact congrFun (V_pad wn wp (f-l₀.length) l₀).symm i
        have Vt : V (ω ^ ·) p (y'+1) < (m.f i) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps ((m.eps) i)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · have F : poly l' y'=m.arg+y' := by rw [←pp,Eq,poly_pad,m.eq_poly]
        rw [F]
        exact Prior y' J
    have H : ∀ z, C stdΩ 2 0 (m.arg+i) (m.f i) z → z<Ω → z < (m.f i) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB IB⟩).antisymm
      low

theorem shifted_collapse_requires_previous {i : O} (Bound : m.f i<Ω)
    (coeffB : ∀ c∈m.coeffs,c<m.f i) (P : i<m.f i) (Shift : m.collapse i≠m.f i) :
    ∃ k : O, i=k+1 ∧ m.collapse k=m.f i := by
  have I := P.trans Bound
  have C (Prior : ∀ j < i,m.collapse j<m.f i) : False := Shift (theta_candidate Bound coeffB P Prior)
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨k,rfl⟩|L
  · exact (C (fun j J=>(not_lt_zero (Z ▸ J)).elim)).elim
  · have K : k<Ω := (Order.lt_succ k).trans I
    have T := collapse_eq_either (m:=m) K
    refine ⟨k,Order.succ_eq_add_one k, T.resolve_left ?_⟩
    intro Eq
    apply C
    intro j J
    have JK := Order.lt_succ_iff.1 J
    rcases JK.lt_or_eq with LT|Q
    · apply (collapse_bounds (m:=m) (J.trans I)).2.trans_lt
      rw [Order.succ_eq_add_one]
      exact (m.normal).strictMono ((add_one_le_of_lt LT).trans_lt (lt_add_one k))
    · rw [Q]
      exact Eq.trans_lt ((m.normal).strictMono (Order.lt_succ k))
  · exact (C fun j J=>(collapse_bounds (m:=m) (J.trans I)).2.trans_lt
      ((m.normal).strictMono (L.add_one_lt J))).elim

theorem arg_data {i a : O} (I : i<Ω)
    (T : m.collapse i=a) :
    thetaLim stdΩ 0 (m.arg+i)=a ∧ argD stdΩ a=m.arg ∧ argE stdΩ a=i := by
  have IΩ := I
  have X : m.arg+i < thetaSup stdΩ 2 1 := by
    rw [m.eq_poly]
    have V := (poly_lt_opow_omega (m.bound) IΩ).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact V.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd := X.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have A : thetaLim stdΩ 0 (m.arg+i)=a := by
    rw [thetaLim_eq stdLadder (by decide) X]
    exact T
  have Div : Ω∣m.arg := m.dvd
  refine ⟨A,?_,?_⟩
  · rw [←A]; exact theta0_argD stdLadder Dd Div IΩ
  · rw [←A,argE,arg0_thetaLim stdLadder Dd]; exact (lvl_split0 stdLadder Div IΩ).2

theorem argument {i : O} (B : m.f i<Ω)
    (C : ∀ c∈m.coeffs,c<m.f i) (I : i<m.f i) : argD stdΩ (m.f i)=m.arg := by
  by_cases H : m.collapse i=m.f i
  · exact (arg_data (I.trans B) H).2.1
  · obtain ⟨k,rfl,S⟩ := shifted_collapse_requires_previous B C I H
    exact (arg_data ((lt_add_one k).trans (I.trans B)) S).2.1

theorem zeta_and_arg_above {i : O} (Bound : m.f i<Ω)
    (C : ∀ c∈m.coeffs,c≤m.f 0) (D : ∀ c∈m.coeffs,c<m.f i) (P : i<m.f i) : argD stdΩ (m.f i)=m.arg ∧ zetaDeg stdΩ (m.f i)=logend i := by
  have I := P.trans Bound
  by_cases Eq : m.collapse i=m.f i
  · obtain ⟨_,A,B⟩ := arg_data I Eq
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    by_cases Z : i=0
    · subst i
      simp [logend]
    have N : ¬IsSupPt stdΩ (m.arg) i := by
      intro S
      have V (j : O) (J : j < i) : m.collapse j ≤ i :=
        (arg_data (J.trans I) (rfl : m.collapse j=m.collapse j)).1.symm.trans_le (S j J)
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with H|⟨j,rfl⟩|L
      · exact Z H
      · obtain ⟨k,K⟩ := (collapse_range_and_residue (m:=m) ((Order.lt_succ j).trans I)).1
        have E : IsEps (m.collapse j) := K ▸ (m.eps) k
        have C := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt
          (collapse_range_and_residue (m:=m) ((Order.lt_succ j).trans I)).2
        exact C.not_ge (by simpa only [Order.succ_eq_add_one] using V j (Order.lt_succ j))
      · apply P.not_ge
        rw [(m.normal).apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun j=>(collapse_bounds (m:=m) (j.2.trans I)).1.trans (V j.1 j.2)
    exact if_neg N
  · obtain ⟨j,rfl,J⟩ := shifted_collapse_requires_previous Bound D P Eq
    have jI := (lt_add_one j).trans I
    obtain ⟨_,A,B⟩ := arg_data jI J
    refine ⟨A,?_⟩
    unfold zetaDeg
    rw [A,B]
    have Zero : logend (j+1)=0 := finite_logend_add_one j
    rw [Zero]
    by_cases F : m.f j=j
    · apply if_pos
      intro k K
      exact (arg_data (K.trans jI) (rfl : m.collapse k=m.collapse k)).1.trans_le
        (((collapse_bounds (m:=m) (K.trans jI)).2.trans ((m.normal).monotone (add_one_le_of_lt K))).trans_eq F)
    · rcases eq_zero_or_pos j with rfl|jP
      · simp [logend]
      have p := (m.normal).strictMono.le_apply.lt_of_ne (Ne.symm F)
      obtain ⟨k,E,_⟩ := shifted_collapse_requires_previous (((m.normal).strictMono (lt_add_one j)).trans Bound)
        (fun c h=>(C c h).trans_lt (m.normal.strictMono jP)) p
        (J.trans_ne ((m.normal).strictMono (lt_add_one j)).ne')
      rw [E,finite_logend_add_one k]
      simp

theorem zeta_and_arg {i : O} (Bound : m.f i<Ω)
    (C : ∀ c∈m.coeffs,c<m.f 0) (P : i<m.f i) : argD stdΩ (m.f i)=m.arg ∧ zetaDeg stdΩ (m.f i)=logend i :=
  zeta_and_arg_above Bound (fun c h=>(C c h).le)
    (fun c h=>(C c h).trans_le (m.normal.monotone zero_le)) P

end Block

#print axioms Block.collapse_range_and_residue
#print axioms Block.collapse_bounds
#print axioms Block.collapse_eq_either
#print axioms Block.theta_candidate
#print axioms Block.shifted_collapse_requires_previous
#print axioms Block.arg_data
#print axioms Block.argument
#print axioms Block.zeta_and_arg_above
#print axioms Block.zeta_and_arg
end
end LogicUnity.CrossRepo.WilkenLocation
