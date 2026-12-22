import LogicUnity.CrossRepo.DotWilkenCubeInnerWidths

/-! Terminal native caps and baseline residuals past a cube, at every inner coefficient. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerGeometry
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)
open RnTernaryVeblen (F)
open RnKappaIndex (laws)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCarlsonIncompressible
open RnCarlson2016Part1Sec2 (div_rem_unique)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open AnswerCoreFirstChainThreshold
open DotWilkenCubeInnerRaw DotWilkenCubeInnerWidths
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenQuaternaryIntervalRepair (cubePhase cubePhase_eps cubeMode cubeGrid)
open WilkenLocation (modeExp modeExp_lt)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open WilkenBridgeFiniteArityVeblenMu (lastNonzero polyAt)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 6600000

def CInnerHost (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ cubeMode a δ≤muVal R a

def cubeCrest (R : Rows) (a δ : O) : O :=
  nuVal R a (cubeMode a δ)+cubeGrid a δ

def CInnerRoom (R : Rows) (a δ r : O) : Prop :=
  r<a ∧ cubeCrest R a δ+r≤lhVal a

theorem two_add_of_omega_le {δ : O} (D : ω≤δ) : (2:O)+δ=δ := by
  rw [←show (1:O)+1=2 by norm_num,add_assoc,one_add_of_omega0_le D,one_add_of_omega0_le D]

theorem cubePhase_admitted {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (H : cubePhase δ i≤nativeChainIndex 1) (D : δ<cubePhase δ i) :
    CInnerHost R δ (cubePhase δ i) := by
  let a := cubePhase δ i
  have E := cubePhase_eps δ i
  have C : ∀ c∈([1,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
  have L := native_finite_arity_veblen_lower hR ([1,0]:List O) δ i (c:=1)
    (by simp [lastNonzero]) C D H
  have NL : ¬IsSuccLimit (1:O) := fun U=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit U)
  have P (y : O) : polyAt a [1,0] y=ackExp a+y := by
    simp [polyAt,ackExp,opow_add_one,opow_one]
  change (ω:O)^(polyAt a [1,0] (limPart δ)+(if δ<ω∧¬IsSuccLimit (1:O) then 1 else 0)+δ%ω)≤muVal R a at L
  rw [P] at L
  refine ⟨D,H,E,?_⟩
  change (ω:O)^(ackExp a+modeExp δ)≤muVal R a
  rcases lt_or_ge δ ω with W|W
  · rw [if_pos ⟨W,NL⟩,limPart_eq_zero_of_lt_omega W,Ordinal.mod_eq_of_lt W,
      add_zero,add_assoc,one_add_eq_modeExp] at L
    exact L
  · rw [if_neg (fun X=>W.not_gt X.1),add_zero,add_assoc,limPart_add_mod] at L
    rw [modeExp,if_neg W.not_gt]
    exact L

theorem cube_widthOff_mode (δ : O) : widthOff (modeExp δ)=2+δ+1 := by
  rcases lt_or_ge δ ω with L|L
  · obtain ⟨n,rfl⟩ := lt_omega0.1 L
    rw [modeExp,if_pos (natCast_lt_omega0 n),←Nat.cast_succ,widthOff,if_pos (natCast_lt_omega0 _)]
    exact_mod_cast (by omega : n+1+2=2+n+1)
  · rw [modeExp,if_neg L.not_gt,widthOff,if_neg L.not_gt,two_add_of_omega_le L]

theorem cube_inner_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (T : cubeMode a δ<muVal R a) :
    nuWidth R a (cubeMode a δ)=cubeGrid a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  change nuWidth R a ((ω:O)^(ackExp a+modeExp δ))=_
  rw [←powerWidthIdx_mul hR AA E T,K]
  change powerCap R a (ackExp a+modeExp δ)=_
  rw [cube_power_width hR AA E _ (modeExp_lt E D) T,cube_widthOff_mode,cubeGrid,←add_assoc,←add_assoc,mul_add_one]

theorem cube_limit_cell {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) (L : IsSuccLimit δ)
    (T : muVal R a=cubeMode a δ) :
    let e := ackExp a+δ
    let v := nuVal R a (cubeMode a δ)
    liftChart R a v (a*e+logend δ)≤lhVal a ∧ lhVal a<v+a*(e+1) := by
  let e := ackExp a+δ
  let v := nuVal R a (cubeMode a δ)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have W := omega0_le_of_isSuccLimit L
  have M : (ω:O)^e=muVal R a := by rw [T,cubeMode,modeExp,if_neg W.not_gt]
  have EL := isSuccLimit_add (ackExp a) L
  let f := fun u : Set.Iio e=>nuWidth R a ((ω:O)^u.val)/kappaVal R a
  have Sup := cube_width_cut_from_earlier hR AA E L M.le
    (fun c C=>cube_power_width hR AA E c (C.trans D))
  have H0 := power_limit_grid_cut_exact hR AA E EL.bot_lt M.le
  let cut := a*(⨆ u : Set.Iio e,powerWidthIdx R a u.val)
  change 0<cut ∧ a∣cut ∧ liftChart R a (nuVal R a ((ω:O)^e)) cut∈blockJBar R a ((ω:O)^e) ∧
    ∀ γ<e,nuVal R a ((ω:O)^e)+nuWidth R a ((ω:O)^γ)≤liftChart R a (nuVal R a ((ω:O)^e)) cut at H0
  have C : cut=a*e := by
    change a*(⨆ u : Set.Iio e,powerWidthIdx R a u.val)=a*e
    rw [Sup]
  rw [C,show (ω:O)^e=cubeMode a δ from M.trans T] at H0
  obtain ⟨b,B0,B1,_,_,Lo,Hi⟩ := terminal_power_component_cell_at hR AA E M H0.1
    (show liftChart R a (nuVal R a ((ω:O)^e)) (a*e)∈blockJBar R a ((ω:O)^e) by
      rw [M,T]; exact H0.2.2.1)
    (show ∀ γ<e,nuVal R a ((ω:O)^e)+nuWidth R a ((ω:O)^γ)≤liftChart R a (nuVal R a ((ω:O)^e)) (a*e) by
      rw [M,T]; exact H0.2.2.2)
  have Two : (2:O)<δ := (natCast_lt_omega0 2).trans_le W
  have Min := cube_raw_tail_min E Two D
  have RT : relRoot a (a*e)=a*e := by
    have F := relRoot_reaches a (a*e)
    exact (rel1_le F).antisymm (le_of_not_gt (fun C=>Min _ C F))
  rw [RT] at B1
  have BX : b=a*e+logend δ := B1.unique (cube_raw_tail E Two.le D)
  rw [BX,M,T] at Lo
  have Ex : b/a=e := by
    rw [BX]
    exact (div_rem_unique ((Wilken2021.logend_le_self δ).trans_lt D) (rfl : a*e+logend δ=a*e+logend δ)).1.symm
  rw [Ex,M,T,K] at Hi
  exact ⟨Lo,Hi⟩

theorem cube_inner_terminal {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (Q : muVal R a=cubeMode a δ) :
    ∃ r<a,lhVal a=cubeCrest R a δ+r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have A := one_lt_of_eps E
  have finite (L : δ<ω) : ∃ r<a,lhVal a=cubeCrest R a δ+r := by
    have H : (ω:O)^((ackExp a+δ)+1)=muVal R a := by rw [Q,cubeMode,modeExp,if_pos L,add_assoc]
    obtain ⟨r,RR,W⟩ := successor_power_terminal_residue hR AA E H
    have X := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (ackExp a+δ))).trans_eq H
    have P := powerWidthIdx_mul hR AA E X
    rw [K] at P
    change powerCap R a (ackExp a+δ)=_ at P
    rw [cube_power_width hR AA E δ D X,widthOff,if_pos L] at P
    have J : δ+2=2+δ := by obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 L; exact_mod_cast (Nat.add_comm n 2)
    rw [J,←add_assoc] at P
    exact ⟨r,RR.trans_eq K,by rw [W,←P,H,Q,cubeCrest,cubeGrid]⟩
  rcases lt_or_ge δ ω with X|X
  · exact finite X
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨d,rfl⟩|L
  · exact (omega0_pos.not_ge (Z ▸ X)).elim
  · have W : ω≤d := by
      rw [Order.succ_eq_add_one] at X
      exact le_of_not_gt (fun H=>X.not_gt (isSuccLimit_omega0.add_one_lt H))
    rw [Order.succ_eq_add_one] at D Q ⊢
    have H : (ω:O)^((ackExp a+d)+1)=muVal R a := by
      rw [Q,cubeMode,modeExp,if_neg (W.trans (lt_add_one d).le).not_gt,add_assoc]
    obtain ⟨r,RR,S⟩ := successor_power_terminal_residue hR AA E H
    have NT := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (ackExp a+d))).trans_eq H
    have P := powerWidthIdx_mul hR AA E NT
    rw [K] at P
    change powerCap R a (ackExp a+d)=_ at P
    rw [cube_power_width hR AA E _ ((lt_add_one d).trans D) NT,widthOff,if_neg W.not_gt] at P
    exact ⟨r,RR.trans_eq K,by
      rw [S,←P,H,Q,cubeCrest,cubeGrid,add_assoc (ackExp a),two_add_of_omega_le (W.trans (lt_add_one d).le)]⟩
  · let e := ackExp a+δ
    let v := nuVal R a (cubeMode a δ)
    obtain ⟨Lo,Hi⟩ := cube_limit_cell hR AH E D L Q
    have B : cubeCrest R a δ=v+a*e := by rw [cubeCrest,cubeGrid,add_assoc (ackExp a),two_add_of_omega_le X]
    have G : liftChart R a v (a*e+logend δ)=v+a*e+kappaVal R (logend δ) := by
      rw [lift_mul_add ((Wilken2021.logend_le_self δ).trans_lt D),K]
    have U : cubeCrest R a δ≤lhVal a :=
      B.trans_le (le_self_add.trans (G.symm.trans_le Lo))
    obtain ⟨r,R⟩ := exists_add_of_le U
    have S : r<a := by
      have T := R.symm.trans_lt Hi
      rw [B,mul_add_one,←add_assoc] at T
      exact (add_lt_add_iff_left _).1 T
    exact ⟨r,S,R⟩

#print axioms cubePhase_admitted
#print axioms cube_inner_width
#print axioms cube_limit_cell
#print axioms cube_inner_terminal
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerGeometry

