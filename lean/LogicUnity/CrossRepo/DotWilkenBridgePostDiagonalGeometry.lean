import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRepaired

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalGeometry
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2 NativeMuFirstLevel
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeMixedCapGeometry
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

def postExp (a : O) (n : ℕ) : O := diagonalExp a+(n:O)+1
def postPower (a : O) (n : ℕ) : O := (ω:O)^postExp a n
def postCrest (R : Rows) (a : O) (n : ℕ) : O := nuVal R a (postPower a n)+a*postExp a n

theorem post_powerCap_finite_translate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) :
    ∀ n : ℕ,(ω:O)^(diagonalExp a+(n:O))<muVal R a →
      powerCap R a (diagonalExp a+(n:O))=a*(diagonalExp a+(n:O)+1) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact diagonal_nonterminal_cap_exact hR AA E
  | succ n IH =>
    rw [Nat.cast_succ,←add_assoc]
    intro H
    have L := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (diagonalExp a+(n:O)))).trans H
    rw [powerCap_succ hR AA E H,IH L,←mul_add_one]

theorem post_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AA : a<A) (E : IsEps a) (M : postPower a n<muVal R a) :
    nuWidth R a (postPower a n)=kappaVal R a*(postExp a n+1) := by
  have C := post_powerCap_finite_translate hR AA E (n+1) (by simpa only [postPower,postExp,Nat.cast_succ,←add_assoc] using M)
  rw [Nat.cast_succ,←add_assoc] at C
  have EQ : powerWidthIdx R a (postExp a n)=postExp a n+1 :=
    mul_left_cancel₀ (one_lt_of_eps E).pos.ne' C
  change nuWidth R a ((ω:O)^postExp a n)=_
  rw [←powerWidthIdx_mul hR AA E M,EQ]

theorem post_terminal_cap_bounds {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AA : a<A) (E : IsEps a) (M : muVal R a=postPower a n) :
    a*postExp a n≤terminalCap R a (postExp a n) ∧
      terminalCap R a (postExp a n)<a*(postExp a n+1) := by
  have S : (ω:O)^(diagonalExp a+(n:O))<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (diagonalExp a+(n:O)))).trans_eq M.symm
  obtain ⟨r,RB,C⟩ := terminal_succ_cap hR AA E M.symm
  rw [post_powerCap_finite_translate hR AA E n S] at C
  change terminalCap R a (postExp a n)=a*postExp a n+r at C
  rw [C,mul_add_one a (postExp a n)]
  exact ⟨le_self_add,(add_lt_add_iff_left _).2 RB⟩

theorem pre_diagonal_width_le {R : Rows} (hR : presents (·≤2) false R)
    {a Δ ξ : O} (AA : a<A) (E : IsEps a) (HP : ω≤Δ) (HB : Δ≤a)
    (Q : mixedIndex a Δ≤muVal R a) (X : ξ<mixedIndex a Δ) :
    nuWidth R a ξ≤kappaVal R a*cutExp a Δ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let k := kappaVal R a
  let cap := cutExp a Δ
  have kp : 0<k := (DotAnswerCoreWall.native_kappa_gt_one hR AA E).pos
  let lim := cutExp a ω
  have Lam : IsSuccLimit lim := cutExp_limit a isSuccLimit_omega0
  have LC : lim ≤ cap := (add_le_add_iff_left _).2 HP
  have Delta : Δ≤a := HB
  have I := X.trans_le Q
  rcases eq_zero_or_pos ξ with rfl|P
  · have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
    have E0 := nuWidth_endpoint hR AA E I
    rw [lh2_nuVal_zero hR a1 AA ai] at V
    rw [nuVal_zero hR a1 AA ai] at E0
    have EQ := add_left_cancel (E0.trans V)
    rw [EQ]
    have O1 := Lam.add_one_lt Lam.pos
    rw [zero_add] at O1
    exact (mul_one k).symm.trans_le ((isNormal_mul_right kp).monotone (O1.le.trans LC))
  · obtain ⟨ζ,f,F⟩ := exact_last_power P
    have D : (ω:O)^ζ ≤ ξ := by
      rw [F]
      conv_lhs => rw [←mul_one ((ω:O)^ζ)]
      exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
    have N := D.trans_lt I
    have ζB : ζ<cap := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (D.trans_lt X)
    have W : nuWidth R a ξ=k*powerWidthIdx R a ζ := by
      have H : ξ=(ω:O)^ζ*f+(ω:O)^ζ := F.trans (mul_add_one _ _)
      rw [H,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I),
        ←powerWidthIdx_mul hR AA E N]
    rw [W]
    apply (isNormal_mul_right kp).monotone
    rcases lt_or_ge ζ (a*ω) with Z|Z
    · have C := powerCap_first_cycles hR AA E Z N
      have J : powerWidthIdx R a ζ=ζ+1 := mul_left_cancel₀ a1.pos.ne' C
      rw [J]
      have W : ζ<lim := Z.trans (lt_add_of_pos_right _ omega0_pos)
      exact (Lam.add_one_lt W).le.trans LC
    · obtain ⟨r,RR⟩ := exists_add_of_le Z
      have RA : r<a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt ζB)).trans_le Delta
      have H : mixedIndex a r<muVal R a := by
        change (ω:O)^cutExp a r<muVal R a
        simpa only [cutExp,←RR] using N
      rcases lt_or_ge r ω with R0|R0
      · have T := transfinite_tail_powerCap_bound hR AA E r RA H
        have C : powerWidthIdx R a ζ≤ζ+2 := by
          have T' : a*powerWidthIdx R a ζ≤a*(ζ+2) := by
            change powerCap R a ζ≤a*(ζ+2)
            simpa only [cutExp,←RR] using T
          exact (mul_le_mul_iff_right₀ a1.pos).1 T'
        have ZL : ζ<lim := RR.trans_lt ((add_lt_add_iff_left _).2 R0)
        exact C.trans (by
          rw [←one_add_one_eq_two,←add_assoc]
          exact (Lam.add_one_lt (Lam.add_one_lt ZL)).le.trans LC)
      · have H := mixed_powerCap_exact hR AA E r R0 RA H
        have J : powerWidthIdx R a ζ=ζ+1 := by
          have J : a*powerWidthIdx R a ζ=a*(ζ+1) := by
            change powerCap R a ζ=a*(ζ+1)
            simpa only [cutGrid,cutExp,←RR,mul_add_one] using H
          exact mul_left_cancel₀ a1.pos.ne' J
        rw [J]
        exact add_one_le_of_lt ζB
theorem grid_coeff_below_later_finite_diagonal_mode {R : Rows} (hR : presents (·≤2) false R)
    {a ξ p j : O} {n : ℕ} (AA : a<A) (E : IsEps a) (NP : 0<n)
    (Low : diagonalPower a≤muVal R a) (Small : muVal R a<postPower a n)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ) (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j<postExp a n := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let e := diagonalExp a
  have e0 : e<postExp a n := (le_self_add : e≤e+(n:O)).trans_lt (lt_add_one _)
  have e1 : e+1<postExp a n := by
    have NP' : 0<(n:O) := by exact_mod_cast NP
    exact ((add_le_add_iff_left e).2 (one_le_iff_pos.2 NP')).trans_lt (lt_add_one (e+(n:O)))
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have EU : e≤u := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 (Low.trans_eq HU)
  have UT : u<postExp a n := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (HU.symm.trans_lt Small)
  have Nω : ((n:O)+1)<ω := isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 n)
  have Tω : postExp a n<e+ω := by
    unfold postExp; rw [add_assoc]; exact (add_lt_add_iff_left _).2 Nω
  rcases Q.lt_or_eq with I|I
  · have W : nuWidth R a ξ≤kappaVal R a*u := by
      rcases lt_or_ge ξ (diagonalPower a) with F|F
      · exact (pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low F).trans
          (mul_le_mul_right EU _)
      · have X0 : 0<ξ := (opow_pos _ omega0_pos).trans_le F
        obtain ⟨ζ,f,G⟩ := exact_last_power X0
        have NE : (ω:O)^ζ≤ξ := by
          rw [G]
          conv_lhs => rw [←mul_one ((ω:O)^ζ)]
          exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
        have N := NE.trans_lt I
        have ZU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_eq HU)
        have W0 : nuWidth R a ξ=kappaVal R a*powerWidthIdx R a ζ := by
          have H : ξ=(ω:O)^ζ*f+(ω:O)^ζ := G.trans (mul_add_one _ _)
          rw [H,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I),←powerWidthIdx_mul hR AA E N]
        rw [W0]
        rcases lt_or_ge ζ e with Z|Z
        · have Z0 : (ω:O)^ζ<diagonalPower a := (isNormal_opow one_lt_omega0).strictMono Z
          have Z1 := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low Z0
          rw [←powerWidthIdx_mul hR AA E N] at Z1
          exact Z1.trans (mul_le_mul_right EU _)
        · obtain ⟨r,RR⟩ := exists_add_of_le Z
          have RW : r<ω := (add_lt_add_iff_left _).1 (RR.symm.trans_lt (ZU.trans (UT.trans Tω)))
          obtain ⟨k,KR⟩ := lt_omega0.1 RW
          have ζE : ζ=e+(k:O) := RR.trans (congrArg (e+·) KR)
          have C := post_powerCap_finite_translate hR AA E k (by rwa [←ζE])
          have EQ : powerWidthIdx R a ζ=ζ+1 := mul_left_cancel₀ a1.pos.ne' (ζE.symm ▸ C)
          rw [EQ]
          exact mul_le_mul_right (add_one_le_of_lt ZU) _
    unfold blockJBar at B
    rw [if_pos I,←nuWidth_endpoint hR AA E I,Grid] at B
    exact ((mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))).trans UT
  · have V : liftChart R a (nuVal R a ξ) (a*j)=p := by
      rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    have T : a*j≤terminalCap R a u := by
      change a*j≤lowerChart R a (nuVal R a ((ω:O)^u)) (lhVal a)
      rw [←HU,←I]
      exact L
    rcases EU.lt_or_eq with Elt|Eeq
    · obtain ⟨r,RR⟩ := exists_add_of_le EU
      have RW : r<ω := (add_lt_add_iff_left _).1 (RR.symm.trans_lt (UT.trans Tω))
      obtain ⟨k,KR⟩ := lt_omega0.1 RW
      have KP : k≠0 := by intro Z; exact Elt.not_ge (by simp [RR,KR,Z])
      obtain ⟨h,KH⟩ := Nat.exists_eq_succ_of_ne_zero KP
      have X : u=postExp a h := by rw [RR,KR,KH,Nat.cast_succ,postExp,add_assoc]
      have CB := (post_terminal_cap_bounds hR AA E (HU.trans (congrArg ((ω:O)^·) X))).2
      rw [←X] at CB
      exact (lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt CB))).trans_lt UT
    · have C := terminal_limit_root_wall hR AA E (cutExp_limit a
        (NativeMuFirstLevel.eps_limit E a1.pos)) (show (ω:O)^e=muVal R a from (congrArg ((ω:O)^·) Eeq).trans HU.symm)
      obtain ⟨w,W,_,Hi⟩ := C
      have Rel := (raw_diagonal_adjacent_grid E).2.1
      change w=relativeWallIndex a (a*e) at W
      change terminalCap R a e<w+a at Hi
      rw [Rel] at W
      rw [←Eeq] at T
      rw [W,←mul_add_one] at Hi
      exact (lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt Hi))).trans_lt e1

#print axioms post_powerCap_finite_translate
#print axioms post_terminal_cap_bounds
#print axioms grid_coeff_below_later_finite_diagonal_mode
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalGeometry
