import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartCore
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCopy

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartFan
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeLimitStrictGrid
open DotWilkenBridgeUniformRestartCore
open RnSerialCalibration (rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

/-- One moving carry and pentagon, followed by any finite number of genuine
additional row-two points with the same source. -/
def GridFan (R : Rows) (x y z s : O) : ℕ → O → Prop
  | 0,d => BeyondCyclePat R x y z s d
  | n+1,d => ∃ e,GridFan R x y z s n e ∧ e<d ∧ R 2 x d

theorem GridFan.last_edge {R : Rows} {x y z s d : O} {n : ℕ}
    (F : GridFan R x y z s n d) : R 2 x d := by
  cases n with
  | zero => exact F.2.2.2.2.2.2.1
  | succ n => exact F.choose_spec.2.2

theorem GridFan.core {R : Rows} {x y z s d : O} {n : ℕ}
    (F : GridFan R x y z s n d) : ∃ e≤d,BeyondCyclePat R x y z s e := by
  induction n generalizing d with
  | zero => exact ⟨d,le_rfl,F⟩
  | succ n IH =>
    obtain ⟨e,E,L,_⟩ := F
    obtain ⟨f,G,H⟩ := IH E
    exact ⟨f,G.trans L.le,H⟩

theorem GridFan.support {R : Rows} {x y z s d : O} {n : ℕ}
    (F : GridFan R x y z s n d) :
    ∃ Y : Finset O, x∈Y ∧ y∈Y ∧ z∈Y ∧ s∈Y ∧ d∈Y ∧
      (∀ p∈Y,x≤p ∧ p≤d) ∧
      ∀ f : O→O,
        (∀ p∈Y,∀ q∈Y,p<q→f p<f q) →
        (∀ p∈Y,∀ q∈Y,p<q→R 1 p q→R 1 (f p) (f q)) →
        (∀ p∈Y,∀ q∈Y,p<q→R 2 p q→R 2 (f p) (f q)) →
        GridFan R (f x) (f y) (f z) (f s) n (f d) := by
  classical
  induction n generalizing d with
  | zero =>
    obtain ⟨xy,yz,zs,sd,Y,Z,D,S⟩ := F
    let P : Finset O := {x,y,z,s,d}
    have X : x∈P := by simp [P]
    have Y' : y∈P := by simp [P]
    have Z' : z∈P := by simp [P]
    have S' : s∈P := by simp [P]
    have D' : d∈P := by simp [P]
    refine ⟨P,X,Y',Z',S',D',?_,?_⟩
    · intro p P0
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at P0
      rcases P0 with rfl|rfl|rfl|rfl|rfl
      · exact ⟨le_rfl,xy.le.trans (yz.le.trans (zs.le.trans sd.le))⟩
      · exact ⟨xy.le,yz.le.trans (zs.le.trans sd.le)⟩
      · exact ⟨xy.le.trans yz.le,zs.le.trans sd.le⟩
      · exact ⟨xy.le.trans (yz.le.trans zs.le),sd.le⟩
      · exact ⟨xy.le.trans (yz.le.trans (zs.le.trans sd.le)),le_rfl⟩
    · intro f M M1 M2
      exact ⟨M _ X _ Y' xy,M _ Y' _ Z' yz,M _ Z' _ S' zs,M _ S' _ D' sd,
        M2 _ X _ Y' xy Y,M2 _ X _ Z' (xy.trans yz) Z,
        M2 _ X _ D' (xy.trans (yz.trans (zs.trans sd))) D,M1 _ Y' _ S' (yz.trans zs) S⟩
  | succ n IH =>
    obtain ⟨e,E,L,Rd⟩ := F
    obtain ⟨Y,X,Y0,Z,S,E0,B,M⟩ := IH E
    have XD := (B x X).1.trans_lt ((B x X).2.trans_lt L)
    have incl {p : O} (P : p∈Y) : p∈insert d Y := Finset.mem_insert_of_mem P
    have D : d∈insert d Y := Finset.mem_insert_self _ _
    refine ⟨insert d Y,incl X,incl Y0,incl Z,incl S,D,?_,?_⟩
    · intro p P
      rcases Finset.mem_insert.1 P with rfl|P
      · exact ⟨XD.le,le_rfl⟩
      · exact ⟨(B p P).1,(B p P).2.trans L.le⟩
    · intro f I I1 I2
      exact ⟨f e,M f (fun p P q Q=>I p (incl P) q (incl Q))
        (fun p P q Q=>I1 p (incl P) q (incl Q))
        (fun p P q Q=>I2 p (incl P) q (incl Q)),I _ (incl E0) _ D L,I2 _ (incl X) _ D XD Rd⟩

theorem fan_top_grid_lower {R : Rows} (hR : presents (·≤2) false R)
    {a y z s d ξ : O} {n : ℕ} (AA : a<A) (E : IsEps a)
    (I : ξ≤muVal R a) (F : GridFan R (nuVal R a ξ) y z s n d) :
    nuVal R a ξ+kappaVal R a*(phaseExp a n+1)≤d := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let Ch (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR a1 AA ai I).1
  let v := nuVal R a ξ
  let k := kappaVal R a
  have kp := (native_kappa_gt_one hR AA E).pos
  have V := (nuVal_mem_nuSet hR a1 AA ai I).2.1
  induction n generalizing d with
  | zero =>
    have D := Ch _ (GridFan.last_edge F)
    have Y := (Ch _ F.2.2.2.2.1).2
    have Z := (Ch _ F.2.2.2.2.2.1).2
    simpa only [phaseExp,Nat.cast_zero,add_zero,add_assoc,one_add_one_eq_two] using
      pentagon_top_ge_local_grid hR F AA E I D.1 Y Z D.2
  | succ n IH =>
    obtain ⟨e,F,L,Rd⟩ := F
    have ED := Ch _ F.last_edge
    have DD := Ch _ Rd
    obtain ⟨j,J⟩ := on_grid kp V ED.2 (in_bar_lower ED.1)
    obtain ⟨l,U⟩ := on_grid kp V DD.2 (in_bar_lower DD.1)
    have jL : phaseExp a n+1≤j := (mul_le_mul_iff_right₀ kp).1
      ((add_le_add_iff_left _).1 ((IH F).trans_eq J))
    have JL : j<l := (mul_lt_mul_iff_right₀ kp).1
      ((add_lt_add_iff_left _).1 (J.symm.trans_lt (L.trans_eq U)))
    rw [U,phaseExp_succ]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right
      ((add_le_add_left jL 1).trans (add_one_le_of_lt JL)) _)

theorem phase_small_exponents_bound_width {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} {n : ℕ} (AA : a<A) (E : IsEps a)
    (M : muVal R a≤phaseIndex a n) (I : ξ<muVal R a) :
    nuWidth R a ξ≤kappaVal R a*(phaseExp a n+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let k := kappaVal R a
  have phaseBound : (1:O)≤phaseExp a n+1 := one_le_iff_pos.2 (lt_add_one _).bot_lt
  rcases eq_zero_or_pos ξ with Z|P
  · subst ξ
    have W := nuWidth_endpoint hR AA E I
    have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
    rw [lh2_nuVal_zero hR a1 AA ai,←nuVal_zero hR a1 AA ai] at V
    rw [nuVal_zero hR a1 AA ai] at W V
    have Q := add_left_cancel (W.trans V)
    rw [Q]
    change k≤k*(phaseExp a n+1)
    calc
      k=k*1 := (mul_one k).symm
      _≤k*(phaseExp a n+1) := mul_le_mul_right phaseBound _
  · obtain ⟨η,j,J⟩ := exact_last_power P
    have B : (ω:O)^η≤ξ := by
      rw [J]
      conv_lhs => rw [←mul_one ((ω:O)^η)]
      exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one j).bot_lt) _
    have N := B.trans_lt I
    have Eη : η<phaseExp a n := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_le M)
    have Cη : η≤a*ω+(n:O) := Order.lt_add_one_iff.1 Eη
    have W : nuWidth R a ξ=k*powerWidthIdx R a η := by
      have U : ξ=(ω:O)^η*j+(ω:O)^η := J.trans (mul_add_one _ _)
      rw [U,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (U ▸ I),
        ←powerWidthIdx_mul hR AA E N]
    have Cap : powerWidthIdx R a η ≤ phaseExp a n+1 := by
      rcases le_or_gt (a*ω) η with L|L
      · obtain ⟨t,T⟩ := exists_add_of_le L
        have tN : t≤(n:O) := (add_le_add_iff_left (a*ω)).1 (T.symm.trans_le Cη)
        obtain ⟨m,hm⟩ := Ordinal.lt_omega0.1 (tN.trans_lt (natCast_lt_omega0 n))
        have HM : η=a*ω+(m:O) := T.trans (congrArg (a*ω+·) hm)
        have X := finite_phase_power_cap hR AA E m (HM ▸ N)
        have Q : powerCap R a η=a*(η+2) := by rw [HM]; exact X
        have G : powerWidthIdx R a η=η+2 := mul_left_cancel₀ a1.pos.ne' Q
        rw [G,phaseExp,add_assoc,one_add_one_eq_two]
        exact add_le_add_left Cη 2
      · have X := powerCap_first_cycles hR AA E L N
        have Q : powerWidthIdx R a η=η+1 := mul_left_cancel₀ a1.pos.ne' X
        rw [Q]
        have N0 : a*ω≤phaseExp a n := le_self_add.trans (lt_add_one (a*ω+(n:O))).le
        exact (add_one_le_of_lt L).trans (N0.trans (lt_add_one _).le)
    exact W.trans_le (mul_le_mul_right Cap _)

theorem phase_fan_not_nonterminal_at_small_cap {R : Rows} (hR : presents (·≤2) false R)
    {a y z s d ξ : O} {n : ℕ} (AA : a<A) (E : IsEps a)
    (M : muVal R a≤phaseIndex a n) (I : ξ<muVal R a)
    (F : GridFan R (nuVal R a ξ) y z s n d) : False := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let k := kappaVal R a
  let v := nuVal R a ξ
  have kp := (native_kappa_gt_one hR AA E).pos
  have GD := fan_top_grid_lower hR AA E I.le F
  have L := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai I.le).1 F.last_edge).1.2
  have W := nuWidth_endpoint hR AA E I
  have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
  have C := add_le_add_left (GD.trans L) k
  change v+k*(phaseExp a n+1)+k≤lh2 R v+k at C
  rw [add_assoc,←mul_add_one,←V,←W] at C
  have Z := (add_le_add_iff_left _).1 C
  have S := phase_small_exponents_bound_width hR AA E M I
  exact ((isNormal_mul_right kp).strictMono (lt_add_one (phaseExp a n+1))).not_ge (Z.trans S)

theorem fan_forces_phase {R : Rows} (hR : presents (·≤2) false R)
    {a y z s d ξ : O} {n : ℕ} (AA : a<A) (E : IsEps a)
    (I : ξ≤muVal R a) (F : GridFan R (nuVal R a ξ) y z s n d) :
    phaseIndex a n≤muVal R a := by
  by_contra! M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let k := kappaVal R a
  let v := nuVal R a ξ
  have kp := (native_kappa_gt_one hR AA E).pos
  have GD := fan_top_grid_lower hR AA E I F
  have L := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai I).1 F.last_edge).1.2
  rcases I.lt_or_eq with I|I
  · have W := nuWidth_endpoint hR AA E I
    have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
    have C := add_le_add_left (GD.trans L) k
    change v+k*(phaseExp a n+1)+k≤lh2 R v+k at C
    rw [add_assoc,←mul_add_one,←V,←W] at C
    have Z := (add_le_add_iff_left _).1 C
    have S := phase_small_exponents_bound_width hR AA E M.le I
    exact ((isNormal_mul_right kp).strictMono (lt_add_one (phaseExp a n+1))).not_ge (Z.trans S)
  · obtain ⟨η,_,MU⟩ := muVal_exists_opow hR AA E
    have ηB : η<phaseExp a n := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (MU.symm.trans_lt M)
    have ηN : η≤a*ω+(n:O) := Order.lt_add_one_iff.1 ηB
    -- The last grid point exceeds the maximal terminal span at any smaller exponent.
    have G : R 2 v d := F.last_edge
    obtain ⟨j,J⟩ := on_grid kp (nuVal_mem_nuSet hR a1 AA ai I.le).2.1
      ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai I.le).1 G).2
      ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai I.le).1 G).1.1
    have Need : phaseExp a n+1≤j := (mul_le_mul_iff_right₀ kp).1
      ((add_le_add_iff_left _).1 (GD.trans_eq J))
    have C : a*j≤terminalCap R a η := by
      have U : liftChart R a v (a*j)=d := by
        rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,J]
      have V := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai I.le).1.2).1
        (U.trans_le (L.trans (nuVal_le_lh2_le_lhVal hR a1 AA ai I.le).2.1))
      rw [terminalCap,←MU,←I]
      exact V
    have Early : a*ω<η := by
      obtain ⟨e,_,P⟩ := F.core
      have H := grid_pentagon_forces_strict_cycle hR AA E I.le
        ⟨_,_,_,P,rows2_rows1 hR P.2.2.2.2.2.2.1⟩
      exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
        ((idx_power E).trans_lt (H.trans_eq MU))
    obtain ⟨t,T⟩ := exists_add_of_le Early.le
    have tN : t≤(n:O) := (add_le_add_iff_left (a*ω)).1 (T.symm.trans_le ηN)
    obtain ⟨m,hm⟩ := Ordinal.lt_omega0.1 (tN.trans_lt (natCast_lt_omega0 n))
    cases m with
    | zero =>
      exact Early.ne (T.trans (congrArg (a*ω+·) (hm.trans Nat.cast_zero)) |>.trans (add_zero _)).symm
    | succ m =>
      have HM : η=phaseExp a m := T.trans (by rw [hm,Nat.cast_succ,←add_assoc,phaseExp])
      have Prev : phaseIndex a m=muVal R a := congrArg ((ω:O)^·) HM.symm |>.trans MU.symm
      obtain ⟨r,RA,W⟩ := phase_terminal_relative_cap hR AA E Prev.symm
      rw [HM,W] at C
      have H := C.trans_lt ((add_lt_add_iff_left (phaseSpan a m)).2 RA)
      have B : phaseExp a m+2≤phaseExp a n+1 := by
        rw [←one_add_one_eq_two,←add_assoc]
        exact add_le_add_left (add_one_le_of_lt (HM.symm.trans_lt ηB)) 1
      rw [phaseSpan,←mul_add_one,add_assoc,one_add_one_eq_two] at H
      exact H.not_ge (mul_le_mul_right (B.trans Need) a)

theorem actual_phase_fan {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AA : a<A) (E : IsEps a) (Q : phaseIndex a n≤muVal R a) :
    let v := nuVal R a (phaseIndex a n)
    let d := v+kappaVal R a*(phaseExp a n+1)
    ∃ y z s, GridFan R v y z s n d := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR AA E).pos
  let q := phaseIndex a n
  let v := nuVal R a q
  let k := kappaVal R a
  let d := v+k*(phaseExp a n+1)
  have D := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 (phase_crest_is_rowtwo hR AA E Q).1
  let y := v+k*(a*ω)
  let z := v+k*(a*ω+1)
  let s := z+1
  let w (m : ℕ) := v+k*(phaseExp a m+1)
  have vy : v<y := lt_add_of_pos_right _ (mul_pos kp (mul_pos ap omega0_pos))
  have yz : y<z := (add_lt_add_iff_left v).2 ((isNormal_mul_right kp).strictMono (lt_add_one _))
  have zs : z<s := lt_add_one z
  have sw : s<w 0 := by
    have EQ : z+k=w 0 := by
      simp only [z,w,phaseExp,Nat.cast_zero,zero_add,add_assoc,←mul_add_one]
    exact ((add_lt_add_iff_left z).2 (native_kappa_gt_one hR AA E)).trans_eq EQ
  have M : Monotone w := by
    intro m l L
    apply (add_le_add_iff_left v).2
    exact mul_le_mul_right (by unfold phaseExp; gcongr) _
  have Grid (j : O) (J : v+k*j≤d) : R 2 v (v+k*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2 ⟨bar_bounds D.1 le_self_add J,
      dvd_add (nuVal_mem_nuSet hR a1 AA ai Q).2.1 (dvd_mul_right _ _)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds D.1 (vy.trans (yz.trans zs)).le (sw.le.trans (M (Nat.zero_le n)))
    have T := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SB).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    exact T W.1
  have Build : ∀ m : ℕ,m≤n→GridFan R v y z s m (w m) := by
    intro m
    induction m with
    | zero =>
      intro L
      have W := M L
      exact ⟨vy,yz,zs,sw,Grid _ (yz.le.trans (zs.le.trans (sw.le.trans W))),
        Grid _ (zs.le.trans (sw.le.trans W)),Grid _ W,RS⟩
    | succ m IH =>
      intro L
      refine ⟨w m,IH ((Nat.le_succ m).trans L),?_,Grid _ (M L)⟩
      apply (add_lt_add_iff_left v).2 ((isNormal_mul_right kp).strictMono ?_)
      rw [phaseExp_succ]
      exact lt_add_one _
  exact ⟨y,z,s,Build n le_rfl⟩

#print axioms actual_phase_fan
#print axioms GridFan.support
#print axioms fan_top_grid_lower
#print axioms fan_forces_phase
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartFan
