import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.DotWilkenBridgeTerminalCellReach
import LogicUnity.CrossRepo.DotWilkenHeightBelowBaseCaps

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactE4
open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnKappaIndex RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold DotWilkenBridgePowerStarts DotWilkenBridgeVeblenLower
open DotWilkenBridgeOmegaTerminal DotWilkenBridgeTerminalCellReach DotWilkenBridgeVeblenAnchors
open DotWilkenBridgeVeblenCofinality DotWilkenBridgeBlockFold DotWilkenBridgePowerTerminal
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt lt_veblen_zero_of_lt_gamma0 isSuccLimit_gamma0_local)
open RnSharpGammaZero

noncomputable abbrev e : O := veblen 1 0
noncomputable abbrev a : O := veblen e 0
noncomputable def start : O := a*e
noncomputable def grid : O := start+a*e
noncomputable def mid : O := grid+e*ω
noncomputable def roof : O := grid+e*(ω+1)

theorem native_e4_bridge_aux {R : Rows} (hR : presents (·≤2) false R) :
    muVal R a=e ∧ start<grid ∧ grid<mid ∧ mid<roof ∧
      R 2 start grid ∧ R 1 grid mid ∧ R 2 mid roof := by
  have eg : e<Γ₀ := veblen_lt_gamma0_of_lt
    (HeightThetaGammaZero.omega0_lt_gamma0_local.trans' one_lt_omega0)
    isSuccLimit_gamma0_local.bot_lt
  have ag : a<Γ₀ := veblen_lt_gamma0_of_lt eg isSuccLimit_gamma0_local.bot_lt
  have aA := ag.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have ea : e<a := lt_veblen_zero_of_lt_gamma0 eg
  have ep : (ω:O)^e=e := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt zero_lt_one 0)
  have epos : 0<e := ep ▸ opow_pos e omega0_pos
  have ap : (ω:O)^a=a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt epos 0)
  obtain ⟨a1,ai⟩ := admissible_epsilon ap
  have kp : 0<kappaVal R a := zero_lt_one.trans (native_kappa_gt_one hR aA ap)
  have kap := (native_epsilon_fixed_through_gamma0 hR ag.le ap).1
  have ekap := (native_epsilon_fixed_through_gamma0 hR eg.le ep).1
  have ge : e≤muVal R a := by
    rw [←ep]
    exact native_mu_ge_veblen_below_A hR e epos 0 aA
  have small := (no_self_exceeding_below_gamma0 hR a ag ap).lt_of_ne
    (epsilon_mu_ne_base hR aA ap)
  have eu : (ω:O)^e≤muVal R a := ep.symm ▸ ge
  have V : nuVal R a e=start := by
    have H := nuVal_power_exact_of_small hR aA ap small epos eu
    rw [ep,kap] at H
    exact H
  have B (r : O) : address R a e e r=grid+r := by
    unfold address grid
    rw [V,kap]
  have D : e*(ω+1)<kappaVal R a := by
    rw [←lhVal_eps0]
    exact lhVal_lt_kappaVal_of_lt hR ea aA
  have leω : e*ω<e*(ω+1) := (Ordinal.isNormal_mul_right epos).strictMono (lt_add_one ω)
  have sg : start<grid := lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans a1) epos)
  have gm : grid<mid := lt_add_of_pos_right _ (mul_pos epos omega0_pos)
  have mr : mid<roof := (add_lt_add_iff_left _).2 leω
  have tail : e=(ω:O)^e*(0+1) := by rw [zero_add,mul_one,ep]
  have edges (bar : roof∈blockJBar R a e) :
      R 2 start grid ∧ R 1 grid mid ∧ R 2 mid roof := by
    have mb := bar_bounds bar (V.symm ▸ sg.le.trans gm.le) mr.le
    have gb := bar_bounds bar (V.symm ▸ sg.le) (gm.trans mr).le
    have H := nuVal_mem_nuSet hR a1 aA ai ge
    have R2 : R 2 start grid := by
      rw [←V]
      exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ge).2
        ⟨gb, by
          have E : grid=nuVal R a e+kappaVal R a*e := by rw [V,kap,grid]
          rw [E]
          exact dvd_add H.2.1 (dvd_mul_right (kappaVal R a) e)⟩
    have idx : kIndex (e*ω)=e := by
      apply (kIndex_eq_iff_mem_compI hR (ea.trans aA)).2
      exact ⟨by rw [ekap]; exact Ordinal.le_mul_left _ omega0_pos,
        by rw [lhVal_eps0]; exact leω.le⟩
    have R1 : R 1 grid mid := by
      have mb' : address R a e e (e*ω)∈blockJBar R a e := by
        rw [B]; exact mb
      have X := (grid_row1_same_cell hR aA ap ge epos ea (leω.trans D) mb').2
      rw [idx] at X
      have al := NativeMuFirstLevel.eps_limit ap (zero_lt_one.trans a1)
      have H' := (relative_cell_classifier al (ea.trans_eq ap.symm) epos e 0 tail).2.1
      change R 1 grid (grid+e*ω)
      simpa only [B,add_zero] using X H'
    have R3 : R 2 mid roof := by
      have T := (positive_residue_rows (q:=e) hR aA ap ge (mul_pos epos omega0_pos) leω.le D.le).2.2
      have U := native_pair_at_mu_omega hR (ea.trans aA) ep (eps0_row2_calibration hR).1
      rw [ekap] at U
      change R 2 (grid+e*ω) (grid+e*(ω+1))
      simpa only [B] using T U
    exact ⟨R2,R1,R3⟩
  have le : muVal R a≤e := by
    by_contra! nt
    have nt' : (ω:O)^e<muVal R a := ep.trans_lt nt
    have W := powerCap_below_base hR aA ap ea nt'
    have I : powerWidthIdx R a e=e+1 := mul_left_cancel₀ (zero_lt_one.trans a1).ne' W
    have endp := nuWidth_endpoint hR aA ap nt'
    rw [←powerWidthIdx_mul hR aA ap nt',I,ep] at endp
    have rlt : roof<nuVal R a (e+1) := by
      calc
        roof < grid+a := (add_lt_add_iff_left _).2 (kap ▸ D)
        _ = nuVal R a (e+1) := by rw [←endp,V,kap,grid,mul_add_one a e,add_assoc]
    have BAR : roof∈blockJBar R a e := by
      rw [blockJBar,if_pos nt,V]
      exact ⟨(sg.trans (gm.trans mr)).le,rlt⟩
    obtain ⟨u,v,w⟩ := edges BAR
    have rL := rlt.trans_le (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt nt)).1.2
    let Z : Finset O := {start,grid,mid,roof}
    have bound (x : O) (hx : x∈Z) : x<lhVal a := by
      rcases (by simpa [Z] using hx : x=start ∨ x=grid ∨ x=mid ∨ x=roof) with rfl|rfl|rfl|rfl
      · exact sg.trans (gm.trans (mr.trans rL))
      · exact gm.trans (mr.trans rL)
      · exact mr.trans rL
      · exact rL
    obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bound
    have sZ : start∈Z := by simp [Z]
    have gZ : grid∈Z := by simp [Z]
    have mZ : mid∈Z := by simp [Z]
    have rZ : roof∈Z := by simp [Z]
    have Y := e4_source_le hR (F.1 _ sZ _ gZ sg) (F.1 _ gZ _ mZ gm) (F.1 _ mZ _ rZ mr)
      (F.2.2 _ sZ _ gZ u) (F.2.1 _ gZ _ mZ v) (F.2.2 _ mZ _ rZ w)
    have C : f start<a := (fb _ sZ).trans_eq kap
    exact (C.trans_le (Ordinal.le_mul_left a epos)).not_ge Y
  have M : muVal R a=e := le.antisymm ge
  have M' : muVal R a=(ω:O)^e := M.trans ep.symm
  have T := power_terminal_grid_exact_wall hR aA ap epos M' (ep.trans_lt ea) tail
  simp only [ep,B,add_zero,lhVal_eps0] at T
  have TR : R 1 grid roof := T.1
  have KR : R 1 (kappaVal R a) grid := by
    have LL := (terminal_wall_power_bounds hR aA ap epos M'.symm small).1
    have gL : grid≤lhVal a := by
      simpa only [powerTail,ep,kap,mul_add,add_zero,grid,start] using LL
    have kg : kappaVal R a≤grid := by
      rw [kap,grid]
      exact (Ordinal.le_mul_left a epos).trans le_self_add
    exact (laws hR).between (kappaVal_spec hR aA).2.1.1 kg gL
  have rL := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans KR TR)
  have bar : roof∈blockJBar R a e := by
    rw [blockJBar,M,if_neg (lt_irrefl _),V]
    exact ⟨(sg.trans (gm.trans mr)).le,rL⟩
  obtain ⟨h01,h12,h23⟩ := edges bar
  exact ⟨M,sg,gm,mr,h01,h12,h23⟩

theorem pure_mu_bridge_e4_base {R : Rows} (hR : presents (·≤2) false R) :
    muVal R a=Wilken2021.muBase 1 a := by
  have ep : (ω:O)^e=e := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt zero_lt_one 0)
  have eg : e<Γ₀ := veblen_lt_gamma0_of_lt
    (one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt
  exact (native_e4_bridge_aux hR).1.trans
    ((wilken_mu_at_veblen_zero (ep ▸ opow_pos e omega0_pos) eg).trans ep).symm

theorem exact_native_e4_value {R : Rows} (hR : presents (·≤2) false R) :
    e4Value=roof := by
  obtain ⟨_,sg,gm,mr,sg2,gm1,mr2⟩ := native_e4_bridge_aux hR
  have h1 : (·≤2) (1:ℕ) := by decide
  have h2 : (·≤2) (2:ℕ) := by decide
  have sg1 := presented_row_down hR h1 h2 (by decide) sg2
  have mr1 := presented_row_down hR h1 h2 (by decide) mr2
  have sm1 := presented_row_trans hR h1 sg1 gm1
  have gr1 := presented_row_trans hR h1 gm1 mr1
  have sr1 := presented_row_trans hR h1 sm1 mr1
  let f : Fin 4 → O := ![start,grid,mid,roof]
  have fm : StrictMono f := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    exacts [sg, sg.trans gm, sg.trans (gm.trans mr), gm, gm.trans mr, mr]
  let toFour (i : Fin (size e4Code)) : Fin 4 := Fin.cast e4Code_size i
  have B1 (i j : Fin 4) (h : i≤j) : R 1 (f i) (f j) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (laws hR).refl _
      | exact sg1
      | exact gm1
      | exact mr1
      | exact sm1
      | exact gr1
      | exact sr1
      | exact (by decide : ¬ (_ : Fin 4) ≤ _) h |>.elim
  have B2 (i j : Fin 4) (h : i.val=j.val ∨ (i.val=0 ∧ j.val=1) ∨ (i.val=2 ∧ j.val=3)) :
      R 2 (f i) (f j) := by
    rcases h with eq|⟨i0,j1⟩|⟨i2,j3⟩
    · rw [Fin.ext eq]
      exact (hR.2 2 (by decide) h2 _ _).2 ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩
    · rw [show i=0 from Fin.ext i0,show j=1 from Fin.ext j1]
      exact sg2
    · rw [show i=2 from Fin.ext i2,show j=3 from Fin.ext j3]
      exact mr2
  apply le_antisymm _ (by simpa only [roof,grid,start,Ordinal.mul_two] using e4_exact_wilken_lower_bound)
  apply (e4Value_spec hR).2
  refine ⟨f ∘ toFour,⟨fun i j h => fm h,?_⟩,⟨⟨3,by rw [e4Code_size];decide⟩,rfl⟩,?_⟩
  · intro r hr i j hij
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · exact (hR.1 _ _).2 (fm.monotone (by simpa [rel,toFour] using hij))
    · exact B1 _ _ ((e4Code_first (toFour i).isLt (toFour j).isLt).1 hij)
    · exact B2 _ _ ((e4Code_second (toFour i).isLt (toFour j).isLt).1 hij)
  · rintro _ ⟨i,rfl⟩
    exact fm.monotone (show toFour i≤(3:Fin 4) from by
      have B := (toFour i).isLt
      change (toFour i).val≤3
      omega)

set_option pp.fullNames true in
#print axioms pure_mu_bridge_e4_base
set_option pp.fullNames true in
#print axioms exact_native_e4_value
set_option pp.fullNames true in
#print axioms native_e4_bridge_aux
end LogicUnity.CrossRepo.DotWilkenBridgeExactE4
