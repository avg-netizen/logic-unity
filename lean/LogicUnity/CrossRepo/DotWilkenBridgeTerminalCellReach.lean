import LogicUnity.CrossRepo.DotWilkenBridgeTerminalIncoming
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.DotWilkenHeightChartRows

namespace LogicUnity.CrossRepo.DotWilkenBridgeTerminalCellReach
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le rows2_rows1)
open DotWilkenBridgeBlockFold DotWilkenBridgeNativePairFold DotWilkenBridgeNativeCellFold
open DotWilkenBridgePowerTerminal DotWilkenBridgeTerminalIncoming DotWilkenBridgeCellFold
open DotWilkenBridgeFirstBandTails
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

theorem terminal_grid_pull {R : Rows} (hR : presents (·≤2) false R)
    {α η d j : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η) (dp : 0<d)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α) (E : η=(ω:O)^d*(j+1)) :
    let b := address R α ((ω:O)^η) η 0
    nativePull R b (b+kappaVal R d) (fun _ _=>True) := by
  intro b X Y Xlt Yband
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let m : O := (ω:O)^η
  let v := nuVal R α m
  let k := kappaVal R α
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have ηa := (right_le_opow η one_lt_omega0).trans_lt small
  have wη : (ω:O)^d≤η := by
    rw [E]
    exact Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one _))
  have da := ((right_le_opow d one_lt_omega0).trans wη).trans_lt ηa
  have dA := da.trans aA
  have dk := kappaVal_strictMono hR da aA
  have Mb := power_terminal_start_mem_bar hR aA ep p M small
  let rem (y : O) := y-b
  have ry (y : O) (hy : y∈Y) : b+rem y=y := Ordinal.add_sub_cancel_of_le (Yband y hy).1
  have rd (y : O) (hy : y∈Y) : rem y<kappaVal R d :=
    (add_lt_add_iff_left b).1 ((ry y hy).trans_lt (Yband y hy).2)
  let t := Y.sup (fun y=>kIndex (rem y))
  have td : t<d := (Finset.sup_lt_iff dp).2
    fun y hy=>(lt_kappaVal_iff_kIndex_lt hR dA).1 (rd y hy)
  have Div : (ω:O)^(t+1)∣η := dvd_trans (opow_dvd_opow_of_le (Order.add_one_le_of_lt td)) ⟨_,E⟩
  have ηL : Order.IsSuccLimit η := by
    refine Ordinal.isSuccLimit_iff.2 ⟨p.ne',?_⟩
    intro z h
    obtain ⟨q,zq,qη,_⟩ := cofinal_opow_dvd p Div z h.lt
    exact h.2 zq qη
  let B (q : O) := v+k*q
  have Bη : B η=b := (add_zero _).symm
  have norm : Order.IsNormal B := (isNormal_add_right v).comp (Ordinal.isNormal_mul_right kp)
  have KB : k≤b := (Ordinal.le_mul_left _ p).trans
    (show k*η≤b from le_add_self.trans le_self_add)
  have xx : X.sup id<b := (Finset.sup_lt_iff (kp.trans_le KB)).2 Xlt
  have XX : X.sup id<B η := xx.trans_eq Bη.symm
  obtain ⟨q0,qη,qx⟩ := (norm.lt_iff_exists_lt ηL).1 XX
  obtain ⟨q,q0q,qη',Dv⟩ := cofinal_opow_dvd p Div q0 qη
  have qp := zero_le.trans_lt q0q
  obtain ⟨d',u,J⟩ := exact_last_power qp
  have td' := (exact_last_power_dvd_iff J).1 Dv
  have qx' := qx.trans (norm.strictMono q0q)
  let F (y : O) := B q+rem y
  have Flo (y : O) : B q≤F y := le_self_add
  have Fhi (y : O) (hy : y∈Y) : F y<b := by
    have sLt : rem y<k := (rd y hy).trans dk
    have a : F y<B (q+1) := by
      change v+k*q+rem y<v+k*(q+1)
      rw [mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).2 sLt
    exact (a.trans_le (norm.monotone (Order.add_one_le_of_lt qη'))).trans_eq Bη
  have fbar (y : O) (hy : y∈Y) : F y∈blockJBar R α m :=
    bar_bounds Mb (le_self_add.trans (Flo y)) (Fhi y hy).le
  have Fcomp (y : O) (hy : y∈Y) : F y∈RnCarlsonRecurrence.CompI R α :=
    (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨m,M.ge,fbar y hy⟩
  have F0 : B q=address R α m q 0 := (add_zero _).symm
  have root_f (y : O) (hy : y∈Y) : R 1 (B q) (F y) := by
    have rα := (lt_kappaVal_iff_kIndex_lt hR aA).1 ((rd y hy).trans dk)
    have j' : kIndex (rem y)≤d' := (Finset.le_sup (f:=fun z=>kIndex (rem z)) hy).trans td'
    have C : CellRow q 0 q (kIndex (rem y)) := Or.inr ⟨rfl,rfl,qp,d',u,J,j'⟩
    have rel := (relative_row1_cell_iff ep (qη'.trans ηa) (zero_lt_one.trans a1) (qη'.trans ηa) rα).2 C
    rw [F0]
    exact (grid_row1_same_cell hR aA ep M.ge qp (qη'.trans ηa) ((rd y hy).trans dk) (fbar y hy)).2
      (by simpa only [add_zero] using rel)
  have Flt (x y : O) (hx : x∈Y) (hy : y∈Y) (xy : x<y) : F x<F y := by
    have u : rem x<rem y := (add_lt_add_iff_left b).1 (by simpa only [ry x hx,ry y hy] using xy)
    exact (add_lt_add_iff_left (B q)).2 u
  have iGrid : k∣b := by simpa only [b,address,add_zero] using address_grid_dvd hR aA ep M.ge η
  have residual_nodvd (y : O) (hy : y∈Y) (by' : b<y) : ¬k∣y :=
    no_dvd_in_cell kp iGrid by'
      ((ry y hy).symm ▸ (add_lt_add_iff_left b).2 ((rd y hy).trans dk))
  have Fgrid : k∣B q := address_grid_dvd hR aA ep M.ge q
  have eqF (y : O) (e : y=b) : F y=B q := by rw [e]; simp [F,rem]
  have up1 (x y : O) (hx : x∈Y) (hy : y∈Y) (R1 : R 1 x y) : R 1 (F x) (F y) := by
    rcases (Yband x hx).1.lt_or_eq with xp|ex
    · have rp : 0<rem x := (add_lt_add_iff_left b).1 (by rwa [add_zero,ry x hx])
      have le : rem x≤rem y := (add_le_add_iff_left b).1
        (by simpa only [ry x hx,ry y hy] using rows_le hR (by decide) R1)
      have S := (positive_residue_rows (q:=η) hR aA ep M.ge rp le ((rd y hy).trans dk).le).1.1
      have T := (positive_residue_rows (q:=q) hR aA ep M.ge rp le ((rd y hy).trans dk).le).1.2
      have dd : address R α m η (rem x)=x := by simpa only [b,address,add_zero] using ry x hx
      have ee : address R α m η (rem y)=y := by simpa only [b,address,add_zero] using ry y hy
      exact T (S (dd.symm ▸ ee.symm ▸ R1))
    · rw [eqF x ex.symm]
      exact root_f y hy
  have up2 (x y : O) (hx : x∈Y) (hy : y∈Y) (R2 : R 2 x y) : R 2 (F x) (F y) := by
    rcases (Yband x hx).1.lt_or_eq with xp|ex
    · have rp : 0<rem x := (add_lt_add_iff_left b).1 (by rwa [add_zero,ry x hx])
      have le : rem x≤rem y := (add_le_add_iff_left b).1
        (by simpa only [ry x hx,ry y hy] using rows_le hR (by decide) R2)
      have S := (positive_residue_rows (q:=η) hR aA ep M.ge rp le ((rd y hy).trans dk).le).2.1
      have T := (positive_residue_rows (q:=q) hR aA ep M.ge rp le ((rd y hy).trans dk).le).2.2
      have dd : address R α m η (rem x)=x := by simpa only [b,address,add_zero] using ry x hx
      have ee : address R α m η (rem y)=y := by simpa only [b,address,add_zero] using ry y hy
      exact T (S (dd.symm ▸ ee.symm ▸ R2))
    · rcases (Yband y hy).1.lt_or_eq with yp|ey
      · exact (residual_nodvd y hy yp (dvd_of_rowTwo_dvd hR a1 aA ai iGrid (ex.symm ▸ R2))).elim
      · rw [eqF x ex.symm,eqF y ey.symm]
        exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
  have cross1 (x y : O) (hx : x∈X) (hy : y∈Y) (R1 : R 1 x y) : R 1 x (F y) := by
    have xb := (laws hR).between R1 (Xlt x hx).le (Yband y hy).1
    obtain ⟨ξ,ξm,E⟩ := incoming_to_power_terminal_start hR aA ep p M small (Xlt x hx) xb
    have J := nuVal_mem_nuSet hR a1 aA ai ξm
    have H := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai J.1 J.2.1 J.2.2
    rw [E]
    exact (laws hR).between H.1 (E ▸ (((Finset.le_sup (f:=id) hx).trans_lt qx').trans_le (Flo y))).le
      (Fcomp y hy).2
  have cross2 (x y : O) (hx : x∈X) (hy : y∈Y) (R2 : R 2 x y) : R 2 x (F y) := by
    rcases (Yband y hy).1.lt_or_eq with yp|ey
    · have xb := (laws hR).between (rows2_rows1 hR R2) (Xlt x hx).le (Yband y hy).1
      obtain ⟨ξ,ξm,E⟩ := incoming_to_power_terminal_start hR aA ep p M small (Xlt x hx) xb
      have J := (nuVal_mem_nuSet hR a1 aA ai ξm).2.1
      exact (residual_nodvd y hy yp (dvd_of_rowTwo_dvd hR a1 aA ai (E.symm ▸ J) R2)).elim
    · have Rb : R 2 x b := ey.symm ▸ R2
      have Xv := incoming_row2_to_power_terminal_start hR aA ep p M small (Xlt x hx) Rb
      rw [Xv]
      exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M.ge).2
        ⟨fbar y hy,(eqF y ey.symm).symm ▸ Fgrid⟩
  let g (z : O) : O := if z∈Y then F z else z
  have GX (x : O) (hx : x∈X) : g x=x :=
    if_neg (fun hy=>(Xlt x hx).not_ge (Yband x hy).1)
  have GY (y : O) (hy : y∈Y) : g y=F y := if_pos hy
  have sep (x : O) (hx : x∈X) (y : O) (hy : y∈Y) : x<F y :=
    ((Finset.le_sup (f:=id) hx).trans_lt qx').trans_le (Flo y)
  have cov : IsCovering R (X∪Y) g := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy xy
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [GX x hx,GX y hy] using xy
      · simpa only [GX x hx,GY y hy] using sep x hx y hy
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans xy.le)).elim
      · simpa only [GY x hx,GY y hy] using Flt x y hx hy xy
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [GX x hx,GX y hy] using row
      · simpa only [GX x hx,GY y hy] using cross1 x y hx hy row
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans (rows_le hR (by decide) row))).elim
      · simpa only [GY x hx,GY y hy] using up1 x y hx hy row
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [GX x hx,GX y hy] using row
      · simpa only [GX x hx,GY y hy] using cross2 x y hx hy row
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans (rows_le hR (by decide) row))).elim
      · simpa only [GY x hx,GY y hy] using up2 x y hx hy row
  exact ⟨g,⟨cov,GX⟩,fun x hx y hy=>(GY y hy).symm ▸ sep x hx y hy,
    fun y hy=>(GY y hy).symm ▸ Fhi y hy,fun _ _=>trivial⟩

/-- Exact row-one reach of the last grid target in a small-μ
terminal block. The component's entire wall may extend further. -/
theorem power_terminal_grid_exact_wall {R : Rows} (hR : presents (·≤2) false R)
    {α η d j : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α) (E : η=(ω:O)^d*(j+1)) :
    let b := address R α ((ω:O)^η) η 0
    RnKappaIndex.IsLh (R 1) b (b+lhVal d) := by
  intro b
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let m : O := (ω:O)^η
  let k := kappaVal R α
  let v := nuVal R α m
  have ηa := (right_le_opow η one_lt_omega0).trans_lt small
  have wη : (ω:O)^d≤η := by
    rw [E]
    exact Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one _))
  have da := ((right_le_opow d one_lt_omega0).trans wη).trans_lt ηa
  have dA := da.trans aA
  have dk := kappaVal_strictMono hR da aA
  have Mb := power_terminal_start_mem_bar hR aA ep p M small
  have bcomp := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨m,M.ge,Mb⟩
  have kr : R 1 k b := (laws hR).between (kappaVal_spec hR aA).2.1.1 bcomp.1 bcomp.2
  have low : R 1 b (b+lhVal d) := by
    rcases eq_zero_or_pos d with rfl|dp
    · rw [lhVal_zero,add_zero]
      exact (laws hR).refl _
    · have P := terminal_grid_pull hR aA ep p dp M small E
      have reaches (v' : O) (bv : b≤v') (vlt : v'<coreBound) (vb : v'≤b+kappaVal R d) :
          R 1 b v' := by
        apply ((RnCoreConverse313.clauses hR vlt _).1).2
        refine ⟨bv,(DotWilkenHeightPure.pull_one_first bv).1 (nativePull_iff.1 ?_)⟩
        intro X Y Xlt Yband
        exact P X Y Xlt (fun y hy=>⟨(Yband y hy).1,(Yband y hy).2.trans_le vb⟩)
      have B : b+kappaVal R d≤lhVal α := by
        by_contra! large
        have L1 := Order.add_one_le_of_lt large
        have bL := bcomp.2.trans (lt_add_one _).le
        have Lc := coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
        have R1 := reaches _ bL Lc L1
        exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 ((laws hR).trans kr R1))
      have mid := reaches _ le_self_add (B.trans_lt (lhVal_lt_coreBound aA)) le_rfl
      have v' : R 1 (b+kappaVal R d) (b+lhVal d) := by
        have pos := dp.trans_le (le_kappaVal hR dA)
        have S := (positive_residue_rows (q:=η) hR aA ep M.ge pos
          (kappaVal_le_lhVal hR dA) (lhVal_lt_kappaVal_of_lt hR da aA).le).1.2
          (kappaVal_spec hR dA).2.1.1
        simpa only [b,address,add_zero] using S
      exact (laws hR).trans mid v'
  refine ⟨low,?_⟩
  intro y R1
  have by' : b≤y := rows_le hR (by decide) R1
  have yL := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans kr R1)
  let r := y-b
  have rY : b+r=y := Ordinal.add_sub_cancel_of_le by'
  have wall := (terminal_wall_power_bounds hR aA ep p M.symm (M.symm ▸ small)).2
  have origin : powerTail R α η k=b+k := by
    change powerTail R α η k=address R α ((ω:O)^η) η 0+k
    rw [←powerTail_zero_address hR aA ep p M small]
    simp only [powerTail,add_zero]
  have rk : r<k := (add_lt_add_iff_left b).1 (rY.symm ▸ (yL.trans_lt (wall.trans_eq origin)))
  have G : address R α m η r=y := by simpa only [b,address,add_zero] using rY
  have ybar : y∈blockJBar R α m := by
    rw [blockJBar,M,if_neg (lt_irrefl _)]
    exact ⟨(in_bar_lower Mb).trans by',yL⟩
  have HR : R 1 (address R α m η 0) y := R1
  have rel := (grid_row1_same_cell hR aA ep M.ge p ηa rk (G.symm ▸ ybar)).1 (G.symm ▸ HR)
  have lim := NativeMuFirstLevel.eps_limit ep (zero_lt_one.trans a1)
  have H := (relative_cell_classifier lim (ηa.trans_eq ep.symm) p d j E).2
  have ri : kIndex r≤d := (add_le_add_iff_left _).1 (H.2 rel)
  have idx := (kIndex_spec_of_lt_coreBound (rk.trans (kappaVal_lt_coreBound hR aA))).2
  have bound : r≤lhVal d := by
    rcases ri.lt_or_eq with l|e
    · exact idx.trans (lhVal_strictMono l dA).le
    · simpa only [e] using idx
  exact rY ▸ (add_le_add_iff_left _).2 bound

set_option pp.fullNames true in
#print axioms power_terminal_grid_exact_wall
set_option pp.fullNames true in
#print axioms terminal_grid_pull
end LogicUnity.CrossRepo.DotWilkenBridgeTerminalCellReach
