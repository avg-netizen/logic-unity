-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightSuccessorGrowth; 208 of 232 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightBoundaryClosure
import LogicUnity.CrossRepo.DotWilkenHeightPowerGrowth
import LogicUnity.CrossRepo.DotWilkenHeightPowerReturn
import LogicUnity.CrossRepo.DotWilkenHeightRelativeWitness
import LogicUnity.CrossRepo.DotWilkenHeightTerminalGrowth

/-! # DotWilkenHeightSuccessorGrowth

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`successor_power_exact_width_nonterminal`, `successor_power_terminal_residue`, `finite_power_width_law`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one Cover rel1 rel2)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnCarlson2016Part1Sec2 (IsRhoClosed)

theorem successor_power_no_second_extra_cell {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^(η+1)≤muVal rows α) :
    ¬ rows 2 (nuVal rows α ((ω:O)^(η+1)))
      (nuVal rows α ((ω:O)^(η+1))+nuWidth rows α ((ω:O)^η)+kappaVal rows α) := by
  classical
  let p := (ω:O)^η
  let q := (ω:O)^(η+1)
  let k := kappaVal rows α
  let v := nuVal rows α q
  let l := liftChart rows α v
  let d := nuWidth rows α p
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai top).2.1
  have pq : p<q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)
  have pμ := pq.trans_le top
  obtain ⟨j,dj⟩ := nuWidth_grid hR aa ep pμ
  let c := α*(j+1)
  have cp : 0<c := mul_pos ap (zero_le.trans_lt (lt_add_one j))
  let t := v+d+k
  have lc : l c=v+d := by
    change liftChart rows α v (α*(j+1))=v+d
    rw [←add_zero (α*(j+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    exact congrArg (v+·) dj.symm
  have Lprev : liftChart rows α (nuVal rows α p) c=nuVal rows α (p+1) := by
    rw [←nuWidth_endpoint hR aa ep pμ]
    change liftChart rows α (nuVal rows α p) (α*(j+1))=nuVal rows α p+d
    rw [←add_zero (α*(j+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    exact congrArg (nuVal rows α p+·) dj.symm
  have e1 : l (c+1)=v+d+1 := by
    change liftChart rows α v (α*(j+1)+1)=_
    rw [lift_mul_add a1,kappaVal_one hR]
    exact congrArg (fun x=>v+x+1) dj.symm
  have Llt : l (c+1)<t := e1.trans_lt ((add_lt_add_iff_left _).2 (native_kappa_gt_one hR aa ep))
  intro R
  have Tj := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai top).1 R |>.1
  have Tbar := blockJ_subset_blockJBar hR a1 aa ai top Tj
  have inBar (x : O) (hx : v≤x) (xt : x≤t) : x∈blockJBar rows α q := bar_down Tbar hx xt
  have inside : l (c+1)∈blockJBar rows α q := inBar _ (chart_base_le ..) Llt.le
  obtain ⟨S,S0,Sc,Sbound,Sclosed,hard⟩ := relative_wall_has_anchored_witness hR aa ep top cp
    (dvd_mul_right _ _) inside (fun z zp zc=>nonterminal_chart_no_row_one_exit hR aa ep pμ zp zc Lprev)
  have vL : v<l (c+1) := ve ▸ m (cp.trans (lt_add_one c))
  obtain ⟨Z,Zrig,Zz⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt (c+1) ap.ne') vd
    (X:=S.image l) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨chart_base_le ..,m ((Sbound z hz).trans_lt (lt_add_one c))⟩) vL
  have Zlt (z : O) (hz : z∈Z) : z<l (c+1) := (Zz z hz).2
  obtain ⟨γ,γq,g,G,gv,gIn⟩ := nu_reflects_to_earlier_power hR aa ep top (vL.trans Llt)
    R Z Zrig.base (fun z hz=>⟨(Zz z hz).1,(Zlt z hz).trans Llt⟩)
  let w := nuVal rows α ((ω:O)^γ)
  have γp : γ≤η := Order.le_of_lt_succ ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 γq)
  have γμ := γq.trans_le top
  have ds : nuWidth rows α ((ω:O)^γ)≤d := by
    rcases γp.lt_or_eq with a|e
    · exact (nu_width_strict_power_nonterminal hR aa ep a pμ).le
    · rw [e]
  let s : O→O := fun z => v+(z-w)
  let f : O→O := s ∘ g
  have root : f v=v := by
    change v+(g v-w)=v
    rw [gv]
    change v+(w-w)=v
    rw [Ordinal.sub_self,add_zero]
  have pIn (y : O) (hy : y∈Z.image g) : y∈blockJBar rows α ((ω:O)^γ) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact gIn z hz
  have subE (y : O) (hy : y∈Z.image g) : w+(y-w)=y := Ordinal.add_sub_cancel_of_le (bar_left (pIn y hy))
  have slt (y : O) (hy : y∈Z.image g) : s y<l c := by
    have rr : y∈Set.Ico w (nuVal rows α ((ω:O)^γ+1)) := by
      have Q := pIn y hy
      unfold blockJBar at Q
      rw [if_pos γμ] at Q
      exact Q
    have W := nuWidth_endpoint hR aa ep γμ
    have a : y-w<nuWidth rows α ((ω:O)^γ) :=
      (add_lt_add_iff_left w).1 ((subE _ hy).trans_lt (rr.2.trans_eq W.symm))
    exact ((add_lt_add_iff_left v).2 (a.trans_le ds)).trans_eq lc.symm
  have sC : IsCovering rows (Z.image g) s := by
    have neg (x y : O) (hx : x∈Z.image g) (hy : y∈Z.image g) (xy : x<y) : x-w<y-w :=
      (add_lt_add_iff_left w).1 ((subE _ hx).trans_lt (xy.trans_eq (subE _ hy).symm))
    refine ⟨fun x hx y hy xy=>(add_lt_add_iff_left _).2 (neg _ _ hx hy xy),?_,?_⟩
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep γμ.le top (neg _ _ hx hy xy)
          ((subE _ hy).symm ▸ pIn _ hy) (inBar _ le_self_add ((slt _ hy).trans (m (lt_add_one c)) |>.trans Llt).le)).1
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep γμ.le top (neg _ _ hx hy xy)
          ((subE _ hy).symm ▸ pIn _ hy) (inBar _ le_self_add ((slt _ hy).trans (m (lt_add_one c)) |>.trans Llt).le)).2
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
  have C := G.comp sC
  have H : BelowAgreement rows α v (c+1) := by
    have b (z : O) (zb : z<c+1) := inBar (l z) (chart_base_le ..) ((m zb).trans Llt).le
    exact ⟨fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).1,
      fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).2⟩
  obtain ⟨K,Kle⟩ := project_native_cover_bar hR aa ep top Sclosed
    (fun z hz=>(Sbound z hz).trans_lt (lt_add_one c)) H Zrig
    (fun x hx=>inBar x (Zz _ hx).1 ((Zlt _ hx).trans Llt).le) C root
    (fun x hx=>(slt _ (Finset.mem_image_of_mem _ hx)).trans (m (lt_add_one c)))
  let f' := pullRelative rows α v f
  have r0 : rhoPin α 0=0 := by simp [rhoPin]
  have g0 : f' 0=0 := relative_project_fixed hR aa ep (by rw [r0]; change f (l 0)=l 0; rw [ve]; exact root)
  have gsmall : f' c<c := m.lt_iff_lt.mp
    ((Kle _ Sc).trans_lt (slt _ (Finset.mem_image_of_mem _ (Zrig.contain (Finset.mem_image_of_mem _ Sc)))))
  exact gsmall.not_ge (hard f' K g0)

theorem successor_power_exact_width_nonterminal {rows : Rows}
    (hR : presents (·≤2) false rows) {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^(η+1)<muVal rows α) :
    nuWidth rows α ((ω:O)^(η+1))=nuWidth rows α ((ω:O)^η)+kappaVal rows α := by
  let p := (ω:O)^η
  let q := (ω:O)^(η+1)
  let k := kappaVal rows α
  let v := nuVal rows α q
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have pq : p<q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)
  have pμ := pq.trans top
  have strict := nu_width_strict_power_nonterminal hR aa ep (lt_add_one η) top
  obtain ⟨i,I⟩ := nuWidth_grid hR aa ep pμ
  obtain ⟨j,J⟩ := nuWidth_grid hR aa ep top
  have IJ : i+1<j+1 := (mul_lt_mul_iff_right₀ kp).1 (I.symm.trans_lt (strict.trans_eq J))
  have lower : nuWidth rows α p+k≤nuWidth rows α q := by
    rw [I,J,←mul_add_one]
    exact (mul_le_mul_iff_right₀ kp).2 (Order.add_one_le_of_lt IJ)
  refine le_antisymm ?_ lower
  by_contra! gt
  have n : v+nuWidth rows α p+k<nuVal rows α (q+1) := by
    rw [add_assoc,←nuWidth_endpoint hR aa ep top]
    exact (add_lt_add_iff_left _).2 gt
  have introBar : v+nuWidth rows α p+k∈blockJBar rows α q := by
    unfold blockJBar
    rw [if_pos top]
    exact ⟨le_self_add.trans le_self_add,n⟩
  have vd := (nuVal_mem_nuSet hR a1 aa ai top.le).2.1
  have d : k∣nuWidth rows α p := by rw [I]; exact dvd_mul_right _ _
  have td : k∣v+nuWidth rows α p+k := dvd_add (dvd_add vd d) (dvd_refl _)
  exact successor_power_no_second_extra_cell hR aa ep top.le
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai top.le).2 ⟨introBar,td⟩)

/-- At a terminal successor power, the old width survives exactly, and
the last piece is shorter than a single κ-cell. -/
theorem successor_power_terminal_residue {rows : Rows}
    (hR : presents (·≤2) false rows) {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^(η+1)=muVal rows α) :
    ∃ r<kappaVal rows α, lhVal α =
      nuVal rows α ((ω:O)^(η+1))+nuWidth rows α ((ω:O)^η)+r := by
  let p := (ω:O)^η
  let q := (ω:O)^(η+1)
  let k := kappaVal rows α
  let v := nuVal rows α q
  let d := nuWidth rows α p
  let L := lhVal α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have pq : p<q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)
  have pμ := pq.trans_eq top
  have V := nuVal_mem_nuSet hR a1 aa ai top.le
  have P : d<L+1-v := nu_width_strict_power_terminal hR aa ep (lt_add_one η) top
  have ve : v+(L+1-v)=L+1 := Ordinal.add_sub_cancel_of_le (V.1.2.trans (lt_add_one L).le)
  have lo : v+d≤L := Order.le_of_lt_succ (((add_lt_add_iff_left v).2 P).trans_eq ve)
  have hi : L<v+d+k := by
    by_contra! no
    have Q : v+d+k∈blockJBar rows α q := by
      unfold blockJBar
      rw [if_neg (not_lt_of_ge top.ge)]
      exact ⟨le_self_add.trans le_self_add,no⟩
    obtain ⟨j,dj⟩ := nuWidth_grid hR aa ep pμ
    have dd : k∣d := by
      change kappaVal rows α ∣ nuWidth rows α ((ω:O)^η)
      rw [dj]
      exact dvd_mul_right _ _
    have entirely : k∣v+d+k := dvd_add (dvd_add V.2.1 dd) (dvd_refl _)
    exact successor_power_no_second_extra_cell hR aa ep top.le
      ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai top.le).2 ⟨Q,entirely⟩)
  let r := L-(v+d)
  have R : v+d+r=L := Ordinal.add_sub_cancel_of_le lo
  exact ⟨r,(add_lt_add_iff_left (v+d)).1 (R.trans_lt hi),R.symm⟩

/-- One theorem for every finite power exponent, not a table of
small examples. The bound is the domain of the native ν enumeration. -/
theorem finite_power_width_law {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ)
    (top : (ω:O)^(n:O)<muVal rows α) :
    nuWidth rows α ((ω:O)^(n:O))=kappaVal rows α*((n:O)+1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,Ordinal.opow_zero,zero_add,mul_one] at top ⊢
    obtain ⟨a1,ai⟩ := admissible_epsilon ep
    have p := zero_lt_one.trans top
    unfold nuWidth
    rw [nuVal_succ_eq_lh2_add_kappa hR a1 aa ai top]
    have E := lh2_nuVal_succ_eq_self hR a1 aa ai p
    simp only [zero_add] at E
    rw [E,Ordinal.add_sub_cancel]
  | succ n ih =>
    simp only [Nat.cast_succ] at top ⊢
    have cast : (n:O)<(n:O)+1 := lt_add_one _
    have p := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 cast).trans top
    rw [successor_power_exact_width_nonterminal hR aa ep top,ih p,←mul_add_one]

end LogicUnity.CrossRepo.DotWilkenHeight
