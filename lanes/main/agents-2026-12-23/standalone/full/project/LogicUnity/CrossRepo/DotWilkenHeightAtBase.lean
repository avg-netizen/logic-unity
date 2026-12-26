-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightAtBase; 152 of 243 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallGeometry
import LogicUnity.CrossRepo.DotWilkenHeightBelowBaseCaps

/-! # DotWilkenHeightAtBase

4 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_first_crossing_cell`, `epsilon_mu_ne_base`, `terminal_cap_lt_base_square`, `powerCap_at_base`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel1_le rel1_spec rel1_between admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1 Wall)

open RnCarlson2016Part1Sec2

open RnCarlsonRecurrence (opow_lt_canonicalAnswer_two nat_lt_canonicalAnswer_two)

theorem relative_first_crossing_cell {ρ : O} (L : Order.IsSuccLimit ρ) :
    let q := (ω:O)^ρ
    let a := ρ*q
    Min1 (rel1 ρ) a ∧ IsLh (rel1 ρ) a (a+ρ) ∧ Wall (rel1 ρ) (a+ρ) := by
  classical
  let q := (ω:O)^ρ
  let a := ρ*q
  let b := a+ρ
  have p : 0<ρ := pos_iff_ne_zero.2 L.ne_bot
  have qp : 0<q := Ordinal.opow_pos _ Ordinal.omega0_pos
  have bForm : b=ρ*(q+1) := (mul_add_one _ _).symm
  have no (i : O) (iq : i<q) : ¬rel1 ρ (ρ*i) (ρ*(i+1)) := by
    intro R
    rcases eq_zero_or_pos i with rfl|ip
    · rw [mul_zero,zero_add,mul_one] at R
      exact (strict_rel1_pos p p R).false
    · obtain ⟨r,j,E⟩ := exact_last_power ip
      have cap := (relative_cell_classifier L iq ip r j E).2.2 R
      have hi : ρ*i+r<ρ*i+ρ := by
        apply (add_lt_add_iff_left _).2
        have le : (ω:O)^r ≤ i := by
          calc (ω:O)^r = (ω:O)^r*1 := (mul_one _).symm
               _ ≤ (ω:O)^r*(j+1) := mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _
               _ = i := E.symm
        exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (le.trans_lt iq)
      rw [mul_add_one] at cap
      exact hi.not_ge cap
  have M := previous_cells_minimal_at_grid p no
  have reach : rel1 ρ a b := by
    apply relative_cell_reaches_of_cofinal p le_rfl M (mul_pos p qp)
    intro d dr k ka
    have kq := (Ordinal.lt_mul_iff_div_lt p.ne').1 ka
    have E : q=(ω:O)^ρ*(0+1) := by simp [q]
    obtain ⟨i,iq,id,ki⟩ := earlier_divisible_cofinal_of_last_power E dr (k/ρ) kq
    have ip := zero_le.trans_lt ki
    obtain ⟨r,j,R⟩ := exact_last_power ip
    have D := (exact_last_power_dvd_iff R).1 id
    exact ⟨ρ*i,(mul_lt_mul_iff_right₀ p).2 iq,dvd_mul_right _ _,
      (Ordinal.lt_mul_iff_div_lt p.ne').2 ki,
      relative_first_between le_self_add ((add_le_add_iff_left _).2 D)
        (relative_cell_classifier L iq ip r j R).2.1⟩
  have short : ¬rel1 ρ a (b+1) := by
    intro r
    let Y : Finset O := {a,b}
    have ay : a∈Y := by simp [Y]
    have byy : b∈Y := by simp [Y]
    have da : ρ∣a := dvd_mul_right _ _
    have db : ρ∣b := bForm.symm ▸ dvd_mul_right _ _
    have ab : a<b := lt_add_of_pos_right _ p
    have cl : IsRhoClosed ρ (↑((∅:Finset O)∪Y):Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro z hz
      rcases (by simpa [Y,or_comm] using hz : z=a ∨ z=b) with rfl|rfl
      · rwa [(fOp_zero_eq_self_iff_dvd p).2 da]
      · rwa [(fOp_zero_eq_self_iff_dvd p).2 db]
    have yb : ∀ y∈Y,a≤y ∧ y<b+1 := by
      intro z hz
      rcases (by simpa [Y] using hz : z=a ∨ z=b) with rfl|rfl
      · exact ⟨le_rfl,ab.trans (lt_add_one b)⟩
      · exact ⟨ab.le,lt_add_one b⟩
    have Au := Finset.mem_union_right (∅:Finset O) ay
    have Bu := Finset.mem_union_right (∅:Finset O) byy
    obtain ⟨g,hg,_,bd,_⟩ := (rel1_spec.1 r).2 ∅ Y (by simp) yb cl
    have Aus : a∈(↑((∅:Finset O)∪Y):Set O) := Au
    have Bus : b∈(↑((∅:Finset O)∪Y):Set O) := Bu
    have ad := (lemma_2_4_1_imp_2 p cl hg.1.2.1 a 0 da p (by simpa only [add_zero] using Aus)).2
    have bdvd := (lemma_2_4_1_imp_2 p cl hg.1.2.1 b 0 db p (by simpa only [add_zero] using Bus)).2
    have lt := hg.1.2.1.1 Au Bu ab
    have Ar := (hg.1.2.2 a Au b Bu).1 reach
    obtain ⟨i,I⟩ := ad
    obtain ⟨j,J⟩ := bdvd
    rw [I,J] at lt Ar
    have iq := (mul_lt_mul_iff_right₀ p).1 (I.symm.trans_lt (bd a ay))
    exact no i iq (relative_first_between ((mul_le_mul_iff_right₀ p).2 (lt_add_one i).le)
      ((mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ p).1 lt))) Ar)
  have R : IsLh (rel1 ρ) a b := by
    refine ⟨reach,?_⟩
    intro y r
    by_contra! lt
    exact short (relative_first_between (le_self_add.trans (lt_add_one b).le)
      (Order.add_one_le_of_lt lt) r)
  exact ⟨M,R,RnKappaIndex.wall_of_isLh (DotAnswerCoreWall.rel1_laws p) M R⟩

theorem epsilon_mu_ne_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) : muVal rows α≠α := by
  intro he
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow ap
  have term := ep.trans he.symm
  have E := limit_cut_through_base hR aa ep lim le_rfl term.le
  obtain ⟨M,R,W⟩ := relative_first_crossing_cell lim
  rw [ep] at M R W
  have cap : α*(α+1)≤terminalCap rows α α := by
    obtain ⟨e',Re,_,lo,_⟩ := terminal_finite_tail_cut_bounds hR aa ep lim 0
      (by rw [Nat.cast_zero,add_zero]; exact term)
    rw [E] at Re
    have f : e'=α*α+α := (R.2 Re.1).antisymm (Re.2 R.1)
    rw [mul_add_one,←f]
    simpa only [Nat.cast_zero,add_zero] using lo
  let q := (ω:O)^α
  let v := nuVal rows α q
  let k := kappaVal rows α
  have vS := nuVal_mem_nuSet hR a1 aa ai term.le
  have t : v+k*(α+1)≤lhVal α := by
    have z := (chart_adjunction hR aa ep vS.1.2).2 cap
    change liftChart rows α v (α*(α+1))≤lhVal α at z
    rw [←add_zero (α*(α+1)),lift_mul_add ap,kappaVal_zero hR,add_zero] at z
    exact z
  have H : v+k*(α+1)∈blockJBar rows α q := by
    unfold blockJBar
    rw [if_neg (not_lt_of_ge term.ge)]
    exact ⟨le_self_add,t⟩
  have row := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai term.le).2
    ⟨H,dvd_add vS.2.1 (dvd_mul_right _ _)⟩
  refine power_wall_no_interior_successor_grid hR aa ep term.le ?_ ?_ row
  · intro z _ le
    rw [mul_add_one] at le ⊢
    exact W z le _ (lt_add_one _)
  · intro γ g
    have gv := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 g
    have old := powerCap_below_base hR aa ep gv (g.trans_eq term)
    have eq : powerWidthIdx rows α γ=γ+1 := mul_left_cancel₀ ap.ne' old
    rw [←powerWidthIdx_mul hR aa ep (g.trans_eq term),eq]
    exact (mul_lt_mul_iff_right₀ kp).2 ((lim.add_one_lt gv).trans (lt_add_one α))

theorem terminal_cap_lt_base_square {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (small : muVal rows α≤α) (term : (ω:O)^η=muVal rows α) :
    terminalCap rows α η<α*α := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow ap
  have mu_lt := small.lt_of_ne (epsilon_mu_ne_base hR aa ep)
  have eta := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
    ((term.trans_lt mu_lt).trans_eq ep.symm)
  exact (terminal_cap_below_base hR aa ep eta term).trans
    ((mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt eta))

theorem powerCap_at_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α) :
    powerCap rows α α=α*(α+1) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow ap
  have h := ep.trans_lt nt
  have E := limit_cut_through_base hR aa ep lim le_rfl h.le
  obtain ⟨M,R,_⟩ := relative_first_crossing_cell lim
  rw [ep] at M R
  have root : relRoot α (α*α)=α*α := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
  obtain ⟨e,_,Ee,_,on,_⟩ := native_power_limit_cap hR aa ep lim h
  rw [E,root] at Ee
  have eE : e=α*(α+1) := (R.2 Ee.1).antisymm (Ee.2 R.1) |>.trans (mul_add_one _ _).symm
  exact (on ⟨α,eE⟩).trans eE

end LogicUnity.CrossRepo.DotWilkenHeight
