import LogicUnity.CrossRepo.DotWilkenHeightG0Anchor
import LogicUnity.CrossRepo.DotWilkenHeightSuccessorGrowth
import LogicUnity.CrossRepo.DotWilkenBridgeCycleTransport
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset

namespace LogicUnity.CrossRepo.DotWilkenBridgeMarkedNativeCut
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (laws)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open RnSerialCalibration (rows2_rows1 rows_refl)
open DotWilkenBridgeCycleTransport DotWilkenBridgeNativeCellFold

noncomputable def cutGrid (R : Rows) (a ξ j : O) : O :=
  nuVal R a ξ+kappaVal R a*j

theorem native_marked_critical_triple {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : ξ≤muVal R a)
    (room : cutGrid R a ξ (a+1) ∈ blockJBar R a ξ) :
    let v := nuVal R a ξ
    let x := cutGrid R a ξ a
    let y := cutGrid R a ξ (a+1)
    v<x ∧ x<y ∧ R 2 v x ∧ R 2 v y ∧ R 1 x y ∧ ¬R 2 x y := by
  intro v x y
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have vx : v<x := lt_add_of_pos_right _ (mul_pos kp ap)
  have xy : x<y := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one a))
  have lb := bar_bounds room vx.le xy.le
  have dv := (nuVal_mem_nuSet hR a1 aA ai μ).2.1
  have hx : R 2 v x := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).2 ⟨lb,dvd_add dv (dvd_mul_right _ _)⟩
  have hy : R 2 v y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ).2 ⟨room,dvd_add dv (dvd_mul_right _ _)⟩
  have Q := native_grid_to_residual hR aA ep μ (i:=a) (j:=a+1) (s:=0) ap kp
    (by simpa only [add_zero,cutGrid] using room)
  have p : DotAnswerCoreWall.rel1 a (a*a) (a*(a+1)) := by
    rw [mul_add_one]
    exact (first_cycle_critical_reach ep).2 le_rfl
  have r : R 1 x y := by
    change R 1 (nuVal R a ξ+kappaVal R a*a) (nuVal R a ξ+kappaVal R a*(a+1))
    apply (by simpa only [add_zero,RnCarlsonIncompressible.kIndex_zero] using Q.1 :
      R 1 (nuVal R a ξ+kappaVal R a*a) (nuVal R a ξ+kappaVal R a*(a+1)) ↔ DotAnswerCoreWall.rel1 a (a*a) (a*(a+1))).2 p
  have N : ¬R 2 x y := by
    intro Rxy
    change R 2 (nuVal R a ξ+kappaVal R a*a) (nuVal R a ξ+kappaVal R a*(a+1)) at Rxy
    have C := (Q.2.1 (by simpa only [add_zero] using Rxy)).2
    exact no_proper_rel2_into_succ_multiple ap ((Ordinal.isNormal_mul_right ap).strictMono (lt_add_one a)) C
  exact ⟨vx,xy,hx,hy,r,N⟩

/-- Fixed coefficients fail in a real native target chart, not just
in the auxiliary relative comparison. The marked triple at the new
base still exists if the destination block contains its roof. -/
theorem native_literal_cut_cannot_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b ξ ζ : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ab : a<b) (μ : ξ≤muVal R a) (ν : ζ≤muVal R b)
    (src : cutGrid R a ξ (a+1)∈blockJBar R a ξ)
    (dst : cutGrid R b ζ (a+1)∈blockJBar R b ζ) :
    R 1 (cutGrid R a ξ a) (cutGrid R a ξ (a+1)) ∧
      ¬R 1 (cutGrid R b ζ a) (cutGrid R b ζ (a+1)) := by
  have ap := zero_lt_one.trans (admissible_epsilon ea).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR bA eb)
  obtain ⟨_,_,_,_,H,_⟩ := native_marked_critical_triple hR aA ea μ src
  refine ⟨H,?_⟩
  intro T
  have Q := native_grid_to_residual hR bA eb ν (i:=a) (j:=a+1) (s:=0) ap kp
    (by simpa only [add_zero,cutGrid] using dst)
  have E := Q.1.1 (by simpa only [add_zero,cutGrid] using T)
  exact (literal_same_coefficient_fails_at_moving_cut ea eb ab).2
    (by simpa only [RnCarlsonIncompressible.kIndex_zero,add_zero] using E)

set_option pp.fullNames true in
#print axioms native_marked_critical_triple
set_option pp.fullNames true in
#print axioms native_literal_cut_cannot_rebase
/-- The marked critical roof is present wherever μ self-exceeds,
including in the terminal case. No first-Gamma or κ-fixed hypothesis. -/
theorem marked_critical_roof_of_self_exceeding {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (ex : a<muVal R a) :
    cutGrid R a (a*ω) (a+1) ∈ blockJBar R a (a*ω) := by
  let k := kappaVal R a
  let ξ : O := a*ω
  let v := nuVal R a ξ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have E : (ω:O)^(a+1)=ξ := by rw [opow_add,opow_one,ep]
  have μ : ξ≤muVal R a := mu_self_exceeds_to_mul_omega hR aA ep ex
  have ex' : (ω:O)^a<muVal R a := ep.trans_lt ex
  have C := powerCap_at_base hR aA ep ex
  have J : powerWidthIdx R a a=a+1 := mul_left_cancel₀ ap.ne' C
  have W : nuWidth R a ((ω:O)^a)=k*(a+1) := by
    rw [←powerWidthIdx_mul hR aA ep ex',J]
  change v+k*(a+1)∈blockJBar R a ξ
  rcases μ.lt_or_eq with nt|t
  · have X := successor_power_exact_width_nonterminal hR aA ep (E.trans_lt nt)
    rw [E,W] at X
    have Y := nuWidth_endpoint hR aA ep nt
    rw [X,←add_assoc] at Y
    rw [blockJBar,if_pos nt]
    exact ⟨le_self_add,(lt_add_of_pos_right _ kp).trans_eq Y⟩
  · obtain ⟨r,_,hr⟩ := successor_power_terminal_residue hR aA ep (E.trans t)
    rw [E,W] at hr
    rw [blockJBar,if_neg t.not_lt]
    exact ⟨le_self_add,hr.symm ▸ le_self_add⟩

set_option pp.fullNames true in
#print axioms marked_critical_roof_of_self_exceeding
noncomputable def marked (R : Rows) (a : O) : Fin 3 → O :=
  ![nuVal R a (a*ω),cutGrid R a (a*ω) a,cutGrid R a (a*ω) (a+1)]

/-- Exact signed table for the moving critical triple. Since it is
independent of the base, every pair of self-exceeding epsilon
components has an actual order/row-preserving correspondence here. -/
theorem native_marked_critical_table {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (ex : a<muVal R a) :
    StrictMono (marked R a) ∧
      (∀ i j, R 1 (marked R a i) (marked R a j) ↔ i≤j) ∧
      (∀ i j, R 2 (marked R a i) (marked R a j) ↔ i=j ∨ i=0) := by
  have D := marked_critical_roof_of_self_exceeding hR aA ep ex
  obtain ⟨l,l',U,V,W,N⟩ := native_marked_critical_triple hR aA ep
    (mu_self_exceeds_to_mul_omega hR aA ep ex) D
  have U1 := rows2_rows1 hR U
  have V1 := rows2_rows1 hR V
  have f : StrictMono (marked R a) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    exacts [l,l.trans l',l']
  refine ⟨f,?_,?_⟩
  · intro i j
    refine ⟨fun r => f.le_iff_le.1 ((laws hR).le r),?_⟩
    intro h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (laws hR).refl _
      | exact U1
      | exact V1
      | exact W
      | exact ((by decide : ¬ (1:Fin 3)≤0) h).elim
      | exact ((by decide : ¬ (2:Fin 3)≤0) h).elim
      | exact ((by decide : ¬ (2:Fin 3)≤1) h).elim
  · intro i j
    constructor
    · intro h
      have L : i≤j := f.le_iff_le.1 ((laws hR).le (rows2_rows1 hR h))
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact (N h).elim
        | exact ((by decide : ¬ (1:Fin 3)≤0) L).elim
        | exact ((by decide : ¬ (2:Fin 3)≤0) L).elim
        | exact ((by decide : ¬ (2:Fin 3)≤1) L).elim
    · rintro (rfl|rfl)
      · exact rows_refl hR (by decide) (by decide) _
      · fin_cases j
        · exact rows_refl hR (by decide) (by decide) _
        · exact U
        · exact V

set_option pp.fullNames true in
#print axioms native_marked_critical_table
/-- The exact earlier critical carry survives at each finite
restart. Native order reduction lifts it in any admitted block. -/
theorem native_marked_carry_at_restart {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : ξ≤muVal R a)
    (n : ℕ) (room : cutGrid R a ξ (a*((n+1:ℕ):O)+1)∈blockJBar R a ξ) :
    R 1 (cutGrid R a ξ (a*((n+1:ℕ):O))) (cutGrid R a ξ (a*((n+1:ℕ):O)+1)) ∧
    ¬ R 2 (cutGrid R a ξ (a*((n+1:ℕ):O))) (cutGrid R a ξ (a*((n+1:ℕ):O)+1)) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let q := a*((n+1:ℕ):O)
  have qp : 0<q := mul_pos ap (by exact_mod_cast (Nat.succ_pos n))
  have E : DotAnswerCoreWall.rel1 a (a*q) (a*(q+1)) := by
    have T := relative_cycle_wall_mul_nat ep n
    obtain ⟨_,M,_⟩ := relative_first_crossing_cell
      (show Order.IsSuccLimit a from ep ▸ isSuccLimit_omega0_opow ap)
    rw [ep] at M
    have d : a∣(a*(a+1))*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have Q := relative_grid_restart_lh ap d T M
    have Z : ∀ n : ℕ,(a+1)*(n:O)+a=a*((n+1:ℕ):O) := by
      intro n
      induction n with
      | zero => simp
      | succ n IH =>
        rw [Nat.cast_succ,mul_add_one,add_assoc,
          (show (a+1)+a=a+a by rw [add_assoc,(admissible_epsilon ep).2.2 1 (admissible_epsilon ep).1]),
          ←add_assoc,IH,←mul_add_one,←Nat.cast_succ]
    have I : (a*(a+1))*(n:O)+a*a=a*q := by
      rw [mul_assoc,←mul_add,Z n]
    rw [←add_assoc,I,←mul_add_one] at Q
    exact Q.1
  have Q := native_grid_to_residual hR aA ep μ (i:=q) (j:=q+1) (s:=0) qp kp
    (by simpa only [cutGrid,add_zero] using room)
  refine ⟨?_,?_⟩
  · simpa only [cutGrid,add_zero] using Q.1.2
      (by simpa only [RnCarlsonIncompressible.kIndex_zero,add_zero] using E)
  · intro H
    have U := (Q.2.1 (by simpa only [cutGrid,add_zero] using H)).2
    exact no_proper_rel2_into_succ_multiple ap
      ((Ordinal.isNormal_mul_right ap).strictMono (lt_add_one q)) U

/-- An actual ν-block with native μ above the stated power accommodates
all the certified finite restarted carries through the indicated one. -/
theorem native_nonterminal_power_has_marked_carry {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (n : ℕ)
    (nt : (ω:O)^(a*((n+1:ℕ):O)+1)<muVal R a) :
    let ξ := (ω:O)^(a*((n+1:ℕ):O)+1)
    R 1 (cutGrid R a ξ (a*((n+1:ℕ):O))) (cutGrid R a ξ (a*((n+1:ℕ):O)+1)) ∧
    ¬R 2 (cutGrid R a ξ (a*((n+1:ℕ):O))) (cutGrid R a ξ (a*((n+1:ℕ):O)+1)) := by
  intro ξ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have lim : Order.IsSuccLimit (a*ω) := by
    rw [show a*ω=(ω:O)^(a+1) by rw [opow_add,opow_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one a))
  have B : a*((n+1:ℕ):O)+1<a*ω :=
    lim.add_one_lt ((Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))
  have C := powerCap_first_cycles hR aA ep B nt
  have I : powerWidthIdx R a (a*((n+1:ℕ):O)+1)=a*((n+1:ℕ):O)+1+1 :=
    mul_left_cancel₀ ap.ne' C
  have Y := nuWidth_endpoint hR aA ep nt
  rw [←powerWidthIdx_mul hR aA ep nt,I,mul_add_one,←add_assoc] at Y
  apply native_marked_carry_at_restart hR aA ep nt.le n
  rw [blockJBar,if_pos nt,cutGrid]
  exact ⟨le_self_add,(lt_add_of_pos_right _ kp).trans_eq Y⟩

set_option pp.fullNames true in
#print axioms native_marked_carry_at_restart
set_option pp.fullNames true in
#print axioms native_nonterminal_power_has_marked_carry
end LogicUnity.CrossRepo.DotWilkenBridgeMarkedNativeCut
