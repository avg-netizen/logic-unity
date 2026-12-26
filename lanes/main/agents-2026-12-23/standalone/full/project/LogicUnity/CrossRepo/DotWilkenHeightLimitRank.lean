-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightLimitRank; 149 of 169 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightLimitCalibration
import LogicUnity.CrossRepo.DotWilkenHeightRelativeIndex
import LogicUnity.CrossRepo.DotWilkenHeightSuccessorGrowth

/-! # DotWilkenHeightLimitRank

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`powerCap_pos`, `powerCap_closed`, `powerCap_succ`, `limitPowerCut_roots_cofinal`, `powerRootRank`,
`limitPowerCut_index`, `native_power_root_sandwich`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1)

theorem powerCap_pos {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η<muVal rows α) :
    0<powerCap rows α η := by
  obtain ⟨j,J⟩ := nuWidth_grid hR aa ep h
  unfold powerCap powerWidthIdx
  rw [J,Ordinal.mul_div_cancel _ (zero_lt_one.trans (native_kappa_gt_one hR aa ep)).ne']
  exact mul_pos (zero_lt_one.trans (admissible_epsilon ep).1) (zero_le.trans_lt (lt_add_one j))

theorem powerCap_closed {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η<muVal rows α) :
    ∀ z≤powerCap rows α η, ¬rel1 α z (powerCap rows α η+1) := by
  intro z zle r
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have p := strict_rel1_pos a0 (zle.trans_lt (lt_add_one _)) r
  exact (lt_add_one (powerCap rows α η)).not_ge
    (nonterminal_chart_bounds_relative_component hR aa ep h p zle (powerCap_image hR aa ep h) r)

theorem powerCap_succ {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^(η+1)<muVal rows α) :
    powerCap rows α (η+1)=powerCap rows α η+α := by
  have hp := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)).trans h
  have w := successor_power_exact_width_nonterminal hR aa ep h
  rw [←powerWidthIdx_mul hR aa ep h,←powerWidthIdx_mul hR aa ep hp,←mul_add_one] at w
  have e := (mul_left_cancel₀ (zero_lt_one.trans (native_kappa_gt_one hR aa ep)).ne') w
  unfold powerCap
  rw [e,mul_add_one]

theorem limitPowerCut_roots_cofinal {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (h : (ω:O)^η≤muVal rows α) :
    let c := limitPowerCut rows α η
    let f := fun g : Set.Iio η => relRoot α (powerCap rows α g.val)
    (∀ g, f g<c) ∧ (∀ z<c,∃ g,z<f g) ∧ Min1 (rel1 α) c := by
  let c := limitPowerCut rows α η
  let f := fun g : Set.Iio η => relRoot α (powerCap rows α g.val)
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have lt (g : Set.Iio η) : f g<c := (rel1_le (relRoot_reaches _ _)).trans_lt
    (limitPowerCut_bounds hR aa ep lim g.2 h)
  have cof : ∀ z<c, ∃ g,z<f g := by
    intro z hz
    have form : c=⨆ g : Set.Iio η,powerCap rows α g.val := by
      unfold c limitPowerCut powerCap
      exact Ordinal.mul_iSup α _
    obtain ⟨g,zg⟩ := Ordinal.lt_iSup_iff.1 (hz.trans_eq form)
    let j : Set.Iio η := ⟨g.val+1,lim.add_one_lt g.2⟩
    have nt (i : Set.Iio η) : (ω:O)^i.val<muVal rows α :=
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 i.2).trans_le h
    have GJ := powerCap_strict hR aa ep (lt_add_one g.val) (nt j)
    have root : powerCap rows α g.val<f j := by
      by_contra! bad
      exact powerCap_closed hR aa ep (nt g) (f j) bad
        (relative_first_between (bad.trans (lt_add_one _).le) (Order.add_one_le_of_lt GJ)
          (relRoot_reaches _ _))
    exact ⟨j,zg.trans root⟩
  refine ⟨lt,cof,?_⟩
  intro z zc zr
  obtain ⟨g,zg⟩ := cof z zc
  exact relRoot_minimal a0 z zg (relative_first_between zg.le (lt g).le zr)

noncomputable def powerRootRank (rows : Rows) (α η : O) : Ordinal.{1} :=
  relativeIndex α (relRoot α (powerCap rows α η))

theorem limitPowerCut_index {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (h : (ω:O)^η≤muVal rows α)
    (ih : ∀ γ<η, Ordinal.lift.{1} (α*γ)≤powerRootRank rows α γ ∧
      powerRootRank rows α γ≤Ordinal.lift.{1} (α*(γ+1))) :
    relativeIndex α (limitPowerCut rows α η)=Ordinal.lift.{1} (α*η) := by
  let f := fun g : Set.Iio η => relRoot α (powerCap rows α g.val)
  have ⟨lt,cof,_⟩ := limitPowerCut_roots_cofinal hR aa ep lim h
  have idx := relativeIndex_cofinal (ρ:=α) f (fun g=>(lt g).le) cof
  rw [idx]
  apply le_antisymm
  · exact Ordinal.iSup_le fun g => (ih g.val g.2).2.trans
      (Ordinal.lift_le.2 ((mul_le_mul_iff_right₀ (zero_lt_one.trans (admissible_epsilon ep).1)).2
        (lim.add_one_lt g.2).le))
  · have eta : η=⨆ g : Set.Iio η,g.val := by
      apply le_antisymm _ (Ordinal.iSup_le fun g=>g.2.le)
      apply le_of_forall_lt
      intro z hz
      exact (lt_add_one z).trans_le (Ordinal.le_iSup _ (⟨z+1,lim.add_one_lt hz⟩ : Set.Iio η))
    apply le_of_forall_lt
    intro y yh
    obtain ⟨y',yl,rfl⟩ := Ordinal.lt_lift_iff.1 yh
    have form : α*η=⨆ g : Set.Iio η,α*g.val :=
      (congrArg (α*·) eta).trans (Ordinal.mul_iSup α _)
    obtain ⟨g,ltg⟩ := Ordinal.lt_iSup_iff.1 (yl.trans_eq form)
    have B : BddAbove (Set.range fun i=>relativeIndex α (f i)) :=
      ⟨relativeIndex α (limitPowerCut rows α η), by
        rintro _ ⟨i,rfl⟩
        exact relativeIndex_monotone α (lt i).le⟩
    exact ((Ordinal.lift_lt.2 ltg).trans_le (ih g.val g.2).1).trans_le (le_ciSup B g)

theorem native_power_root_sandwich {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η<muVal rows α) :
    Ordinal.lift.{1} (α*η)≤powerRootRank rows α η ∧
      powerRootRank rows α η≤Ordinal.lift.{1} (α*(η+1)) := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  induction η using Ordinal.limitRecOn with
  | zero =>
    have Z := finite_power_width_law hR aa ep 0 (by simpa only [Nat.cast_zero] using h)
    simp only [Nat.cast_zero,zero_add,mul_one] at Z
    have cap : powerCap rows α 0=α := by
      unfold powerCap powerWidthIdx
      rw [Z,show kappaVal rows α / kappaVal rows α=1 from (by nth_rw 1 [←mul_one (kappaVal rows α)]; exact Ordinal.mul_div_cancel _ kp.ne'),mul_one]
    have ⟨R,M⟩ := relativeIndex_initial_cell a0
    have root : relRoot α α=α := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
    unfold powerRootRank
    rw [cap,root,R,mul_zero,zero_add,mul_one]
    exact ⟨Ordinal.lift_le.2 zero_le,le_rfl⟩
  | add_one η ih =>
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)).trans h
    have S := ih nt
    let b := powerCap rows α η
    let r := relRoot α b
    obtain ⟨M,E⟩ := nonterminal_relative_component_exact hR aa ep nt
      (powerCap_pos hR aa ep nt) (powerCap_image hR aa ep nt)
    obtain ⟨Je,Jm⟩ := relativeIndex_after_wall ai M E (powerCap_closed hR aa ep nt) a0 le_rfl
    have root : relRoot α (b+α)=b+α := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>Jm _ lt (relRoot_reaches _ _))
    have Eq : powerRootRank rows α (η+1)=powerRootRank rows α η+Ordinal.lift.{1} α := by
      unfold powerRootRank
      rw [powerCap_succ hR aa ep h]
      change relativeIndex α (relRoot α (b+α))=_
      rw [root,Je]
    rw [Eq,mul_add_one,mul_add_one,Ordinal.lift_add,Ordinal.lift_add]
    exact ⟨add_le_add_left S.1 _,add_le_add_left S.2 _⟩
  | limit η lim ih =>
    let c := limitPowerCut rows α η
    have I : relativeIndex α c=Ordinal.lift.{1} (α*η) :=
      limitPowerCut_index hR aa ep lim h.le fun γ g=>ih γ g
        (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans h)
    have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aa ep lim h.le
    have root : relRoot α c=c := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>C _ lt (relRoot_reaches _ _))
    obtain ⟨e,ce,R,W,inGrid,outGrid⟩ := native_power_limit_cap hR aa ep lim h
    change IsLh (rel1 α) (relRoot α c) e at R
    rw [root] at R
    by_cases grid : ∃ j, e=α*(j+1)
    · unfold powerRootRank
      rw [inGrid grid,←relRoot_eq_of_first a0 R.1,root,I]
      exact ⟨le_rfl,Ordinal.lift_le.2 ((mul_le_mul_iff_right₀ a0).2 (lt_add_one η).le)⟩
    · obtain ⟨Je,Jm⟩ := relativeIndex_after_wall ai C R W a0 le_rfl
      have rootE : relRoot α (e+α)=e+α := by
        apply le_antisymm (rel1_le (relRoot_reaches _ _))
        exact not_lt.mp (fun lt=>Jm _ lt (relRoot_reaches _ _))
      unfold powerRootRank
      rw [outGrid grid,rootE,Je,I,mul_add_one,Ordinal.lift_add]
      exact ⟨le_self_add,le_rfl⟩

end LogicUnity.CrossRepo.DotWilkenHeight
