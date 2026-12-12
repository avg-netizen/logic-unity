import LogicUnity.CrossRepo.OmegaCoefficientChart

/-! Exact original row through the source coefficient of the omega-power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaCarryRange (f : O→O) : O→O := derivFamily (fun d : ℕ=>Sd d f)

theorem omegaCarryRange_iff {f : O→O} (hf : EpsilonBase f) (a : O) :
    a∈Set.range (omegaCarryRange f) ↔ ∀ d : ℕ, Sd d f a=a := by
  apply mem_range_derivFamily
  intro d
  have H := epsilonBase_Lv d hf ((0:O)+1)
  rw [Lv_succ,Lv_zero] at H
  exact H.normal

/-- The fallback makes the generic range hierarchy applicable on
arbitrary positive normal functions; no stage below takes it. -/
noncomputable def omegaCarryStep (f : O→O) : O→O :=
  if EpsilonBase f then omegaCarryRange f else deriv f

theorem omegaCarryStep_of_epsilonBase {f : O→O} (hf : EpsilonBase f) :
    omegaCarryStep f=omegaCarryRange f := if_pos hf

theorem omegaCarryStep_diagonal : DiagonalStep omegaCarryStep := by
  constructor
  · intro f _ _
    by_cases hf : EpsilonBase f
    · rw [omegaCarryStep_of_epsilonBase hf]; exact isNormal_derivFamily _
    · rw [omegaCarryStep,if_neg hf]; exact isNormal_deriv f
  · intro f N _ x
    by_cases hf : EpsilonBase f
    · rw [omegaCarryStep_of_epsilonBase hf]
      have fix := (omegaCarryRange_iff hf _).mp ⟨x,rfl⟩
      exact Sd_fixed_implies_base_fixed 0 hf (fix 0)
    · rw [omegaCarryStep,if_neg hf]; exact deriv_fp N x

noncomputable def omegaCoefficientRange (u : O) : O→O :=
  rangeHierarchy omegaCarryStep omegaPowerRange u

theorem omegaCoefficientRange_normal (hR : presents (·≤1) true R) (u : O) :
    IsNormal (omegaCoefficientRange u) :=
  (rangeHierarchy_stages omegaCarryStep_diagonal omegaPowerRange_normal
    (epsilonBase_omegaPowerRange hR).positive u).1

theorem omegaCoefficientRange_epsilon (hR : presents (·≤1) true R) (u i : O) :
    (ω : O)^(omegaCoefficientRange u i)=omegaCoefficientRange u i := by
  have H := epsilonBase_omegaPowerRange hR
  rcases eq_zero_or_pos u with rfl|up
  · rw [omegaCoefficientRange,rangeHierarchy_zero]
    exact (cal_level 0 1).epsilon _ ((mem_omegaPowerRange_iff.mp ⟨i,rfl⟩) 0)
  · have absor := (rangeHierarchy_stages omegaCarryStep_diagonal H.normal H.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at absor
    exact H.epsilon _ absor

theorem omegaCoefficientRange_epsilonBase (hR : presents (·≤1) true R) (u : O) :
    EpsilonBase (omegaCoefficientRange u) :=
  ⟨omegaCoefficientRange_normal hR u,epsilon_pos (omegaCoefficientRange_epsilon hR u 0),
    fun a h=> h ▸ omegaCoefficientRange_epsilon hR u a⟩

theorem omegaCoefficientRange_succ (hR : presents (·≤1) true R) (u : O) :
    omegaCoefficientRange (u+1)=omegaCarryRange (omegaCoefficientRange u) := by
  simp only [omegaCoefficientRange,rangeHierarchy_succ]
  exact omegaCarryStep_of_epsilonBase (omegaCoefficientRange_epsilonBase hR u)

private theorem omegaStage_veblen_epsilon (hR : presents (·≤1) true R) (u v i : O) :
    (ω : O)^(veblenWith (omegaCoefficientRange u) v i)=veblenWith (omegaCoefficientRange u) v i := by
  obtain rfl|vp := eq_zero_or_pos v
  · rw [veblenWith_zero]; exact omegaCoefficientRange_epsilon hR u i
  · have H := veblenWith_veblenWith_of_lt (omegaCoefficientRange_normal hR u) vp i
    rw [veblenWith_zero] at H
    exact (omegaCoefficientRange_epsilonBase hR u).epsilon _ H

private theorem add_one_left_le_succ (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem omegaCoefficientRange_limit (hR : presents (·≤1) true R) {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (omegaCoefficientRange u) ↔ ∀ j<u, a∈Set.range (omegaCoefficientRange j) := by
  have unbd : ¬ BddAbove {z | ∀ j<u, z∈Set.range (omegaCoefficientRange j)} := by
    rintro ⟨b,hb⟩
    let y := omegaCoefficientRange u (Order.succ b)
    have ge : Order.succ b≤y := (omegaCoefficientRange_normal hR u).strictMono.le_apply
    have inside : y∈{z | ∀ j<u, z∈Set.range (omegaCoefficientRange j)} := by
      intro j hj
      exact ⟨y,(rangeHierarchy_stages omegaCarryStep_diagonal omegaPowerRange_normal
        (epsilonBase_omegaPowerRange hR).positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb inside))
  rw [omegaCoefficientRange,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ j<u, z∈Set.range (omegaCoefficientRange j)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

private theorem omega_coeff_boundary_from_finite (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω : O)^a=a) (cp : 0<c) {P : ℕ→Prop}
    (lower : ∀ d : ℕ, R 1 a (a^ω*c+nestedPower a d) ↔ P d) :
    R 1 a (a^ω*(c+1)) ↔ ∀ d, P d := by
  rw [mul_add,mul_one]
  let M := (isNormal_add_right (a^ω*c)).comp
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea)))
  have base : a≤a^ω*c := by
    have le := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (a^ω)
    rw [mul_one] at le
    exact (epsilon_lt_omega_power ea).le.trans le
  constructor
  · intro reach d
    exact (lower d).mp (rowOne_between hR le_rfl (base.trans le_self_add)
      (M.monotone (natCast_lt_omega0 (d+2)).le) reach)
  · intro all
    have L := M.map_isSuccLimit isSuccLimit_omega0
    have above : a<a^ω*c+a^ω := base.trans_lt (lt_add_of_pos_right _ (opow_pos _ (epsilon_pos ea)))
    apply rowOne_right_at_limit hR le_rfl above
      (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xu
    obtain ⟨v,vω,xv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vω
    have le : a^ω*c+a^(n:O)≤a^ω*c+nestedPower a n :=
      M.monotone (by exact_mod_cast (show n≤n+2 by omega))
    exact rowOne_between hR le_rfl ax (xv.le.trans le) ((lower n).mpr (all n))

/-- Exact original row at all coefficients of the form 1+u through
the coefficient equal to the source. The index may be infinite. -/
theorem original_omega_power_ordinal_coefficients (hR : presents (·≤1) true R) :
    ∀ u a : O, (ω : O)^a=a → u≤a →
      (R 1 a (a^ω*(1+u)) ↔ a∈Set.range (omegaCoefficientRange u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,omegaCoefficientRange,rangeHierarchy_zero]
      exact (original_omega_power_iff hR ea).trans mem_omegaPowerRange_iff.symm
    · have qA : q<a := (Order.lt_succ q).trans_le ua
      rw [Order.succ_eq_add_one,←add_assoc,omegaCoefficientRange_succ hR,
        omegaCarryRange_iff (omegaCoefficientRange_epsilonBase hR q)]
      by_cases qz : q=0
      · subst q
        rw [add_zero,omegaCoefficientRange,rangeHierarchy_zero,mul_add,mul_one]
        exact original_double_omega_power_iff hR ea
      · let c : O := 1+q
        have cp : 1<c := lt_add_of_pos_right _ (pos_of_ne_zero qz)
        have ca : c<a := (add_one_left_le_succ q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qA)
        apply omega_coeff_boundary_from_finite hR ea (zero_lt_one.trans cp)
        intro d
        let C := PowerContext.hole d
        have E (b : O) : C.omegaCoeffTop c b=b^ω*c := by
          simp [C,PowerContext.omegaCoeffTop,PowerContext.prefix]
        have H := C.omegaCoeffCarry hR cp d (omegaCoefficientRange_epsilonBase hR q)
          (Or.inl (show (0:O)=0 from rfl))
          (fun v i=>by simpa only [zero_add] using omegaStage_veblen_epsilon hR q v i)
          (fun {b} eb cb=>by
            rw [E,veblenWith_zero]
            exact ih q (Order.lt_succ _) b eb ((le_add_self : q≤1+q).trans ((le_max_left _ _).trans cb.le)))
          ea (by simpa [C,PowerContext.floor] using ca)
        simpa only [E] using H
    · rw [omegaCoefficientRange_limit hR lim]
      let M := isNormal_mul_right (opow_pos ω (epsilon_pos ea) : 0<a^ω)
      rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      constructor
      · intro reach j ju
        have J : 1+j<u := (add_one_left_le_succ j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤a^ω*(1+j) := (epsilon_lt_omega_power ea).le.trans (by
          simpa only [mul_one] using M.monotone (show (1:O)≤1+j from le_self_add))
        exact (ih j ju a ea (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<a^ω*u := (epsilon_lt_omega_power ea).trans_le (by
          simpa only [mul_one] using M.monotone (Ordinal.one_lt_of_isSuccLimit lim).le)
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above
          (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

noncomputable def omegaCoefficientDiagonal (u : O) : O := omegaCoefficientRange u 0

theorem omegaCoefficientDiagonal_normal (hR : presents (·≤1) true R) :
    IsNormal omegaCoefficientDiagonal :=
  rangeHierarchy_diag_normal omegaCarryStep_diagonal omegaPowerRange_normal
    (epsilonBase_omegaPowerRange hR).positive

theorem original_omega_successor_power_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) : R 1 a (a^(ω+1)) ↔ omegaCoefficientDiagonal a=a := by
  rw [opow_add_one]
  have phase := original_omega_power_ordinal_coefficients hR a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at phase
  refine phase.trans ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,h⟩
  have lo : a≤omegaCoefficientDiagonal a := (omegaCoefficientDiagonal_normal hR).strictMono.le_apply
  exact le_antisymm (((omegaCoefficientRange_normal hR a).monotone zero_le).trans_eq h) lo

noncomputable def omegaSuccessorPowerMinimum : O := nfp omegaCoefficientDiagonal 0

theorem least_original_omega_successor_power (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^(ω+1))} omegaSuccessorPowerMinimum := by
  have h : omegaCoefficientDiagonal omegaSuccessorPowerMinimum=omegaSuccessorPowerMinimum :=
    nfp_fp (omegaCoefficientDiagonal_normal hR) 0
  have ep : (ω : O)^omegaSuccessorPowerMinimum=omegaSuccessorPowerMinimum :=
    h ▸ omegaCoefficientRange_epsilon hR omegaSuccessorPowerMinimum 0
  refine ⟨⟨ep,(original_omega_successor_power_iff hR ep).mpr h⟩,?_⟩
  intro a ha
  exact nfp_le_fp (omegaCoefficientDiagonal_normal hR).monotone zero_le
    ((original_omega_successor_power_iff hR ha.1).mp ha.2).le

theorem doubleOmegaPowerRange_lt_omegaSuccessorPowerMinimum (hR : presents (·≤1) true R) :
    doubleOmegaPowerRange 0<omegaSuccessorPowerMinimum := by
  have E : omegaCoefficientDiagonal 1=doubleOmegaPowerRange 0 := by
    rw [omegaCoefficientDiagonal,←zero_add (1:O),omegaCoefficientRange_succ hR,
      omegaCoefficientRange,rangeHierarchy_zero]
    rfl
  have ep := (least_original_omega_successor_power hR).1.1
  have h := (original_omega_successor_power_iff hR ep).mp (least_original_omega_successor_power hR).1.2
  rw [←E,←h]
  exact (omegaCoefficientDiagonal_normal hR).strictMono
    (one_lt_omega0.trans (omega_lt_of_epsilon ep))

theorem omegaSuccessorPowerMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaSuccessorPowerMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have lt : a^(ω+1)<b := by
    rw [opow_add_one]
    exact (omegaPower_mul_inside hR ep le_rfl).trans_le ((nextEpsLevel_isLeast hR a 0).2 ⟨eb,ab⟩)
  have lo : a≤a^(ω+1) := (epsilon_lt_omega_power ep).le.trans
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ep))).monotone le_self_add)
  exact (least_original_omega_successor_power hR).2 ⟨ep,rowOne_between hR le_rfl lo lt.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_power_ordinal_coefficients
#print axioms LogicUnity.CrossRepo.original_omega_successor_power_iff
#print axioms LogicUnity.CrossRepo.least_original_omega_successor_power

#print axioms LogicUnity.CrossRepo.omegaSuccessorPowerMinimum_le_of_iv6
