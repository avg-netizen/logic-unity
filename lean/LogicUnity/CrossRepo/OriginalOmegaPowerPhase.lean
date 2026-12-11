import LogicUnity.CrossRepo.OmegaPowerOffsets

/-! The first ordinal source phase after the omega-power. Its base
enumerator is the common-fixed-point enumeration over every finite
depth, not another finite-depth transformer. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaPowerRange : O→O := derivFamily (fun d : ℕ=>Sd d (scale 0))

theorem omegaPowerRange_normal : IsNormal omegaPowerRange := isNormal_derivFamily _

theorem mem_omegaPowerRange_iff {a : O} :
    a∈Set.range omegaPowerRange ↔ ∀ d : ℕ, Sd d (scale 0) a=a :=
  mem_range_derivFamily (fun d=>(cal_level d 1).normal)

private theorem omega_range_eps (i : O) : (ω : O)^(omegaPowerRange i)=omegaPowerRange i :=
  (cal_level 0 1).epsilon _ ((mem_omegaPowerRange_iff.mp ⟨i,rfl⟩) 0)

private theorem omega_stage_eps (u i : O) :
    (ω : O)^(veblenWith omegaPowerRange u i)=veblenWith omegaPowerRange u i := by
  by_cases uz : u=0
  · subst u
    simpa only [veblenWith_zero] using omega_range_eps i
  · have eq := veblenWith_veblenWith_of_lt omegaPowerRange_normal (pos_of_ne_zero uz) i
    rw [veblenWith_zero] at eq
    exact eq ▸ omega_range_eps (veblenWith omegaPowerRange u i)

noncomputable def omegaSourceTop (u a : O) : O := a^ω+a*(1+u)
noncomputable def omegaSourceBuffer (u : O) : O := if u=0 then 1 else 0
noncomputable def omegaSourceBuffered (u a : O) : O :=
  omegaWeightTop (1+u) (omegaSourceBuffer u) a

private theorem shifted_pos (u : O) : (0:O)<1+u := zero_lt_one.trans_le le_self_add

private theorem shifted_lt_epsilon {a u : O} (ea : (ω : O)^a=a) (ua : u<a) :
    (1:O)+u<a :=
  (ea ▸ isPrincipal_add_omega0_opow a : IsPrincipal (·+·) a)
    (one_lt_omega0.trans (omega_lt_of_epsilon ea)) ua

private theorem buffer_le_one (u : O) : omegaSourceBuffer u≤1 := by
  unfold omegaSourceBuffer
  split <;> simp

private theorem source_buffer_room (u : O) : 1<(1:O)+u ∨ omegaSourceBuffer u=1 := by
  by_cases h : u=0
  · exact Or.inr (by simp [omegaSourceBuffer,h])
  · exact Or.inl (lt_add_of_pos_right _ (pos_of_ne_zero h))

private theorem le_omega_cut {a : O} (ea : (ω : O)^a=a) (u : O) :
    a≤omegaSourceTop u a := (epsilon_lt_omega_power ea).le.trans le_self_add

private theorem omega_buffer_base (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    (R 1 a (a^ω+a+1) ↔ R 1 a (a^ω)) ∧
      (R 1 a (a^ω+a) ↔ R 1 a (a^ω)) := by
  have low := (epsilon_lt_omega_power ea).le
  have cap := original_omega_power_exact_row hR (b:=a^ω+(a+1)) ea
  have edge : R 1 (a^ω) (a^ω+a+1) := by
    rw [add_assoc]
    exact cap.mpr ⟨le_self_add,le_rfl⟩
  exact ⟨⟨fun h=>rowOne_between hR le_rfl low (le_self_add.trans le_self_add) h,
    fun h=>rowOne_transitive hR le_rfl h edge⟩,
    ⟨fun h=>rowOne_between hR le_rfl low le_self_add h,
    fun h=>rowOne_between hR le_rfl (low.trans le_self_add) le_self_add
      (rowOne_transitive hR le_rfl h edge)⟩⟩

theorem omega_source_offset_chart (hR : presents (· ≤ 1) true R) :
    SourceOffsetChart R 0 omegaSourceTop omegaSourceBuffered := by
  refine ⟨?_,fun ea _ u=>le_omega_cut ea u,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right (a^ω)).comp
      ((isNormal_mul_right (epsilon_pos ea)).comp (isNormal_add_right 1))
  · intro a u ea _ _
    exact (le_omega_cut ea u).trans le_self_add
  · intro a u ea _ _
    by_cases uz : u=0
    · subst u
      have H := omega_buffer_base hR ea
      simpa [omegaSourceBuffered,omegaWeightTop,omegaSourceBuffer,omegaSourceTop] using H.1.trans H.2.symm
    · simp [omegaSourceBuffered,omegaWeightTop,omegaSourceBuffer,omegaSourceTop,uz]
  · intro a u ea _ _
    have drop : omegaSourceBuffer u+a=a := by
      rw [←ea]
      exact add_omega0_opow (ea.symm ▸ (buffer_le_one u).trans_lt
        (one_lt_omega0.trans (omega_lt_of_epsilon ea)))
    simp only [omegaSourceBuffered,omegaWeightTop,omegaSourceTop,←add_assoc,add_assoc,
      mul_add,mul_one]
    rw [drop]
  · intro a u r ea ua ra
    have ha := (le_max_right 0 u).trans_lt ua
    rw [omegaSourceBuffered]
    rw [omega_weight_succ_iff hR ea (shifted_pos u) (shifted_lt_epsilon ea ha)
      (buffer_le_one u) (source_buffer_room u) ra]
    simp only [max_eq_right zero_le,omegaSourceBuffered]
    constructor
    · intro h p pa
      obtain ⟨d,dp,da,du,dr,de,re⟩ := h p pa
      exact ⟨d,dp,da,le_add_self.trans_lt du,dr,de,re⟩
    · intro h p pa
      obtain ⟨d,dp,da,du,dr,de,re⟩ := h p pa
      exact ⟨d,dp,da,shifted_lt_epsilon de du,dr,de,re⟩

/-- Exact positive source offsets, indexed by the number of offsets
after the first. In particular u=a reaches the first square offset. -/
theorem original_omega_source_phase (hR : presents (· ≤ 1) true R) {a u : O}
    (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (a^ω+a*(1+u)) ↔ a∈Set.range (veblenWith omegaPowerRange u) := by
  simpa only [omegaSourceTop,zero_add] using (omega_source_offset_chart hR).phase hR
    omegaPowerRange_normal (Or.inl (show (0:O)=0 from rfl))
    (fun v i=>by simpa only [zero_add] using omega_stage_eps v i)
    (fun {b} eb _=>by
      simpa only [omegaSourceTop,add_zero,mul_one,veblenWith_zero] using
        (omega_buffer_base hR eb).2.trans ((original_omega_power_iff hR eb).trans mem_omegaPowerRange_iff.symm))
    u a ea (epsilon_pos ea) ua

theorem original_omega_power_two_sources_iff (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (a^ω+a+a) ↔ omegaPowerRange a=a := by
  have H := original_omega_source_phase hR ea (show (1:O)≤a from Order.one_le_iff_pos.mpr (epsilon_pos ea))
  rw [veblenWith_one omegaPowerRange_normal,mem_range_deriv omegaPowerRange_normal] at H
  simpa only [mul_add,mul_one,add_assoc] using H

theorem omegaPowerRange_zero (hR : presents (· ≤ 1) true R) :
    omegaPowerRange 0=smallVeblenOrdinal := by
  have I := smallVeblen_least_original_omega_power hR
  have ep := omega_range_eps 0
  have bottom := I.2 ⟨ep,(original_omega_power_iff hR ep).mpr
    (mem_omegaPowerRange_iff.mp ⟨0,rfl⟩)⟩
  obtain ⟨i,eq⟩ := mem_omegaPowerRange_iff.mpr ((original_omega_power_iff hR I.1.1).mp I.1.2)
  exact le_antisymm ((omegaPowerRange_normal.monotone zero_le).trans_eq eq) bottom

noncomputable def omegaPowerNextMinimum : O := nfp omegaPowerRange 0

theorem omegaPowerNextMinimum_least (hR : presents (· ≤ 1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^ω+a+a)} omegaPowerNextMinimum := by
  have fp : omegaPowerRange omegaPowerNextMinimum=omegaPowerNextMinimum :=
    nfp_fp omegaPowerRange_normal 0
  have ep : (ω : O)^omegaPowerNextMinimum=omegaPowerNextMinimum :=
    fp ▸ omega_range_eps omegaPowerNextMinimum
  exact ⟨⟨ep,(original_omega_power_two_sources_iff hR ep).mpr fp⟩,
    fun a ha=>nfp_le_fp omegaPowerRange_normal.monotone zero_le
      ((original_omega_power_two_sources_iff hR ha.1).mp ha.2).le⟩

theorem smallVeblen_lt_omegaPowerNextMinimum (hR : presents (· ≤ 1) true R) :
    smallVeblenOrdinal<omegaPowerNextMinimum := by
  rw [←omegaPowerRange_zero hR]
  have fp : omegaPowerRange omegaPowerNextMinimum=omegaPowerNextMinimum :=
    nfp_fp omegaPowerRange_normal 0
  have E : (ω : O)^omegaPowerNextMinimum=omegaPowerNextMinimum :=
    fp ▸ omega_range_eps omegaPowerNextMinimum
  exact ((omegaPowerRange_normal.strictMono (epsilon_pos E)).trans_eq fp)

theorem omegaPowerNextMinimum_le_of_level_one (hR : presents (· ≤ 1) true R) {a : O}
    (ha : a∈level R 1) : omegaPowerNextMinimum≤a := by
  obtain ⟨ea,b,nb,reach⟩ := ha
  have ep : (ω : O)^a=a := ea
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have above := epsilon_omega_power_lt_next_epsilon ep eb ab
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have less := principal (principal above ab) ab
  exact (omegaPowerNextMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    ((epsilon_lt_omega_power ep).le.trans (le_self_add.trans le_self_add)) less.le reach⟩

theorem omegaPowerNextMinimum_le_of_iv6 {a : O} (h : iv6 a) : omegaPowerNextMinimum≤a := by
  obtain ⟨R,hR,H⟩ := h
  exact omegaPowerNextMinimum_le_of_level_one hR (H.1 1)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_source_phase
#print axioms LogicUnity.CrossRepo.original_omega_power_two_sources_iff

#print axioms LogicUnity.CrossRepo.omegaPowerNextMinimum_le_of_iv6
