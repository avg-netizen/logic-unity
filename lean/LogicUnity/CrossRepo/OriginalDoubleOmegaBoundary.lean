import LogicUnity.CrossRepo.GenericEpsilonCoefficientChart

/-! Every finite lower-power interval above the first omega-power,
and the exact limit test at the doubled omega-power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.omegaTop {d D : ℕ} (C : PowerContext d D) (a : O) : O :=
  a^ω+C.prefix a

private noncomputable def omegaContextSource {D : ℕ} (C : PowerContext 0 D) (u a : O) : O :=
  C.omegaTop a+a*u

private theorem omega_context_extend {d D : ℕ} (C : PowerContext (d+1) D) (c a : O) :
    (C.extend c).omegaTop a=C.omegaTop a+nestedPower a d*c := by
  simp only [PowerContext.omegaTop,PowerContext.prefix,add_assoc]

private theorem prefix_sentinel_room {d D : ℕ} (C : PowerContext d D) {a : O}
    (ea : (ω : O)^a=a) (nonzero : C.floor≠0) : a+1≤C.prefix a := by
  induction C with
  | hole=>exact (nonzero rfl).elim
  | @extend d D C q ih =>
    by_cases q0 : q=0
    · have ne : C.floor≠0 := by
        intro C0
        apply nonzero
        simp [PowerContext.floor,q0,C0]
      simpa only [PowerContext.prefix,q0,mul_zero,add_zero] using ih ne
    · have aNext : a+1≤nestedPower a d := by
        rw [←Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (epsilon_lt_nestedPower ea d)
      have h := mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero q0)) (nestedPower a d)
      rw [mul_one] at h
      exact aNext.trans (h.trans le_add_self)

private theorem omega_context_source_chart (hR : presents (· ≤ 1) true R) {D : ℕ}
    (C : PowerContext 0 D) (ne : C.floor≠0) :
    SourceOffsetChart R C.floor (omegaContextSource C) (omegaContextSource C) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (epsilon_lt_omega_power ea).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (epsilon_lt_omega_power ea).le.trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    simp only [omegaContextSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have trace := PowerTail.protected hR (C.plug (.source u))
    have P : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at trace
    have room : a^ω+(a+1)≤omegaPolynomialTop (fun b=>C.prefix b+b*u) 0 a := by
      rw [omegaPolynomialTop,add_zero]
      exact add_le_add_right ((prefix_sentinel_room C ea ne).trans le_self_add) (a^ω)
    have H := omega_polynomial_succ_iff hR P ea fa (buf:=0) zero_le room ra
    simpa only [omegaPolynomialTop,omegaContextSource,PowerContext.omegaTop,add_zero,add_assoc] using H

private theorem range_self_diagonal {f : O→O} (hf : EpsilonBase f) (a : O) :
    a∈Set.range (veblenWith f a) ↔ diagonal f a=a := by
  constructor
  · rintro ⟨i,eq⟩
    have lo := left_le_veblenWith hf.normal hf.positive a 0
    have hi := ((isNormal_veblenWith hf.normal a).monotone (show (0:O) ≤ i from zero_le)).trans_eq eq
    exact le_antisymm hi lo
  · exact fun h=>⟨0,h⟩

private theorem epsilon_shift {a start : O} (ea : (ω : O)^a=a)
    (st : start=0 ∨ start=1) : start+a=a := by
  rcases st with rfl|rfl
  · exact zero_add a
  · exact one_add_of_omega0_le (omega_lt_of_epsilon ea).le

/-- Fill an arbitrary finite lower-power interval above the
omega-power, under any already calibrated positive normal base. -/
theorem PowerContext.omegaCarry (hR : presents (· ≤ 1) true R) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (C.floor=0 → f=omegaPowerRange) →
      (∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.omegaTop a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.omegaTop a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps empty base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.omegaTop a+a*a) ↔ diagonal f a=a
    by_cases z : C.floor=0
    · have H := original_omega_source_phase hR ea (u:=a) le_rfl
      rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,
        range_self_diagonal (epsilonBase_omegaPowerRange hR)] at H
      simpa only [PowerContext.omegaTop,C.prefix_eq_zero z,add_zero,empty z] using H
    · have H := (omega_context_source_chart hR C z).phase hR hf.normal st eps
        (fun {b} eb fb=>by simpa only [omegaContextSource,mul_zero,add_zero] using base eb fb)
        a a ea fa le_rfl
      simpa only [omegaContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps empty base a ea fa
    let Y (u b : O) := C.omegaTop b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).omegaTop x=C.omegaTop x := by
        rw [omega_context_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps (fun z=>empty (F.symm ▸ z))
        (fun {x} ex fx=>by simpa only [E] using base ex (F ▸ fx)) eb (F.symm ▸ fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v vp bv b eb fb vb
      have F : (C.extend v).floor=max C.floor v := rfl
      have E (x : O) : (C.extend v).omegaTop x=Y v x := omega_context_extend C v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift (generic_coefficient_stage_eps n hf v)
        (fun zero=>False.elim (vp.not_ge ((le_max_right C.floor v).trans_eq (F.symm.trans zero))))
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun c=>(epsilonBase_Lv n hf c).normal)
      (fun j _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf j))
      (floor:=C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>(epsilon_lt_omega_power eb).le.trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem original_omega_plus_finite_power (hR : presents (· ≤ 1) true R)
    (d : ℕ) {a : O} (ea : (ω : O)^a=a) :
    R 1 a (a^ω+nestedPower a d) ↔ Sd d omegaPowerRange a=a := by
  let C := PowerContext.hole d
  have top (b : O) : C.omegaTop b=b^ω := by simp [C,PowerContext.omegaTop,PowerContext.prefix]
  have Eps (u i : O) : (ω : O)^(veblenWith omegaPowerRange u i)=veblenWith omegaPowerRange u i := by
    by_cases uz : u=0
    · subst u
      rw [veblenWith_zero]
      exact (cal_level 0 1).epsilon _ ((mem_omegaPowerRange_iff.mp ⟨i,rfl⟩) 0)
    · have h := veblenWith_veblenWith_of_lt omegaPowerRange_normal (pos_of_ne_zero uz) i
      rw [veblenWith_zero] at h
      exact (epsilonBase_omegaPowerRange hR).epsilon _ h
  have H := C.omegaCarry hR d (epsilonBase_omegaPowerRange hR) (Or.inl (show (0:O)=0 from rfl))
    (fun u i=>by simpa only [zero_add] using Eps u i) (fun _=>rfl)
    (fun {b} eb _=>by
      rw [top,veblenWith_zero]
      exact (original_omega_power_iff hR eb).trans mem_omegaPowerRange_iff.symm)
    ea (epsilon_pos ea)
  rwa [top] at H

/-- Exact doubled omega-power boundary: common fixed points of every
finite transformer over the first infinite-power enumeration. -/
theorem original_double_omega_power_iff (hR : presents (· ≤ 1) true R)
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (a^ω+a^ω) ↔ ∀ d : ℕ, Sd d omegaPowerRange a=a := by
  let M := (isNormal_add_right (a^ω)).comp
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea)))
  have lo : a≤a^ω := (epsilon_lt_omega_power ea).le
  constructor
  · intro reach d
    exact (original_omega_plus_finite_power hR d ea).mp
      (rowOne_between hR le_rfl (lo.trans le_self_add)
        (M.monotone (natCast_lt_omega0 (d+2)).le) reach)
  · intro fixed
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    have above : a<a^ω+a^ω := (epsilon_lt_omega_power ea).trans_le le_self_add
    apply rowOne_right_at_limit hR le_rfl above
      (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xu
    obtain ⟨q,qω,xq⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp qω
    have upper : a^ω+a^(n:O)≤a^ω+nestedPower a n :=
      M.monotone (by exact_mod_cast (show n≤n+2 by omega))
    exact rowOne_between hR le_rfl ax (xq.le.trans upper)
      ((original_omega_plus_finite_power hR n ea).mpr (fixed n))

noncomputable def doubleOmegaPowerRange : O→O := derivFamily (fun d : ℕ=>Sd d omegaPowerRange)

theorem doubleOmegaPowerRange_normal : IsNormal doubleOmegaPowerRange := isNormal_derivFamily _

/-- Genuine next minimum, obtained as a common fixed-point enumeration
over the first infinite-power base. -/
theorem least_original_double_omega_power (hR : presents (· ≤ 1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^ω+a^ω)} (doubleOmegaPowerRange 0) := by
  have N (d : ℕ) : IsNormal (Sd d omegaPowerRange) := by
    have h := epsilonBase_Lv d (epsilonBase_omegaPowerRange hR) ((0:O)+1)
    rw [Lv_succ,Lv_zero] at h
    exact h.normal
  have E (a : O) : a∈Set.range doubleOmegaPowerRange ↔ ∀ d : ℕ, Sd d omegaPowerRange a=a :=
    mem_range_derivFamily N
  have fixe := (E _).mp ⟨0,rfl⟩
  have eps := (epsilonBase_omegaPowerRange hR).epsilon _
    (Sd_fixed_implies_base_fixed 0 (epsilonBase_omegaPowerRange hR) (fixe 0))
  refine ⟨⟨eps,(original_double_omega_power_iff hR eps).mpr fixe⟩,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (E a).mpr ((original_double_omega_power_iff hR ha.1).mp ha.2)
  exact doubleOmegaPowerRange_normal.monotone zero_le

theorem omegaPowerNextMinimum_lt_doubleOmegaPowerRange (hR : presents (· ≤ 1) true R) :
    omegaPowerNextMinimum < doubleOmegaPowerRange 0 := by
  obtain ⟨ep,reach⟩ := (least_original_double_omega_power hR).1
  have diag := ((original_double_omega_power_iff hR ep).mp reach) 0
  change veblenWith omegaPowerRange (doubleOmegaPowerRange 0) 0=doubleOmegaPowerRange 0 at diag
  have pf := (epsilonBase_omegaPowerRange hR).positive
  have h := veblenWith_zero_strictMono omegaPowerRange_normal pf
    (one_lt_omega0.trans (omega_lt_of_epsilon ep))
  dsimp only at h
  rw [veblenWith_one omegaPowerRange_normal,deriv_zero_right,diag] at h
  exact h

theorem doubleOmegaPowerMinimum_le_of_level_one (hR : presents (· ≤ 1) true R) {a : O}
    (ha : a∈level R 1) : doubleOmegaPowerRange 0≤a := by
  obtain ⟨ea,b,nb,reach⟩ := ha
  have ep : (ω : O)^a=a := ea
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have above := epsilon_omega_power_lt_next_epsilon ep eb ab
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have less := principal above above
  exact (least_original_double_omega_power hR).2 ⟨ep,rowOne_between hR le_rfl
    ((epsilon_lt_omega_power ep).le.trans le_self_add) less.le reach⟩

theorem doubleOmegaPowerMinimum_le_of_iv6 {a : O} (h : iv6 a) : doubleOmegaPowerRange 0≤a := by
  obtain ⟨R,hR,H⟩ := h
  exact doubleOmegaPowerMinimum_le_of_level_one hR (H.1 1)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_plus_finite_power
#print axioms LogicUnity.CrossRepo.original_double_omega_power_iff

#print axioms LogicUnity.CrossRepo.doubleOmegaPowerMinimum_le_of_iv6

#print axioms LogicUnity.CrossRepo.omegaPowerNextMinimum_lt_doubleOmegaPowerRange
