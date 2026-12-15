import LogicUnity.CrossRepo.ClosedTypesHoward
import LogicUnity.CrossRepo.TransfiniteClosedTypesGain

/-! **The row-one reach test for transfinite closed types**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-TRANSFINITE-CLOSED-TYPES-draft.md`).

`type_iff`: for every ordinal `α` and every epsilon number `a` with `α < a`,

  `R₁(a, a^a·(1+α)) ↔ a ∈ range F_α`        (`F_α = TF α`).

For finite `α = k` this is A-R1016's `closed_iff` (`1+k = k+1`). The successor step is
A-R1016's `self_next` with the coefficient `M` allowed to be any ordinal below `a`
(`self_next_gen`: the carry needs only `M < a`, never `M < ω`); the limit step is
continuity of `c ↦ a^a·c`.

* `diag_iff`: `R₁(a, a^(a+1)) ↔ F_a(0) = a`, i.e. the diagonal reach test.
* `f0_isLeast`: `F_α(0)` is the least epsilon `x > α` with `R₁(x, x^x·(1+α))`
  (when `α < F_α(0)`).
* `Lv_one_isLeast`: `Lv₁` (least fixed point of `α ↦ F_α(0)`) is the least epsilon
  `x` with `R₁(x, x^(x+1))`.
* `towerMinimum_two_diag`, `Lv_one_lt_howard`: `Lv₁ ≤ towerMinimum 2 < howardThreshold`. -/
namespace LogicUnity.CrossRepo.TransfiniteClosedTypesReach

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy
open LogicUnity.CrossRepo.TransfiniteCarry LogicUnity.CrossRepo.TransfiniteContexts
open LogicUnity.CrossRepo.ClosedTypesHowardScale LogicUnity.CrossRepo.ClosedTypesHowardCarry
open LogicUnity.CrossRepo.Gain2ClosedTypes LogicUnity.CrossRepo.TransfiniteClosedTypes
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (Lv_one_fixed Lv_one_least)
/-- The least fixed point of `α ↦ F_α(0)` (`Lv 1 0`). -/
noncomputable abbrev Lv₁ : Ordinal.{0} := LogicUnity.CrossRepo.TransfiniteClosedTypesGain.Lv 1 0
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_lt_eps' {a : O} (ea : (ω:O)^a=a) : (1:O)<a :=
  one_lt_omega0.trans (omega_lt_of_epsilon ea)

private theorem not_lim_succ' (q : O) : ¬IsSuccLimit (q+1) := by
  rw [←Order.succ_eq_add_one]
  exact fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

/-- **The diagonal above `a^a·M`, for any coefficient `0 < M < a`.** A-R1016's
`self_next` with `M < ω` replaced by `M < a`, and the base test needed only above `M`. -/
theorem self_next_gen (hR : presents (· ≤ 1) true R) {M : O} (Mp : 0<M)
    {F G : O → O} (cal : Calibrates F G) (vals : ∀ i,(ω:O)^(F i)=F i)
    (base : ∀ {b : O},(ω:O)^b=b → M<b → (R 1 b (sp b*M)↔b∈Set.range F))
    {a : O} (ea : (ω:O)^a=a) (Ma : M<a) :
    R 1 a (sp a*(M+1))↔∀ δ<a,D δ F a=a := by
  let K := selfContexts (R:=R) hR M Mp
  have eps : ∀ u i,(ω:O)^(veblenWith F (0+u) i)=veblenWith F (0+u) i := by
    intro u x
    rw [zero_add]
    by_cases uz : u=0
    · subst u
      rw [veblenWith_zero]
      exact vals x
    · have h := veblenWith_veblenWith_of_lt cal.normal (pos_of_ne_zero uz) x
      rw [veblenWith_zero] at h
      exact cal.epsilon _ h
  have carry : ∀ j<a,(R 1 a (sp a*M+a^(2+j))↔Test j F a) := by
    intro j ja
    have adm : K.Adm (fun b=>sp b*M) (max M j) j :=
      .inr ⟨[],List.Pairwise.nil,fun _ h=>by simp at h,le_max_left _ _,le_max_right _ _,
        by funext b; simp [sumL]⟩
    exact carry_all hR K j adm cal (start:=0) (.inl rfl) eps (fun c=>c.elim)
      (fun {b} eb fb=>by rw [veblenWith_zero]; exact base eb ((le_max_left _ _).trans_lt fb)) ea
      (max_lt Ma ja) ja
  have la := epsilon_is_limit ea
  let N : O → O := fun i=>sp a*M+a^(2+i)
  have NN : IsNormal N :=
    (isNormal_add_right _).comp ((isNormal_opow (one_lt_eps' ea)).comp (isNormal_add_right 2))
  have top : N a=sp a*(M+1) := by
    have two : (2:O)+a=a := add_absorp (b:=1) (by rw [opow_one]; exact natCast_lt_omega0 2)
      (by rw [opow_one]; exact (omega_lt_of_epsilon ea).le)
    simp only [N,two,← sp_eq ea,mul_add,mul_one]
  have lowN (i : O) : a≤N i := by
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr Mp) (sp a)
    rw [mul_one] at B
    exact (source_lt_sp ea).le.trans (B.trans le_self_add)
  rw [←top]
  constructor
  · intro reach δ hδ
    have hs := la.isSuccPrelimit.succ_lt hδ
    rw [Order.succ_eq_add_one] at hs
    have r := rowOne_between hR le_rfl (lowN _) (NN.monotone hs.le) reach
    have t := (carry (δ+1) hs).mp r
    rw [test_fixed (not_lim_succ' δ),D_succ,Sx_fixed_iff (good_depth δ) cal] at t
    have one := t.2 1 (one_lt_eps' ea)
    rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
  · intro fixed
    have lm := NN.map_isSuccLimit la
    have strict : a<N a := (lowN 1).trans_lt (NN.strictMono (one_lt_eps' ea))
    apply rowOne_right_at_limit hR le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d ad dj
    obtain ⟨i,hi,di⟩ := (NN.lt_iff_exists_lt la).mp dj
    have r := (carry i hi).mpr (test_of_fixed (fixed i hi))
    exact rowOne_between hR le_rfl ad di.le r

theorem one_add_lt {α a : O} (ea : (ω:O)^a=a) (αa : α<a) : 1+α<a :=
  isPrincipal_add_omega0_opow a (by rw [ea]; exact one_lt_eps' ea) (by rw [ea]; exact αa)
    |>.trans_eq ea

theorem one_add_lt_limit {l β : O} (hl : IsSuccLimit l) (hβ : β<l) : 1+β<l := by
  rcases lt_or_ge β ω with h|h
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    have e : (1:O)+n = ((1+n : ℕ) : O) := by push_cast; rfl
    rw [e]
    exact (natCast_lt_omega0 _).trans_le (omega0_le_of_isSuccLimit hl)
  · rwa [one_add_of_omega0_le h]

/-- **The reach test for transfinite closed types.** -/
theorem type_iff (hR : presents (· ≤ 1) true R) (α : O) :
    ∀ {a : O},(ω:O)^a=a → α<a → (R 1 a (sp a*(1+α))↔a∈Set.range (TF α)) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro a ea _
    rw [add_zero,mul_one,sp_eq ea,self_power_iff hR ea,TF_zero]
    change _↔a∈Set.range Gain2Calibration.F0
    rw [Gain2Calibration.mem_range_F0]
    exact ⟨fun h=>⟨ea,h⟩,fun h=>h.2⟩
  | add_one α ih =>
    intro a ea αa
    have Ma : 1+α<a := one_add_lt ea ((lt_add_one α).trans αa)
    have H := self_next_gen hR (M:=1+α) (zero_lt_one.trans_le le_self_add) (TF_cal α) (TF_eps α)
      (fun {b} eb Mb => ih eb ((le_add_self : α ≤ 1+α).trans_lt Mb)) ea Ma
    rw [← add_assoc,H,range_TF_succ,ClosedOver]
    exact ⟨fun h=>⟨ea,h⟩,fun h=>h.2⟩
  | limit l hl ih =>
    intro a ea la
    have wl : ω ≤ l := omega0_le_of_isSuccLimit hl
    rw [one_add_of_omega0_le wl,range_TF_limit hl]
    let N : O → O := fun c=>sp a*c
    have NN : IsNormal N := isNormal_mul_right (opow_pos _ omega0_pos)
    have lowN (c : O) (hc : 1≤c) : a≤N c := by
      have B := mul_le_mul_right hc (sp a)
      rw [mul_one] at B
      exact (source_lt_sp ea).le.trans B
    constructor
    · intro reach β hβ
      refine (ih β hβ ea (hβ.trans la)).1 (rowOne_between hR le_rfl (lowN _ le_self_add)
        (NN.monotone ?_) reach)
      exact (one_add_lt_limit hl hβ).le
    · intro all
      have lm := NN.map_isSuccLimit hl
      have strict : a<N l := (lowN 1 le_rfl).trans_lt (NN.strictMono (one_lt_omega0.trans_le wl))
      apply rowOne_right_at_limit hR le_rfl strict
        (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
      intro d ad dl
      obtain ⟨c,cl,dc⟩ := (NN.lt_iff_exists_lt hl).mp dl
      have r := (ih c cl ea (cl.trans la)).2 (all c cl)
      exact rowOne_between hR le_rfl ad (dc.le.trans (NN.monotone le_add_self)) r

/-- `F_k` agrees with the finite case: `R₁(a, a^a·(1+k))` for `k < a` is A-R1016's test. -/
theorem type_iff_opow (hR : presents (· ≤ 1) true R) (α : O) {a : O} (ea : (ω:O)^a=a)
    (αa : α<a) : R 1 a (a^a*(1+α))↔a∈Set.range (TF α) := by
  rw [← sp_eq ea]; exact type_iff hR α ea αa

/-- **The diagonal reach test:** `R₁(a, a^a·a)` iff `a` is a fixed point of `α ↦ F_α(0)`. -/
theorem diag_iff (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (sp a*a)↔f0 a=a := by
  have la := epsilon_is_limit ea
  rw [fixed_iff_mem_range_self,range_TF_limit la]
  let N : O → O := fun c=>sp a*c
  have NN : IsNormal N := isNormal_mul_right (opow_pos _ omega0_pos)
  have lowN (c : O) (hc : 1≤c) : a≤N c := by
    have B := mul_le_mul_right hc (sp a)
    rw [mul_one] at B
    exact (source_lt_sp ea).le.trans B
  constructor
  · intro reach β hβ
    exact (type_iff hR β ea hβ).1 (rowOne_between hR le_rfl (lowN _ le_self_add)
      (NN.monotone (one_add_lt_limit la hβ).le) reach)
  · intro all
    have lm := NN.map_isSuccLimit la
    have strict : a<N a := (lowN 1 le_rfl).trans_lt (NN.strictMono (one_lt_eps' ea))
    apply rowOne_right_at_limit hR le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d ad dl
    obtain ⟨c,cl,dc⟩ := (NN.lt_iff_exists_lt la).mp dl
    have r := (type_iff hR c ea cl).2 (all c cl)
    exact rowOne_between hR le_rfl ad (dc.le.trans (NN.monotone le_add_self)) r

theorem diag_iff_opow (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(a+1))↔f0 a=a := by
  rw [opow_add,opow_one,← sp_eq ea]; exact diag_iff hR ea

private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _

/-- **`F_α(0)` is the least epsilon `x > α` reaching `x^x·(1+α)`** (when `α < F_α(0)`). -/
theorem f0_isLeast {α : O} (h : α<f0 α) :
    IsLeast {x : O | (ω:O)^x=x ∧ α<x ∧ Q 1 x (x^x*(1+α))} (f0 α) := by
  refine ⟨⟨TF_eps α 0,h,(type_iff_opow hQ α (TF_eps α 0) h).2 (f0_mem α)⟩,?_⟩
  rintro x ⟨ex,αx,hx⟩
  obtain ⟨b,rfl⟩ := (type_iff_opow hQ α ex αx).1 hx
  exact TF_zero_le α b

/-- **The least fixed point of `α ↦ F_α(0)` is the least epsilon reaching `x^(x+1)`.** -/
theorem Lv_one_isLeast : IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (x^(x+1))} Lv₁ := by
  have e : (ω:O)^Lv₁=Lv₁ := by
    have := TF_eps Lv₁ 0
    change (ω:O)^(f0 Lv₁)=f0 Lv₁ at this
    rwa [Lv_one_fixed] at this
  refine ⟨⟨e,(diag_iff_opow hQ e).2 Lv_one_fixed⟩,?_⟩
  rintro x ⟨ex,hx⟩
  exact Lv_one_least ((diag_iff_opow hQ ex).1 hx)

/-- **`towerMinimum 2` is a diagonal point.** -/
theorem towerMinimum_two_diag : f0 (towerMinimum 2)=towerMinimum 2 := by
  have T := towerMinimum_least 2
  set t := towerMinimum 2
  have et : (ω:O)^t=t := T.1.1
  have tp := Proofs.N61.epsilon_pos et
  have hit : Q 1 t (bandTower t 2) := T.1.2
  have form : bandTower t 2=(ω:O)^(ω:O)^((ω:O)^(ω:O)^(t+1)) := rfl
  have tt : t+t<(ω:O)^(ω:O)^(t+1) := by
    have h1 : t+t<(ω:O)^(t+1) := by
      rw [opow_add,opow_one,et]
      have h := (isNormal_mul_right tp).strictMono
        (show (2:O)<ω from natCast_lt_omega0 2)
      rwa [show (2:O)=1+1 by norm_num,mul_add,mul_one] at h
    exact h1.trans_le (right_le_opow _ one_lt_omega0)
  have kslt : ks t<(ω:O)^((ω:O)^(ω:O)^(t+1)) :=
    (isNormal_opow one_lt_omega0).strictMono tt
  have tlt : t<(ω:O)^((ω:O)^(ω:O)^(t+1)) := (a_lt_ks et).trans kslt
  have e : sp t*t=(ω:O)^(ks t+t) := by
    rw [opow_add,et]; rfl
  have up : sp t*t≤bandTower t 2 := by
    rw [form,e]
    exact ((isNormal_opow one_lt_omega0).strictMono
      (isPrincipal_add_omega0_opow _ kslt tlt)).le
  have B := mul_le_mul_right (Order.one_le_iff_pos.mpr tp) (sp t)
  rw [mul_one] at B
  exact (diag_iff hQ et).1 (rowOne_between hQ le_rfl ((source_lt_sp et).le.trans B) up hit)

theorem towerMinimum_two_mem_TF {α : O} (hα : α≤towerMinimum 2) :
    towerMinimum 2∈Set.range (TF α) :=
  range_TF_anti hα ((fixed_iff_mem_range_self _).1 towerMinimum_two_diag)

/-- **Level 1 lies below `towerMinimum 2`, hence below BHO.** -/
theorem Lv_one_le_towerMinimum : Lv₁≤towerMinimum 2 := Lv_one_least towerMinimum_two_diag

theorem Lv_one_lt_howard : Lv₁<howardThreshold :=
  Lv_one_le_towerMinimum.trans_lt ((towerMinimum_strictMono (show 2<3 by norm_num)).trans_le
    (Ordinal.le_iSup towerMinimum 3))

end LogicUnity.CrossRepo.TransfiniteClosedTypesReach

#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.self_next_gen
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.type_iff
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.diag_iff_opow
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.f0_isLeast
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.Lv_one_isLeast
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.towerMinimum_two_diag
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesReach.Lv_one_lt_howard
