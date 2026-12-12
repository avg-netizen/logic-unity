import LogicUnity.CrossRepo.PowerContextCarry

/-! The whole original finite nested family: all partner depths,
leading multiplicities, and ordinary source offset counts. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_shift : squarePhaseShift (1:O)=1 := by
  have nl : ¬ IsSuccLimit (1:O) := fun lim=> (Ordinal.one_lt_of_isSuccLimit lim).false
  simp [squarePhaseShift,nl]

private theorem offset_shift_cases (c : O) : squarePhaseShift c=0 ∨ squarePhaseShift c=1 := by
  unfold squarePhaseShift
  split <;> simp

/-- From the first boundary for a power, recover its entire ordinal
coefficient chart. The last carry uses the complete lower interval. -/
theorem power_ordinal_coefficients_of_seed (hR : presents (· ≤ 1) true R) (d : ℕ)
    (seed : ∀ {a : O}, (ω : O)^a=a → (R 1 a (nestedPower a d) ↔ Sd d (scale 0) a=a)) :
    ∀ c : O, 0<c → ∀ a : O, (ω : O)^a=a → c≤a →
      (R 1 a (nestedPower a d*c) ↔ coefficientTest (Sd d) (scale 0) c a) := by
  intro c cp a ea ca
  apply ordinal_coefficient_chart hR (good_all d) (calibrates 0)
    (floor:=0) (Y:=fun c b=>nestedPower b d*c) ?_ ?_ ?_ ?_ c cp a ea (epsilon_pos ea) ca
  · intro b eb
    exact isNormal_mul_right (nestedPower_pos_of_epsilon eb d)
  · intro b eb _ q qp
    have h := mul_le_mul_right (Order.one_le_iff_pos.mpr qp) (nestedPower b d)
    rw [mul_one] at h
    exact (epsilon_lt_nestedPower eb d).le.trans h
  · intro b eb _
    simpa only [mul_one] using seed eb
  · intro q qp ih b eb _ qb
    let C := PowerContext.hole d
    have top (x : O) : C.top q x=nestedPower x d*q := by simp [C,PowerContext.top,PowerContext.prefix]
    have F : max q C.floor=q := by simp [C,PowerContext.floor]
    have H := C.carry hR d qp (calibrationG (good_all d) (calibrates 0) q).1
      (offset_shift_cases q) (relative_coefficient_stage_eps (good_all d) (calibrates 0) q)
      (fun z=>z.1.symm ▸ one_shift)
      (fun {x} ex fx=>by
        rw [F] at fx
        rw [top]
        exact (ih ex (epsilon_pos ex) fx).trans (relative_coefficient_range (good_all d) (calibrates 0) q x))
      eb (F.symm ▸ qb)
    simpa only [top,mul_add,mul_one] using H

/-- Exact original reach to every finite power, not just up to the
quartic: the fixed points of the corresponding raw transformer. -/
theorem original_nested_power_boundary (hR : presents (· ≤ 1) true R) :
    ∀ d : ℕ, ∀ {a : O}, (ω : O)^a=a → (R 1 a (nestedPower a d) ↔ Sd d (scale 0) a=a) := by
  intro d
  induction d with
  | zero =>
    intro a ea
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    exact (rowOne_square_iff_gamma hR ea).trans mem_range_gamma
  | succ d ih =>
    intro a ea
    rw [←nestedPower_step a d]
    exact (power_ordinal_coefficients_of_seed hR d (fun e=>ih e)
      a (epsilon_pos ea) a ea le_rfl).trans
        (coefficient_test_self (good_all d) (calibrates 0) ea)

theorem original_all_ordinal_power_coefficients (hR : presents (· ≤ 1) true R) (d : ℕ)
    {a c : O} (ea : (ω : O)^a=a) (cp : 0<c) (ca : c≤a) :
    R 1 a (nestedPower a d*c) ↔ coefficientTest (Sd d) (scale 0) c a :=
  power_ordinal_coefficients_of_seed hR d (fun e=>original_nested_power_boundary hR d e) c cp a ea ca

noncomputable def finiteNestedLevel (d k : ℕ) : O→O := (Sd d)^[k] (scale 0)

private theorem finiteNested_cal (d k : ℕ) :
    Calibrates (finiteNestedLevel d k) ((B (d+1))^[k] (action 0)) := cal_level d k

theorem original_finite_weight_boundary (hR : presents (· ≤ 1) true R) (d : ℕ) {k : ℕ}
    (kp : 1≤k) {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedPower a d*(k:O)) ↔ finiteNestedLevel d k a=a := by
  have pk : (0:O)<(k:O) := by exact_mod_cast (show 0<k by omega)
  have ka := (natCast_lt_omega0 k).trans (omega_lt_of_epsilon ea)
  have h := original_all_ordinal_power_coefficients hR d ea pk ka.le
  simpa only [coefficientTest,if_neg (not_isSuccLimit_natCast (α:=O) k),Lv_nat,finiteNestedLevel] using h

private theorem leading_one_phase (hR : presents (· ≤ 1) true R) (d : ℕ)
    {a u : O} (ea : (ω : O)^a=a) (up : 0<u) (ua : u≤a) :
    R 1 a (nestedPower a d+a*u) ↔ a∈Set.range (veblenWith (finiteNestedLevel d 1) u) := by
  let f := finiteNestedLevel d 1
  have cal := finiteNested_cal d 1
  have base : ∀ {b : O}, (ω : O)^b=b →
      (R 1 b (nestedWeightTop d 1 1 b) ↔ b∈Set.range (veblenWith f 1)) := by
    intro b eb
    have E : nestedWeightTop d 1 1 b=nestedPower b d+b := by simp [nestedWeightTop]
    rw [E,veblenWith_one cal.normal,mem_range_deriv cal.normal]
    have H := original_nested_power_boundary hR d eb
    have ep := (presented_epsilon_power_row_iff hR eb d (c:=nestedPower b d+b)).mpr ⟨le_self_add,le_rfl⟩
    exact ⟨fun reach=>H.mp (rowOne_between hR le_rfl (epsilon_lt_nestedPower eb d).le le_self_add reach),
      fun fixed=>rowOne_transitive hR le_rfl (H.mpr fixed) ep⟩
  simpa only [nestedWeightTop,Nat.cast_one,mul_one] using
    first_weight_phase_iff hR d cal.normal (fun {b}=>cal.epsilon b) base u up a ea ua

private theorem wide_source_chart (hR : presents (· ≤ 1) true R) (d : ℕ) {k : ℕ} (hk : 1<k) :
    SourceOffsetChart R 0 (nestedWeightTop d k) (nestedWeightTop d k) := by
  refine ⟨?_,fun ea _ u=>nestedWeightTop_lower ea d hk.le u,
    fun ea _ _=>nestedWeightTop_lower ea d hk.le _,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    simpa only [nestedWeightTop,Function.comp_def] using
      (isNormal_add_right (nestedPower a d*(k:O))).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea _ _
    simp only [nestedWeightTop,mul_add,mul_one,add_assoc]
  · intro a u r ea ua ra
    simpa only [max_eq_right zero_le] using
      nested_weight_succ_iff hR d hk.le (Or.inl hk) ea ((le_max_right 0 u).trans_lt ua) ra

private theorem wide_phase (hR : presents (· ≤ 1) true R) (d : ℕ) {k : ℕ}
    (hk : 1<k) {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (nestedWeightTop d k u a) ↔
      a∈Set.range (veblenWith (finiteNestedLevel d k) (1+u)) := by
  have cal := finiteNested_cal d k
  have eps (v i : O) : (ω : O)^(veblenWith (finiteNestedLevel d k) (1+v) i)=
      veblenWith (finiteNestedLevel d k) (1+v) i := by
    apply cal.epsilon
    have H := veblenWith_veblenWith_of_lt cal.normal
      (show 0<(1:O)+v from zero_lt_one.trans_le le_self_add) i
    rwa [veblenWith_zero] at H
  exact (wide_source_chart hR d hk).phase hR cal.normal (Or.inr rfl) eps
    (fun {b} eb _=>by
      rw [nestedWeightTop,mul_zero,add_zero,veblenWith_one cal.normal,mem_range_deriv cal.normal]
      exact original_finite_weight_boundary hR d hk.le eb)
    u a ea (epsilon_pos ea) ua

noncomputable def finiteNestedRank (d m x : ℕ) : O→O :=
  veblenWith (finiteNestedLevel d (m+1)) (1+(x:O))

private theorem finite_nested_top (hR : presents (· ≤ 1) true R) (d m x : ℕ) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a d) m x) ↔ a∈Set.range (finiteNestedRank d m x) := by
  cases m with
  | zero =>
    have eq : (1:O)+(x:O)=((1+x:ℕ):O) := by simp only [Nat.cast_add,Nat.cast_one]
    have ua : (1:O)+(x:O)<a := eq.symm ▸
      (natCast_lt_omega0 (1+x)).trans (omega_lt_of_epsilon ea)
    simpa only [nestedTop,finiteNestedRank,Nat.zero_add] using
      leading_one_phase hR d ea (zero_lt_one.trans_le le_self_add) ua.le
  | succ m =>
    simpa only [nestedTop,finiteNestedRank,nestedWeightTop] using
      wide_phase hR d (k:=m+2) (by omega) ea ((natCast_lt_omega0 x).trans (omega_lt_of_epsilon ea)).le

private theorem from_gamma_eps {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0<a := veblen_pos.trans_eq g
  rw [←veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0:O)

private theorem finite_rank_eps (d m x : ℕ) (i : O) :
    (ω : O)^(finiteNestedRank d m x i)=finiteNestedRank d m x i := by
  apply (finiteNested_cal d (m+1)).epsilon
  have H := veblenWith_veblenWith_of_lt (finiteNested_cal d (m+1)).normal
    (show 0<(1:O)+(x:O) from zero_lt_one.trans_le le_self_add) i
  rwa [veblenWith_zero] at H

theorem original_all_signed_nested_iff (hR : presents (· ≤ 1) true R) (d m x : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) d m x a b) ↔ a∈Set.range (finiteNestedRank d m x) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,reach⟩
    exact (finite_nested_top hR d m x (from_gamma_eps g)).mp reach
  · rintro ⟨i,rfl⟩
    let a := finiteNestedRank d m x i
    have ea := finite_rank_eps d m x i
    have top := (finite_nested_top hR d m x ea).mpr
      (show a∈Set.range (finiteNestedRank d m x) from ⟨i,rfl⟩)
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    have first : a*a≤nestedPower a d := by
      rw [←sq]
      rcases Nat.eq_zero_or_pos d with rfl|dp
      · rfl
      · exact le_self_add.trans (epsilon_nestedPower_separated ea dp).le
    have below : a*a≤nestedTop a (nestedPower a d) m x := by
      cases m with
      | zero => exact first.trans le_self_add
      | succ k =>
        change a*a≤nestedPower a d*((k+2:ℕ):O)+a*(x:O)
        have one : (1:O)≤((k+2:ℕ):O) := by exact_mod_cast (show 1≤k+2 by omega)
        have B := mul_le_mul_right one (nestedPower a d)
        rw [mul_one] at B
        exact first.trans (B.trans le_self_add)
    exact ⟨mem_range_gamma.mp ((rowOne_square_iff_gamma hR ea).mp
      (rowOne_between hR le_rfl (square_lt ea).le below top)),top⟩

/-- Simultaneous least partners and the least source coincide with the
literal normal rank for every finite original signed nested diagram. -/
theorem original_all_signed_nested_bridge (hR : presents (· ≤ 1) true R) (d m x : ℕ) :
    let a := finiteNestedRank d m x 0
    HasRankRaw (gadgetLevelRows d (m+1) x) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) d m x a b} a ∧
      IsLeast {b : Fin (d+1)→O | SignedNestedGadgetAt (R 1) d m x a b}
        (fun i=>nestedPower a i) := by
  let a := finiteNestedRank d m x 0
  have raw : HasRankRaw (gadgetLevelRows d (m+1) x) a := raw_gadget_level d (m+1) x
  obtain ⟨b,sign⟩ := (original_all_signed_nested_iff hR d m x).mpr
    (show a∈Set.range (finiteNestedRank d m x) from ⟨0,rfl⟩)
  have canon := (presented_nested_signed_minimizer hR (by decide) (fun _ h=>h) sign.toNestedGadgetAt).1
  refine ⟨raw,⟨⟨_,sign⟩,?_⟩,⟨canon,?_⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (original_all_signed_nested_iff hR d m x).mp hz
    exact (isNormal_veblenWith (finiteNested_cal d (m+1)).normal _).monotone zero_le
  · intro z hz i
    exact (presented_nested_normalization hR (by decide) hz.toNestedGadgetAt).2.1 i

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_nested_power_boundary
#print axioms LogicUnity.CrossRepo.original_all_ordinal_power_coefficients
#print axioms LogicUnity.CrossRepo.original_all_signed_nested_bridge
