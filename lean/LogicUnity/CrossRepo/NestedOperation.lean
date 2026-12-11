import LogicUnity.CrossRepo.OriginalAllFiniteNested
import LogicUnity.TrackA.MixedAllLevels

/-! Literal Qi fundamental sequences and original additive reflection at the
first limit coefficient, uniformly in the finite power of the target. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- Epsilon sources reaching the indicated coefficient of their own finite power. -/
def nestedCoefficientSources (R : Rows) (d : ℕ) (c : O) : Set O :=
  {a | (ω : O)^a = a ∧ R 1 a (nestedPower a d * c)}

noncomputable def finiteCoefficientMinimum (d k : ℕ) : O :=
  veblenWith (finiteNestedLevel d k) 1 0

private theorem finiteCoefficientMinimum_fixed (d k : ℕ) :
    finiteNestedLevel d k (finiteCoefficientMinimum d k) = finiteCoefficientMinimum d k := by
  have normal : IsNormal (finiteNestedLevel d k) := (cal_level d k).normal
  rw [finiteCoefficientMinimum, veblenWith_one normal, deriv_zero_right]
  exact nfp_fp normal 0

private theorem finiteCoefficientMinimum_le {d k : ℕ} {a : O}
    (ha : finiteNestedLevel d k a = a) : finiteCoefficientMinimum d k ≤ a := by
  have normal : IsNormal (finiteNestedLevel d k) := (cal_level d k).normal
  rw [finiteCoefficientMinimum, veblenWith_one normal, deriv_zero_right]
  exact nfp_le_fp normal.monotone zero_le ha.le

theorem finiteCoefficientMinimum_mono (d : ℕ) : Monotone (finiteCoefficientMinimum d) := by
  apply monotone_nat_of_le_succ
  intro k
  apply finiteCoefficientMinimum_le
  have hf := finiteCoefficientMinimum_fixed d (k+1)
  rw [finiteNestedLevel, Function.iterate_succ_apply'] at hf
  exact (good_all d).down (cal_level d k) _ hf

theorem original_finite_coefficient_minimum (hR : presents (· ≤ 1) true R)
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (nestedCoefficientSources R d (k:O)) (finiteCoefficientMinimum d k) := by
  have hf := finiteCoefficientMinimum_fixed d k
  have ea := (cal_level d k).epsilon _ hf
  exact ⟨⟨ea, (original_finite_weight_boundary hR d hk ea).mpr hf⟩,
    fun a ha => finiteCoefficientMinimum_le ((original_finite_weight_boundary hR d hk ha.1).mp ha.2)⟩

/-- The right limit in the original row is exactly the intersection of the
domains of the finite dyadic approximations appearing in the raw sequence. -/
theorem original_dyadic_coefficient_intersection (hR : presents (· ≤ 1) true R) (d : ℕ) :
    nestedCoefficientSources R d ω = ⋂ m : ℕ, nestedCoefficientSources R d ((2^(m+1):ℕ):O) := by
  ext a
  rw [Set.mem_iInter]
  let p := nestedPower a d
  constructor
  · rintro ⟨ea, reach⟩ m
    have N := isNormal_mul_right (nestedPower_pos_of_epsilon ea d)
    have one : (1:O) ≤ ((2^(m+1):ℕ):O) := by
      exact_mod_cast (show 1 ≤ 2^(m+1) from Nat.one_le_two_pow)
    have low : a ≤ p * ((2^(m+1):ℕ):O) := by
      calc a ≤ p := (epsilon_lt_nestedPower ea d).le
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * ((2^(m+1):ℕ):O) := N.monotone one
    exact ⟨ea, rowOne_between hR le_rfl low (N.monotone (natCast_lt_omega0 _).le) reach⟩
  · intro all
    have ea : (ω : O)^a = a := (all 0).1
    have N := isNormal_mul_right (nestedPower_pos_of_epsilon ea d)
    have above : a < p * ω := by
      calc a < p := epsilon_lt_nestedPower ea d
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * ω := N.monotone one_lt_omega0.le
    have limit := N.map_isSuccLimit isSuccLimit_omega0
    refine ⟨ea, ?_⟩
    apply rowOne_right_at_limit hR le_rfl above
      (fun _ h => limit.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bω
    obtain ⟨j, jω, bj⟩ := (N.lt_iff_exists_lt isSuccLimit_omega0).mp bω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp jω
    have bound : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans (by rw [pow_succ]; omega)
    exact rowOne_between hR le_rfl ab (bj.le.trans (N.monotone (Nat.cast_le.mpr bound))) (all n).2

theorem original_omega_coefficient_minimum (hR : presents (· ≤ 1) true R) (d : ℕ) :
    IsLeast (nestedCoefficientSources R d ω) (B (d+2) (action 0) 0) := by
  have common := P_least_common d
  have eps : (ω : O)^(B (d+2) (action 0) 0) = B (d+2) (action 0) 0 :=
    (cal_level d 0).epsilon _ (common.1 0)
  have chart {a : O} (ea : (ω : O)^a = a) :
      R 1 a (nestedPower a d * ω) ↔ ∀ j < ω, Lv (Sd d) (scale 0) j a = a :=
    (original_all_ordinal_power_coefficients hR d ea omega0_pos (omega_lt_of_epsilon ea).le).trans
      (by simpa only [coefficientTest, if_pos isSuccLimit_omega0] using
        (range_Lv_limit (good_all d) (calibrates 0) (z:=a) isSuccLimit_omega0))
  refine ⟨⟨eps, (chart eps).mpr ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hj
    rw [Lv_nat]
    exact common.1 n
  · intro a ha
    rw [P_eq_Lv]
    exact (Lv_least_common (good_all d) (calibrates 0) isSuccLimit_omega0).2 ((chart ha.1).mp ha.2)

/-- Iterating the marker action supplies the value of each open child. -/
noncomputable def openMarkerValue (d k : ℕ) : O := ((B (d+1))^[k] (action 0)) 0

private theorem openMarkerValue_fixed (d k : ℕ) :
    finiteNestedLevel d k (openMarkerValue d (k+1)) = openMarkerValue d (k+1) := by
  rw [openMarkerValue, Function.iterate_succ_apply']
  exact (good_all d).fixT (cal_level d k) 0

theorem openMarkerValue_bounds (d k : ℕ) :
    finiteCoefficientMinimum d k ≤ openMarkerValue d (k+1) ∧
      openMarkerValue d (k+1) < finiteCoefficientMinimum d (k+1) := by
  refine ⟨finiteCoefficientMinimum_le (openMarkerValue_fixed d k), ?_⟩
  let g := (B (d+1))^[k+1] (action 0)
  have C := cal_level d (k+1)
  have fix := finiteCoefficientMinimum_fixed d (k+1)
  have pos : 0 < finiteCoefficientMinimum d (k+1) :=
    C.positive.trans_le (fix ▸ C.normal.monotone zero_le)
  have value_le : Hier g 1 0 ≤ finiteCoefficientMinimum d (k+1) :=
    (C.nextFixed 0).2 ⟨pos, fix⟩
  have twice : g (g 0) ≤ Hier g 1 0 := by
    rw [Hier_one]
    exact Ordinal.le_iSup (fun n : ℕ => g^[n] 0) 2
  exact (C.expansive (g 0)).trans_le (twice.trans value_le)

private theorem open_marker_rank (d k : ℕ) :
    HasRankRaw (atUnit .nil .nil (markerSeq (d+1) (k+1) .nil)).rows (openMarkerValue d (k+1)) := by
  have h := raw_markerSeq .nil .nil .nil (d+1) (k+1)
  change HasRankRaw _ ((0:O) + ω^ω^(openMarkerValue d (k+1))) at h
  have eps := (cal_level d k).epsilon _ (openMarkerValue_fixed d k)
  simpa only [zero_add, eps] using h

private theorem omega_marker_steps (d : ℕ) :
    Raw.case (openRowsD d [1]) = .limit ∧
      ∀ m, Raw.E (openRowsD d [1]) m = some (atUnit .nil .nil (markerSeq (d+1) (2^m) .nil)).rows := by
  have H := flat_to_markerSeq .nil .nil (d+1)
  exact ⟨H.2.2.1, H.2.2.2⟩

private theorem positive_veblen_epsilon {f g : O → O} (C : Calibrates f g)
    {j : O} (hj : 0 < j) (i : O) : (ω : O)^(veblenWith f j i) = veblenWith f j i := by
  apply C.epsilon
  have H := veblenWith_veblenWith_of_lt C.normal hj i
  rwa [veblenWith_zero] at H

private theorem square_omega_tail_range (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a = a) {k : ℕ} (hk : 1 ≤ k) :
    R 1 a (nestedPower a 0 * (k:O) + a * ω) ↔
      a ∈ Set.range (veblenWith (finiteNestedLevel 0 k) ω) := by
  have C : Calibrates (finiteNestedLevel 0 k) ((B (0+1))^[k] (action 0)) := cal_level 0 k
  by_cases k1 : k = 1
  · subst k
    simp only [Nat.cast_one, mul_one]
    have base {b : O} (eb : (ω : O)^b = b) :
        R 1 b (nestedWeightTop 0 1 1 b) ↔ b ∈ Set.range (veblenWith (finiteNestedLevel 0 1) 1) := by
      have B := original_finite_weight_boundary hR 0 le_rfl eb
      rw [nestedWeightTop, Nat.cast_one, mul_one, mul_one,
        veblenWith_one C.normal, mem_range_deriv C.normal]
      rw [Nat.cast_one,mul_one] at B
      have tail := (presented_epsilon_power_row_iff hR eb 0).mpr
        ⟨le_self_add, le_rfl⟩
      exact ⟨fun reach => B.mp (rowOne_between hR le_rfl (epsilon_lt_nestedPower eb 0).le le_self_add reach),
        fun fixed => rowOne_transitive hR le_rfl (B.mpr fixed) tail⟩
    simpa only [nestedWeightTop, Nat.cast_one, mul_one] using
      first_weight_phase_iff hR 0 C.normal (fun {b} => C.epsilon b) base ω omega0_pos a ea
        (omega_lt_of_epsilon ea).le
  · let P := PowerContext.hole 0
    have floor : max (k:O) P.floor = (k:O) := by simp [P, PowerContext.floor]
    have top (u b : O) : P.sourceTop (k:O) u b = nestedPower b 0 * (k:O) + b*u := by
      simp [P, PowerContext.sourceTop, PowerContext.top, PowerContext.prefix]
    have kp : (0:O) < (k:O) := by exact_mod_cast (show 0 < k by omega)
    have wide : (1:O) < (k:O) := by exact_mod_cast (show 1 < k by omega)
    have base {b : O} (eb : (ω : O)^b = b) :
        R 1 b (P.sourceTop (k:O) 0 b) ↔ b ∈ Set.range (veblenWith (finiteNestedLevel 0 k) 1) := by
      rw [top, mul_zero, add_zero, veblenWith_one C.normal, mem_range_deriv C.normal]
      exact original_finite_weight_boundary hR 0 hk eb
    have H := (P.source_chart hR kp (Or.inl wide)).phase hR C.normal (Or.inr rfl)
      (fun u i => positive_veblen_epsilon C (zero_lt_one.trans_le (le_self_add : (1:O) ≤ 1+u)) i)
      (fun {b} eb _ => base eb) ω a ea
      (floor.symm ▸ (natCast_lt_omega0 k).trans (omega_lt_of_epsilon ea))
      (omega_lt_of_epsilon ea).le
    simpa only [top, one_add_of_omega0_le (le_rfl : (ω:O) ≤ ω)] using H

private theorem successor_power_finite_tail_iff (hR : presents (· ≤ 1) true R)
    (d k : ℕ) (hk : 1 ≤ k) (n : ℕ) {a : O} (ea : (ω : O)^a = a) :
    R 1 a (nestedPower a (d+1) * (k:O) + nestedPower a d * (n:O)) ↔
      Lv (Sd d) (finiteNestedLevel (d+1) k) (n:O) a = a := by
  induction n generalizing a with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero, add_zero, Lv_zero] using
      original_finite_weight_boundary hR (d+1) hk ea
  | succ n ih =>
    let P := (PowerContext.hole (d+1)).extend (n:O)
    have floor : P.floor = (n:O) := by simp [P, PowerContext.floor]
    have top (b : O) : P.top (k:O) b = nestedPower b (d+1) * (k:O) + nestedPower b d * (n:O) := by
      simp [P, PowerContext.top, PowerContext.prefix]
    have C := (calibrationG (good_all d) (cal_level (d+1) k) (n:O)).1
    have kp : (0:O) < (k:O) := by exact_mod_cast (show 0 < k by omega)
    have Psmall : max (k:O) P.floor < a := by
      rw [floor]
      exact max_lt ((natCast_lt_omega0 k).trans (omega_lt_of_epsilon ea))
        ((natCast_lt_omega0 n).trans (omega_lt_of_epsilon ea))
    have H := P.carry hR d kp C (Or.inr rfl)
      (fun u i => positive_veblen_epsilon C (zero_lt_one.trans_le (le_self_add : (1:O) ≤ 1+u)) i)
      (fun _ => rfl)
      (fun {b} eb _ => by rw [top, veblenWith_one C.normal, mem_range_deriv C.normal]; exact ih eb)
      ea Psmall
    simpa only [top, Nat.cast_succ, mul_add, mul_one, add_assoc, Lv_succ, finiteNestedLevel] using H

private theorem successor_power_omega_tail_range (hR : presents (· ≤ 1) true R)
    (d k : ℕ) (hk : 1 ≤ k) {a : O} (ea : (ω : O)^a = a) :
    R 1 a (nestedPower a (d+1) * (k:O) + nestedPower a d * ω) ↔
      a ∈ Set.range (Lv (Sd d) (finiteNestedLevel (d+1) k) ω) := by
  let Y (c : O) := nestedPower a (d+1) * (k:O) + nestedPower a d * c
  have N : IsNormal Y := (isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon ea d))
  have low : a ≤ Y 0 := by
    change a ≤ nestedPower a (d+1) * (k:O) + nestedPower a d * 0
    rw [mul_zero, add_zero]
    have one : (1:O) ≤ (k:O) := by exact_mod_cast hk
    have h := mul_le_mul_right one (nestedPower a (d+1))
    rw [mul_one] at h
    exact (epsilon_lt_nestedPower ea (d+1)).le.trans h
  rw [range_Lv_limit (f:=finiteNestedLevel (d+1) k) (good_all d) (cal_level (d+1) k) isSuccLimit_omega0]
  constructor
  · intro reach j hj
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hj
    exact (successor_power_finite_tail_iff hR d k hk n ea).mp
      (rowOne_between hR le_rfl (low.trans (N.monotone zero_le)) (N.monotone hj.le) reach)
  · intro fixed
    have limit := N.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl (low.trans_lt (N.strictMono omega0_pos))
      (fun _ h => limit.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bω
    obtain ⟨j,jω,bj⟩ := (N.lt_iff_exists_lt isSuccLimit_omega0).mp bω
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
    exact rowOne_between hR le_rfl ab bj.le
      ((successor_power_finite_tail_iff hR d k hk n ea).mpr (fixed _ jω))

/-- An open stack with `k+1` markers corresponds to keeping `k` full blocks
and replacing the last block by an omega coefficient on the next lower power. -/
theorem original_open_marker_minimum (hR : presents (· ≤ 1) true R) (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {a : O | (ω : O)^a = a ∧
      R 1 a (nestedPower a d * (k:O) + a^((d+1:ℕ):O) * ω)} (openMarkerValue d (k+1)) := by
  have ea := (cal_level d k).epsilon _ (openMarkerValue_fixed d k)
  cases d with
  | zero =>
    have C := cal_level 0 k
    have v : openMarkerValue 0 (k+1) = veblenWith (finiteNestedLevel 0 k) ω 0 := by
      rw [openMarkerValue, Function.iterate_succ_apply']
      exact push_zero C
    refine ⟨⟨ea, ?_⟩, ?_⟩
    · simpa only [Nat.zero_add, Nat.cast_one, opow_one] using
        (square_omega_tail_range hR ea hk).mpr ⟨0,v.symm⟩
    · rintro a ⟨ea',reach⟩
      simp only [Nat.zero_add, Nat.cast_one, opow_one] at reach
      obtain ⟨j,rfl⟩ := (square_omega_tail_range hR ea' hk).mp reach
      rw [v]
      exact (isNormal_veblenWith C.normal ω).monotone zero_le
  | succ d =>
    have C := cal_level (d+1) k
    have v : openMarkerValue (d+1) (k+1) = Lv (Sd d) (finiteNestedLevel (d+1) k) ω 0 := by
      rw [openMarkerValue, Function.iterate_succ_apply']
      exact Tx_zero (good_all d) C
    refine ⟨⟨ea, (successor_power_omega_tail_range hR d k hk ea).mpr ⟨0,v.symm⟩⟩, ?_⟩
    rintro a ⟨ea',reach⟩
    obtain ⟨j,rfl⟩ := (successor_power_omega_tail_range hR d k hk ea').mp reach
    rw [v]
    exact (calibrationG (good_all d) C ω).1.normal.monotone zero_le

/-- A literal positive `E` choice yields an open marker stack. Its rank lies
between the preceding coefficient minimum and the minimum for its copied coefficient. -/
theorem original_nested_fundamental_step (hR : presents (· ≤ 1) true R) (d m : ℕ) :
    let k := 2^(m+1)
    let child := (atUnit .nil .nil (markerSeq (d+1) k .nil)).rows
    Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child (openMarkerValue d k) ∧
      IsLeast (nestedCoefficientSources R d (k:O)) (finiteCoefficientMinimum d k) ∧
      finiteCoefficientMinimum d (k-1) ≤ openMarkerValue d k ∧
      openMarkerValue d k < finiteCoefficientMinimum d k := by
  dsimp only
  have hk : 1 ≤ 2^(m+1) := Nat.one_le_two_pow
  have e : 2^(m+1)-1+1 = 2^(m+1) := by omega
  refine ⟨(omega_marker_steps d).2 (m+1), ?_, original_finite_coefficient_minimum hR d hk, ?_⟩
  · simpa only [e] using open_marker_rank d (2^(m+1)-1)
  · simpa only [e] using openMarkerValue_bounds d (2^(m+1)-1)

/-- The exact operation-level translation at every positive fundamental index. -/
theorem original_nested_fundamental_exact (hR : presents (· ≤ 1) true R) (d m : ℕ) :
    let k := 2^(m+1)
    let child := (atUnit .nil .nil (markerSeq (d+1) k .nil)).rows
    Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child (openMarkerValue d k) ∧
      IsLeast {a : O | (ω : O)^a = a ∧
        R 1 a (nestedPower a d * ((k-1:ℕ):O) + a^((d+1:ℕ):O) * ω)} (openMarkerValue d k) := by
  dsimp only
  have step := original_nested_fundamental_step hR d m
  have large : 2 ≤ 2^(m+1) := by
    rw [pow_succ]
    have one : 1 ≤ 2^m := Nat.one_le_two_pow
    omega
  have pos : 1 ≤ 2^(m+1)-1 := by omega
  have e : 2^(m+1)-1+1 = 2^(m+1) := by omega
  exact ⟨step.1, step.2.1, by simpa only [e] using original_open_marker_minimum hR d pos⟩

/-- The literal raw children and the finite reflection minima are cofinal in
the very same limit, whose value is both the raw rank and the original minimum. -/
theorem original_nested_fundamental_sup (hR : presents (· ≤ 1) true R) (d : ℕ) :
    let p := B (d+2) (action 0) 0
    HasRankRaw (openRowsD d [1]) p ∧ IsLeast (nestedCoefficientSources R d ω) p ∧
      (⨆ m : ℕ, openMarkerValue d (2^(m+1))) = p ∧
      (⨆ m : ℕ, finiteCoefficientMinimum d (2^(m+1))) = p := by
  dsimp only
  let v (m : ℕ) := openMarkerValue d (2^(m+1))
  let u (m : ℕ) := finiteCoefficientMinimum d (2^(m+1))
  have steps (m : ℕ) := original_nested_fundamental_step hR d m
  have limit : HasRankRaw (openRowsD d [1]) (⨆ m : ℕ, v m) :=
    HasRankRaw.lim v _ (omega_marker_steps d).1 (fun m => (steps m).1) (fun m => (steps m).2.1)
  have sup := hasRankRaw_unique limit (raw_P d)
  refine ⟨raw_P d, original_omega_coefficient_minimum hR d, sup, ?_⟩
  change (⨆ m : ℕ, u m) = _
  rw [← sup]
  refine (Ordinal.iSup_le fun m => ?_).antisymm (Ordinal.iSup_le fun m => ?_)
  · have h (m : ℕ) : 2^(m+1) ≤ 2^(m+1+1)-1 := by
      have pos : 0 < 2^(m+1) := Nat.two_pow_pos _
      rw [pow_succ]
      omega
    exact ((finiteCoefficientMinimum_mono d (h m)).trans (steps (m+1)).2.2.2.1).trans
      (Ordinal.le_iSup v (m+1))
  · exact (steps m).2.2.2.2.le.trans (Ordinal.le_iSup u m)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_dyadic_coefficient_intersection
#print axioms LogicUnity.CrossRepo.original_open_marker_minimum
#print axioms LogicUnity.CrossRepo.original_nested_fundamental_step
#print axioms LogicUnity.CrossRepo.original_nested_fundamental_exact
#print axioms LogicUnity.CrossRepo.original_nested_fundamental_sup
