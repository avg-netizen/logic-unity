import LogicUnity.CrossRepo.CubeOrdinalCoefficients

/-! A-R70: complete original depth-one calibration, including arbitrary
finite leading cube multiplicities, ordinary offsets, and raw ranks. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def twoPartnerLevel (k : ℕ) : O→O := (Sd 1)^[k] (scale 0)

private theorem twoPartnerLevel_cal (k : ℕ) :
    Calibrates (twoPartnerLevel k) ((B 2)^[k] (action 0)) := cal_level 1 k

private theorem twoPartnerLevel_one : twoPartnerLevel 1=cubeBase := rfl

private theorem twoPartnerLevel_succ (k : ℕ) : twoPartnerLevel (k+1)=Sd 1 (twoPartnerLevel k) :=
  Function.iterate_succ_apply' (Sd 1) k (scale 0)

private theorem power_cube (a : O) : nestedPower a 1=a*a*a := by
  change a^((3:ℕ):O)=a*a*a
  rw [opow_natCast,pow_succ,pow_two]

private theorem diagonal_range_at_self (cal : Calibrates f g) (a : O) :
    a∈Set.range (veblenWith f a) ↔ diagonal f a=a := by
  constructor
  · rintro ⟨i,eq⟩
    have lo := left_le_veblenWith cal.normal cal.positive a 0
    have zeroI : (0:O) ≤ i := zero_le
    have hi := ((isNormal_veblenWith cal.normal a).monotone zeroI).trans_eq eq
    exact le_antisymm hi lo
  · exact fun h=>⟨0,h⟩

private theorem level_zero (f : O→O) : cubeCoefficientLevel f 0=f := Lv_zero diagonal f

private theorem not_limit_zero : ¬IsSuccLimit (0:O) := fun h=>h.ne_bot rfl

private theorem cube_weight_source_phase (hR : presents (· ≤ 1) true R)
    {f g : O→O} (cal : Calibrates f g) {k : ℕ} (hk : 1<k)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (nestedPower a 1*(k:O)) ↔ f a=a))
    {a u : O} (ea : (ω : O)^a=a) (ua : u≤a) :
    R 1 a (cubeSquareTop k 0 u a) ↔ a∈Set.range (veblenWith f (1+u)) := by
  have phase := cube_ordinal_square_phase hR cal hk.le (c:=0) (Or.inl hk)
    (by
      intro a ea _
      simpa only [cubeSquareTop,mul_zero,add_zero,if_neg not_limit_zero,level_zero] using base ea)
    u a ea (epsilon_pos ea) ua
  simpa only [cubeCoefficientStage,level_zero,squarePhaseShift,if_neg not_limit_zero] using phase

private theorem first_square_above_weight (hR : presents (· ≤ 1) true R)
    {k : ℕ} (hk : 1≤k)
    (base : ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (nestedPower a 1*(k:O)) ↔ twoPartnerLevel k a=a))
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (cubeSquareTop k 1 0 a) ↔ diagonal (twoPartnerLevel k) a=a := by
  have step : cubeSquareTop k 1 0 a=cubeSquareTop k 0 a a := by
    simp only [cubeSquareTop,mul_zero,add_zero,mul_one]
  by_cases k1 : k=1
  · subst k
    rw [← diagonal_range_at_self (twoPartnerLevel_cal 1),twoPartnerLevel_one]
    simpa only [cubeSquareTop,Nat.cast_one,mul_one,mul_zero,add_zero,power_cube] using
      original_cube_source_phase hR ea (epsilon_pos ea) le_rfl
  · have wide : 1<k := Nat.lt_of_le_of_ne hk (Ne.symm k1)
    have phase := cube_weight_source_phase hR (twoPartnerLevel_cal k) wide base ea (le_rfl : a≤a)
    rwa [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,
      diagonal_range_at_self (twoPartnerLevel_cal k),←step] at phase

private theorem cube_weight_boundary_next (hR : presents (· ≤ 1) true R)
    {k : ℕ} (hk : 1≤k)
    (base : ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (nestedPower a 1*(k:O)) ↔ twoPartnerLevel k a=a))
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedPower a 1*((k+1:ℕ):O)) ↔ twoPartnerLevel (k+1) a=a := by
  have calc' := cube_ordinal_squared_coefficient hR (twoPartnerLevel_cal k) hk
    (first_square_above_weight hR hk base) a (epsilon_pos ea) a ea le_rfl
  have step : cubeSquareTop k a 0 a=nestedPower a 1*((k+1:ℕ):O) := by
    rw [cubeSquareTop,mul_zero,add_zero,Nat.cast_succ,mul_add,mul_one,power_cube]
  rw [step,if_pos (epsilon_is_limit ea),cubeCoefficientLevel,range_Lv_limit good_base
    (twoPartnerLevel_cal k) (epsilon_is_limit ea)] at calc'
  rw [twoPartnerLevel_succ]
  change _ ↔ Sx diagonal (twoPartnerLevel k) a=a
  rw [Sx_fixed_iff good_base (twoPartnerLevel_cal k)]
  exact calc'.trans ⟨fun h=>⟨epsilon_pos ea,h⟩,fun h=>h.2⟩

/-- Every finite leading cube boundary is exactly its iterated
two-copy transformer, rather than an extrapolation from raw syntax. -/
theorem original_cube_weight_boundary (hR : presents (· ≤ 1) true R) :
    ∀ k : ℕ, 1≤k → ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (nestedPower a 1*(k:O)) ↔ twoPartnerLevel k a=a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk a ea
    by_cases k1 : k=1
    · subst k
      rw [Nat.cast_one,mul_one,power_cube,twoPartnerLevel_one]
      exact original_cube_reach_iff hR ea
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      exact cube_weight_boundary_next hR (by omega)
        (fun ea=>ih n (by omega) (by omega) ea) ea

/-- The original row throughout all proper positive square
coefficients of any finite leading cube block. -/
theorem original_cube_weight_square_phase (hR : presents (· ≤ 1) true R)
    {k : ℕ} (hk : 1≤k) {a c u : O} (ea : (ω : O)^a=a)
    (cp : 0<c) (ca : c<a) (ua : u≤a) :
    R 1 a (cubeSquareTop k c u a) ↔ a∈Set.range (cubeCoefficientStage (twoPartnerLevel k) c u) := by
  have base : ∀ {b : O}, (ω : O)^b=b →
      (R 1 b (nestedPower b 1*(k:O)) ↔ twoPartnerLevel k b=b) :=
    fun e=>original_cube_weight_boundary hR k hk e
  have sq := cube_ordinal_squared_coefficient hR (twoPartnerLevel_cal k) hk
    (first_square_above_weight hR hk base)
  exact cube_ordinal_square_phase hR (twoPartnerLevel_cal k) hk (Or.inr cp)
    (fun {a} e lt=>sq c cp a e lt.le) u a ea ca ua

noncomputable def allTwoPartnerRank (m x : ℕ) : O→O :=
  veblenWith (twoPartnerLevel (m+1)) (1+(x:O))

private theorem two_top (hR : presents (· ≤ 1) true R) (m x : ℕ) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a 1) m x) ↔ a∈Set.range (allTwoPartnerRank m x) := by
  cases m with
  | zero =>
    have E : (1:O)+(x:O)=((1+x:ℕ):O) := by simp only [Nat.cast_add,Nat.cast_one]
    have up : 0 < (1:O)+(x:O) := zero_lt_one.trans_le le_self_add
    have uA : (1:O)+(x:O)≤a := (E.symm ▸ (natCast_lt_omega0 (1+x)).trans (omega_lt_of_epsilon ea)).le
    simpa only [nestedTop,power_cube,allTwoPartnerRank,Nat.zero_add,twoPartnerLevel_one] using
      original_cube_source_phase hR ea up uA
  | succ m =>
    have H := cube_weight_source_phase hR (twoPartnerLevel_cal (m+2)) (by omega)
      (original_cube_weight_boundary hR (m+2) (by omega)) ea
      ((natCast_lt_omega0 x).trans (omega_lt_of_epsilon ea)).le
    simpa only [nestedTop,cubeSquareTop,mul_zero,add_zero,allTwoPartnerRank] using H

private theorem gamma_eps {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq g
  rw [←veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0:O)

private theorem rank_eps (m x : ℕ) (i : O) :
    (ω : O)^(allTwoPartnerRank m x i)=allTwoPartnerRank m x i := by
  apply (twoPartnerLevel_cal (m+1)).epsilon
  have H := veblenWith_veblenWith_of_lt (twoPartnerLevel_cal (m+1)).normal
    (show 0<(1:O)+(x:O) from zero_lt_one.trans_le le_self_add) i
  rwa [veblenWith_zero] at H

theorem presented_all_two_partner_iff (hR : presents (· ≤ 1) true R) (m x : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 1 m x a b) ↔ a∈Set.range (allTwoPartnerRank m x) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,reach⟩
    exact (two_top hR m x (gamma_eps g)).mp reach
  · rintro ⟨i,rfl⟩
    let a := allTwoPartnerRank m x i
    have ea := rank_eps m x i
    have top := (two_top hR m x ea).mpr (show a∈Set.range (allTwoPartnerRank m x) from ⟨i,rfl⟩)
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    have below : a*a ≤ nestedTop a (nestedPower a 1) m x := by
      have lb : a*a ≤ nestedPower a 1 :=
        sq ▸ le_self_add.trans (epsilon_nestedPower_separated ea (show 0<1 by decide)).le
      cases m with
      | zero => exact lb.trans le_self_add
      | succ m =>
        change a*a ≤ nestedPower a 1*((m+2:ℕ):O)+a*(x:O)
        have one : (1:O) ≤ ((m+2:ℕ):O) := by exact_mod_cast (show 1≤m+2 by omega)
        have B := mul_le_mul_right one (nestedPower a 1)
        rw [mul_one] at B
        exact lb.trans (B.trans le_self_add)
    have reach := rowOne_between hR le_rfl (square_lt ea).le below top
    exact ⟨mem_range_gamma.mp ((rowOne_square_iff_gamma hR ea).mp reach),top⟩

theorem original_all_two_partner_bridge (hR : presents (· ≤ 1) true R) (m x : ℕ) :
    let a := allTwoPartnerRank m x 0
    HasRankRaw (gadgetLevelRows 1 (m+1) x) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 1 m x a b} a ∧
      IsLeast {b : Fin 2→O | SignedNestedGadgetAt (R 1) 1 m x a b}
        (fun i=>nestedPower a i) := by
  let a := allTwoPartnerRank m x 0
  have raw : HasRankRaw (gadgetLevelRows 1 (m+1) x) a := raw_gadget_level 1 (m+1) x
  obtain ⟨b,sign⟩ := (presented_all_two_partner_iff hR m x).mpr
    (show a∈Set.range (allTwoPartnerRank m x) from ⟨0,rfl⟩)
  have canon := (presented_nested_signed_minimizer hR (by decide) (fun _ h=>h) sign.toNestedGadgetAt).1
  refine ⟨raw,⟨⟨_,sign⟩,?_⟩,⟨canon,?_⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (presented_all_two_partner_iff hR m x).mp hz
    exact (isNormal_veblenWith (twoPartnerLevel_cal (m+1)).normal _).monotone zero_le
  · intro z hz i
    exact (presented_nested_normalization hR (by decide) hz.toNestedGadgetAt).2.1 i

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_cube_weight_boundary
#print axioms LogicUnity.CrossRepo.original_cube_weight_square_phase
#print axioms LogicUnity.CrossRepo.original_all_two_partner_bridge
