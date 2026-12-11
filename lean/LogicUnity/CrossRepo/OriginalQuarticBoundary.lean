import LogicUnity.CrossRepo.CubedCoefficientOffsets

/-! Exact transfinite leading cube coefficients, including the
quartic boundary and its original three-partner calibration. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {f g : O→O}

theorem coefficient_test_self {S T : (O→O)→(O→O)} (G : Good S T) (cal : Calibrates f g) {a : O}
    (ea : (ω : O)^a=a) : coefficientTest S f a a ↔ Sx S f a=a := by
  have lim := epsilon_is_limit ea
  rw [coefficientTest,if_pos lim,range_Lv_limit G cal lim,Sx_fixed_iff G cal]
  exact ⟨fun fixed=>⟨epsilon_pos ea,fixed⟩,fun H=>H.2⟩

private theorem self_diagonal_iff (ca : Calibrates f g) (a : O) :
    a∈Set.range (veblenWith f a) ↔ diagonal f a=a := by
  constructor
  · rintro ⟨n,eq⟩
    have lo := left_le_veblenWith ca.normal ca.positive a 0
    have hi := ((isNormal_veblenWith ca.normal a).monotone (show (0:O) ≤ n from zero_le)).trans_eq eq
    exact le_antisymm hi lo
  · intro e
    exact ⟨0,e⟩

private theorem first_stage_shift_eq_self {a : O} (ea : (ω : O)^a=a) (p : O) :
    squarePhaseShift p+a=a := by
  unfold squarePhaseShift
  split
  · exact zero_add a
  · exact one_add_of_omega0_le (omega_lt_of_epsilon ea).le

theorem cubed_offset_carry (hR : presents (· ≤ 1) true R)
    {S T : (O→O)→(O→O)} (G : Good S T) (cal : Calibrates f g)
    {c v : O} (hc : 1<c) (p : O)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a → v<a →
      (R 1 a (cubedCoefficientTop c v 0 a) ↔ coefficientTest S f p a))
    {a : O} (ea : (ω : O)^a=a) (ca:c<a) (va:v<a) :
    R 1 a (cubedCoefficientTop c (v+1) 0 a) ↔ diagonal (Lv S f p) a=a := by
  have H := cubed_source_offset_phase hR G cal hc v p base a a ea ca va le_rfl
  have E : cubedCoefficientTop c (v+1) 0 a=cubedCoefficientTop c v a a := by
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    simp only [cubedCoefficientTop,cubedLower,sq,mul_add,mul_one,mul_zero,add_zero,add_assoc]
  rw [E,H,first_stage_shift_eq_self ea,
    self_diagonal_iff (calibrationG G cal p).1]

theorem cubed_square_coefficients (hR : presents (· ≤ 1) true R)
    {S T : (O→O)→(O→O)} (G : Good S T) (cal : Calibrates f g)
    {c : O} (hc : 1<c) (p : O)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a →
      (R 1 a (cubedCoefficientTop c 0 0 a) ↔ coefficientTest S f p a)) :
    ∀ v : O, 0<v → ∀ a : O, (ω : O)^a=a → c<a → v≤a →
      (R 1 a (cubedCoefficientTop c v 0 a) ↔ coefficientTest diagonal (Lv S f p) v a) := by
  have ca' := (calibrationG G cal p).1
  refine ordinal_coefficient_chart hR good_base ca' (floor:=c)
    (Y:=fun v a=>cubedCoefficientTop c v 0 a) ?_ ?_ ?_ ?_
  · intro a ea
    simpa only [cubedCoefficientTop,cubedLower,mul_zero,add_zero,Function.comp_def] using
      (isNormal_add_right (nestedPower a 1*c)).comp
        (isNormal_mul_right (nestedPower_pos_of_epsilon ea 0))
  · intro a ea ca v _
    exact (epsilon_lt_nestedPower ea 1).le.trans
      (le_self_add.trans ((nested_grown_coeff_lower ea hc 1).trans le_self_add))
  · intro a ea ca
    have H := cubed_offset_carry hR G cal hc (v:=0) p (fun eb cb _=>base eb cb)
      ea ca (epsilon_pos ea)
    simpa only [zero_add] using H
  · intro v _ ih a ea ca va
    exact cubed_offset_carry hR good_base ca' hc v (fun eb cb vb=>ih eb cb vb) ea ca va

theorem cubed_outer_carry (hR : presents (· ≤ 1) true R)
    {c : O} (hc : 1<c)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a →
      (R 1 a (nestedPower a 1*c) ↔ coefficientTest (Sd 1) (scale 0) c a))
    {a : O} (ea : (ω : O)^a=a) (ca : c<a) :
    R 1 a (nestedPower a 1*(c+1)) ↔ Sd 1 (Lv (Sd 1) (scale 0) c) a=a := by
  have H := cubed_square_coefficients hR (good_all 1) (calibrates 0) hc c
    (fun eb cb=>by simpa only [cubedCoefficientTop,cubedLower,mul_zero,add_zero,zero_add] using base eb cb)
    a (epsilon_pos ea) a ea ca le_rfl
  have E : cubedCoefficientTop c a 0 a=nestedPower a 1*(c+1) := by
    simp only [cubedCoefficientTop,cubedLower,mul_zero,add_zero,nestedPower_step,mul_add,mul_one]
  rw [E,coefficient_test_self good_base (calibrationG (good_all 1) (calibrates 0) c).1 ea] at H
  exact H

/-- All positive leading cube coefficients through the source equal
the iterated two-copy transformer, with the limit range convention. -/
theorem original_ordinal_cube_coefficient (hR : presents (· ≤ 1) true R) :
    ∀ c : O, 0<c → ∀ a : O, (ω : O)^a=a → c≤a →
      (R 1 a (nestedPower a 1*c) ↔ coefficientTest (Sd 1) (scale 0) c a) := by
  intro c cp a ea ca
  apply ordinal_coefficient_chart hR (good_all 1) (calibrates 0)
    (floor:=0) (Y:=fun c a=>nestedPower a 1*c) ?_ ?_ ?_ ?_ c cp a ea (epsilon_pos ea) ca
  · intro b eb
    exact isNormal_mul_right (nestedPower_pos_of_epsilon eb 1)
  · intro b eb _ x xp
    have H := mul_le_mul_right (Order.one_le_iff_pos.mpr xp) (nestedPower b 1)
    rw [mul_one] at H
    exact (epsilon_lt_nestedPower eb 1).le.trans H
  · intro b eb _
    rw [mul_one]
    have E : nestedPower b 1=b*b*b := by
      change b^((3:ℕ):O)=b*b*b
      rw [opow_natCast,pow_succ,pow_two]
    rw [E]
    exact original_cube_reach_iff hR eb
  · intro q qp ih b eb _ qb
    by_cases q1 : q=1
    · subst q
      have E : Lv (Sd 1) (scale 0) 1=Sd 1 (scale 0) :=
        (by simpa only [zero_add,Lv_zero] using Lv_succ (Sd 1) (scale 0) (0:O))
      rw [E,show (1:O)+1=((2:ℕ):O) by norm_num]
      exact original_cube_weight_boundary hR 2 (by decide) eb
    · have qH : 1<q := lt_of_le_of_ne (Order.one_le_iff_pos.mpr qp) (fun h=>q1 h.symm)
      exact cubed_outer_carry hR qH (fun ec qc=>ih ec (epsilon_pos ec) qc) eb qb

theorem original_quartic_reach_iff (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) : R 1 a (nestedPower a 2) ↔ Sd 2 (scale 0) a=a := by
  rw [← show nestedPower a 1*a=nestedPower a 2 from nestedPower_step a 1]
  exact (original_ordinal_cube_coefficient hR a (epsilon_pos ea) a ea le_rfl).trans
    (coefficient_test_self (good_all 1) (calibrates 0) ea)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cubed_square_coefficients
#print axioms LogicUnity.CrossRepo.original_ordinal_cube_coefficient
#print axioms LogicUnity.CrossRepo.original_quartic_reach_iff
