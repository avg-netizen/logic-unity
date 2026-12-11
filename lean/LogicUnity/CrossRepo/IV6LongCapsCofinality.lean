import LogicUnity.CrossRepo.DoubleOmegaHeldScalarBoundary
import Proofs.Dec8.IV6LevelTwoCapSupport

/-! A cross-repository obstruction to relying on a uniform finite
cutoff for the original level-two cap matching. The high caps are
cofinal already below the first level-one source. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem level_one_cofinal_multiple_successor (hR : presents (·≤1) true R)
    {a : O} (L : a∈level R 1) {j : ℕ} (jp : 0<j) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ (ω:O)^d=d ∧ R 1 d (multipleSuccessorPower d 2 j+d) := by
  have ea := level_epsilon 1 L
  obtain ⟨_,b,nb,reach⟩ := L
  have U := (nextEpsLevel_isLeast hR a 0).2 nb.1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have V : multipleSuccessorPower a 2 j<b := (multipleSuccessorPower_inside hR ea 2 j).trans_le U
  have P : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have full : R 1 a (multipleSuccessorPower a 2 j+a+1) := by
    have low := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    have hi := P (P V ab) ((one_lt_omega0.trans (omega_lt_of_epsilon ea)).trans ab)
    exact rowOne_between hR le_rfl (low.le.trans (le_self_add.trans le_self_add)) hi.le reach
  have tail : ProtectedHigherOmegaTail R 0 0 1 (fun x=>x) := by
    have H := (OmegaPolynomial.empty : OmegaPolynomial 0).protect hR (ProtectedPowerTail.source hR 0 1)
    simpa only [OmegaPolynomial.eval,OmegaPolynomial.floor,max_eq_right zero_le,mul_one,zero_add] using H
  have room : multipleSuccessorPowerEnd a 2 j≤multipleSuccessorPolynomialTop 2 j (fun x=>x) 0 a := by
    simp only [multipleSuccessorPowerEnd,if_neg (Nat.ne_of_gt jp),multipleSuccessorPolynomialTop,add_zero]
    exact le_rfl
  have H := multiple_successor_higher_succ_iff hR (by decide) jp tail ea
    (one_lt_omega0.trans (omega_lt_of_epsilon ea)) (show (0:O)≤1 from zero_le)
    room (epsilon_pos ea)
  have F := H.mp (by simpa only [multipleSuccessorPolynomialTop,zero_add,add_zero] using full)
  intro p pa
  obtain ⟨d,pd,da,_,_,ed,D⟩ := F p pa
  exact ⟨d,pd,da,ed,by simpa only [multipleSuccessorPolynomialTop,add_zero] using D⟩

theorem first_level_one_cofinal_long_caps (hR : presents (·≤1) true R) {j : ℕ} (jp : 0<j) :
    let b := nextEpsLevel hR 0 1
    ∀ p<b, ∃ d c, p<d ∧ d<b ∧ (ω:O)^d=d ∧ d∉level R 1 ∧
      c<nextEpsLevel hR d 0 ∧ RowOneExactCap R d c ∧ multipleSuccessorPower d 2 j<c ∧
      R 1 d (d*ω^ω) := by
  let b := nextEpsLevel hR 0 1
  have B := nextEpsLevel_isLeast hR 0 1
  dsimp only
  intro p pp
  obtain ⟨d,pd,db,ed,reach⟩ := level_one_cofinal_multiple_successor hR B.1.1 jp p pp
  have nd : d∉level R 1 := fun h=>db.not_ge (B.2 ⟨h,epsilon_pos ed⟩)
  obtain ⟨c,cap,exact⟩ := not_level_one_cap_below_next_epsilon hR nd
  have A := epsilon_lt_multipleSuccessorPower ed (by decide : 0<(2:ℕ)) j
  have hc := (exact.2 _ (A.le.trans le_self_add)).mp reach
  have K : d*ω^ω<multipleSuccessorPower d 2 j := by
    have w : (ω:O)^ω<d :=
      ((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ed)).trans_eq ed
    have le : d*d≤doubleOmegaAnchor d := by
      have N : d*d=nestedPower d 0 := by
        change d*d=d^((2:ℕ):O)
        rw [opow_natCast,pow_two]
      exact N ▸ le_self_add.trans (nested_square_end_le_double_anchor ed)
    exact ((isNormal_mul_right (epsilon_pos ed)).strictMono w).trans_le
      (le.trans (next_held_power_mono ed jp))
  exact ⟨d,c,pd,db,ed,nd,cap,exact,(lt_add_of_pos_right _ (epsilon_pos ed)).trans_le hc,
    rowOne_between hR le_rfl (by
      simpa only [mul_one] using mul_le_mul_right
        ((right_le_opow (ω:O) one_lt_omega0).trans' one_lt_omega0.le) d)
      (K.le.trans le_self_add) reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.level_one_cofinal_multiple_successor
#print axioms LogicUnity.CrossRepo.first_level_one_cofinal_long_caps
