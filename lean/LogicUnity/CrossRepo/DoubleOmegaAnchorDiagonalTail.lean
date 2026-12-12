import LogicUnity.CrossRepo.DoubleOmegaAnchorDiagonalMinimum
import LogicUnity.CrossRepo.DoubleOmegaAnchorTailCopy

/-! Exact next carry after the movable two-anchor diagonal. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def twoAnchorSquareSource (a : O) : O :=
  doubleOmegaCopies 2 a+nestedPower a 0

private theorem nestedSquare_eq_mul (a : O) : nestedPower a 0=a*a := by
  change a^((2:ℕ):O)=a*a
  rw [opow_natCast,pow_two]

private theorem twoAnchorSquareSource_eq (a : O) :
    twoAnchorSquareSource a=doubleOmegaCopiesOrdinalSource 2 a a := by
  simp only [twoAnchorSquareSource,doubleOmegaCopiesOrdinalSource,nestedSquare_eq_mul]

private noncomputable def squareExponent : BandTerm :=
  .node .root 2 (.old 0)

private noncomputable def squareTail (r : O) : BandTerm :=
  .node squareExponent 1 (.old r)

private theorem squareTail_ok {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    (squareTail r).Valid a ∧ (squareTail r).val a=nestedPower a 0+r := by
  have ap := epsilon_pos ea
  have expEq : squareExponent.val a=a+a := by
    simp only [squareExponent,BandTerm.val,ea,add_zero,Nat.cast_two,
      show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have exV : squareExponent.Valid a := by
    refine ⟨trivial,ap,le_rfl,by decide,?_,?_⟩
    · change 0<(ω:O)^a
      rw [ea]
      exact ap
    · change a<squareExponent.val a
      rw [expEq]
      exact lt_add_of_pos_right _ ap
  have exp : (ω:O)^(squareExponent.val a)=nestedPower a 0 := by
    rw [expEq,opow_add,ea,nestedSquare_eq_mul]
  have E : (squareTail r).val a=nestedPower a 0+r := by
    simp only [squareTail,BandTerm.val,exp,Nat.cast_one,mul_one]
  have large := epsilon_lt_nestedPower ea 0
  refine ⟨⟨exV,ra,?_,by decide,?_,?_⟩,E⟩
  · rw [expEq]
    exact le_self_add
  · rw [exp]
    exact ra.trans large
  · change a<(squareTail r).val a
    rw [E]
    exact large.trans_le le_self_add

private theorem square_full_term_ok {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    let T := attachDoubleOmegaAnchors 2 (squareTail r)
    T.IsNew ∧ T.Valid a ∧ T.val a=twoAnchorSquareSource a+r := by
  obtain ⟨V,E⟩ := squareTail_ok ea ra
  have L : (squareTail r).val a<doubleOmegaAnchor a := by
    rw [E]
    exact ((isNormal_add_right (nestedPower a 0)).strictMono ra).trans_le
      (nested_square_end_le_double_anchor ea)
  obtain ⟨N,V',E'⟩ := attachDoubleOmegaAnchors_ok ea (by decide : 0<(2:ℕ)) V L
  exact ⟨N,V',by rw [E',E,twoAnchorSquareSource,add_assoc]⟩

theorem two_anchor_square_source_short_succ_iff (hR : presents (·≤1) true R)
    {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    R 1 a (twoAnchorSquareSource a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ 0<d ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (twoAnchorSquareSource d+r) := by
  constructor
  · intro H
    apply protected_two_anchor_tail_reflect hR (by decide) (G:=fun x=>nestedPower x 0)
      ea (epsilon_pos ea) ra (le_self_add.trans (nested_square_end_le_double_anchor ea)) ∅
    · simp
    · intro _ _ _ _ _ square
      exact square
    · exact H
  · intro H
    obtain ⟨N,V,E⟩ := square_full_term_ok ea ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea V N (by
      intro p pa
      obtain ⟨d,dp,da,_,rd,de,reach⟩ := H p pa
      obtain ⟨_,D,F⟩ := square_full_term_ok de rd
      exact ⟨d,da,dp,de,D,F.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one,add_assoc] at J
    exact J

theorem two_anchor_square_source_endpoint (hR : presents (·≤1) true R) :
    CofinalEndpoint R twoAnchorSquareSource twoAnchorDiagonalRange 0 := by
  refine ⟨isNormal_deriv _,two_anchor_diagonal_range_epsilon hR,?_,?_,?_⟩
  · intro a ea _
    change a≤doubleOmegaCopies 2 a+nestedPower a 0
    have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
      simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    rw [E]
    exact A.le.trans (le_self_add.trans le_self_add)
  · intro a ea _
    rw [twoAnchorSquareSource_eq,two_anchor_diagonal_range_iff hR ea]
  · intro a r ea _ ra
    exact two_anchor_square_source_short_succ_iff hR ea ra

theorem two_anchor_square_plus_source_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (twoAnchorSquareSource a+a) ↔ a∈Set.range (deriv twoAnchorDiagonalRange) :=
  ((two_anchor_square_source_endpoint hR).whole_source hR ea (epsilon_pos ea)).trans
    (mem_range_deriv (isNormal_deriv _)).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_anchor_square_plus_source_iff
