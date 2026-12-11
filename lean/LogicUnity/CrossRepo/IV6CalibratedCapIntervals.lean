import LogicUnity.CrossRepo.ThirdExponentHeldCarry
import LogicUnity.CrossRepo.IV6SelectedEpsilonBrackets

/-! Explicit witnesses for some genuinely long cap brackets.
Any fixed earlier range containing only epsilon values has
cofinally many points outside its own fixed points, below a
later fixed point. Exact calibrations turn this into cap bounds. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem cofinal_range_without_later_fixed_values {f g : O→O}
    (F : IsNormal f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (G : ∀ i,f (g i)=g i) {b : O} (eb : (ω:O)^b=b) (inG : b∈Set.range g) :
    ∀ p<b,∃ d,p<d ∧ d<b ∧ (ω:O)^d=d ∧ d∈Set.range f ∧ d∉Set.range g := by
  obtain ⟨i,rfl⟩ := inG
  intro p pb
  let v := Order.succ p
  let d := f v
  have vb : v<g i := (epsilon_is_limit eb).isSuccPrelimit.succ_lt pb
  have db : d<g i := (F.strictMono vb).trans_eq (G i)
  have ed : (ω:O)^d=d := fe v
  have pd : p<d := (Order.lt_succ p).trans_le F.strictMono.le_apply
  have vd : v<d := (epsilon_is_limit ed).isSuccPrelimit.succ_lt pd
  have non : d∉Set.range g := by
    rintro ⟨k,h⟩
    have less : d<f d := F.strictMono vd
    rw [←h,G] at less
    exact (lt_irrefl _ less)
  exact ⟨d,pd,db,ed,⟨v,rfl⟩,non⟩

theorem level_one_reaches_below_next_epsilon (hR : presents (·≤1) true R)
    {a t : O} (L : a∈level R 1) (at' : a≤t) (tb : t≤nextEpsLevel hR a 0) :
    R 1 a t := by
  obtain ⟨_,b,nb,reach⟩ := L
  exact rowOne_between hR le_rfl at' (tb.trans ((nextEpsLevel_isLeast hR a 0).2 nb.1)) reach

theorem cofinal_calibrated_cap_brackets (hR : presents (·≤1) true R)
    (a : O) {lower upper f g : O→O}
    (F : IsNormal f) (fe : ∀ i,(ω:O)^(f i)=f i) (G : ∀ i,f (g i)=g i)
    (LB : ∀ {x : O}, (ω:O)^x=x → x≤lower x)
    (UB : ∀ {x : O}, (ω:O)^x=x → x≤upper x)
    (Top : ∀ {x : O}, (ω:O)^x=x → upper x≤nextEpsLevel hR x 0)
    (beLower : ∀ {x : O}, (ω:O)^x=x → (R 1 x (lower x) ↔ x∈Set.range f))
    (beUpper : ∀ {x : O}, (ω:O)^x=x → (R 1 x (upper x) ↔ x∈Set.range g)) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      lower d ≤ insideCap hR a 1 d ∧ insideCap hR a 1 d<upper d := by
  dsimp only
  let b := nextEpsLevel hR a 1
  have B := nextEpsLevel_isLeast hR a 1
  have eb : (ω:O)^b=b := level_epsilon 1 B.1.1
  have bg : b∈Set.range g := (beUpper eb).mp
    (level_one_reaches_below_next_epsilon hR B.1.1 (UB eb) (Top eb))
  intro p pb
  obtain ⟨d,pd,db,ed,df,dg⟩ := cofinal_range_without_later_fixed_values F fe G eb bg
    (max p a) (max_lt pb B.1.2)
  have ad := (le_max_right _ _).trans_lt pd
  have C := (insideCap_spec hR a 1 ad db).2
  exact ⟨d,(le_max_left _ _).trans_lt pd,ad,db,ed,
    (C.2 _ (LB ed)).mp ((beLower ed).mpr df),
    lt_of_not_ge (fun ge=>dg ((beUpper ed).mp ((C.2 _ (UB ed)).mpr ge)))⟩

theorem cofinal_third_exponent_to_anchor_brackets (hR : presents (·≤1) true R) (a : O) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      multipleSuccessorPower d 2 3 ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<multipleSuccessorPower d 2 3+doubleOmegaAnchor d := by
  apply cofinal_calibrated_cap_brackets hR a (thirdExponentRange_base hR).normal
    (thirdExponentRange_eps hR) (anchorCountCarry_diagonal.2 (thirdExponentRange_base hR).normal
      (thirdExponentRange_base hR).positive)
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) 3).le
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) 3).le.trans le_self_add
  · intro x ex
    have N := nextEpsLevel_isLeast hR x 0
    have P : IsPrincipal (·+·) (nextEpsLevel hR x 0) := N.1.1 ▸ isPrincipal_add_omega0_opow _
    exact (P (multipleSuccessorPower_inside hR ex 2 3) (multipleSuccessorPower_inside hR ex 2 1)).le
  · exact third_exponent_iff hR
  · exact third_exponent_plus_anchor_iff hR

theorem cofinal_third_exponent_anchor_to_second_brackets (hR : presents (·≤1) true R) (a : O) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      multipleSuccessorPower d 2 3+doubleOmegaAnchor d ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<multipleSuccessorPower d 2 3+multipleSuccessorPower d 2 2 := by
  apply cofinal_calibrated_cap_brackets hR a (thirdExponentAnchorRange_base hR).normal
    (thirdExponentAnchorRange_eps hR) (heldScalarDiagonal_diagonal.2 (thirdExponentAnchorRange_base hR).normal
      (thirdExponentAnchorRange_base hR).positive)
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) 3).le.trans le_self_add
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) 3).le.trans le_self_add
  · intro x ex
    have N := nextEpsLevel_isLeast hR x 0
    have P : IsPrincipal (·+·) (nextEpsLevel hR x 0) := N.1.1 ▸ isPrincipal_add_omega0_opow _
    exact (P (multipleSuccessorPower_inside hR ex 2 3) (multipleSuccessorPower_inside hR ex 2 2)).le
  · exact third_exponent_plus_anchor_iff hR
  · exact third_exponent_plus_second_iff hR

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cofinal_third_exponent_to_anchor_brackets
#print axioms LogicUnity.CrossRepo.cofinal_third_exponent_anchor_to_second_brackets
