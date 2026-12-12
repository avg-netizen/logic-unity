import LogicUnity.CrossRepo.DoubleOmegaAnchorScalarReflect

/-! A finite omega-band polynomial can sit underneath a proper
coefficient of the lower double-omega power in the same copy. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem lower_band_lt_second {a : O} (ea : (ω:O)^a=a) (N : ℕ) :
    higherOmegaPower a N<omegaMultiplePower a 2 := by
  simpa only [higherOmegaPower,multipleSuccessorPower,Nat.cast_one,mul_one] using
    multipleSuccessorPower_lt_next ea 1 N

private theorem second_coeff_below_anchor {a c t : O} (ca : c<a)
    (tA : t<omegaMultiplePower a 2) : omegaMultiplePower a 2*c+t<doubleOmegaAnchor a := by
  let W := omegaMultiplePower a 2
  have E : doubleOmegaAnchor a=W*a := by
    rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
  rw [E]
  calc W*c+t<W*c+W := (isNormal_add_right _).strictMono tA
    _=W*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _≤W*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem ProtectedHigherOmegaTail.prepend_second_power (hR : presents (·≤1) true R)
    {N D : ℕ} {floor : O} {V : O→O} (T : ProtectedHigherOmegaTail R N D floor V) (c : O) :
    ProtectedPreAnchorTail R N D (max c floor) (fun a=>omegaMultiplePower a 2*c+V a) := by
  classical
  by_cases H : c=0
  · subst c
    simpa only [max_eq_right zero_le,mul_zero,zero_add] using T.toPreAnchor
  have cp := pos_of_ne_zero H
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact second_coeff_below_anchor ((le_max_left _ _).trans_lt fa)
      ((T.small ea ((le_max_right _ _).trans_lt fa) ra).trans (lower_band_lt_second ea N))
  · obtain ⟨M,_,V'⟩ := omegaMultiple_coefficient_term (by decide : 0<(2:ℕ)) floor
      (fun a r=>V a+r) (fun e fl rt=>(T.small e fl rt).trans (lower_band_lt_second e N)) T.term c cp
    exact ⟨M,fun ea fa ra=>by
      simpa only [add_assoc] using
        V' ea ((le_max_left _ _).trans_lt fa) ((le_max_right _ _).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left _ _).trans_lt fa
    obtain ⟨S,ms,cs,fs⟩ := finite_omegaMultiple_coefficient_trace hR ea cp ca (by decide : 0<(2:ℕ))
    obtain ⟨U,mu,cu,fu⟩ := T.trace ea ((le_max_right _ _).trans_lt fa)
    let b := omegaMultiplePower a 2*c
    let Q := insert (b+V a) (S∪U)
    have is : S⊆Q := fun _ z=>Finset.mem_insert_of_mem (Finset.mem_union_left _ z)
    have iu : U⊆Q := fun _ z=>Finset.mem_insert_of_mem (Finset.mem_union_right _ z)
    refine ⟨Q,Finset.mem_insert_self _ _,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (second_coeff_below_anchor ca ((cu _ mu).trans (lower_band_lt_second ea N))).le
      rcases Finset.mem_union.mp hx with hs|hu
      · exact (cs _ hs).trans (second_coeff_below_anchor ca
          ((scaleTail_le c).trans_lt (ca.trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))).le
      · exact (cu _ hu).le.trans ((lower_band_lt_second ea N).le.trans
          (omegaMultiple_le_multipleSuccessor ea 2 1))
    · intro f C keep ef cf nested higher force
      have head := fs f (C.restrict is) (fun x xs=>keep x (is xs)) ef
        ((le_max_left _ _).trans_lt cf) force
      have low := fu f (C.restrict iu) (fun x xu=>keep x (iu xu)) ef
        ((le_max_right _ _).trans_lt cf) (fun i hi=>nested i hi.le) (fun i hi=>higher i hi.le)
      exact (add_le_add head low).trans_eq (C.add _ (is ms) _ (iu mu) _ (Finset.mem_insert_self _ _) rfl)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ProtectedHigherOmegaTail.prepend_second_power
