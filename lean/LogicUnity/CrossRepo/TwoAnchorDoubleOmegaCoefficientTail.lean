import LogicUnity.CrossRepo.TwoAnchorDoubleOmegaTail
import LogicUnity.CrossRepo.OmegaMultipleLeadingCoefficient

/-! The two anchor blocks and an arbitrary proper coefficient
of their own lower double-omega band are copied independently. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}
set_option maxHeartbeats 3500000

private theorem band_lt_double {a : O} (ea : (ω:O)^a=a) (N : ℕ) :
    higherOmegaPower a N<omegaMultiplePower a 2 := by
  simpa only [higherOmegaPower,multipleSuccessorPower,Nat.cast_one,mul_one] using
    multipleSuccessorPower_lt_next ea 1 N

private theorem double_coeff_add_lt_anchor {a c s : O} (ca : c<a) (sl : s<omegaMultiplePower a 2) :
    omegaMultiplePower a 2*c+s<doubleOmegaAnchor a := by
  let b := omegaMultiplePower a 2
  have E : doubleOmegaAnchor a=b*a := by
    rw [doubleOmegaAnchor,multipleSuccessorPower_step,multipleSuccessorPower_zero]
  rw [E]
  calc b*c+s<b*c+b := (isNormal_add_right (b*c)).strictMono sl
    _=b*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _≤b*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem anchor_copies_double_omega_coefficient_step (hR : presents (·≤1) true R)
    {k : ℕ} (hk : 2≤k) {N D : ℕ} {floor a c r : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (doubleOmegaCopies k a+(omegaMultiplePower a 2*c+V a)+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (doubleOmegaCopies k e+(omegaMultiplePower e 2*c+V e)+r) := by
  classical
  by_cases cz : c=0
  · subst c
    simpa only [max_eq_right zero_le,mul_zero,zero_add] using
      anchor_copies_higher_tail_step hR hk P ea ((le_max_right _ _).trans_lt ca) ra
  have cp := pos_of_ne_zero cz
  constructor
  · intro reach
    let K := omegaMultiplePower a 2*c
    let G (x : O) := omegaMultiplePower x 2*c+V x
    obtain ⟨S,ms,cs,fs⟩ := finite_omegaMultiple_coefficient_trace hR ea cp
      ((le_max_left _ _).trans_lt ca) (by decide : 0<(2:ℕ))
    obtain ⟨T,mt,ct,ft⟩ := P.trace ea ((le_max_right _ _).trans_lt ca)
    let Q := insert (G a) (S∪T)
    have mS : S⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have mT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have ga : G a<doubleOmegaAnchor a :=
      double_coeff_add_lt_anchor ((le_max_left _ _).trans_lt ca) ((ct _ mt).trans (band_lt_double ea N))
    have QB : ∀ x∈Q,x≤doubleOmegaAnchor a := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ga.le
      rcases Finset.mem_union.mp hx with hS|hT
      · exact (cs _ hS).trans (double_coeff_add_lt_anchor ((le_max_left _ _).trans_lt ca)
          ((scaleTail_le c).trans_lt (((le_max_left _ _).trans_lt ca).trans
            (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))).le
      · exact ((ct _ hT).trans (band_lt_double ea N)).le.trans
          (omegaMultiple_le_multipleSuccessor ea 2 1)
    apply protected_two_anchor_tail_reflect_with_bands hR hk D N ea ca ra ga.le Q QB
    · intro f C fix ef cf fn hn double
      have first := fs f (C.restrict mS) (fun x h=>fix x (mS h)) ef ((le_max_left _ _).trans_lt cf) double
      have last := ft f (C.restrict mT) (fun x h=>fix x (mT h)) ef ((le_max_right _ _).trans_lt cf)
        (fun i hi=>fn i hi.le) (fun i hi=>hn i hi.le)
      have E := C.add K (mS ms) (V a) (mT mt) (G a) (Finset.mem_insert_self _ _) (by rfl)
      exact (add_le_add first last).trans_eq E
    · exact reach
  · intro h
    obtain ⟨tail,_,tailValid⟩ := omegaMultiple_coefficient_term (by decide : 0<(2:ℕ)) floor
      (fun x t=>V x+t) (fun e fl rt=>(P.small e fl rt).trans (band_lt_double e N)) P.term c cp
    have full {x : O} (e : (ω:O)^x=x) (fl : max c floor<x) (rt : r<x) :
        let t := attachDoubleOmegaAnchors k (tail r)
        t.IsNew ∧ t.Valid x ∧ t.val x=doubleOmegaCopies k x+(omegaMultiplePower x 2*c+V x)+r := by
      have cx := (le_max_left _ _).trans_lt fl
      have fx := (le_max_right _ _).trans_lt fl
      obtain ⟨v,eq⟩ := tailValid e cx fx rt
      have lt : (tail r).val x<doubleOmegaAnchor x := by
        rw [eq]
        exact double_coeff_add_lt_anchor cx ((P.small e fx rt).trans (band_lt_double e N))
      obtain ⟨nw,v',eq'⟩ := attachDoubleOmegaAnchors_ok e (by omega : 0<k) v lt
      exact ⟨nw,v',by rw [eq',eq,add_assoc,add_assoc]⟩
    obtain ⟨nw,v,eq⟩ := full ea ca ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea v nw (by
      intro p pa
      obtain ⟨d,pd,da,fl,rt,de,reach⟩ := h p pa
      obtain ⟨_,dv,e⟩ := full de fl rt
      exact ⟨d,da,pd,de,dv,e.symm ▸ reach⟩)
    rwa [eq,Order.succ_eq_add_one,add_assoc] at J

theorem two_anchor_double_omega_coefficient_step (hR : presents (·≤1) true R)
    {N D : ℕ} {floor a c r : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (doubleOmegaCopies 2 a+(omegaMultiplePower a 2*c+V a)+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (doubleOmegaCopies 2 e+(omegaMultiplePower e 2*c+V e)+r) := by
  exact anchor_copies_double_omega_coefficient_step hR (by decide) P ea ca ra

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_anchor_double_omega_coefficient_step
